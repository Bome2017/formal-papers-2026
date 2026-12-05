module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roy Hermann,
"Reflection of optimal supports for k-wise independent bits",
arXiv:2609.25595 (v1), https://arxiv.org/abs/2609.25595v1.
Original paper copyright (c) 2026 Roy Hermann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2609_25595.ExtremalProblem
public import Papers.arxiv_2609_25595.PairedBases

/-!
# Basic Weight Reflection, Dual Polynomial Positivity, and Unique Optimality

For even $k < n$ and any paired dual-feasible basis
$I = J \cup \{n\}$ with $J = \bigcup_{j=1}^{k/2} \{a_j, a_j + 1\} \subseteq \{0, \ldots, n - 1\}$,
this module establishes the reflection identity relating the basic count weights $w^I(p)$ to the
basic weights $w^{I^*}(1 - p)$ of the reflected basis
$I^* = \{n - 1 - s : s \in J\} \cup \{n\}$, proves positivity of the distinguished weight
$w_n^I(p) \ge p^n > 0$ via the dual Lagrange polynomial $Q_I$, deduces reflection of interior
feasibility sets, their closures, and their connected components, and proves that every feasible
paired basis yields the unique optimal count distribution attaining $M(n, k, p) = w_n^I(p)$.
Finally, it formalizes the boundary degeneracy at $p = 1$ (including the explicit $n = 3$, $k = 2$
counterexample showing that closed-interval feasibility sets on $[0, 1]$ do not reflect) and the
normalization formula for the reflected objective value $w_n^{I^*}(1 - p)$.

## Main declarations

* `Papers.arxiv_2609_25595.lagrange_basis_insert_last`,
  `Papers.arxiv_2609_25595.basicWeight_eq_integral_binomial`,
  `Papers.arxiv_2609_25595.sum_sub_mul_choose_pow`,
  `Papers.arxiv_2609_25595.integral_sub_mul_binomial`,
  `Papers.arxiv_2609_25595.basicWeight_eq_reduced_sum_binom`,
  `Papers.arxiv_2609_25595.basicWeight_eq_reduced_integral_binomial`,
  `Papers.arxiv_2609_25595.eval_lagrange_basis_reflectNodes`,
  `Papers.arxiv_2609_25595.integral_lagrange_basis_reflectNodes_binomial`:
  Lagrange factorization, binomial expectation representation, degree-$n$ to degree-$(n - 1)$
  binomial reweighting, and node-reflection identities on $\{0, \ldots, n - 1\}$.
* `Papers.arxiv_2609_25595.dualPoly`, `Papers.arxiv_2609_25595.dualPoly_def`,
  `Papers.arxiv_2609_25595.dualPoly_eq_lagrange_basis`,
  `Papers.arxiv_2609_25595.basicWeight_last_eq_integral_dualPoly`,
  `Papers.arxiv_2609_25595.eval_dualPoly_last`,
  `Papers.arxiv_2609_25595.IsPairedBasis.eval_dualPoly_int_nonneg`,
  `Papers.arxiv_2609_25595.IsPairedBasis.eval_dualPoly_nat_nonneg`,
  `Papers.arxiv_2609_25595.IsPairedBasis.eval_dualPoly_pos_of_notMem`:
  the dual Lagrange polynomial $Q_I(x) = \prod_{j \in J} \frac{x - j}{n - j}$ for node $n$, its
  nonnegativity on $\mathbb{Z}$, and strict positivity outside $I$.
* `Papers.arxiv_2609_25595.basicWeight_reflectBasis`,
  `Papers.arxiv_2609_25595.basicWeight_reflectBasis_cleared`,
  `Papers.arxiv_2609_25595.IsPairedBasis.pow_le_basicWeight_last`,
  `Papers.arxiv_2609_25595.IsPairedBasis.basicWeight_last_ge_pow_pos`,
  `Papers.arxiv_2609_25595.IsPairedBasis.basicWeight_last_pos`,
  `Papers.arxiv_2609_25595.IsPairedBasis.isFeasibleAt_reflectBasis_iff`,
  `Papers.arxiv_2609_25595.IsPairedBasis.forall_basicWeight_pos_reflectBasis_iff`,
  `Papers.arxiv_2609_25595.IsPairedBasis.interiorFeasibleSet_reflectBasis`,
  `Papers.arxiv_2609_25595.IsPairedBasis.closure_interiorFeasibleSet_reflectBasis`,
  `Papers.arxiv_2609_25595.IsPairedBasis.connectedComponentIn_interiorFeasibleSet_reflectBasis`:
  the basic-weight reflection formula, positivity of $w_n^I(p)$, and reflection of interior
  feasibility sets, closures, and connected components.
* `Papers.arxiv_2609_25595.IsPairedBasis.isFeasibleCountDist_basicWeight`,
  `Papers.arxiv_2609_25595.IsPairedBasis.apply_last_le_basicWeight`,
  `Papers.arxiv_2609_25595.IsPairedBasis.eq_basicWeight_of_apply_last_eq`,
  `Papers.arxiv_2609_25595.IsPairedBasis.optimal_countDist_iff`,
  `Papers.arxiv_2609_25595.IsPairedBasis.existsUnique_optimal_countDist`,
  `Papers.arxiv_2609_25595.IsPairedBasis.maxAllOnesProb_eq_basicWeight_last`:
  dual optimality and uniqueness of feasible paired-basis count distributions for $M(n, k, p)$.
* `Papers.arxiv_2609_25595.basicWeight_at_one`, `Papers.arxiv_2609_25595.isFeasibleAt_one_of_mem`,
  `Papers.arxiv_2609_25595.endpoint_fullFeasibleSet_not_reflect_witness`,
  `Papers.arxiv_2609_25595.IsPairedBasis.basicWeight_reflectBasis_last`:
  endpoint degeneracy at $p = 1$, non-reflection of full $[0, 1]$ feasibility sets, and
  normalization of the reflected objective weight.

## Source correspondence

* Section 2 (`reflection-note.tex`, lines 70–102):
  * `\label{eq:lagrange}`: `Papers.arxiv_2609_25595.lagrange_basis_insert_last`.
  * `\label{eq:expectation}`: `Papers.arxiv_2609_25595.basicWeight_eq_integral_binomial`.
  * `\label{eq:reweight}`: `Papers.arxiv_2609_25595.sum_sub_mul_choose_pow` and
    `Papers.arxiv_2609_25595.integral_sub_mul_binomial`.
  * `\label{eq:reduced}`: `Papers.arxiv_2609_25595.basicWeight_eq_reduced_sum_binom` and
    `Papers.arxiv_2609_25595.basicWeight_eq_reduced_integral_binomial`.
  * Reflected Lagrange interpolation and binomial complement step (lines 92–101):
    `Papers.arxiv_2609_25595.eval_lagrange_basis_reflectNodes` and
    `Papers.arxiv_2609_25595.integral_lagrange_basis_reflectNodes_binomial`.
* Section 2 (`reflection-note.tex`, lines 104–110, `\label{eq:dual}`):
  `Papers.arxiv_2609_25595.dualPoly`, `Papers.arxiv_2609_25595.dualPoly_eq_lagrange_basis`,
  `Papers.arxiv_2609_25595.basicWeight_last_eq_integral_dualPoly`,
  `Papers.arxiv_2609_25595.eval_dualPoly_last`,
  `Papers.arxiv_2609_25595.IsPairedBasis.eval_dualPoly_int_nonneg`, and
  `Papers.arxiv_2609_25595.IsPairedBasis.eval_dualPoly_nat_nonneg`.
* Section 2 (`reflection-note.tex`, lines 56–68, `\label{thm:identity}` and
  `\label{eq:identity}`): `Papers.arxiv_2609_25595.basicWeight_reflectBasis`,
  `Papers.arxiv_2609_25595.basicWeight_reflectBasis_cleared`,
  `Papers.arxiv_2609_25595.IsPairedBasis.pow_le_basicWeight_last`,
  `Papers.arxiv_2609_25595.IsPairedBasis.basicWeight_last_ge_pow_pos`,
  `Papers.arxiv_2609_25595.IsPairedBasis.basicWeight_last_pos`,
  `Papers.arxiv_2609_25595.IsPairedBasis.isFeasibleAt_reflectBasis_iff`,
  `Papers.arxiv_2609_25595.IsPairedBasis.forall_basicWeight_pos_reflectBasis_iff`, and
  `Papers.arxiv_2609_25595.IsPairedBasis.interiorFeasibleSet_reflectBasis`.
* Section 2 (`reflection-note.tex`, lines 113–122, `\label{lem:optimal}`):
  `Papers.arxiv_2609_25595.IsPairedBasis.eval_dualPoly_pos_of_notMem`,
  `Papers.arxiv_2609_25595.IsPairedBasis.isFeasibleCountDist_basicWeight`,
  `Papers.arxiv_2609_25595.IsPairedBasis.apply_last_le_basicWeight`,
  `Papers.arxiv_2609_25595.IsPairedBasis.eq_basicWeight_of_apply_last_eq`,
  `Papers.arxiv_2609_25595.IsPairedBasis.optimal_countDist_iff`,
  `Papers.arxiv_2609_25595.IsPairedBasis.existsUnique_optimal_countDist`, and
  `Papers.arxiv_2609_25595.IsPairedBasis.maxAllOnesProb_eq_basicWeight_last`.
* Section 3 (`reflection-note.tex`, lines 144–152):
  component reflection in
  `Papers.arxiv_2609_25595.IsPairedBasis.connectedComponentIn_interiorFeasibleSet_reflectBasis`;
  endpoint closure and full-interval non-reflection (lines 146–148) in
  `Papers.arxiv_2609_25595.IsPairedBasis.closure_interiorFeasibleSet_reflectBasis`,
  `basicWeight_at_one`, `isFeasibleAt_one_of_mem`, and
  `Papers.arxiv_2609_25595.endpoint_fullFeasibleSet_not_reflect_witness`;
  reflected objective normalization (lines 150–152) in
  `Papers.arxiv_2609_25595.IsPairedBasis.basicWeight_reflectBasis_last`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Polynomial ProbabilityTheory

namespace Papers.arxiv_2609_25595

/-! ### Lagrange factorization and binomial reweighting identities -/

/-- Separating the upper node `n ∉ J` factors the Lagrange basis polynomial at any node `s ∈ J`
as $L_s^{J \cup \{n\}}(X) = (n - s)^{-1} (n - X) \ell_s^J(X)$. -/
theorem lagrange_basis_insert_last {n s : ℕ} {J : Finset ℕ} (hn : n ∉ J) (hs : s ∈ J) :
    Lagrange.basis (insert n J) (Nat.cast : ℕ → ℝ) s =
      Polynomial.C ((n : ℝ) - s)⁻¹ * (Polynomial.C (n : ℝ) - Polynomial.X) *
        Lagrange.basis J (Nat.cast : ℕ → ℝ) s := by
  have hns : s ≠ n := fun h ↦ hn (h ▸ hs)
  have hn_erase : n ∉ J.erase s := fun h ↦ hn (Finset.mem_of_mem_erase h)
  rw [Lagrange.basis, Finset.erase_insert_of_ne hns.symm, Finset.prod_insert hn_erase,
    ← Lagrange.basis]
  congr 1
  rw [Lagrange.basisDivisor, show ((s : ℝ) - n)⁻¹ = -((n : ℝ) - s)⁻¹ by
    rw [← neg_sub (n : ℝ) s, inv_neg], map_neg]
  ring

/-- For `p ∈ [0, 1]` and `s ∈ I`, the basic weight `basicWeight n I p s` equals the expectation
of the Lagrange basis polynomial `Lagrange.basis I (Nat.cast : ℕ → ℝ) s` under `Bin(n, ⟨p, hp⟩)`. -/
theorem basicWeight_eq_integral_binomial {n : ℕ} {I : Finset ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {s : ℕ} (hs : s ∈ I) :
    basicWeight n I p s =
      ∫ x, (Lagrange.basis I (Nat.cast : ℕ → ℝ) s).eval (x : ℝ) ∂Bin(n, ⟨p, hp⟩) := by
  rw [basicWeight_eq_sum_binom_lagrange hs, integral_binomial, ← Nat.range_succ_eq_Iic]
  exact Finset.sum_congr rfl fun x _ ↦ (smul_eq_mul _ _).symm

/-- Algebraic binomial reweighting identity: for `1 ≤ n`, any `p : ℝ`, and any `f : ℕ → ℝ`,
$\sum_{x=0}^n \binom{n}{x} p^x (1 - p)^{n - x} (n - x) f(x)
= n(1 - p) \sum_{y=0}^{n - 1} \binom{n - 1}{y} p^y (1 - p)^{n - 1 - y} f(y)$. -/
theorem sum_sub_mul_choose_pow {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.range (n + 1),
      (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * (((n : ℝ) - x) * f x) =
    (n : ℝ) * (1 - p) *
      ∑ y ∈ Finset.range n,
        ((n - 1).choose y : ℝ) * p ^ y * (1 - p) ^ (n - 1 - y) * f y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ, sub_self, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyle : y ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  have hch_nat : (m + 1).choose y * (m + 1 - y) = (m + 1) * m.choose y := by
    have hmul := Nat.choose_mul (n := m + 1) (k := m) (s := y) hyle
    have h1 : (m + 1).choose m = m + 1 := by
      rw [← Nat.choose_symm (Nat.le_succ m)]
      simp
    have h2 : (m + 1 - y).choose (m - y) = m + 1 - y := by
      have hsub : m + 1 - y = m - y + 1 := by omega
      rw [hsub, ← Nat.choose_symm (Nat.le_succ (m - y))]
      simp
    rw [h1, h2] at hmul
    exact hmul.symm
  have hch : ((m + 1).choose y : ℝ) * ((m + 1 : ℕ) - (y : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * (m.choose y : ℝ) := by
    have hle' : y ≤ m + 1 := by omega
    rw [← Nat.cast_sub hle', ← Nat.cast_mul, hch_nat, Nat.cast_mul]
  have hexp : m + 1 - y = m - y + 1 := by omega
  rw [hexp, pow_succ]
  linear_combination p ^ y * (1 - p) ^ (m - y) * (1 - p) * f y * hch

/-- Binomial expectation reweighting identity: for `1 ≤ n`, `p : unitInterval`, and `f : ℕ → ℝ`,
$\mathbb{E}_{X \sim \mathrm{Bin}(n, p)}[(n - X) f(X)]
= n(1 - p) \mathbb{E}_{Y \sim \mathrm{Bin}(n - 1, p)}[f(Y)]$. -/
theorem integral_sub_mul_binomial {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) (f : ℕ → ℝ) :
    ∫ x, ((n : ℝ) - x) * f x ∂Bin(n, p) =
      (n : ℝ) * (1 - (p : ℝ)) * ∫ y, f y ∂Bin(n - 1, p) := by
  simp_rw [integral_binomial, smul_eq_mul, ← Nat.range_succ_eq_Iic]
  rw [Nat.sub_add_cancel hn]
  exact sum_sub_mul_choose_pow hn (p : ℝ) f

/-- Algebraic reduced binomial-sum representation of `basicWeight n (insert n J) p s` for every
interior node `s ∈ J` when all elements of `J` are strictly less than `n` and `p : ℝ` is
arbitrary. -/
theorem basicWeight_eq_reduced_sum_binom {n s : ℕ} {J : Finset ℕ}
    (hJ : ∀ t ∈ J, t < n) (hs : s ∈ J) (p : ℝ) :
    basicWeight n (insert n J) p s =
      (n : ℝ) * (1 - p) / ((n : ℝ) - s) *
        ∑ y ∈ Finset.range n,
          ((n - 1).choose y : ℝ) * p ^ y * (1 - p) ^ (n - 1 - y) *
            (Lagrange.basis J (Nat.cast : ℕ → ℝ) s).eval (y : ℝ) := by
  have hnJ : n ∉ J := fun hn ↦ Nat.lt_irrefl n (hJ n hn)
  have hsn : s < n := hJ s hs
  have hn1 : 1 ≤ n := by omega
  rw [basicWeight_eq_sum_binom_lagrange (Finset.mem_insert_of_mem hs),
    lagrange_basis_insert_last hnJ hs]
  have hterm : ∀ x ∈ Finset.range (n + 1),
      (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) *
        (Polynomial.C ((n : ℝ) - s)⁻¹ * (Polynomial.C (n : ℝ) - Polynomial.X) *
          Lagrange.basis J (Nat.cast : ℕ → ℝ) s).eval (x : ℝ) =
      ((n : ℝ) - s)⁻¹ *
        ((n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) *
          (((n : ℝ) - x) * (Lagrange.basis J (Nat.cast : ℕ → ℝ) s).eval (x : ℝ))) := by
    intro x _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_sub_mul_choose_pow hn1 p (fun y ↦ (Lagrange.basis J (Nat.cast : ℕ → ℝ) s).eval (y : ℝ))]
  ring

/-- Reduced binomial-expectation formula for `basicWeight n (insert n J) p s` at an interior node
`s ∈ J` when all elements of `J` lie in `{0, …, n - 1}` and `p ∈ [0, 1]`:
$w_s^{J \cup \{n\}}(p) = \frac{n(1 - p)}{n - s} \mathbb{E}_{Y \sim \mathrm{Bin}(n - 1, p)}
[\ell_s^J(Y)]$. -/
theorem basicWeight_eq_reduced_integral_binomial {n s : ℕ} {J : Finset ℕ}
    (hJ : ∀ t ∈ J, t < n) (hs : s ∈ J) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    basicWeight n (insert n J) p s =
      (n : ℝ) * (1 - p) / ((n : ℝ) - s) *
        ∫ y, (Lagrange.basis J (Nat.cast : ℕ → ℝ) s).eval (y : ℝ) ∂Bin(n - 1, ⟨p, hp⟩) := by
  have hsn : s < n := hJ s hs
  have hn1 : 1 ≤ n := by omega
  rw [basicWeight_eq_reduced_sum_binom hJ hs p, integral_binomial, ← Nat.range_succ_eq_Iic,
    Nat.sub_add_cancel hn1]
  simp_rw [smul_eq_mul]

private lemma cast_sub_one_sub_of_lt {n s : ℕ} (h : s < n) :
    ((n - 1 - s : ℕ) : ℝ) = (n : ℝ) - 1 - s := by
  have hnat : (n - 1 - s) + 1 + s = n := by omega
  have hreal : ((n - 1 - s : ℕ) : ℝ) + 1 + s = n := by exact_mod_cast hnat
  linarith

/-- Reflecting an interior node set `J ⊆ {0, …, n - 1}` by `t ↦ n - 1 - t` reflects the
corresponding Lagrange basis polynomials via $\ell_{n - 1 - s}^{J^*}(x) = \ell_s^J(n - 1 - x)$. -/
theorem eval_lagrange_basis_reflectNodes {n s : ℕ} {J : Finset ℕ}
    (hJ : ∀ t ∈ J, t < n) (hs : s ∈ J) (x : ℝ) :
    (Lagrange.basis (reflectNodes n J) (Nat.cast : ℕ → ℝ) (n - 1 - s)).eval x =
      (Lagrange.basis J (Nat.cast : ℕ → ℝ) s).eval ((n : ℝ) - 1 - x) := by
  have hsn : s < n := hJ s hs
  rw [Lagrange.basis, Lagrange.basis, Polynomial.eval_prod, Polynomial.eval_prod]
  symm
  refine Finset.prod_bij (fun t _ ↦ n - 1 - t) ?_ ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_erase.mp ht with ⟨hts, htJ⟩
    have htn : t < n := hJ t htJ
    refine Finset.mem_erase.mpr ⟨by omega, (mem_reflectNodes_iff hJ).mpr ⟨by omega, ?_⟩⟩
    have hsub : n - 1 - (n - 1 - t) = t := by omega
    rwa [hsub]
  · intro t₁ ht₁ t₂ ht₂ heq
    have h₁ : t₁ < n := hJ t₁ (Finset.mem_of_mem_erase ht₁)
    have h₂ : t₂ < n := hJ t₂ (Finset.mem_of_mem_erase ht₂)
    omega
  · intro u hu
    rcases Finset.mem_erase.mp hu with ⟨hus, hu_mem⟩
    rcases (mem_reflectNodes_iff hJ).mp hu_mem with ⟨hun, hsub_mem⟩
    exact ⟨n - 1 - u, Finset.mem_erase.mpr ⟨by omega, hsub_mem⟩, by omega⟩
  · intro t ht
    have htn : t < n := hJ t (Finset.mem_of_mem_erase ht)
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, cast_sub_one_sub_of_lt hsn, cast_sub_one_sub_of_lt htn]
    have hden :
        (((n : ℝ) - 1 - s - ((n : ℝ) - 1 - t))⁻¹) = -(((s : ℝ) - t)⁻¹) := by
      have hsub : (n : ℝ) - 1 - s - ((n : ℝ) - 1 - t) = -((s : ℝ) - t) := by ring
      rw [hsub, inv_neg]
    rw [hden]
    ring

/-- Expectation symmetry of reflected Lagrange basis polynomials under complementary degree-$(n-1)$
binomial laws: for `J ⊆ {0, …, n - 1}`, `s ∈ J`, and `p : unitInterval`,
$\mathbb{E}_{Y^* \sim \mathrm{Bin}(n - 1, 1 - p)}[\ell_{n - 1 - s}^{J^*}(Y^*)]
= \mathbb{E}_{Y \sim \mathrm{Bin}(n - 1, p)}[\ell_s^J(Y)]$. -/
theorem integral_lagrange_basis_reflectNodes_binomial {n s : ℕ} {J : Finset ℕ}
    (hJ : ∀ t ∈ J, t < n) (hs : s ∈ J) (p : unitInterval) :
    ∫ z, (Lagrange.basis (reflectNodes n J) (Nat.cast : ℕ → ℝ) (n - 1 - s)).eval (z : ℝ)
        ∂Bin(n - 1, unitInterval.symm p) =
      ∫ y, (Lagrange.basis J (Nat.cast : ℕ → ℝ) s).eval (y : ℝ) ∂Bin(n - 1, p) := by
  have hsn : s < n := hJ s hs
  have hn1 : 1 ≤ n := by omega
  have hsymm : (↑(unitInterval.symm p) : ℝ) = 1 - (p : ℝ) := rfl
  simp_rw [integral_binomial, smul_eq_mul, ← Nat.range_succ_eq_Iic, Nat.sub_add_cancel hn1]
  conv_lhs => rw [← Nat.sub_add_cancel hn1, ← Finset.sum_range_reflect]
  rw [Nat.sub_add_cancel hn1]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyn : y < n := Finset.mem_range.mp hy
  have hyle : y ≤ n - 1 := by omega
  rw [Nat.choose_symm hyle, Nat.sub_sub_self hyle, hsymm, sub_sub_cancel,
    eval_lagrange_basis_reflectNodes hJ hs, cast_sub_one_sub_of_lt hyn]
  have harg : (n : ℝ) - 1 - ((n : ℝ) - 1 - y) = (y : ℝ) := by ring
  rw [harg]
  ring

/-! ### The dual Lagrange polynomial at the distinguished node `n` -/

/-- The dual Lagrange polynomial
$Q_I(X) = \prod_{j \in J} ((n - j)^{-1} (X - j))$ associated with the upper endpoint `n` and an
interior node set `J`. -/
noncomputable def dualPoly (n : ℕ) (J : Finset ℕ) : ℝ[X] :=
  ∏ j ∈ J, Polynomial.C ((n : ℝ) - j)⁻¹ * (Polynomial.X - Polynomial.C (j : ℝ))

/-- Definitional unfolding of `dualPoly`. -/
theorem dualPoly_def (n : ℕ) (J : Finset ℕ) :
    dualPoly n J =
      ∏ j ∈ J, Polynomial.C ((n : ℝ) - j)⁻¹ * (Polynomial.X - Polynomial.C (j : ℝ)) := by
  rfl

@[simp, grind =]
theorem dualPoly_empty (n : ℕ) : dualPoly n ∅ = 1 := by
  simp [dualPoly_def]

/-- Pointwise evaluation formula for `dualPoly`. -/
theorem eval_dualPoly (n : ℕ) (J : Finset ℕ) (x : ℝ) :
    (dualPoly n J).eval x = ∏ j ∈ J, ((n : ℝ) - j)⁻¹ * (x - j) := by
  rw [dualPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]

/-- When `n ∉ J`, `dualPoly n J` coincides with the Lagrange basis polynomial at `n` on
`insert n J`. -/
theorem dualPoly_eq_lagrange_basis {n : ℕ} {J : Finset ℕ} (hn : n ∉ J) :
    dualPoly n J = Lagrange.basis (insert n J) (Nat.cast : ℕ → ℝ) n := by
  rw [dualPoly_def, Lagrange.basis, Finset.erase_insert hn]
  rfl

/-- For `n ∉ J` and `p ∈ [0, 1]`, the basic weight at `n` on `insert n J` equals the expectation
of `dualPoly n J` under `Bin(n, ⟨p, hp⟩)`. -/
theorem basicWeight_last_eq_integral_dualPoly {n : ℕ} {J : Finset ℕ} (hn : n ∉ J) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    basicWeight n (insert n J) p n = ∫ x, (dualPoly n J).eval (x : ℝ) ∂Bin(n, ⟨p, hp⟩) := by
  rw [dualPoly_eq_lagrange_basis hn,
    basicWeight_eq_integral_binomial hp (Finset.mem_insert_self n J)]

/-- Whenever `n ∉ J`, evaluating `dualPoly n J` at `n` gives `1`. -/
theorem eval_dualPoly_last {n : ℕ} {J : Finset ℕ} (hn : n ∉ J) :
    (dualPoly n J).eval (n : ℝ) = 1 := by
  rw [dualPoly_eq_lagrange_basis hn]
  exact Lagrange.eval_basis_self Nat.cast_injective.injOn (Finset.mem_insert_self n J)

/-- For any paired basis `I` on `{0, …, n}` and every integer `z : ℤ`, the dual polynomial
`dualPoly n (I.erase n)` is nonnegative at `z`, since each consecutive pair `{a, a + 1}`
contributes a nonnegative integer product `(z - a) * (z - a - 1)` divided by positive factors
`(n - a) * (n - a - 1)`. -/
theorem IsPairedBasis.eval_dualPoly_int_nonneg {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) (z : ℤ) :
    0 ≤ (dualPoly n (I.erase n)).eval (z : ℝ) := by
  rcases isPairedBasis_iff.mp hI with ⟨_, _, a, hsep, hbound, rfl⟩
  let J : Finset ℕ := Finset.univ.biUnion fun j : Fin (k / 2) ↦ {a j, a j + 1}
  have hnJ : n ∉ J := by
    intro hn
    rcases Finset.mem_biUnion.mp hn with ⟨j, _, hj⟩
    have hbj := hbound j
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · omega
    · rw [Finset.mem_singleton.mp hj'] at hbj; omega
  rw [Finset.erase_insert hnJ, eval_dualPoly]
  have hdisj :
      (↑(Finset.univ : Finset (Fin (k / 2))) : Set (Fin (k / 2))).PairwiseDisjoint
        (fun j : Fin (k / 2) ↦ ({a j, a j + 1} : Finset ℕ)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    have hxi_bounds : a i ≤ x ∧ x ≤ a i + 1 := by
      rcases Finset.mem_insert.mp hxi with rfl | hx'
      · omega
      · rw [Finset.mem_singleton.mp hx']; omega
    have hxj_bounds : a j ≤ x ∧ x ≤ a j + 1 := by
      rcases Finset.mem_insert.mp hxj with rfl | hx'
      · omega
      · rw [Finset.mem_singleton.mp hx']; omega
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hgap := hsep i j hlt; omega
    · have hgap := hsep j i hgt; omega
  rw [Finset.prod_biUnion hdisj]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  rw [Finset.prod_pair (Nat.ne_of_lt (Nat.lt_succ_self (a j)))]
  have hbj : a j + 1 < n := hbound j
  have hden₁ : 0 < ((n : ℝ) - a j)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Nat.cast_lt.mpr (by omega)))
  have hden₂ : 0 < ((n : ℝ) - (a j + 1 : ℕ))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Nat.cast_lt.mpr hbj))
  have hnum_int : (0 : ℤ) ≤ (z - (a j : ℤ)) * (z - ((a j : ℤ) + 1)) := by
    rcases le_or_gt z (a j : ℤ) with hle | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hnum_real : 0 ≤ ((z : ℝ) - a j) * ((z : ℝ) - (a j + 1 : ℕ)) := by
    have hcast : (((z - (a j : ℤ)) * (z - ((a j : ℤ) + 1)) : ℤ) : ℝ) =
        ((z : ℝ) - a j) * ((z : ℝ) - (a j + 1 : ℕ)) := by push_cast; ring
    have hnn : (0 : ℝ) ≤ (((z - (a j : ℤ)) * (z - ((a j : ℤ) + 1)) : ℤ) : ℝ) := by
      exact_mod_cast hnum_int
    exact hcast ▸ hnn
  have hrearr :
      (((n : ℝ) - a j)⁻¹ * ((z : ℝ) - a j)) *
        (((n : ℝ) - (a j + 1 : ℕ))⁻¹ * ((z : ℝ) - (a j + 1 : ℕ))) =
      (((n : ℝ) - a j)⁻¹ * ((n : ℝ) - (a j + 1 : ℕ))⁻¹) *
        (((z : ℝ) - a j) * ((z : ℝ) - (a j + 1 : ℕ))) := by ring
  rw [hrearr]
  exact mul_nonneg (mul_pos hden₁ hden₂).le hnum_real

/-- For any paired basis `I` on `{0, …, n}` and every natural number `s : ℕ`,
`0 ≤ (dualPoly n (I.erase n)).eval (s : ℝ)`. -/
theorem IsPairedBasis.eval_dualPoly_nat_nonneg {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) (s : ℕ) :
    0 ≤ (dualPoly n (I.erase n)).eval (s : ℝ) := by
  simpa using hI.eval_dualPoly_int_nonneg (s : ℤ)

/-- For any paired basis `I` on `{0, …, n}` and every natural number `s ∉ I`, the dual polynomial
`dualPoly n (I.erase n)` is strictly positive at `s`. -/
theorem IsPairedBasis.eval_dualPoly_pos_of_notMem {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {s : ℕ} (hsI : s ∉ I) :
    0 < (dualPoly n (I.erase n)).eval (s : ℝ) := by
  refine lt_of_le_of_ne (hI.eval_dualPoly_nat_nonneg s) (Ne.symm ?_)
  rw [eval_dualPoly, Finset.prod_ne_zero_iff]
  intro j hj
  have hjn : j < n := hI.lt_of_mem_erase j hj
  have hsj : s ≠ j := fun h ↦ hsI (h ▸ Finset.mem_of_mem_erase hj)
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (Nat.cast_lt.mpr hjn).ne'))
    (sub_ne_zero.mpr (Nat.cast_injective.ne hsj))

/-! ### Reflection identity for basic weights and feasibility sets -/

/-- Cleared-denominator polynomial identity for reflected basic weights: for every paired basis
`I`, every interior node `s ∈ I.erase n`, and every `p : ℝ`,
$(1 - p)(s + 1) w_{n - 1 - s}^{I^*}(1 - p) = p(n - s) w_s^I(p)$. -/
theorem basicWeight_reflectBasis_cleared {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {s : ℕ} (hs : s ∈ I.erase n) (p : ℝ) :
    (1 - p) * ((s : ℝ) + 1) * basicWeight n (reflectBasis n I) (1 - p) (n - 1 - s) =
      p * ((n : ℝ) - s) * basicWeight n I p s := by
  let J : Finset ℕ := I.erase n
  have hJ : ∀ t ∈ J, t < n := hI.lt_of_mem_erase
  have hsn : s < n := hJ s hs
  have hn1 : 1 ≤ n := by omega
  have hJ_star : ∀ t ∈ reflectNodes n J, t < n := fun t ht ↦ (mem_reflectNodes_iff hJ).mp ht |>.1
  have hs_star : n - 1 - s ∈ reflectNodes n J := by
    rw [mem_reflectNodes_iff hJ]
    refine ⟨by omega, ?_⟩
    have hsub : n - 1 - (n - 1 - s) = s := by omega
    rwa [hsub]
  have h_rhs : basicWeight n I p s =
      (n : ℝ) * (1 - p) / ((n : ℝ) - s) *
        ∑ y ∈ Finset.range n,
          ((n - 1).choose y : ℝ) * p ^ y * (1 - p) ^ (n - 1 - y) *
            (Lagrange.basis J (Nat.cast : ℕ → ℝ) s).eval (y : ℝ) := by
    rw [← hI.insert_erase]
    exact basicWeight_eq_reduced_sum_binom hJ hs p
  have h_lhs : basicWeight n (reflectBasis n I) (1 - p) (n - 1 - s) =
      (n : ℝ) * (1 - (1 - p)) / ((n : ℝ) - (n - 1 - s : ℕ)) *
        ∑ z ∈ Finset.range n,
          ((n - 1).choose z : ℝ) * (1 - p) ^ z * (1 - (1 - p)) ^ (n - 1 - z) *
            (Lagrange.basis (reflectNodes n J) (Nat.cast : ℕ → ℝ) (n - 1 - s)).eval (z : ℝ) := by
    rw [reflectBasis_def]
    exact basicWeight_eq_reduced_sum_binom hJ_star hs_star (1 - p)
  have hsum_eq :
      ∑ z ∈ Finset.range n,
        ((n - 1).choose z : ℝ) * (1 - p) ^ z * (1 - (1 - p)) ^ (n - 1 - z) *
          (Lagrange.basis (reflectNodes n J) (Nat.cast : ℕ → ℝ) (n - 1 - s)).eval (z : ℝ) =
      ∑ y ∈ Finset.range n,
        ((n - 1).choose y : ℝ) * p ^ y * (1 - p) ^ (n - 1 - y) *
          (Lagrange.basis J (Nat.cast : ℕ → ℝ) s).eval (y : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1, ← Finset.sum_range_reflect]
    rw [Nat.sub_add_cancel hn1]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyn : y < n := Finset.mem_range.mp hy
    have hyle : y ≤ n - 1 := by omega
    rw [Nat.choose_symm hyle, Nat.sub_sub_self hyle, sub_sub_cancel,
      eval_lagrange_basis_reflectNodes hJ hs, cast_sub_one_sub_of_lt hyn]
    have harg : (n : ℝ) - 1 - ((n : ℝ) - 1 - y) = (y : ℝ) := by ring
    rw [harg]
    ring
  have hden_lhs : (n : ℝ) - (n - 1 - s : ℕ) = (s : ℝ) + 1 := by
    rw [cast_sub_one_sub_of_lt hsn]; ring
  have hns_ne : (n : ℝ) - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hsn))
  have hs1_ne : (s : ℝ) + 1 ≠ 0 := by positivity
  rw [h_lhs, h_rhs, hsum_eq, hden_lhs, sub_sub_cancel]
  field_simp [hns_ne, hs1_ne]

/-- Reflection identity for basic weights: for every paired basis `I`, every interior node
`s ∈ I.erase n`, and every `p ∈ (0, 1)`,
$w_{n - 1 - s}^{I^*}(1 - p) = \frac{p(n - s)}{(1 - p)(s + 1)} w_s^I(p)$. -/
theorem basicWeight_reflectBasis {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {s : ℕ} (hs : s ∈ I.erase n)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    basicWeight n (reflectBasis n I) (1 - p) (n - 1 - s) =
      p * ((n : ℝ) - s) / ((1 - p) * ((s : ℝ) + 1)) * basicWeight n I p s := by
  have hden : (1 - p) * ((s : ℝ) + 1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hp.2.ne') (by positivity)
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm, basicWeight_reflectBasis_cleared hI hs p]

/-- For any paired basis `I` on `{0, …, n}` and any `p ∈ [0, 1]`, the basic weight at the
distinguished upper node `n` satisfies `p ^ n ≤ basicWeight n I p n`. -/
theorem IsPairedBasis.pow_le_basicWeight_last {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p ^ n ≤ basicWeight n I p n := by
  have hlast := basicWeight_last_eq_integral_dualPoly (Finset.notMem_erase n I) hp
  rw [hI.insert_erase] at hlast
  rw [hlast, integral_binomial]
  simp_rw [smul_eq_mul]
  have hterm_n :
      ((n.choose n : ℝ) * p ^ n * (1 - p) ^ (n - n)) *
        (dualPoly n (I.erase n)).eval (n : ℝ) = p ^ n := by
    rw [eval_dualPoly_last (Finset.notMem_erase n I), Nat.choose_self, Nat.sub_self, pow_zero]
    simp
  rw [← hterm_n]
  exact Finset.single_le_sum
    (f := fun x : ℕ ↦
      ((n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x)) *
        (dualPoly n (I.erase n)).eval (x : ℝ))
    (fun x _ ↦ mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
        (pow_nonneg (sub_nonneg.mpr hp.2) _))
      (hI.eval_dualPoly_nat_nonneg x))
    (Finset.mem_Iic.mpr le_rfl)

/-- For any paired basis `I` on `{0, …, n}` and any `p ∈ (0, 1)`, the distinguished basic weight
satisfies both `p ^ n ≤ basicWeight n I p n` and `0 < p ^ n`. -/
theorem IsPairedBasis.basicWeight_last_ge_pow_pos {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    p ^ n ≤ basicWeight n I p n ∧ 0 < p ^ n :=
  ⟨hI.pow_le_basicWeight_last (Set.Ioo_subset_Icc_self hp), pow_pos hp.1 n⟩

/-- For any paired basis `I` on `{0, …, n}` and any `p ∈ (0, 1)`, the basic weight at `n` is
strictly positive. -/
theorem IsPairedBasis.basicWeight_last_pos {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < basicWeight n I p n :=
  (pow_pos hp.1 n).trans_le (hI.pow_le_basicWeight_last (Set.Ioo_subset_Icc_self hp))

private lemma isFeasibleAt_reflectBasis_of_isFeasibleAt {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas : IsFeasibleAt n I p) :
    IsFeasibleAt n (reflectBasis n I) (1 - p) := by
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  rw [isFeasibleAt_iff]
  intro t ht
  rw [reflectBasis_def] at ht
  rcases Finset.mem_insert.mp ht with rfl | ht_ref
  · exact (hI.reflectBasis.basicWeight_last_pos h1p).le
  · rcases (mem_reflectNodes_iff hI.lt_of_mem_erase).mp ht_ref with ⟨htn, hs_mem⟩
    have hsub : n - 1 - (n - 1 - t) = t := by omega
    rw [← hsub, basicWeight_reflectBasis hI hs_mem hp]
    have hsn : n - 1 - t < n := hI.lt_of_mem_erase _ hs_mem
    have hmul_pos :
        0 < p * ((n : ℝ) - (n - 1 - t : ℕ)) / ((1 - p) * (((n - 1 - t : ℕ) : ℝ) + 1)) :=
      div_pos (mul_pos hp.1 (sub_pos.mpr (Nat.cast_lt.mpr hsn)))
        (mul_pos h1p.1 (by positivity))
    exact mul_nonneg hmul_pos.le (isFeasibleAt_iff.mp hfeas _ (Finset.mem_of_mem_erase hs_mem))

/-- On the open interval `(0, 1)`, `reflectBasis n I` is feasible at `1 - p` if and only if the
paired basis `I` is feasible at `p`. -/
theorem IsPairedBasis.isFeasibleAt_reflectBasis_iff {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    IsFeasibleAt n (_root_.Papers.arxiv_2609_25595.reflectBasis n I) (1 - p) ↔
      IsFeasibleAt n I p := by
  refine ⟨fun h ↦ ?_, isFeasibleAt_reflectBasis_of_isFeasibleAt hI hp⟩
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have h2 := isFeasibleAt_reflectBasis_of_isFeasibleAt hI.reflectBasis h1p h
  rwa [reflectBasis_reflectBasis hI.mem_last hI.le_last, sub_sub_cancel] at h2

private lemma forall_basicWeight_pos_reflectBasis_of_pos {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ s ∈ I, 0 < basicWeight n I p s) :
    ∀ t ∈ reflectBasis n I, 0 < basicWeight n (reflectBasis n I) (1 - p) t := by
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  intro t ht
  rw [reflectBasis_def] at ht
  rcases Finset.mem_insert.mp ht with rfl | ht_ref
  · exact hI.reflectBasis.basicWeight_last_pos h1p
  · rcases (mem_reflectNodes_iff hI.lt_of_mem_erase).mp ht_ref with ⟨htn, hs_mem⟩
    have hsub : n - 1 - (n - 1 - t) = t := by omega
    rw [← hsub, basicWeight_reflectBasis hI hs_mem hp]
    have hsn : n - 1 - t < n := hI.lt_of_mem_erase _ hs_mem
    have hmul_pos :
        0 < p * ((n : ℝ) - (n - 1 - t : ℕ)) / ((1 - p) * (((n - 1 - t : ℕ) : ℝ) + 1)) :=
      div_pos (mul_pos hp.1 (sub_pos.mpr (Nat.cast_lt.mpr hsn)))
        (mul_pos h1p.1 (by positivity))
    exact mul_pos hmul_pos (hpos _ (Finset.mem_of_mem_erase hs_mem))

/-- On `(0, 1)`, all basic weights of `reflectBasis n I` at `1 - p` are strictly positive if and
only if all basic weights of the paired basis `I` at `p` are strictly positive. -/
theorem IsPairedBasis.forall_basicWeight_pos_reflectBasis_iff {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ t ∈ _root_.Papers.arxiv_2609_25595.reflectBasis n I,
        0 < basicWeight n (_root_.Papers.arxiv_2609_25595.reflectBasis n I) (1 - p) t) ↔
      ∀ s ∈ I, 0 < basicWeight n I p s := by
  refine ⟨fun h ↦ ?_, forall_basicWeight_pos_reflectBasis_of_pos hI hp⟩
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have h2 := forall_basicWeight_pos_reflectBasis_of_pos hI.reflectBasis h1p h
  rwa [reflectBasis_reflectBasis hI.mem_last hI.le_last, sub_sub_cancel] at h2

/-- Reflection of interior feasibility sets: for any paired basis `I`,
$\mathcal{F}^\circ(I^*) = \{1 - p : p \in \mathcal{F}^\circ(I)\}$. -/
theorem IsPairedBasis.interiorFeasibleSet_reflectBasis {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) :
    interiorFeasibleSet n (_root_.Papers.arxiv_2609_25595.reflectBasis n I) =
      (fun p ↦ 1 - p) '' interiorFeasibleSet n I := by
  ext q
  rw [mem_interiorFeasibleSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hq, hfeas⟩
    have h1q : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
    refine ⟨1 - q, mem_interiorFeasibleSet_iff.mpr ⟨h1q, ?_⟩, sub_sub_cancel 1 q⟩
    exact (hI.isFeasibleAt_reflectBasis_iff h1q).mp (by rwa [sub_sub_cancel])
  · rintro ⟨p, hp_mem, rfl⟩
    rcases mem_interiorFeasibleSet_iff.mp hp_mem with ⟨hp, hfeas⟩
    exact ⟨⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩, (hI.isFeasibleAt_reflectBasis_iff hp).mpr hfeas⟩

/-- By continuity of `p ↦ 1 - p`, the closure of the interior feasibility set of `reflectBasis n I`
is the image under `p ↦ 1 - p` of the closure of `interiorFeasibleSet n I`. -/
theorem IsPairedBasis.closure_interiorFeasibleSet_reflectBasis {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) :
    closure (interiorFeasibleSet n (_root_.Papers.arxiv_2609_25595.reflectBasis n I)) =
      (fun p ↦ 1 - p) '' closure (interiorFeasibleSet n I) := by
  rw [hI.interiorFeasibleSet_reflectBasis, ← Homeomorph.coe_subLeft (1 : ℝ),
    ← (Homeomorph.subLeft (1 : ℝ)).image_closure]

/-- Every connected component of `interiorFeasibleSet n I` reflects via the homeomorphism
`q ↦ 1 - q` to the corresponding connected component of
`interiorFeasibleSet n (reflectBasis n I)`. -/
theorem IsPairedBasis.connectedComponentIn_interiorFeasibleSet_reflectBasis
    {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) (p : ℝ) :
    connectedComponentIn
        (interiorFeasibleSet n (_root_.Papers.arxiv_2609_25595.reflectBasis n I)) (1 - p) =
      (fun q ↦ 1 - q) '' connectedComponentIn (interiorFeasibleSet n I) p := by
  by_cases hp : p ∈ interiorFeasibleSet n I
  · change connectedComponentIn
        (interiorFeasibleSet n (_root_.Papers.arxiv_2609_25595.reflectBasis n I))
        ((Homeomorph.subLeft (1 : ℝ)) p) = _
    rw [hI.interiorFeasibleSet_reflectBasis, ← Homeomorph.coe_subLeft (1 : ℝ)]
    exact ((Homeomorph.subLeft (1 : ℝ)).image_connectedComponentIn hp).symm
  · have h1p : 1 - p ∉ interiorFeasibleSet n (_root_.Papers.arxiv_2609_25595.reflectBasis n I) := by
      rw [hI.interiorFeasibleSet_reflectBasis]
      rintro ⟨q, hq, heq⟩
      exact hp ((show q = p by linarith) ▸ hq)
    rw [connectedComponentIn_eq_empty h1p, connectedComponentIn_eq_empty hp, Set.image_empty]

/-! ### Dual optimality and uniqueness of feasible paired-basis distributions -/

/-- Whenever a paired basis `I` is feasible at `p`, its basic weight sequence `basicWeight n I p`
is a feasible count distribution for `(n, k, p)`. -/
theorem IsPairedBasis.isFeasibleCountDist_basicWeight {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hfeas : IsFeasibleAt n I p) :
    IsFeasibleCountDist n k p (basicWeight n I p) := by
  rw [isFeasibleCountDist_iff]
  refine ⟨fun s hs ↦ basicWeight_eq_zero_of_notMem fun hsI ↦ not_lt_of_ge (hI.le_last s hsI) hs,
    fun s _ ↦ ?_, fun r hr ↦ sum_range_basicWeight_choose_eq hI.card hI.le_last hr⟩
  by_cases hsI : s ∈ I
  · exact isFeasibleAt_iff.mp hfeas s hsI
  · rw [basicWeight_eq_zero_of_notMem hsI]

private lemma sum_feasibleCountDist_eval_dualPoly {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} {μ : ℕ → ℝ} (hμ : IsFeasibleCountDist n k p μ) :
    ∑ s ∈ Finset.range (n + 1), μ s * (dualPoly n (I.erase n)).eval (s : ℝ) =
      basicWeight n I p n := by
  let evalDiff : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun P ↦
        ∑ s ∈ Finset.range (n + 1), (μ s - basicWeight n I p s) * P.eval (s : ℝ)
      map_add' := fun P Q ↦ by simp_rw [Polynomial.eval_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c P ↦ by
        simp_rw [Polynomial.eval_smul, smul_eq_mul, ← mul_assoc, mul_comm _ c, mul_assoc,
          ← Finset.mul_sum, RingHom.id_apply] }
  have hQ_eq : dualPoly n (I.erase n) = Lagrange.basis I (Nat.cast : ℕ → ℝ) n := by
    rw [dualPoly_eq_lagrange_basis (Finset.notMem_erase n I), hI.insert_erase]
  have hdeg : (dualPoly n (I.erase n)).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    rw [hQ_eq, Lagrange.degree_basis Nat.cast_injective.injOn hI.mem_last, hI.card,
      Nat.add_sub_cancel, Nat.cast_lt]
    exact Nat.lt_succ_self k
  have hmem : dualPoly n (I.erase n) ∈
      Submodule.span ℝ (Set.range fun r : Fin (k + 1) ↦ binomPoly r) := by
    rw [span_binomPoly_eq_degreeLT, Polynomial.mem_degreeLT]
    exact hdeg
  have hker :
      Submodule.span ℝ (Set.range fun r : Fin (k + 1) ↦ binomPoly r) ≤
        LinearMap.ker evalDiff := by
    rw [Submodule.span_le]
    rintro P ⟨r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ∑ s ∈ Finset.range (n + 1),
      (μ s - basicWeight n I p s) * (binomPoly r).eval (s : ℝ) = 0
    simp_rw [eval_binomPoly_nat, sub_mul, Finset.sum_sub_distrib]
    have hr : (r : ℕ) ≤ k := Nat.lt_succ_iff.mp r.isLt
    rw [hμ.moment_eq hr, sum_range_basicWeight_choose_eq hI.card hI.le_last hr, sub_self]
  have hzero : evalDiff (dualPoly n (I.erase n)) = 0 := LinearMap.mem_ker.mp (hker hmem)
  change ∑ s ∈ Finset.range (n + 1),
    (μ s - basicWeight n I p s) * (dualPoly n (I.erase n)).eval (s : ℝ) = 0 at hzero
  simp_rw [sub_mul, Finset.sum_sub_distrib] at hzero
  rw [sub_eq_zero.mp hzero, hQ_eq]
  have hI_sub : I ⊆ Finset.range (n + 1) := fun s hs ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hI.le_last s hs))
  rw [← Finset.sum_subset hI_sub
    (fun s _ hs ↦ by rw [basicWeight_eq_zero_of_notMem hs, zero_mul]),
    Finset.sum_eq_single n]
  · rw [Lagrange.eval_basis_self Nat.cast_injective.injOn hI.mem_last, mul_one]
  · intro s hsI hsn
    rw [Lagrange.eval_basis_of_ne hsn.symm hsI, mul_zero]
  · exact fun hn ↦ False.elim (hn hI.mem_last)

/-- Weak LP duality bound: for every paired basis `I` (even if infeasible at `p`) and every
feasible count distribution `μ`, `μ n ≤ basicWeight n I p n`. -/
theorem IsPairedBasis.apply_last_le_basicWeight {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} {μ : ℕ → ℝ} (hμ : IsFeasibleCountDist n k p μ) :
    μ n ≤ basicWeight n I p n := by
  rw [← sum_feasibleCountDist_eval_dualPoly hI hμ,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_self n)),
    eval_dualPoly_last (Finset.notMem_erase n I), mul_one]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ ?_)
  exact mul_nonneg (hμ.nonneg s) (hI.eval_dualPoly_nat_nonneg s)

/-- Complementary slackness and moment uniqueness: if a feasible count distribution `μ` attains the
paired-basis dual bound `μ n = basicWeight n I p n`, then `μ = basicWeight n I p`. -/
theorem IsPairedBasis.eq_basicWeight_of_apply_last_eq {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} {μ : ℕ → ℝ} (hμ : IsFeasibleCountDist n k p μ)
    (heq : μ n = basicWeight n I p n) :
    μ = basicWeight n I p := by
  have hsum := sum_feasibleCountDist_eval_dualPoly hI hμ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_self n)),
    eval_dualPoly_last (Finset.notMem_erase n I), mul_one, heq] at hsum
  have herase_zero :
      ∑ s ∈ (Finset.range (n + 1)).erase n, μ s * (dualPoly n (I.erase n)).eval (s : ℝ) = 0 := by
    linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
    mul_nonneg (hμ.nonneg s) (hI.eval_dualPoly_nat_nonneg s)).mp herase_zero
  refine eq_basicWeight_of_moment_range hI.card hI.le_last (fun s hsI ↦ ?_)
    (fun r hr ↦ hμ.moment_eq hr)
  rcases lt_or_ge n s with hgt | hle
  · exact hμ.eq_zero_of_gt hgt
  · have hsn : s ≠ n := fun h ↦ hsI (h ▸ hI.mem_last)
    have hs_mem : s ∈ (Finset.range (n + 1)).erase n :=
      Finset.mem_erase.mpr ⟨hsn, Finset.mem_range.mpr (Nat.lt_succ_of_le hle)⟩
    have hmul0 := hterm_zero s hs_mem
    exact (mul_eq_zero.mp hmul0).resolve_right (hI.eval_dualPoly_pos_of_notMem hsI).ne'

/-- When a paired basis `I` is feasible at `p`, a count distribution `μ` is feasible and maximizes
`μ n` over all feasible count distributions if and only if `μ = basicWeight n I p`. -/
theorem IsPairedBasis.optimal_countDist_iff {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hfeas : IsFeasibleAt n I p) {μ : ℕ → ℝ} :
    (IsFeasibleCountDist n k p μ ∧ ∀ ν, IsFeasibleCountDist n k p ν → ν n ≤ μ n) ↔
      μ = basicWeight n I p := by
  constructor
  · rintro ⟨hμ, hmax⟩
    have hle := hI.apply_last_le_basicWeight hμ
    have hge := hmax (basicWeight n I p) (hI.isFeasibleCountDist_basicWeight hfeas)
    exact hI.eq_basicWeight_of_apply_last_eq hμ (le_antisymm hle hge)
  · rintro rfl
    exact ⟨hI.isFeasibleCountDist_basicWeight hfeas,
      fun ν hν ↦ hI.apply_last_le_basicWeight hν⟩

/-- Whenever a paired basis `I` is feasible at `p`, there exists a unique optimal count
distribution maximizing `μ n` subject to `IsFeasibleCountDist n k p μ`. -/
theorem IsPairedBasis.existsUnique_optimal_countDist {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hfeas : IsFeasibleAt n I p) :
    ∃! μ : ℕ → ℝ,
      IsFeasibleCountDist n k p μ ∧ ∀ ν, IsFeasibleCountDist n k p ν → ν n ≤ μ n := by
  simp_rw [hI.optimal_countDist_iff hfeas]
  exact ⟨basicWeight n I p, rfl, fun _ h ↦ h⟩

/-- Whenever `1 ≤ k` and a paired basis `I` is feasible at `p`, the extremal all-ones probability
`maxAllOnesProb n k p` equals `basicWeight n I p n`. -/
theorem IsPairedBasis.maxAllOnesProb_eq_basicWeight_last {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) (hk : 1 ≤ k) {p : ℝ} (hfeas : IsFeasibleAt n I p) :
    maxAllOnesProb n k p = basicWeight n I p n := by
  rw [maxAllOnesProb_eq_sSup_feasibleCountDist hk hI.lt.le]
  have hw := hI.isFeasibleCountDist_basicWeight hfeas
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨basicWeight n I p n, basicWeight n I p, hw, rfl⟩
      fun _ ⟨ν, hν, hq⟩ ↦ hq ▸ hI.apply_last_le_basicWeight hν
  · exact le_csSup ⟨basicWeight n I p n, fun _ ⟨ν, hν, hq⟩ ↦ hq ▸ hI.apply_last_le_basicWeight hν⟩
      ⟨basicWeight n I p, hw, rfl⟩

/-! ### Endpoint degeneracy and reflected objective normalization -/

/-- At `p = 1`, any node set `I` containing `n` has degenerate basic weight `1` at `n` and `0`
everywhere else. -/
theorem basicWeight_at_one {n : ℕ} {I : Finset ℕ} (hn : n ∈ I) (s : ℕ) :
    basicWeight n I 1 s = if s = n then 1 else 0 := by
  let w : ℕ → ℝ := fun t ↦ if t = n then 1 else 0
  have hw : IsSignedMomentSolution n I 1 w := by
    rw [isSignedMomentSolution_iff]
    refine ⟨fun t ht ↦ ite_eq_right_iff.mpr fun htn ↦ absurd (htn ▸ hn) ht, fun r _ ↦ ?_⟩
    rw [Finset.sum_eq_single n]
    · simp [w]
    · intro t _ htn
      simp [w, htn]
    · exact fun hn' ↦ False.elim (hn' hn)
  exact congrFun (eq_basicWeight_of_isSignedMomentSolution hw).symm s

/-- Every node set `I` containing `n` is feasible at the upper endpoint `p = 1`. -/
theorem isFeasibleAt_one_of_mem {n : ℕ} {I : Finset ℕ} (hn : n ∈ I) :
    IsFeasibleAt n I 1 := by
  rw [isFeasibleAt_iff]
  intro s _
  rw [basicWeight_at_one hn s]
  split_ifs <;> norm_num

private lemma basicWeight_three_013_zero (p : ℝ) :
    basicWeight 3 ({0, 1, 3} : Finset ℕ) p 0 = (1 - p) * (1 - 2 * p) := by
  let w : ℕ → ℝ := fun s ↦
    if s = 0 then (1 - p) * (1 - 2 * p)
    else if s = 1 then 3 * p * (1 - p)
    else if s = 3 then p ^ 2
    else 0
  have hw : IsSignedMomentSolution 3 ({0, 1, 3} : Finset ℕ) p w := by
    rw [isSignedMomentSolution_iff]
    refine ⟨fun s hs ↦ ?_, fun r hr ↦ ?_⟩
    · have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
      have hs1 : s ≠ 1 := fun h ↦ hs (by simp [h])
      have hs3 : s ≠ 3 := fun h ↦ hs (by simp [h])
      simp [w, hs0, hs1, hs3]
    · have hcard : ({0, 1, 3} : Finset ℕ).card = 3 := by decide
      rw [hcard] at hr
      have hsum : ∑ s ∈ ({0, 1, 3} : Finset ℕ), w s * (s.choose r : ℝ) =
          w 0 * ((0 : ℕ).choose r : ℝ) + w 1 * ((1 : ℕ).choose r : ℝ) +
            w 3 * ((3 : ℕ).choose r : ℝ) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      rw [hsum]
      interval_cases r <;>
        · dsimp only [w]
          norm_num
          ring
  have heq := congrFun (eq_basicWeight_of_isSignedMomentSolution hw) 0
  simpa [w] using heq.symm

private lemma basicWeight_three_123_at_zero_two :
    basicWeight 3 ({1, 2, 3} : Finset ℕ) 0 2 = -3 := by
  let w : ℕ → ℝ := fun s ↦
    if s = 1 then 3 else if s = 2 then -3 else if s = 3 then 1 else 0
  have hw : IsSignedMomentSolution 3 ({1, 2, 3} : Finset ℕ) 0 w := by
    rw [isSignedMomentSolution_iff]
    refine ⟨fun s hs ↦ ?_, fun r hr ↦ ?_⟩
    · have hs1 : s ≠ 1 := fun h ↦ hs (by simp [h])
      have hs2 : s ≠ 2 := fun h ↦ hs (by simp [h])
      have hs3 : s ≠ 3 := fun h ↦ hs (by simp [h])
      simp [w, hs1, hs2, hs3]
    · have hcard : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
      rw [hcard] at hr
      have hsum : ∑ s ∈ ({1, 2, 3} : Finset ℕ), w s * (s.choose r : ℝ) =
          w 1 * ((1 : ℕ).choose r : ℝ) + w 2 * ((2 : ℕ).choose r : ℝ) +
            w 3 * ((3 : ℕ).choose r : ℝ) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      rw [hsum]
      interval_cases r <;>
        · dsimp only [w]
          norm_num
  have heq := congrFun (eq_basicWeight_of_isSignedMomentSolution hw) 2
  simpa [w] using heq.symm

/-- Explicit witness (`n = 3`, `k = 2`, `I = {0, 1, 3}`) demonstrating that full closed-interval
feasibility sets on `[0, 1]` do not reflect: `1 ∈ fullFeasibleSet 3 {0, 1, 3}`, `{0, 1, 3}` is
infeasible on `(1 / 2, 1)`, `0 ∉ fullFeasibleSet 3 (reflectBasis 3 {0, 1, 3})`, and
`fullFeasibleSet 3 (reflectBasis 3 {0, 1, 3}) ≠ (1 - ·) '' fullFeasibleSet 3 {0, 1, 3}`. -/
theorem endpoint_fullFeasibleSet_not_reflect_witness :
    IsPairedBasis 3 2 ({0, 1, 3} : Finset ℕ) ∧
      (1 : ℝ) ∈ fullFeasibleSet 3 ({0, 1, 3} : Finset ℕ) ∧
      (∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, ¬ IsFeasibleAt 3 ({0, 1, 3} : Finset ℕ) p) ∧
      (0 : ℝ) ∉ fullFeasibleSet 3 (reflectBasis 3 ({0, 1, 3} : Finset ℕ)) ∧
      fullFeasibleSet 3 (reflectBasis 3 ({0, 1, 3} : Finset ℕ)) ≠
        (fun p ↦ 1 - p) '' fullFeasibleSet 3 ({0, 1, 3} : Finset ℕ) := by
  have hpaired : IsPairedBasis 3 2 ({0, 1, 3} : Finset ℕ) := by
    rw [isPairedBasis_iff]
    refine ⟨⟨1, rfl⟩, by omega, fun _ ↦ 0, fun i j hij ↦ by omega,
      fun _ ↦ by norm_num, ?_⟩
    ext s
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨0, Or.inl rfl⟩
      · exact Or.inr ⟨0, Or.inr rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨_, rfl | rfl⟩) <;> simp
  have h1_mem : (1 : ℝ) ∈ fullFeasibleSet 3 ({0, 1, 3} : Finset ℕ) :=
    mem_fullFeasibleSet_iff.mpr ⟨by norm_num, isFeasibleAt_one_of_mem (by simp)⟩
  have hinfeas : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, ¬ IsFeasibleAt 3 ({0, 1, 3} : Finset ℕ) p := by
    intro p hp hfeas
    have h0 : 0 ≤ basicWeight 3 ({0, 1, 3} : Finset ℕ) p 0 :=
      isFeasibleAt_iff.mp hfeas 0 (by simp)
    rw [basicWeight_three_013_zero p] at h0
    nlinarith [hp.1, hp.2]
  have href_eq : reflectBasis 3 ({0, 1, 3} : Finset ℕ) = {1, 2, 3} := by
    rw [reflectBasis_def, reflectNodes_def]
    decide
  have h0_notMem : (0 : ℝ) ∉ fullFeasibleSet 3 (reflectBasis 3 ({0, 1, 3} : Finset ℕ)) := by
    rw [href_eq, mem_fullFeasibleSet_iff]
    rintro ⟨_, hfeas⟩
    have h2 : 0 ≤ basicWeight 3 ({1, 2, 3} : Finset ℕ) 0 2 :=
      isFeasibleAt_iff.mp hfeas 2 (by simp)
    rw [basicWeight_three_123_at_zero_two] at h2
    linarith
  have hne : fullFeasibleSet 3 (reflectBasis 3 ({0, 1, 3} : Finset ℕ)) ≠
      (fun p ↦ 1 - p) '' fullFeasibleSet 3 ({0, 1, 3} : Finset ℕ) := by
    intro heq
    apply h0_notMem
    rw [heq]
    exact ⟨1, h1_mem, sub_self 1⟩
  exact ⟨hpaired, h1_mem, hinfeas, h0_notMem, hne⟩

/-- Normalization formula for the reflected basic weight at the distinguished node `n`: for every
paired basis `I` and every `p ∈ (0, 1)`,
$w_n^{I^*}(1 - p) = 1 - \sum_{s \in I \setminus \{n\}} \frac{p(n - s)}{(1 - p)(s + 1)} w_s^I(p)$. -/
theorem IsPairedBasis.basicWeight_reflectBasis_last {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    basicWeight n (_root_.Papers.arxiv_2609_25595.reflectBasis n I) (1 - p) n =
      1 - ∑ s ∈ I.erase n,
        p * ((n : ℝ) - s) / ((1 - p) * ((s : ℝ) + 1)) * basicWeight n I p s := by
  have hsum := sum_basicWeight_eq_one (n := n) (p := 1 - p) hI.reflectBasis.nonempty
  rw [← Finset.add_sum_erase _ _ (mem_last_reflectBasis n I),
    erase_last_reflectBasis hI.lt_of_mem_erase, reflectNodes_def,
    Finset.sum_image (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have h₁ := hI.lt_of_mem_erase s₁ hs₁
      have h₂ := hI.lt_of_mem_erase s₂ hs₂
      omega)] at hsum
  have hcongr :
      ∑ s ∈ I.erase n,
          basicWeight n (_root_.Papers.arxiv_2609_25595.reflectBasis n I) (1 - p) (n - 1 - s) =
        ∑ s ∈ I.erase n,
          p * ((n : ℝ) - s) / ((1 - p) * ((s : ℝ) + 1)) * basicWeight n I p s :=
    Finset.sum_congr rfl fun s hs ↦ basicWeight_reflectBasis hI hs hp
  rw [hcongr] at hsum
  linarith

end Papers.arxiv_2609_25595

end
