module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thu Le-Anh, Tuan Phung-Duc,
   "Energy-performance tradeoffs in server farms with batch services and setup times",
   arXiv:2610.04881, https://arxiv.org/abs/2610.04881, DOI:
   https://doi.org/10.1016/j.peva.2025.102468. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thu Le-Anh, Tuan Phung-Duc,
"Energy-performance tradeoffs in server farms with batch services and setup times",
arXiv:2610.04881 (v1), https://arxiv.org/abs/2610.04881 (DOI: 10.1016/j.peva.2025.102468).
Original paper copyright (c) 2026 Thu Le-Anh, Tuan Phung-Duc, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_04881/README.md.
-/

public import Papers.arxiv_2610_04881.HomogeneousRate
public import Papers.arxiv_2610_04881.Model
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `M/M/c/SET--BATCH` Level-Dependent QSF Blocks, Non-Homogeneous Rate Matrices, and Global Balance

Formalization of the level-dependent quasi-skip-free (QSF) generator blocks, the repaired
finite-buffer `M/M/c/K/SET--BATCH` system, the Section 4.1.2 forward-substitution solver (Eq. (5)),
the full backward-recursive family of non-homogeneous rate matrices $\{R^{(i)}\}_{i \ge 1}$, and
the strictly positive normalized global stationary distribution $\boldsymbol{\pi}$ solving
$\boldsymbol{\pi} Q = \mathbf{0}$ and $\boldsymbol{\pi} \mathbf{e} = 1$ from Sections 4.1 and
4.1.2 of Thu Le-Anh and Tuan Phung-Duc (`arXiv:2610.04881v1`), under standard Lean axioms.

## Source correspondence & errata

* Section 4.1 (`\label{sec4}`, lines 160–277): generator blocks, rate-matrix equations, global
  balance, and finite-buffer system. Section 4.1.2 (`\label{sec:4.1.2}`, Eq. (5) `\label{eq5}`,
  lines 332–354): backward recursion for $R^{(i)}$ ($1 \le i \le cb$) and forward substitution.
* Line 197 prints $(\lfloor i/b \rfloor + 1)\mu$ instead of $\lfloor i/b \rfloor \mu$ in the
  bottom row of $Q_{-b}^{(i)}$ ($b \le i \le cb - 1$), leaving a row-sum residual $\mu \ne 0$
  (`setBatchLevelQDown_line197_literal_row_sum_ne_zero`).
* Lines 261–264 retain unblocked $Q_0^{(K)}$ with no upward block beyond $K$;
  `finSetBatch_unblocked_Q0_inconsistent` proves inconsistency for $\lambda > 0$, while
  `setBatchFinLevelQ0` restores conservativity (`exists_pos_isFinSetBatchStationary_witness`).
-/

public section

namespace Papers.arxiv_2610_04881

open Matrix

private lemma sum_ite_fin_val {m v : ℕ} (hv : v ≤ m) (x : ℝ) :
    ∑ k : Fin (m + 1), (if k.1 = v then x else 0) = x := by
  let k0 : Fin (m + 1) := ⟨v, Nat.lt_succ_of_le hv⟩
  have hiff : ∀ k : Fin (m + 1), (k.1 = v) ↔ k = k0 :=
    fun k ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
  simp_rw [hiff]; simp

/-! ### 1. Level-Dependent QSF Generator Blocks -/

/-- Maximum number of active servers $\min(\lfloor i / b \rfloor, c)$ at job level $i$. -/
def setBatchMaxActive (c b i : ℕ) : ℕ := min (i / b) c
@[grind =]
theorem setBatchMaxActive_def (c b i : ℕ) : setBatchMaxActive c b i = min (i / b) c := by rfl
@[simp]
theorem setBatchMaxActive_zero_right (c b : ℕ) : setBatchMaxActive c b 0 = 0 := by
  simp [setBatchMaxActive_def]
/-- The maximum number of active servers at any level $i$ never exceeds $c$. -/
theorem setBatchMaxActive_le_right (c b i : ℕ) : setBatchMaxActive c b i ≤ c := by
  rw [setBatchMaxActive_def]; exact Nat.min_le_right _ _
/-- Below the homogeneous threshold $i < c b$ ($b > 0$), `setBatchMaxActive c b i = i / b`. -/
theorem setBatchMaxActive_eq_div_of_lt {c b i : ℕ} (hb : 0 < b) (hi : i < c * b) :
    setBatchMaxActive c b i = i / b := by
  rw [setBatchMaxActive_def, Nat.min_eq_left]; exact le_of_lt ((Nat.div_lt_iff_lt_mul hb).mpr hi)
/-- At or above the homogeneous threshold $i \ge c b$ ($b > 0$), `setBatchMaxActive c b i = c`. -/
theorem setBatchMaxActive_eq_of_ge {c b i : ℕ} (hb : 0 < b) (hi : c * b ≤ i) :
    setBatchMaxActive c b i = c := by
  rw [setBatchMaxActive_def, Nat.min_eq_right]; exact (Nat.le_div_iff_mul_le hb).mpr hi
/-- `setBatchMaxActive c b i` is monotone in the job level $i$. -/
theorem setBatchMaxActive_mono (c b : ℕ) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    setBatchMaxActive c b i₁ ≤ setBatchMaxActive c b i₂ :=
  min_le_min_right c (Nat.div_le_div_right h)
/-- For $b > 0$ and $j \le \min(\lfloor i / b \rfloor, c)$, `setBatchMaxActive c b i - j` equals
`setBatchSetupServers c b j i`. -/
theorem setBatchMaxActive_sub_eq_setBatchSetupServers {c b i j : ℕ}
    (hb : 0 < b) (hj : j ≤ setBatchMaxActive c b i) :
    setBatchMaxActive c b i - j = setBatchSetupServers c b j i := by
  have hm : j * b ≤ i := (Nat.le_div_iff_mul_le hb).mp (le_trans hj (Nat.min_le_left _ _))
  rw [setBatchSetupServers_eq_min_div_sub hb hm, setBatchMaxActive_def]; omega

/-- Level-$i$ upward arrival block $Q_1^{(i)} = \mathrm{diag}(\lambda, \ldots, \lambda)$. -/
def setBatchLevelQ1 (c b : ℕ) (lam : ℝ) (i : ℕ) :
    Matrix (Fin (setBatchMaxActive c b i + 1)) (Fin (setBatchMaxActive c b (i + 1) + 1)) ℝ :=
  Matrix.of fun j k ↦ if j.1 = k.1 then lam else 0
theorem setBatchLevelQ1_def (c b : ℕ) (lam : ℝ) (i : ℕ) :
    setBatchLevelQ1 c b lam i = Matrix.of fun j k ↦ if j.1 = k.1 then lam else 0 := by rfl
@[simp, grind =]
theorem setBatchLevelQ1_apply (c b : ℕ) (lam : ℝ) (i : ℕ)
    (j : Fin (setBatchMaxActive c b i + 1)) (k : Fin (setBatchMaxActive c b (i + 1) + 1)) :
    setBatchLevelQ1 c b lam i j k = if j.1 = k.1 then lam else 0 := by rfl
/-- Every row of the upward arrival block $Q_1^{(i)}$ sums to $\lambda$. -/
theorem sum_row_setBatchLevelQ1 (c b : ℕ) (lam : ℝ) (i : ℕ)
    (j : Fin (setBatchMaxActive c b i + 1)) :
    ∑ k : Fin (setBatchMaxActive c b (i + 1) + 1), setBatchLevelQ1 c b lam i j k = lam := by
  have hle : j.1 ≤ setBatchMaxActive c b (i + 1) :=
    le_trans (Nat.le_of_lt_succ j.2) (setBatchMaxActive_mono c b (Nat.le_succ i))
  simpa only [setBatchLevelQ1_apply, eq_comm] using sum_ite_fin_val hle lam

/-- Level-$i$ diagonal exit rate $q_j^{(i)} = \lambda + j\mu + (\min(\lfloor i/b \rfloor, c) - j)
\alpha$. -/
def setBatchLevelDiagLoss (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ)
    (j : Fin (setBatchMaxActive c b i + 1)) : ℝ :=
  lam + (j.1 : ℝ) * mu + ((setBatchMaxActive c b i - j.1 : ℕ) : ℝ) * alpha
@[grind =]
theorem setBatchLevelDiagLoss_def (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ)
    (j : Fin (setBatchMaxActive c b i + 1)) :
    setBatchLevelDiagLoss c b lam mu alpha i j =
      lam + (j.1 : ℝ) * mu + ((setBatchMaxActive c b i - j.1 : ℕ) : ℝ) * alpha := by rfl
/-- Under $\lambda > 0$ and $\mu, \alpha \ge 0$, every exit rate $q_j^{(i)}$ is positive. -/
theorem setBatchLevelDiagLoss_pos {c b : ℕ} {lam mu alpha : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (i : ℕ)
    (j : Fin (setBatchMaxActive c b i + 1)) :
    0 < setBatchLevelDiagLoss c b lam mu alpha i j := by
  rw [setBatchLevelDiagLoss_def]; positivity

/-- Level-$i$ intra-level phase transition block $Q_0^{(i)}$. -/
def setBatchLevelQ0 (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    Matrix (Fin (setBatchMaxActive c b i + 1)) (Fin (setBatchMaxActive c b i + 1)) ℝ :=
  Matrix.of fun j k ↦
    if k.1 = j.1 then -setBatchLevelDiagLoss c b lam mu alpha i j
    else if k.1 = j.1 + 1 then ((setBatchMaxActive c b i - j.1 : ℕ) : ℝ) * alpha else 0
theorem setBatchLevelQ0_def (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    setBatchLevelQ0 c b lam mu alpha i = Matrix.of fun j k ↦
      if k.1 = j.1 then -setBatchLevelDiagLoss c b lam mu alpha i j
      else if k.1 = j.1 + 1 then ((setBatchMaxActive c b i - j.1 : ℕ) : ℝ) * alpha else 0 := by rfl
@[simp, grind =]
theorem setBatchLevelQ0_apply (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ)
    (j k : Fin (setBatchMaxActive c b i + 1)) :
    setBatchLevelQ0 c b lam mu alpha i j k =
      if k.1 = j.1 then -setBatchLevelDiagLoss c b lam mu alpha i j
      else if k.1 = j.1 + 1 then ((setBatchMaxActive c b i - j.1 : ℕ) : ℝ) * alpha else 0 := by rfl
/-- The level-$i$ intra-level block $Q_0^{(i)}$ is upper-triangular. -/
theorem blockTriangular_setBatchLevelQ0 (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    (setBatchLevelQ0 c b lam mu alpha i).BlockTriangular id := fun j k hkj ↦ by
  have hlt : k.1 < j.1 := hkj; have h1 : k.1 ≠ j.1 := (by omega)
  have h2 : k.1 ≠ j.1 + 1 := (by omega); simp [h1, h2]
/-- Every row $j$ of $Q_0^{(i)}$ sums to $-(\lambda + j\mu)$. -/
theorem sum_row_setBatchLevelQ0 (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ)
    (j : Fin (setBatchMaxActive c b i + 1)) :
    ∑ k : Fin (setBatchMaxActive c b i + 1), setBatchLevelQ0 c b lam mu alpha i j k =
      -(lam + (j.1 : ℝ) * mu) := by
  have hsplit : ∀ k : Fin (setBatchMaxActive c b i + 1), setBatchLevelQ0 c b lam mu alpha i j k =
      (if k = j then -setBatchLevelDiagLoss c b lam mu alpha i j else 0) +
        (if k.1 = j.1 + 1 then ((setBatchMaxActive c b i - j.1 : ℕ) : ℝ) * alpha else 0) := by
    intro k; rw [setBatchLevelQ0_apply]; by_cases hkj : k = j
    · subst hkj; simp
    · have hval : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h); simp [hkj, hval]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsup : ∑ k : Fin (setBatchMaxActive c b i + 1),
      (if k.1 = j.1 + 1 then ((setBatchMaxActive c b i - j.1 : ℕ) : ℝ) * alpha else 0) =
      ((setBatchMaxActive c b i - j.1 : ℕ) : ℝ) * alpha := by
    by_cases hj : j.1 < setBatchMaxActive c b i
    · exact sum_ite_fin_val (by omega) _
    · simp [(by omega : setBatchMaxActive c b i - j.1 = 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsup, setBatchLevelDiagLoss_def]; ring

/-- Level-$i$ downward batch-service block $Q_{-b}^{(i)}$ from level $i$ to $i - b$. -/
def setBatchLevelQDown (c b : ℕ) (mu : ℝ) (i : ℕ) :
    Matrix (Fin (setBatchMaxActive c b i + 1)) (Fin (setBatchMaxActive c b (i - b) + 1)) ℝ :=
  Matrix.of fun j k ↦
    if j.1 = 0 then 0
    else if k.1 = min j.1 (setBatchMaxActive c b (i - b)) then (j.1 : ℝ) * mu else 0
theorem setBatchLevelQDown_def (c b : ℕ) (mu : ℝ) (i : ℕ) :
    setBatchLevelQDown c b mu i = Matrix.of fun j k ↦
      if j.1 = 0 then 0
      else if k.1 = min j.1 (setBatchMaxActive c b (i - b)) then (j.1 : ℝ) * mu else 0 := by rfl
@[simp, grind =]
theorem setBatchLevelQDown_apply (c b : ℕ) (mu : ℝ) (i : ℕ)
    (j : Fin (setBatchMaxActive c b i + 1)) (k : Fin (setBatchMaxActive c b (i - b) + 1)) :
    setBatchLevelQDown c b mu i j k =
      if j.1 = 0 then 0
      else if k.1 = min j.1 (setBatchMaxActive c b (i - b)) then (j.1 : ℝ) * mu else 0 := by rfl
/-- Every row $j$ of the downward block $Q_{-b}^{(i)}$ sums to $j\mu$. -/
theorem sum_row_setBatchLevelQDown (c b : ℕ) (mu : ℝ) (i : ℕ)
    (j : Fin (setBatchMaxActive c b i + 1)) :
    ∑ k : Fin (setBatchMaxActive c b (i - b) + 1), setBatchLevelQDown c b mu i j k =
      (j.1 : ℝ) * mu := by
  by_cases hj0 : j.1 = 0
  · simp [setBatchLevelQDown_apply, hj0]
  · simp only [setBatchLevelQDown_apply, hj0, ↓reduceIte]
    exact sum_ite_fin_val (Nat.min_le_right _ _) _
/-- When $i < b$, `setBatchMaxActive c b i = 0`, so $Q_{-b}^{(i)} \mathbf{1} = \mathbf{0}$. -/
theorem setBatchLevelQDown_mulVec_one_of_lt {c b i : ℕ} (mu : ℝ) (hi : i < b) :
    setBatchLevelQDown c b mu i *ᵥ (1 : Fin (setBatchMaxActive c b (i - b) + 1) → ℝ) = 0 := by
  have hm0 : setBatchMaxActive c b i = 0 := by
    rw [setBatchMaxActive_def, Nat.div_eq_of_lt hi, Nat.zero_min]
  ext j; have hj0 : j.1 = 0 := by have := j.2; omega
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  simp only [Pi.one_apply, mul_one, sum_row_setBatchLevelQDown, hj0, Nat.cast_zero, zero_mul]
/-- Row-sum conservativity of the `M/M/c/SET--BATCH` level-dependent QSF generator blocks. -/
theorem setBatchLevelGenerator_row_sum_eq_zero (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ)
    (j : Fin (setBatchMaxActive c b i + 1)) :
    (∑ k : Fin (setBatchMaxActive c b (i - b) + 1), setBatchLevelQDown c b mu i j k) +
      (∑ k : Fin (setBatchMaxActive c b i + 1), setBatchLevelQ0 c b lam mu alpha i j k) +
      (∑ k : Fin (setBatchMaxActive c b (i + 1) + 1), setBatchLevelQ1 c b lam i j k) = 0 := by
  rw [sum_row_setBatchLevelQDown, sum_row_setBatchLevelQ0, sum_row_setBatchLevelQ1]; ring

/-- Literal matrix for $Q_{-b}^{(i)}$ ($b \le i \le cb - 1$) where the bottom row carries
$(\lfloor i/b \rfloor + 1)\mu$ instead of $\lfloor i/b \rfloor \mu$. -/
def setBatchLiteralLine197QDown (c b : ℕ) (mu : ℝ) (i : ℕ) :
    Matrix (Fin (setBatchMaxActive c b i + 1)) (Fin (setBatchMaxActive c b (i - b) + 1)) ℝ :=
  Matrix.of fun j k ↦
    if j.1 = 0 then 0
    else if j.1 + 1 ≥ setBatchMaxActive c b i ∧ k.1 = setBatchMaxActive c b (i - b) then
      ((j.1 + 1 : ℕ) : ℝ) * mu
    else if k.1 = min j.1 (setBatchMaxActive c b (i - b)) then (j.1 : ℝ) * mu else 0
theorem setBatchLiteralLine197QDown_def (c b : ℕ) (mu : ℝ) (i : ℕ) :
    setBatchLiteralLine197QDown c b mu i = Matrix.of fun j k ↦
      if j.1 = 0 then 0
      else if j.1 + 1 ≥ setBatchMaxActive c b i ∧ k.1 = setBatchMaxActive c b (i - b) then
        ((j.1 + 1 : ℕ) : ℝ) * mu
      else if k.1 = min j.1 (setBatchMaxActive c b (i - b)) then (j.1 : ℝ) * mu else 0 := by rfl
/-- On any level $b \le i < c b$ ($b > 0$, $\mu \ne 0$), the bottom row of
`setBatchLiteralLine197QDown` leaves a nonzero row-sum residual $\mu \ne 0$. -/
theorem setBatchLevelQDown_line197_literal_row_sum_ne_zero {c b i : ℕ} {lam mu alpha : ℝ}
    (hb : 0 < b) (hbi : b ≤ i) (hicb : i < c * b) (hmu : mu ≠ 0) :
    let jLast : Fin (setBatchMaxActive c b i + 1) :=
      ⟨setBatchMaxActive c b i, Nat.lt_succ_self _⟩
    ((∑ k : Fin (setBatchMaxActive c b (i - b) + 1),
        setBatchLiteralLine197QDown c b mu i jLast k) +
      (∑ k : Fin (setBatchMaxActive c b i + 1), setBatchLevelQ0 c b lam mu alpha i jLast k) +
      (∑ k : Fin (setBatchMaxActive c b (i + 1) + 1),
        setBatchLevelQ1 c b lam i jLast k) = mu) ∧
    ((∑ k : Fin (setBatchMaxActive c b (i - b) + 1),
        setBatchLiteralLine197QDown c b mu i jLast k) +
      (∑ k : Fin (setBatchMaxActive c b i + 1), setBatchLevelQ0 c b lam mu alpha i jLast k) +
      (∑ k : Fin (setBatchMaxActive c b (i + 1) + 1),
        setBatchLevelQ1 c b lam i jLast k) ≠ 0) := by
  intro jLast
  have hmax : 0 < setBatchMaxActive c b i := by
    rw [setBatchMaxActive_eq_div_of_lt hb hicb]
    exact (Nat.le_div_iff_mul_le hb).mpr (by simpa using hbi)
  have hj0 : jLast.1 ≠ 0 := ne_of_gt hmax
  have hj_ge : jLast.1 + 1 ≥ setBatchMaxActive c b i := Nat.le_succ _
  have hmin : min jLast.1 (setBatchMaxActive c b (i - b)) = setBatchMaxActive c b (i - b) :=
    Nat.min_eq_right (setBatchMaxActive_mono c b (Nat.sub_le i b))
  have hsum_lit : ∑ k : Fin (setBatchMaxActive c b (i - b) + 1),
      setBatchLiteralLine197QDown c b mu i jLast k = ((jLast.1 + 1 : ℕ) : ℝ) * mu := by
    have hrew : ∀ k : Fin (setBatchMaxActive c b (i - b) + 1),
        setBatchLiteralLine197QDown c b mu i jLast k =
          if k.1 = setBatchMaxActive c b (i - b) then ((jLast.1 + 1 : ℕ) : ℝ) * mu else 0 :=
      fun k ↦ by
        simp only [setBatchLiteralLine197QDown_def, Matrix.of_apply, hj0, ↓reduceIte, hj_ge,
          true_and, hmin]
        split_ifs <;> rfl
    simp_rw [hrew]; exact sum_ite_fin_val le_rfl _
  have hEq : (∑ k : Fin (setBatchMaxActive c b (i - b) + 1),
        setBatchLiteralLine197QDown c b mu i jLast k) +
      (∑ k : Fin (setBatchMaxActive c b i + 1), setBatchLevelQ0 c b lam mu alpha i jLast k) +
      (∑ k : Fin (setBatchMaxActive c b (i + 1) + 1),
        setBatchLevelQ1 c b lam i jLast k) = mu := by
    rw [hsum_lit, sum_row_setBatchLevelQ0, sum_row_setBatchLevelQ1, Nat.cast_add, Nat.cast_one]
    ring
  exact ⟨hEq, by rw [hEq]; exact hmu⟩

/-! ### 2. Repaired Finite-Buffer `M/M/c/K/SET--BATCH` System -/

/-- Repaired finite-buffer intra-level block $Q_0^{(i)}$ for `M/M/c/K/SET--BATCH`: arrivals are
blocked ($\lambda \mapsto 0$) at capacity $i = K$ so row sums vanish at level $K$. -/
def setBatchFinLevelQ0 (c b K : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    Matrix (Fin (setBatchMaxActive c b i + 1)) (Fin (setBatchMaxActive c b i + 1)) ℝ :=
  if i = K then setBatchLevelQ0 c b 0 mu alpha i else setBatchLevelQ0 c b lam mu alpha i
theorem setBatchFinLevelQ0_def (c b K : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    setBatchFinLevelQ0 c b K lam mu alpha i =
      if i = K then setBatchLevelQ0 c b 0 mu alpha i else setBatchLevelQ0 c b lam mu alpha i := by
  rfl
@[simp, grind =]
theorem setBatchFinLevelQ0_apply_of_eq (c b K : ℕ) (lam mu alpha : ℝ) :
    setBatchFinLevelQ0 c b K lam mu alpha K = setBatchLevelQ0 c b 0 mu alpha K := by
  simp [setBatchFinLevelQ0_def]
@[simp, grind =]
theorem setBatchFinLevelQ0_apply_of_ne (c b K : ℕ) (lam mu alpha : ℝ) {i : ℕ} (hi : i ≠ K) :
    setBatchFinLevelQ0 c b K lam mu alpha i = setBatchLevelQ0 c b lam mu alpha i := by
  simp [setBatchFinLevelQ0_def, hi]
/-- Row-sum conservativity of the repaired finite-buffer generator at every level $i$ (with arrival
blocking at $i = K$). -/
theorem setBatchFinGenerator_row_sum_eq_zero (c b K : ℕ) (lam mu alpha : ℝ) (i : ℕ)
    (j : Fin (setBatchMaxActive c b i + 1)) :
    (∑ k : Fin (setBatchMaxActive c b (i - b) + 1), setBatchLevelQDown c b mu i j k) +
      (∑ k : Fin (setBatchMaxActive c b i + 1), setBatchFinLevelQ0 c b K lam mu alpha i j k) +
      (if i = K then 0
       else ∑ k : Fin (setBatchMaxActive c b (i + 1) + 1), setBatchLevelQ1 c b lam i j k) = 0 := by
  by_cases hK : i = K
  · subst hK; simp only [setBatchFinLevelQ0_apply_of_eq, ↓reduceIte, add_zero]
    rw [sum_row_setBatchLevelQDown, sum_row_setBatchLevelQ0]; ring
  · simp only [setBatchFinLevelQ0_apply_of_ne _ _ _ _ _ _ hK, hK, ↓reduceIte]
    exact setBatchLevelGenerator_row_sum_eq_zero c b lam mu alpha i j

/-- Stationary balance and normalization system for the repaired finite-buffer
`M/M/c/K/SET--BATCH` model with $0 < b \le K$. -/
def IsFinSetBatchStationary (c b K : ℕ) (lam mu alpha : ℝ)
    (pi : (i : ℕ) → Fin (setBatchMaxActive c b i + 1) → ℝ) : Prop :=
  0 < b ∧ b ≤ K ∧
    (∀ k : Fin (setBatchMaxActive c b 0 + 1),
      vecMul (pi 0) (setBatchFinLevelQ0 c b K lam mu alpha 0) k +
        vecMul (pi b) (setBatchLevelQDown c b mu b) ⟨k.1, by rw [Nat.sub_self]; exact k.2⟩ = 0) ∧
    (∀ (i : ℕ) (hi1 : 1 ≤ i), i + b ≤ K → ∀ k : Fin (setBatchMaxActive c b i + 1),
      vecMul (pi (i - 1)) (setBatchLevelQ1 c b lam (i - 1))
          ⟨k.1, by rw [Nat.sub_add_cancel hi1]; exact k.2⟩ +
        vecMul (pi i) (setBatchFinLevelQ0 c b K lam mu alpha i) k +
        vecMul (pi (i + b)) (setBatchLevelQDown c b mu (i + b))
          ⟨k.1, by rw [Nat.add_sub_cancel]; exact k.2⟩ = 0) ∧
    (∀ (i : ℕ) (hi1 : 1 ≤ i), K < i + b → i ≤ K → ∀ k : Fin (setBatchMaxActive c b i + 1),
      vecMul (pi (i - 1)) (setBatchLevelQ1 c b lam (i - 1))
          ⟨k.1, by rw [Nat.sub_add_cancel hi1]; exact k.2⟩ +
        vecMul (pi i) (setBatchFinLevelQ0 c b K lam mu alpha i) k = 0) ∧
    (∑ i ∈ Finset.range (K + 1), ∑ j : Fin (setBatchMaxActive c b i + 1), pi i j) = 1
@[simp, grind =]
theorem isFinSetBatchStationary_iff (c b K : ℕ) (lam mu alpha : ℝ)
    (pi : (i : ℕ) → Fin (setBatchMaxActive c b i + 1) → ℝ) :
    IsFinSetBatchStationary c b K lam mu alpha pi ↔
      0 < b ∧ b ≤ K ∧
      (∀ k : Fin (setBatchMaxActive c b 0 + 1),
        vecMul (pi 0) (setBatchFinLevelQ0 c b K lam mu alpha 0) k +
          vecMul (pi b) (setBatchLevelQDown c b mu b)
            ⟨k.1, by rw [Nat.sub_self]; exact k.2⟩ = 0) ∧
      (∀ (i : ℕ) (hi1 : 1 ≤ i), i + b ≤ K → ∀ k : Fin (setBatchMaxActive c b i + 1),
        vecMul (pi (i - 1)) (setBatchLevelQ1 c b lam (i - 1))
            ⟨k.1, by rw [Nat.sub_add_cancel hi1]; exact k.2⟩ +
          vecMul (pi i) (setBatchFinLevelQ0 c b K lam mu alpha i) k +
          vecMul (pi (i + b)) (setBatchLevelQDown c b mu (i + b))
            ⟨k.1, by rw [Nat.add_sub_cancel]; exact k.2⟩ = 0) ∧
      (∀ (i : ℕ) (hi1 : 1 ≤ i), K < i + b → i ≤ K → ∀ k : Fin (setBatchMaxActive c b i + 1),
        vecMul (pi (i - 1)) (setBatchLevelQ1 c b lam (i - 1))
            ⟨k.1, by rw [Nat.sub_add_cancel hi1]; exact k.2⟩ +
          vecMul (pi i) (setBatchFinLevelQ0 c b K lam mu alpha i) k = 0) ∧
      (∑ i ∈ Finset.range (K + 1), ∑ j : Fin (setBatchMaxActive c b i + 1), pi i j) = 1 :=
  Iff.rfl

private lemma fin_univ_eq_singleton {n : ℕ} (hn : n = 0) :
    (Finset.univ : Finset (Fin (n + 1))) = {⟨0, by omega⟩} := by
  ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact Fin.ext (by have := x.2; omega)
private lemma fin_univ_eq_pair {n : ℕ} (hn : n = 1) :
    (Finset.univ : Finset (Fin (n + 1))) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases (by have := x.2; omega : x.1 = 0 ∨ x.1 = 1) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-- Inconsistency of unblocked $Q_0^{(K)}$ in finite-buffer `M/M/c/K/SET--BATCH`: at
$c = 1, b = 1, K = 1, \lambda = 1, \mu = 2, \alpha = 1$, no $\pi$ solves the unblocked balance
equations with normalization $\sum_{i=0}^1 \boldsymbol{\pi}_i \mathbf{e} = 1$. -/
theorem finSetBatch_unblocked_Q0_inconsistent :
    ¬ ∃ pi : (i : ℕ) → Fin (setBatchMaxActive 1 1 i + 1) → ℝ,
      (∀ k : Fin (setBatchMaxActive 1 1 0 + 1),
        vecMul (pi 0) (setBatchLevelQ0 1 1 1 2 1 0) k +
          vecMul (pi 1) (setBatchLevelQDown 1 1 2 1) ⟨k.1, by rw [Nat.sub_self]; exact k.2⟩ = 0) ∧
      (∀ k : Fin (setBatchMaxActive 1 1 1 + 1),
        vecMul (pi 0) (setBatchLevelQ1 1 1 1 0) k +
          vecMul (pi 1) (setBatchLevelQ0 1 1 1 2 1 1) k = 0) ∧
      (∑ i ∈ Finset.range 2, ∑ j : Fin (setBatchMaxActive 1 1 i + 1), pi i j) = 1 := by
  rintro ⟨pi, h0, h1, hnorm⟩
  have hm0 := setBatchMaxActive_zero_right 1 1
  have hm1 : setBatchMaxActive 1 1 1 = 1 := setBatchMaxActive_eq_of_ge Nat.one_pos (by omega)
  have hne : (⟨0, by omega⟩ : Fin (setBatchMaxActive 1 1 1 + 1)) ≠ ⟨1, by omega⟩ :=
    fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have heq0 := h0 ⟨0, by omega⟩; have heq10 := h1 ⟨0, by omega⟩; have heq11 := h1 ⟨1, by omega⟩
  simp only [vecMul, dotProduct, fin_univ_eq_singleton hm0, fin_univ_eq_pair hm1,
    Finset.sum_singleton, Finset.sum_pair hne, setBatchLevelQ0_apply, setBatchLevelDiagLoss_def,
    setBatchLevelQDown_apply, setBatchLevelQ1_apply, hm0, hm1] at heq0 heq10 heq11
  norm_num at heq0 heq10 heq11
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hnorm
  simp only [fin_univ_eq_singleton hm0, fin_univ_eq_pair hm1, Finset.sum_singleton,
    Finset.sum_pair hne] at hnorm
  change pi 0 0 + (pi 1 0 + pi 1 ⟨1, by omega⟩) = 1 at hnorm; linarith

/-- Explicit strictly positive stationary witness for repaired `IsFinSetBatchStationary` at
$c = 1, b = 1, K = 2, \lambda = 1, \mu = 2, \alpha = 1$: $\pi_0 = (1/3)$,
$\pi_1 = \pi_2 = (1/6, 1/6)$. -/
theorem exists_pos_isFinSetBatchStationary_witness :
    ∃ pi : (i : ℕ) → Fin (setBatchMaxActive 1 1 i + 1) → ℝ,
      IsFinSetBatchStationary 1 1 2 1 2 1 pi ∧
      (∀ i ≤ 2, ∀ j : Fin (setBatchMaxActive 1 1 i + 1), 0 < pi i j) := by
  let pi : (i : ℕ) → Fin (setBatchMaxActive 1 1 i + 1) → ℝ :=
    fun i _ ↦ if i = 0 then (1 : ℝ) / 3 else (1 : ℝ) / 6
  refine ⟨pi, ?_, fun i _ _ ↦ by dsimp only [pi]; split_ifs <;> norm_num⟩
  have hm0 := setBatchMaxActive_zero_right 1 1
  have hm1 : setBatchMaxActive 1 1 1 = 1 := setBatchMaxActive_eq_of_ge Nat.one_pos (by omega)
  have hm2 : setBatchMaxActive 1 1 2 = 1 := setBatchMaxActive_eq_of_ge Nat.one_pos (by omega)
  have hne1 : (⟨0, by omega⟩ : Fin (setBatchMaxActive 1 1 1 + 1)) ≠ ⟨1, by omega⟩ :=
    fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hne2 : (⟨0, by omega⟩ : Fin (setBatchMaxActive 1 1 2 + 1)) ≠ ⟨1, by omega⟩ :=
    fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  rw [isFinSetBatchStationary_iff]; refine ⟨Nat.one_pos, by omega, ?_, ?_, ?_, ?_⟩
  · intro k; obtain rfl : k = ⟨0, by omega⟩ := Fin.ext (by have := k.2; omega)
    rw [setBatchFinLevelQ0_apply_of_ne _ _ _ _ _ _ (by omega)]
    simp only [vecMul, dotProduct, fin_univ_eq_singleton hm0, fin_univ_eq_pair hm1,
      Finset.sum_singleton, Finset.sum_pair hne1, setBatchLevelQ0_apply, setBatchLevelDiagLoss_def,
      setBatchLevelQDown_apply, hm0, pi]; norm_num
  · intro i hi1 hi2 k; obtain rfl : i = 1 := by omega
    rw [setBatchFinLevelQ0_apply_of_ne _ _ _ _ _ _ (by omega)]
    have hk : k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ := by
      rcases (by have := k.2; omega : k.1 = 0 ∨ k.1 = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hk with rfl | rfl <;>
    · simp only [vecMul, dotProduct, fin_univ_eq_singleton hm0, fin_univ_eq_pair hm1,
        fin_univ_eq_pair hm2, Finset.sum_singleton, Finset.sum_pair hne1, Finset.sum_pair hne2,
        setBatchLevelQ1_apply, setBatchLevelQ0_apply, setBatchLevelDiagLoss_def,
        setBatchLevelQDown_apply, hm1, pi]; norm_num
  · intro i hi1 hi2 hi3 k; obtain rfl : i = 2 := by omega
    rw [setBatchFinLevelQ0_apply_of_eq]
    have hk : k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ := by
      rcases (by have := k.2; omega : k.1 = 0 ∨ k.1 = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hk with rfl | rfl <;>
    · simp only [vecMul, dotProduct, fin_univ_eq_pair hm1, fin_univ_eq_pair hm2,
        Finset.sum_pair hne1, Finset.sum_pair hne2, setBatchLevelQ1_apply, setBatchLevelQ0_apply,
        setBatchLevelDiagLoss_def, hm2, pi]; norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [fin_univ_eq_singleton hm0, fin_univ_eq_pair hm1, fin_univ_eq_pair hm2,
      Finset.sum_singleton, Finset.sum_pair hne1, Finset.sum_pair hne2, pi]; norm_num

/-! ### 3. Upper-Trapezoidal Forward-Substitution Solver -/

/-- Step-$d$ diagonal-band recursion constructing the $(n + 1) \times (m + 1)$ upper-trapezoidal
solution $X$ of $X A = -Q_1^{(i-1)}$. -/
noncomputable def setBatchForwardSubStep (n m : ℕ) (lam : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℕ → Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ
  | 0 => Matrix.of fun j h ↦ if h.1 = j.1 then -lam / A h h else 0
  | d + 1 =>
      let Xd := setBatchForwardSubStep n m lam A d
      Matrix.of fun j h ↦
        if h.1 = j.1 + (d + 1) then
          -(∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ j.1 ≤ k.1 ∧ k.1 < h.1),
              Xd j k * A k h) / A h h
        else Xd j h

/-- Constructive $(n + 1) \times (m + 1)$ upper-trapezoidal solution $X$ of
$X A = -Q_1^{(i-1)}$. -/
noncomputable def setBatchForwardSubMatrix (n m : ℕ) (lam : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ :=
  setBatchForwardSubStep n m lam A m
theorem setBatchForwardSubMatrix_def (n m : ℕ) (lam : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    setBatchForwardSubMatrix n m lam A = setBatchForwardSubStep n m lam A m := by rfl
private lemma setBatchForwardSubStep_apply_of_lt (n m : ℕ) (lam : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (d : ℕ)
    {j : Fin (n + 1)} {h : Fin (m + 1)} (hjh : h.1 < j.1) :
    setBatchForwardSubStep n m lam A d j h = 0 := by
  induction d with
  | zero => simp [setBatchForwardSubStep, Nat.ne_of_lt hjh]
  | succ d ih =>
    have hne : h.1 ≠ j.1 + (d + 1) := by omega
    simp [setBatchForwardSubStep, hne, ih]
/-- `setBatchForwardSubMatrix n m lam A` is upper-trapezoidal: $x_{j, h} = 0$ for $h < j$. -/
theorem setBatchForwardSubMatrix_apply_of_lt (n m : ℕ) (lam : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {j : Fin (n + 1)} {h : Fin (m + 1)} (hjh : h.1 < j.1) :
    setBatchForwardSubMatrix n m lam A j h = 0 :=
  setBatchForwardSubStep_apply_of_lt n m lam A m hjh
private lemma setBatchForwardSubStep_eq_of_le (n m : ℕ) (lam : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {j : Fin (n + 1)} {h : Fin (m + 1)} (hjh : h.1 - j.1 ≤ d₁) :
    setBatchForwardSubStep n m lam A d₂ j h = setBatchForwardSubStep n m lam A d₁ j h := by
  induction d₂ with
  | zero => cases Nat.eq_zero_of_le_zero hd; rfl
  | succ d ih =>
    rcases Nat.of_le_succ hd with hle | rfl
    · have hne : h.1 ≠ j.1 + (d + 1) := (by omega); simp [setBatchForwardSubStep, hne, ih hle]
    · rfl
/-- Diagonal forward-substitution entry: $x_{j, j} = -\lambda / a_{j, j}$. -/
theorem setBatchForwardSubMatrix_apply_diag (n m : ℕ) (lam : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {j : Fin (n + 1)} {h : Fin (m + 1)} (hjh : h.1 = j.1) :
    setBatchForwardSubMatrix n m lam A j h = -lam / A h h := by
  rw [setBatchForwardSubMatrix_def,
    setBatchForwardSubStep_eq_of_le n m lam A (Nat.zero_le m) (by omega)]
  simp [setBatchForwardSubStep, hjh]
/-- Strictly upper-triangular forward-substitution recursion:
$x_{j, h} = -\left(\sum_{k=j}^{h-1} x_{j, k} a_{k, h}\right) / a_{h, h}$ for $j < h$. -/
theorem setBatchForwardSubMatrix_apply_of_gt (n m : ℕ) (lam : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {j : Fin (n + 1)} {h : Fin (m + 1)} (hjh : j.1 < h.1) :
    setBatchForwardSubMatrix n m lam A j h =
      -(∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ j.1 ≤ k.1 ∧ k.1 < h.1),
          setBatchForwardSubMatrix n m lam A j k * A k h) / A h h := by
  let d := h.1 - j.1 - 1
  have hdm : d + 1 ≤ m := by have := Nat.le_of_lt_succ h.2; omega
  rw [setBatchForwardSubMatrix_def, setBatchForwardSubStep_eq_of_le n m lam A hdm (by omega)]
  simp only [setBatchForwardSubStep, Matrix.of_apply, (by omega : h.1 = j.1 + (d + 1)), ↓reduceIte]
  congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  rw [setBatchForwardSubStep_eq_of_le n m lam A (Nat.le_of_succ_le hdm) (by omega)]
/-- For any upper-triangular $A$ with $a_{h, h} \ne 0$, `setBatchForwardSubMatrix n m lam A` solves
$X A = -Q_1^{(i-1)}$. -/
theorem setBatchForwardSubMatrix_mul_eq_neg_Q1 (n m : ℕ) (lam : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hTri : ∀ k h : Fin (m + 1), h < k → A k h = 0) (hDiag : ∀ h : Fin (m + 1), A h h ≠ 0) :
    setBatchForwardSubMatrix n m lam A * A =
      -(Matrix.of fun (j : Fin (n + 1)) (h : Fin (m + 1)) ↦ if j.1 = h.1 then lam else 0) := by
  ext j h; rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply]
  have hsplit : (∑ k : Fin (m + 1), setBatchForwardSubMatrix n m lam A j k * A k h) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ j.1 ≤ k.1 ∧ k.1 ≤ h.1),
        setBatchForwardSubMatrix n m lam A j k * A k h := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun k : Fin (m + 1) ↦ j.1 ≤ k.1 ∧ k.1 ≤ h.1)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ ¬(j.1 ≤ k.1 ∧ k.1 ≤ h.1)),
        setBatchForwardSubMatrix n m lam A j k * A k h = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_filter] at hk; by_cases hjk : j.1 ≤ k.1
      · rw [hTri k h (lt_of_not_ge fun hle ↦ hk.2 ⟨hjk, hle⟩), mul_zero]
      · rw [setBatchForwardSubMatrix_apply_of_lt n m lam A (lt_of_not_ge hjk), zero_mul]
    rw [h0, add_zero]
  rw [hsplit]; rcases lt_trichotomy h.1 j.1 with hlt | heq | hgt
  · have hemp : Finset.univ.filter (fun k : Fin (m + 1) ↦ j.1 ≤ k.1 ∧ k.1 ≤ h.1) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hemp, Finset.sum_empty]; simp [ne_of_gt hlt]
  · have hsing : Finset.univ.filter (fun k : Fin (m + 1) ↦ j.1 ≤ k.1 ∧ k.1 ≤ h.1) = {h} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by omega), fun hk ↦ by subst hk; omega⟩
    rw [hsing, Finset.sum_singleton, setBatchForwardSubMatrix_apply_diag n m lam A heq,
      div_mul_cancel₀ _ (hDiag h)]; simp [heq]
  · rw [← Finset.add_sum_erase _ _ (by simp [le_of_lt hgt] : h ∈ _),
      show (Finset.univ.filter (fun k : Fin (m + 1) ↦ j.1 ≤ k.1 ∧ k.1 ≤ h.1)).erase h =
          Finset.univ.filter (fun k : Fin (m + 1) ↦ j.1 ≤ k.1 ∧ k.1 < h.1) by
        ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 fun hv ↦ hne (Fin.ext hv)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨fun hk ↦ by subst hk; exact lt_irrefl _ h2, h1, le_of_lt h2⟩⟩,
      setBatchForwardSubMatrix_apply_of_gt n m lam A hgt, div_mul_cancel₀ _ (hDiag h),
      neg_add_cancel]; simp [ne_of_lt hgt]
/-- Uniqueness of the upper-trapezoidal solution: for upper-triangular $A$ with $a_{h, h} \ne 0$,
$X A = -Q_1^{(i-1)}$ iff $X = \mathrm{setBatchForwardSubMatrix}(n, m, \lambda, A)$. -/
theorem mul_eq_neg_Q1_iff_eq_setBatchForwardSubMatrix (n m : ℕ) (lam : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hTri : ∀ k h : Fin (m + 1), h < k → A k h = 0) (hDiag : ∀ h : Fin (m + 1), A h h ≠ 0)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    X * A =
      -(Matrix.of fun (j : Fin (n + 1)) (h : Fin (m + 1)) ↦ if j.1 = h.1 then lam else 0) ↔
      X = setBatchForwardSubMatrix n m lam A := by
  refine ⟨fun hXA ↦ ?_, fun h ↦ h ▸ setBatchForwardSubMatrix_mul_eq_neg_Q1 n m lam A hTri hDiag⟩
  have hDiff : (X - setBatchForwardSubMatrix n m lam A) * A = 0 := by
    rw [Matrix.sub_mul, hXA, setBatchForwardSubMatrix_mul_eq_neg_Q1 n m lam A hTri hDiag, sub_self]
  let D := X - setBatchForwardSubMatrix n m lam A
  have hD0 : ∀ col : ℕ, ∀ (j : Fin (n + 1)) (h : Fin (m + 1)), h.1 = col → D j h = 0 := fun col ↦ by
    induction col using Nat.strong_induction_on with
    | ind col ih =>
      intro j h hcol
      have hE : (D * A) j h = 0 := by
        change ((X - setBatchForwardSubMatrix n m lam A) * A) j h = 0; rw [hDiff, Matrix.zero_apply]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at hE
      have hR : ∑ k ∈ Finset.univ.erase h, D j k * A k h = 0 := Finset.sum_eq_zero fun k hk ↦ by
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
        · rw [ih k.1 (by rw [← hcol]; exact hlt) j k rfl, zero_mul]
        · rw [hTri k h hgt, mul_zero]
      rw [hR, add_zero] at hE; exact (mul_eq_zero.mp hE).resolve_right (hDiag h)
  ext j h; exact sub_eq_zero.mp (hD0 h.1 j h rfl)
/-- Nonnegativity of `setBatchForwardSubMatrix` when $\lambda > 0$, $A_{h, h} < 0$, and
$A_{k, h} \ge 0$ ($k < h$). -/
theorem setBatchForwardSubMatrix_nonneg {n m : ℕ} {lam : ℝ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hlam : 0 < lam) (hDiag : ∀ h : Fin (m + 1), A h h < 0)
    (hOff : ∀ k h : Fin (m + 1), k < h → 0 ≤ A k h) (j : Fin (n + 1)) (h : Fin (m + 1)) :
    0 ≤ setBatchForwardSubMatrix n m lam A j h := by
  have hInd : ∀ col : ℕ, ∀ h : Fin (m + 1), h.1 = col →
      0 ≤ setBatchForwardSubMatrix n m lam A j h := fun col ↦ by
    induction col using Nat.strong_induction_on with
    | ind col ih =>
      intro h hcol; rcases lt_trichotomy h.1 j.1 with hlt | heq | hgt
      · rw [setBatchForwardSubMatrix_apply_of_lt n m lam A hlt]
      · rw [setBatchForwardSubMatrix_apply_diag n m lam A heq]
        exact le_of_lt (div_pos_of_neg_of_neg (by linarith) (hDiag h))
      · rw [setBatchForwardSubMatrix_apply_of_gt n m lam A hgt]
        refine div_nonneg_of_nonpos (neg_nonpos.mpr (Finset.sum_nonneg fun k hk ↦ ?_))
          (le_of_lt (hDiag h))
        rw [Finset.mem_filter] at hk; exact mul_nonneg (ih k.1 (by omega) k rfl) (hOff k h hk.2.2)
  exact hInd h.1 h rfl
/-- Strict positivity of `setBatchForwardSubMatrix` on $j \le h$ when $\lambda > 0$,
$A_{h, h} < 0$, $A_{k, h} \ge 0$ ($k < h$), and $A_{k, k+1} > 0$. -/
theorem setBatchForwardSubMatrix_pos_of_le {n m : ℕ} {lam : ℝ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hlam : 0 < lam) (hDiag : ∀ h : Fin (m + 1), A h h < 0)
    (hOff : ∀ k h : Fin (m + 1), k < h → 0 ≤ A k h)
    (hSup : ∀ k h : Fin (m + 1), h.1 = k.1 + 1 → 0 < A k h)
    {j : Fin (n + 1)} {h : Fin (m + 1)} (hjh : j.1 ≤ h.1) :
    0 < setBatchForwardSubMatrix n m lam A j h := by
  have hInd : ∀ col : ℕ, ∀ h : Fin (m + 1), h.1 = col → j.1 ≤ h.1 →
      0 < setBatchForwardSubMatrix n m lam A j h := fun col ↦ by
    induction col using Nat.strong_induction_on with
    | ind col ih =>
      intro h hcol hle; rcases eq_or_lt_of_le hle with heq | hgt
      · rw [setBatchForwardSubMatrix_apply_diag n m lam A heq.symm]
        exact div_pos_of_neg_of_neg (by linarith) (hDiag h)
      · rw [setBatchForwardSubMatrix_apply_of_gt n m lam A hgt]
        refine div_pos_of_neg_of_neg (neg_lt_zero.mpr ?_) (hDiag h)
        let k0 : Fin (m + 1) := ⟨h.1 - 1, by omega⟩
        exact Finset.sum_pos' (fun k hk ↦ mul_nonneg
            (setBatchForwardSubMatrix_nonneg hlam hDiag hOff j k)
            (hOff k h (Finset.mem_filter.mp hk).2.2))
          ⟨k0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, k0]; omega,
            mul_pos (ih k0.1 (by dsimp [k0]; omega) k0 rfl (by dsimp [k0]; omega))
              (hSup k0 h (by dsimp [k0]; omega))⟩
  exact hInd h.1 h rfl hjh

/-! ### 4. Non-Homogeneous Rate Matrices $R^{(i)}$ and Level-$0$ Boundary Equation -/

private def toHomFin {c b i : ℕ} (u : Fin (setBatchMaxActive c b i + 1)) : Fin (c + 1) :=
  ⟨u.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ u.2) (setBatchMaxActive_le_right c b i))⟩
private lemma toHomFin_eq_iff {c b i₁ i₂ : ℕ}
    (u : Fin (setBatchMaxActive c b i₁ + 1)) (v : Fin (setBatchMaxActive c b i₂ + 1)) :
    toHomFin u = toHomFin v ↔ u.1 = v.1 := by
  simp [toHomFin, Fin.ext_iff]

/-- Shifted downward block $Q_{-b}^{(i+b)}$ mapping level $i + b$ to level $i$. -/
def setBatchLevelQDownShift (c b : ℕ) (mu : ℝ) (i : ℕ) :
    Matrix (Fin (setBatchMaxActive c b (i + b) + 1)) (Fin (setBatchMaxActive c b i + 1)) ℝ :=
  Matrix.of fun j k ↦
    setBatchLevelQDown c b mu (i + b) j ⟨k.1, by rw [Nat.add_sub_cancel]; exact k.2⟩
theorem setBatchLevelQDownShift_def (c b : ℕ) (mu : ℝ) (i : ℕ) :
    setBatchLevelQDownShift c b mu i = Matrix.of fun j k ↦
      setBatchLevelQDown c b mu (i + b) j ⟨k.1, by rw [Nat.add_sub_cancel]; exact k.2⟩ := by rfl
@[simp, grind =]
theorem setBatchLevelQDownShift_apply (c b : ℕ) (mu : ℝ) (i : ℕ)
    (j : Fin (setBatchMaxActive c b (i + b) + 1)) (k : Fin (setBatchMaxActive c b i + 1)) :
    setBatchLevelQDownShift c b mu i j k =
      if j.1 = 0 then 0
      else if k.1 = min j.1 (setBatchMaxActive c b i) then (j.1 : ℝ) * mu else 0 := by
  simp only [setBatchLevelQDownShift_def, Matrix.of_apply, setBatchLevelQDown_apply,
    Nat.add_sub_cancel]
private lemma setBatchLevelQDownShift_mulVec_one (c b : ℕ) (mu : ℝ) (i : ℕ) :
    setBatchLevelQDownShift c b mu i *ᵥ (1 : Fin (setBatchMaxActive c b i + 1) → ℝ) =
      fun j ↦ (j.1 : ℝ) * mu := by
  ext j; rw [Matrix.mulVec, dotProduct]; simp only [Pi.one_apply, mul_one]
  rw [← sum_row_setBatchLevelQDown c b mu (i + b) j]
  refine Fintype.sum_equiv (finCongr (by rw [Nat.add_sub_cancel])) _ _ fun k ↦ ?_
  simp only [setBatchLevelQDownShift_apply, setBatchLevelQDown_apply, Nat.add_sub_cancel,
    finCongr_apply, Fin.val_cast]

private def setBatchMatChain (c b a : ℕ) : (k : ℕ) →
    (∀ j, a < j → Matrix (Fin (setBatchMaxActive c b (j - 1) + 1))
      (Fin (setBatchMaxActive c b j + 1)) ℝ) →
    Matrix (Fin (setBatchMaxActive c b a + 1)) (Fin (setBatchMaxActive c b (a + k) + 1)) ℝ
  | 0, _ => 1
  | k + 1, f => setBatchMatChain c b a k f *
      (f (a + k + 1) (by omega)).submatrix (finCongr (by rw [Nat.add_sub_cancel])) id

/-- Level-dependent rate matrix $R^{(i)}$ ($i \ge 1$) of size
$(\min(\lfloor (i - 1)/b \rfloor, c) + 1) \times (\min(\lfloor i/b \rfloor, c) + 1)$:
homogeneous `setBatchRateMatrix` for $i > cb$ and backward recursion via
`setBatchForwardSubMatrix` for $1 \le i \le cb$. -/
noncomputable def setBatchLevelRateMatrix (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    Matrix (Fin (setBatchMaxActive c b (i - 1) + 1)) (Fin (setBatchMaxActive c b i + 1)) ℝ :=
  if _hi0 : i = 0 then 0
  else if _hi : c * b < i then
    Matrix.of fun u v ↦ setBatchRateMatrix c b lam mu alpha (toHomFin u) (toHomFin v)
  else
    let P := setBatchMatChain c b i b fun j _ ↦ setBatchLevelRateMatrix c b lam mu alpha j
    let A := setBatchLevelQ0 c b lam mu alpha i + P * setBatchLevelQDownShift c b mu i
    setBatchForwardSubMatrix (setBatchMaxActive c b (i - 1)) (setBatchMaxActive c b i) lam A
termination_by c * b + 1 - i

/-- Step rate matrix $R^{(k + 1)}$ with unshifted row index `Fin (setBatchMaxActive c b k + 1)`. -/
noncomputable def setBatchLevelRateStep (c b : ℕ) (lam mu alpha : ℝ) (k : ℕ) :
    Matrix (Fin (setBatchMaxActive c b k + 1)) (Fin (setBatchMaxActive c b (k + 1) + 1)) ℝ :=
  (setBatchLevelRateMatrix c b lam mu alpha (k + 1)).submatrix
    (finCongr (by rw [Nat.add_sub_cancel])) id
theorem setBatchLevelRateStep_def (c b : ℕ) (lam mu alpha : ℝ) (k : ℕ) :
    setBatchLevelRateStep c b lam mu alpha k =
      (setBatchLevelRateMatrix c b lam mu alpha (k + 1)).submatrix
        (finCongr (by rw [Nat.add_sub_cancel])) id := by rfl
@[simp, grind =]
theorem setBatchLevelRateStep_apply (c b : ℕ) (lam mu alpha : ℝ) (k : ℕ)
    (u : Fin (setBatchMaxActive c b k + 1)) (v : Fin (setBatchMaxActive c b (k + 1) + 1)) :
    setBatchLevelRateStep c b lam mu alpha k u v =
      setBatchLevelRateMatrix c b lam mu alpha (k + 1)
        ⟨u.1, by rw [Nat.add_sub_cancel]; exact u.2⟩ v := by rfl

/-- Ordered product $\prod_{s=1}^k R^{(a+s)} = R^{(a+1)} \cdots R^{(a+k)}$ mapping level $a$ to
level $a + k$. -/
noncomputable def setBatchLevelRateProd (c b : ℕ) (lam mu alpha : ℝ) (a : ℕ) : (k : ℕ) →
    Matrix (Fin (setBatchMaxActive c b a + 1)) (Fin (setBatchMaxActive c b (a + k) + 1)) ℝ
  | 0 => 1
  | k + 1 =>
      setBatchLevelRateProd c b lam mu alpha a k * setBatchLevelRateStep c b lam mu alpha (a + k)
@[simp, grind =]
theorem setBatchLevelRateProd_zero (c b : ℕ) (lam mu alpha : ℝ) (a : ℕ) :
    setBatchLevelRateProd c b lam mu alpha a 0 = 1 := by rfl
@[simp, grind =]
theorem setBatchLevelRateProd_succ (c b : ℕ) (lam mu alpha : ℝ) (a k : ℕ) :
    setBatchLevelRateProd c b lam mu alpha a (k + 1) =
      setBatchLevelRateProd c b lam mu alpha a k *
        setBatchLevelRateStep c b lam mu alpha (a + k) := by rfl

/-- Coefficient matrix $A^{(i)} = Q_0^{(i)} + (\prod_{s=1}^b R^{(i+s)}) Q_{-b}^{(i+b)}$. -/
noncomputable def setBatchLevelCoeffMatrix (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    Matrix (Fin (setBatchMaxActive c b i + 1)) (Fin (setBatchMaxActive c b i + 1)) ℝ :=
  setBatchLevelQ0 c b lam mu alpha i +
    setBatchLevelRateProd c b lam mu alpha i b * setBatchLevelQDownShift c b mu i
theorem setBatchLevelCoeffMatrix_def (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    setBatchLevelCoeffMatrix c b lam mu alpha i =
      setBatchLevelQ0 c b lam mu alpha i +
        setBatchLevelRateProd c b lam mu alpha i b * setBatchLevelQDownShift c b mu i := by rfl

private lemma setBatchMatChain_eq_rateProd (c b : ℕ) (lam mu alpha : ℝ) (a k : ℕ) :
    setBatchMatChain c b a k (fun j _ ↦ setBatchLevelRateMatrix c b lam mu alpha j) =
      setBatchLevelRateProd c b lam mu alpha a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [setBatchMatChain, ih, setBatchLevelRateProd_succ, setBatchLevelRateStep_def]
/-- For $i > cb$, `setBatchLevelRateMatrix c b lam mu alpha i` agrees entrywise with
`setBatchRateMatrix c b lam mu alpha`. -/
theorem setBatchLevelRateMatrix_of_gt {c b i : ℕ} (lam mu alpha : ℝ) (hi : c * b < i)
    (u : Fin (setBatchMaxActive c b (i - 1) + 1)) (v : Fin (setBatchMaxActive c b i + 1)) :
    setBatchLevelRateMatrix c b lam mu alpha i u v =
      setBatchRateMatrix c b lam mu alpha
        ⟨u.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ u.2)
          (setBatchMaxActive_le_right c b (i - 1)))⟩
        ⟨v.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ v.2)
          (setBatchMaxActive_le_right c b i))⟩ := by
  have hi0 : i ≠ 0 := by omega
  rw [setBatchLevelRateMatrix]; simp [hi0, hi, toHomFin]
/-- For $1 \le i \le cb$, `setBatchLevelRateMatrix c b lam mu alpha i` equals
`setBatchForwardSubMatrix` applied to `setBatchLevelCoeffMatrix c b lam mu alpha i`. -/
theorem setBatchLevelRateMatrix_of_le {c b i : ℕ} (lam mu alpha : ℝ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ c * b) :
    setBatchLevelRateMatrix c b lam mu alpha i =
      setBatchForwardSubMatrix (setBatchMaxActive c b (i - 1)) (setBatchMaxActive c b i) lam
        (setBatchLevelCoeffMatrix c b lam mu alpha i) := by
  have hi0 : i ≠ 0 := by omega
  rw [setBatchLevelRateMatrix]
  simp only [hi0, ↓reduceDIte, not_lt.mpr hi2, setBatchMatChain_eq_rateProd,
    setBatchLevelCoeffMatrix_def]

private lemma setBatchLevelRateStep_congr (c b : ℕ) (lam mu alpha : ℝ) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (u₁ : Fin (setBatchMaxActive c b k₁ + 1)) (v₁ : Fin (setBatchMaxActive c b (k₁ + 1) + 1))
    (u₂ : Fin (setBatchMaxActive c b k₂ + 1)) (v₂ : Fin (setBatchMaxActive c b (k₂ + 1) + 1))
    (hu : u₁.1 = u₂.1) (hv : v₁.1 = v₂.1) :
    setBatchLevelRateStep c b lam mu alpha k₁ u₁ v₁ =
      setBatchLevelRateStep c b lam mu alpha k₂ u₂ v₂ := by
  subst hk; cases Fin.ext hu; cases Fin.ext hv; rfl
private lemma setBatchLevelRateProd_succ_left (c b : ℕ) (lam mu alpha : ℝ) (a k : ℕ)
    (u : Fin (setBatchMaxActive c b a + 1))
    (v : Fin (setBatchMaxActive c b (a + (k + 1)) + 1)) :
    setBatchLevelRateProd c b lam mu alpha a (k + 1) u v =
      (setBatchLevelRateStep c b lam mu alpha a *
        setBatchLevelRateProd c b lam mu alpha (a + 1) k) u
          ⟨v.1, by rw [show a + 1 + k = a + (k + 1) by omega]; exact v.2⟩ := by
  induction k with
  | zero =>
    simp only [setBatchLevelRateProd_succ, setBatchLevelRateProd_zero, Matrix.one_mul,
      Matrix.mul_one]
    exact setBatchLevelRateStep_congr c b lam mu alpha (Nat.add_zero a) _ _ _ _ rfl rfl
  | succ k ih =>
    conv_lhs => rw [setBatchLevelRateProd_succ]
    conv_rhs => rw [setBatchLevelRateProd_succ, ← Matrix.mul_assoc]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (finCongr (by rw [show a + (k + 1) = a + 1 + k by omega]))
      _ _ fun w ↦ ?_
    rw [ih w]
    exact congrArg _ (setBatchLevelRateStep_congr c b lam mu alpha (by omega) _ _ _ _ rfl rfl)
private lemma setBatchLevelRateProd_of_ge {c b : ℕ} (lam mu alpha : ℝ)
    (hb : 0 < b) {a : ℕ} (ha : c * b ≤ a) (k : ℕ)
    (u : Fin (setBatchMaxActive c b a + 1)) (v : Fin (setBatchMaxActive c b (a + k) + 1)) :
    setBatchLevelRateProd c b lam mu alpha a k u v =
      ((setBatchRateMatrix c b lam mu alpha) ^ k) (toHomFin u) (toHomFin v) := by
  induction k with
  | zero =>
    simp only [setBatchLevelRateProd_zero, pow_zero, Matrix.one_apply, Fin.ext_iff, toHomFin]
  | succ k ih =>
    rw [setBatchLevelRateProd_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (finCongr (by rw [setBatchMaxActive_eq_of_ge hb (by omega)]))
      _ _ fun w ↦ ?_
    rw [ih w, setBatchLevelRateStep_apply, setBatchLevelRateMatrix_of_gt lam mu alpha (by omega)]
    rfl
private lemma setBatchLevelRateProd_upperTriangular {c b a k : ℕ} {lam mu alpha : ℝ}
    (hTri : ∀ j, a < j → j ≤ a + k →
      ∀ (u : Fin (setBatchMaxActive c b (j - 1) + 1)) (v : Fin (setBatchMaxActive c b j + 1)),
        v.1 < u.1 → setBatchLevelRateMatrix c b lam mu alpha j u v = 0)
    (u : Fin (setBatchMaxActive c b a + 1)) (v : Fin (setBatchMaxActive c b (a + k) + 1))
    (hvu : v.1 < u.1) : setBatchLevelRateProd c b lam mu alpha a k u v = 0 := by
  induction k with
  | zero =>
    simp only [setBatchLevelRateProd_zero, Matrix.one_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hvu)
  | succ k ih =>
    rw [setBatchLevelRateProd_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwu : w.1 < u.1
    · rw [ih (fun j h1 h2 ↦ hTri j h1 (by omega)) w hwu, zero_mul]
    · rw [setBatchLevelRateStep_apply,
        hTri (a + k + 1) (by omega) (by omega) _ v (by dsimp; omega), mul_zero]
private lemma setBatchLevelRateProd_nonneg {c b a k : ℕ} {lam mu alpha : ℝ}
    (hNN : ∀ j, a < j → j ≤ a + k →
      ∀ (u : Fin (setBatchMaxActive c b (j - 1) + 1)) (v : Fin (setBatchMaxActive c b j + 1)),
        0 ≤ setBatchLevelRateMatrix c b lam mu alpha j u v)
    (u : Fin (setBatchMaxActive c b a + 1)) (v : Fin (setBatchMaxActive c b (a + k) + 1)) :
    0 ≤ setBatchLevelRateProd c b lam mu alpha a k u v := by
  induction k with
  | zero => simp only [setBatchLevelRateProd_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [setBatchLevelRateProd_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih (fun j h1 h2 ↦ hNN j h1 (by omega)) w)
      (by rw [setBatchLevelRateStep_apply]; exact hNN (a + k + 1) (by omega) (by omega) _ v)
private lemma setBatchLevelRateProd_pos_of_le {c b a k : ℕ} {lam mu alpha : ℝ}
    (hNN : ∀ j, a < j → j ≤ a + (k + 1) →
      ∀ (u : Fin (setBatchMaxActive c b (j - 1) + 1)) (v : Fin (setBatchMaxActive c b j + 1)),
        0 ≤ setBatchLevelRateMatrix c b lam mu alpha j u v)
    (hPos : ∀ j, a < j → j ≤ a + (k + 1) →
      ∀ (u : Fin (setBatchMaxActive c b (j - 1) + 1)) (v : Fin (setBatchMaxActive c b j + 1)),
        u.1 ≤ v.1 → 0 < setBatchLevelRateMatrix c b lam mu alpha j u v)
    (u : Fin (setBatchMaxActive c b a + 1)) (v : Fin (setBatchMaxActive c b (a + (k + 1)) + 1))
    (huv : u.1 ≤ v.1) : 0 < setBatchLevelRateProd c b lam mu alpha a (k + 1) u v := by
  induction k with
  | zero =>
    rw [setBatchLevelRateProd_succ, setBatchLevelRateProd_zero, Matrix.one_mul,
      setBatchLevelRateStep_apply]; exact hPos (a + 1) (by omega) (by omega) _ v huv
  | succ k ih =>
    rw [setBatchLevelRateProd_succ, Matrix.mul_apply]
    have hmono := setBatchMaxActive_mono c b (show a ≤ a + (k + 1) by omega)
    let w0 : Fin (setBatchMaxActive c b (a + (k + 1)) + 1) := ⟨u.1, by omega⟩
    exact Finset.sum_pos' (fun w _ ↦ mul_nonneg
      (setBatchLevelRateProd_nonneg (fun j h1 h2 ↦ hNN j h1 (by omega)) u w)
      (by rw [setBatchLevelRateStep_apply]
          exact hNN (a + (k + 1) + 1) (by omega) (by omega) _ v))
      ⟨w0, Finset.mem_univ w0, mul_pos
        (ih (fun j h1 h2 ↦ hNN j h1 (by omega)) (fun j h1 h2 ↦ hPos j h1 (by omega)) w0 le_rfl)
        (by rw [setBatchLevelRateStep_apply]
            exact hPos (a + (k + 1) + 1) (by omega) (by omega) _ v huv)⟩

private lemma sum_range_eq_sub_one {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 0 < n) (f : ℕ → α) :
    ∑ s ∈ Finset.range n, f s = (∑ s ∈ Finset.range (n - 1), f s) + f (n - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ]
private lemma sum_range_eq_sub_one' {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 0 < n) (f : ℕ → α) :
    ∑ s ∈ Finset.range n, f s = (∑ s ∈ Finset.range (n - 1), f (s + 1)) + f 0 := by
  conv_lhs => rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ']

private noncomputable def setBatchFlowVec (c b : ℕ) (lam mu alpha : ℝ) (a : ℕ) :
    Fin (setBatchMaxActive c b a + 1) → ℝ :=
  ∑ s ∈ Finset.range b, setBatchLevelRateProd c b lam mu alpha a (s + 1) *ᵥ
    (fun w : Fin (setBatchMaxActive c b (a + (s + 1)) + 1) ↦ (w.1 : ℝ) * mu)
private lemma setBatchFlowVec_of_ge {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) {a : ℕ} (ha : c * b ≤ a) :
    setBatchFlowVec c b lam mu alpha a = lam • (1 : Fin (setBatchMaxActive c b a + 1) → ℝ) := by
  have hHom := sum_pow_mul_setBatchHomQDown_mulVec_one hc hb hlam hmu halpha hstab
  ext u; have hHom_u := congr_fun hHom (toHomFin u)
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hHom_u ⊢
  refine Eq.trans ?_ hHom_u
  rw [setBatchFlowVec, Finset.sum_apply, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (finCongr (by rw [setBatchMaxActive_eq_of_ge hb (by omega)]))
    _ _ fun w ↦ ?_
  rw [setBatchLevelRateProd_of_ge lam mu alpha hb ha (s + 1) u w]
  let w' : Fin (c + 1) := finCongr (by rw [setBatchMaxActive_eq_of_ge hb (by omega)]) w
  change _ * _ = ((setBatchRateMatrix c b lam mu alpha) ^ (s + 1)) (toHomFin u) w' *
    (setBatchHomQDown c mu *ᵥ 1) w'
  congr 1; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w']
  · simp [setBatchHomQDown_apply, w']
  · intro x _ hx; simp [setBatchHomQDown_apply, hx.symm]
  · simp
private lemma setBatchLevelRateProd_mulVec_downVec_left (c b : ℕ) (lam mu alpha : ℝ) (a k : ℕ) :
    setBatchLevelRateProd c b lam mu alpha a (k + 1) *ᵥ
        (fun w : Fin (setBatchMaxActive c b (a + (k + 1)) + 1) ↦ (w.1 : ℝ) * mu) =
      setBatchLevelRateStep c b lam mu alpha a *ᵥ
        (setBatchLevelRateProd c b lam mu alpha (a + 1) k *ᵥ
          (fun w : Fin (setBatchMaxActive c b (a + 1 + k) + 1) ↦ (w.1 : ℝ) * mu)) := by
  ext u; rw [Matrix.mulVec, dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (finCongr (by rw [show a + (k + 1) = a + 1 + k by omega]))
    _ _ fun w ↦ ?_
  rw [setBatchLevelRateProd_succ_left]; rfl

private lemma coeffMatrix_upperTriangular_and_offDiag {c b i : ℕ} {lam mu alpha : ℝ}
    (hmu : 0 < mu) (halpha : 0 < alpha)
    (hTri : ∀ j, i < j → j ≤ i + b →
      ∀ (u : Fin (setBatchMaxActive c b (j - 1) + 1)) (v : Fin (setBatchMaxActive c b j + 1)),
        v.1 < u.1 → setBatchLevelRateMatrix c b lam mu alpha j u v = 0)
    (hNN : ∀ j, i < j → j ≤ i + b →
      ∀ (u : Fin (setBatchMaxActive c b (j - 1) + 1)) (v : Fin (setBatchMaxActive c b j + 1)),
        0 ≤ setBatchLevelRateMatrix c b lam mu alpha j u v) :
    (∀ u v : Fin (setBatchMaxActive c b i + 1), v < u →
      setBatchLevelCoeffMatrix c b lam mu alpha i u v = 0) ∧
    (∀ u v : Fin (setBatchMaxActive c b i + 1), u < v →
      0 ≤ setBatchLevelCoeffMatrix c b lam mu alpha i u v) ∧
    (∀ u v : Fin (setBatchMaxActive c b i + 1), v.1 = u.1 + 1 →
      0 < setBatchLevelCoeffMatrix c b lam mu alpha i u v) := by
  have hP_tri := setBatchLevelRateProd_upperTriangular hTri
  have hP_nn := setBatchLevelRateProd_nonneg hNN
  have hPQ_nn : ∀ u v : Fin (setBatchMaxActive c b i + 1),
      0 ≤ (setBatchLevelRateProd c b lam mu alpha i b * setBatchLevelQDownShift c b mu i) u v :=
    fun u v ↦ by
      rw [Matrix.mul_apply]; refine Finset.sum_nonneg fun w _ ↦ mul_nonneg (hP_nn u w) ?_
      rw [setBatchLevelQDownShift_apply]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hmu)
      · exact le_rfl
  refine ⟨fun u v hvu ↦ ?_, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [setBatchLevelCoeffMatrix_def, Matrix.add_apply,
      blockTriangular_setBatchLevelQ0 c b lam mu alpha i hvu, zero_add, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwu : w.1 < u.1
    · rw [hP_tri u w hwu, zero_mul]
    · rw [setBatchLevelQDownShift_apply]
      have hne : v.1 ≠ min w.1 (setBatchMaxActive c b i) := by
        have hv : v.1 < u.1 := hvu; have hu := Nat.le_of_lt_succ u.2; omega
      simp [hne]
  · rw [setBatchLevelCoeffMatrix_def, Matrix.add_apply]; refine add_nonneg ?_ (hPQ_nn u v)
    rw [setBatchLevelQ0_apply]; simp only [Nat.ne_of_gt huv, ↓reduceIte]
    split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt halpha); exact le_rfl]
  · rw [setBatchLevelCoeffMatrix_def, Matrix.add_apply]
    have hQ0_pos : 0 < setBatchLevelQ0 c b lam mu alpha i u v := by
      rw [setBatchLevelQ0_apply]; have hne : v.1 ≠ u.1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd huv h]
      exact mul_pos (Nat.cast_pos.mpr (by have hv := v.2; omega)) halpha
    linarith [hPQ_nn u v]

private lemma setBatchLevelRate_backward_invariant {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    ∀ d : ℕ, ∀ i : ℕ, 1 ≤ i → c * b + 1 - i ≤ d →
      (∀ u v, v.1 < u.1 → setBatchLevelRateMatrix c b lam mu alpha i u v = 0) ∧
      (∀ u v, 0 ≤ setBatchLevelRateMatrix c b lam mu alpha i u v) ∧
      (∀ u v, u.1 ≤ v.1 → 0 < setBatchLevelRateMatrix c b lam mu alpha i u v) ∧
      (∀ h, setBatchLevelCoeffMatrix c b lam mu alpha i h h < 0) ∧
      (setBatchLevelRateMatrix c b lam mu alpha i * setBatchLevelCoeffMatrix c b lam mu alpha i =
        -(Matrix.of fun (j : Fin (setBatchMaxActive c b (i - 1) + 1))
          (h : Fin (setBatchMaxActive c b i + 1)) ↦ if j.1 = h.1 then lam else 0)) ∧
      (setBatchFlowVec c b lam mu alpha (i - 1) =
        lam • (1 : Fin (setBatchMaxActive c b (i - 1) + 1) → ℝ)) := by
  intro d; induction d with
  | zero =>
    intro i hi1 hi; have hgt : c * b < i := by omega
    have hFlowPrev := setBatchFlowVec_of_ge hc hb hlam hmu halpha hstab (a := i - 1) (by omega)
    have hTriR : ∀ u v, v.1 < u.1 → setBatchLevelRateMatrix c b lam mu alpha i u v = 0 :=
      fun u v hvu ↦ by
        rw [setBatchLevelRateMatrix_of_gt lam mu alpha hgt]
        exact blockTriangular_setBatchRateMatrix c b lam mu alpha (show _ < _ from hvu)
    have hPosR : ∀ u v, u.1 ≤ v.1 → 0 < setBatchLevelRateMatrix c b lam mu alpha i u v :=
      fun u v huv ↦ by
        rw [setBatchLevelRateMatrix_of_gt lam mu alpha hgt]
        exact setBatchRateMatrix_pos_of_le hc hb hlam hmu halpha hstab (show _ ≤ _ from huv)
    have hNNR : ∀ u v, 0 ≤ setBatchLevelRateMatrix c b lam mu alpha i u v := fun u v ↦ by
      by_cases huv : u.1 ≤ v.1
      · exact le_of_lt (hPosR u v huv)
      · rw [hTriR u v (lt_of_not_ge huv)]
    have hRA : setBatchLevelRateMatrix c b lam mu alpha i *
        setBatchLevelCoeffMatrix c b lam mu alpha i =
        -(Matrix.of fun (j : Fin (setBatchMaxActive c b (i - 1) + 1))
          (h : Fin (setBatchMaxActive c b i + 1)) ↦ if j.1 = h.1 then lam else 0) := by
      have hRate := (isSetBatchRateMatrix_iff ..).mp
        (isSetBatchRateMatrix_setBatchRateMatrix hc hb hlam hmu halpha hstab)
      have hmi : setBatchMaxActive c b i = c := setBatchMaxActive_eq_of_ge hb (by omega)
      have hmib : setBatchMaxActive c b (i + b) = c := setBatchMaxActive_eq_of_ge hb (by omega)
      ext u v; have hEntry := congr_fun (congr_fun hRate (toHomFin u)) (toHomFin v)
      simp only [Matrix.add_apply, Matrix.zero_apply] at hEntry
      rw [Matrix.neg_apply, Matrix.of_apply, setBatchLevelCoeffMatrix_def, Matrix.mul_add,
        Matrix.add_apply, ← Matrix.mul_assoc]
      have hT1 : (setBatchLevelRateMatrix c b lam mu alpha i *
          setBatchLevelQ0 c b lam mu alpha i) u v =
          (setBatchRateMatrix c b lam mu alpha * setBatchHomQ0 c lam mu alpha)
            (toHomFin u) (toHomFin v) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Fintype.sum_equiv (finCongr (by rw [hmi])) _ _ fun w ↦ ?_
        rw [setBatchLevelRateMatrix_of_gt lam mu alpha hgt u w, setBatchLevelQ0_apply,
          setBatchHomQ0_apply, setBatchLevelDiagLoss_def, setBatchHomDiagLoss_def]
        have hw : toHomFin w = finCongr (by rw [hmi]) w := Fin.ext rfl
        simp [hmi, toHomFin, ← hw]
      have hT2 : (setBatchLevelRateMatrix c b lam mu alpha i *
          setBatchLevelRateProd c b lam mu alpha i b * setBatchLevelQDownShift c b mu i) u v =
          ((setBatchRateMatrix c b lam mu alpha) ^ (b + 1) * setBatchHomQDown c mu)
            (toHomFin u) (toHomFin v) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Fintype.sum_equiv (finCongr (by rw [hmib])) _ _ fun w ↦ ?_
        let w' : Fin (c + 1) := finCongr (by rw [hmib]) w
        have hRP : (setBatchLevelRateMatrix c b lam mu alpha i *
            setBatchLevelRateProd c b lam mu alpha i b) u w =
            ((setBatchRateMatrix c b lam mu alpha) ^ (b + 1)) (toHomFin u) w' := by
          rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
          refine Fintype.sum_equiv (finCongr (by rw [hmi])) _ _ fun z ↦ ?_
          rw [setBatchLevelRateMatrix_of_gt lam mu alpha hgt u z,
            setBatchLevelRateProd_of_ge lam mu alpha hb (by omega) b z w]; rfl
        have hmin : min w.1 (setBatchMaxActive c b i) = w.1 := Nat.min_eq_left (by
          rw [hmi]; exact le_trans (Nat.le_of_lt_succ w.2) (setBatchMaxActive_le_right c b (i + b)))
        change _ * _ = ((setBatchRateMatrix c b lam mu alpha) ^ (b + 1)) (toHomFin u) w' *
          setBatchHomQDown c mu w' (toHomFin v)
        rw [hRP, setBatchLevelQDownShift_apply, setBatchHomQDown_apply, hmin]
        have hweq : (w' = toHomFin v) ↔ (v.1 = w.1) := by
          simp [w', toHomFin, Fin.ext_iff, eq_comm]
        have hwv : w'.1 = w.1 := rfl
        by_cases hw0 : w.1 = 0 <;> simp [hw0, hwv, hweq]
      have hQ1 : setBatchHomQ1 c lam (toHomFin u) (toHomFin v) =
          if u.1 = v.1 then lam else 0 := by simp [setBatchHomQ1_apply, toHomFin_eq_iff]
      rw [hT1, hT2]; rw [hQ1] at hEntry; linarith
    have hDiagNeg : ∀ h, setBatchLevelCoeffMatrix c b lam mu alpha i h h < 0 := fun h ↦ by
      have h1m := setBatchMaxActive_eq_of_ge hb (show c * b ≤ i - 1 by omega)
      have h2m := setBatchMaxActive_eq_of_ge hb (show c * b ≤ i by omega)
      let h1 : Fin (setBatchMaxActive c b (i - 1) + 1) := ⟨h.1, by have := h.2; omega⟩
      have hEntry := congr_fun (congr_fun hRA h1) h
      have hTriA := (coeffMatrix_upperTriangular_and_offDiag (c := c) (b := b) (i := i) hmu halpha
        (fun j _ _ u v hvu ↦ by
          rw [setBatchLevelRateMatrix_of_gt lam mu alpha (by omega)]
          exact blockTriangular_setBatchRateMatrix c b lam mu alpha (show _ < _ from hvu))
        (fun j _ _ u v ↦ by
          rw [setBatchLevelRateMatrix_of_gt lam mu alpha (by omega)]
          exact setBatchRateMatrix_nonneg hc hb hlam hmu halpha hstab _ _)).1
      rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply, Finset.sum_eq_single h] at hEntry
      · simp only [show h1.1 = h.1 from rfl, ↓reduceIte] at hEntry; nlinarith [hPosR h1 h le_rfl]
      · intro k _ hkh; rcases lt_or_gt_of_ne hkh with hlt | hgt
        · rw [hTriR h1 k hlt, zero_mul]
        · rw [hTriA k h hgt, mul_zero]
      · simp
    exact ⟨hTriR, hNNR, hPosR, hDiagNeg, hRA, hFlowPrev⟩
  | succ d ih =>
    intro i hi1 hi; by_cases hle : c * b + 1 - i ≤ d
    · exact ih i hi1 hle
    · have hi_le : i ≤ c * b := by omega
      have hNext : ∀ j, i < j →
          (∀ u v, v.1 < u.1 → setBatchLevelRateMatrix c b lam mu alpha j u v = 0) ∧
          (∀ u v, 0 ≤ setBatchLevelRateMatrix c b lam mu alpha j u v) ∧
          (∀ u v, u.1 ≤ v.1 → 0 < setBatchLevelRateMatrix c b lam mu alpha j u v) :=
        fun j hj ↦ let h := ih j (by omega) (by omega); ⟨h.1, h.2.1, h.2.2.1⟩
      have hFlowCur : setBatchFlowVec c b lam mu alpha i =
          lam • (1 : Fin (setBatchMaxActive c b i + 1) → ℝ) := by
        simpa [Nat.add_sub_cancel] using (ih (i + 1) (by omega) (by omega)).2.2.2.2.2
      have hCoeff := coeffMatrix_upperTriangular_and_offDiag (c := c) (b := b) (i := i)
        hmu halpha (fun j hj1 _ ↦ (hNext j hj1).1) (fun j hj1 _ ↦ (hNext j hj1).2.1)
      have hA_mulVec : setBatchLevelCoeffMatrix c b lam mu alpha i *ᵥ
            (1 : Fin (setBatchMaxActive c b i + 1) → ℝ) =
          -((fun h : Fin (setBatchMaxActive c b i + 1) ↦ (h.1 : ℝ) * mu) +
            ∑ s ∈ Finset.range (b - 1),
              setBatchLevelRateProd c b lam mu alpha i (s + 1) *ᵥ
                (fun w : Fin (setBatchMaxActive c b (i + (s + 1)) + 1) ↦ (w.1 : ℝ) * mu)) := by
        have hFlowSplit := sum_range_eq_sub_one hb (fun s ↦
          setBatchLevelRateProd c b lam mu alpha i (s + 1) *ᵥ
            (fun w : Fin (setBatchMaxActive c b (i + (s + 1)) + 1) ↦ (w.1 : ℝ) * mu))
        have hLast : setBatchLevelRateProd c b lam mu alpha i (b - 1 + 1) *ᵥ
              (fun w : Fin (setBatchMaxActive c b (i + (b - 1 + 1)) + 1) ↦ (w.1 : ℝ) * mu) =
            setBatchLevelRateProd c b lam mu alpha i b *ᵥ
              (fun w : Fin (setBatchMaxActive c b (i + b) + 1) ↦ (w.1 : ℝ) * mu) := by
          have hsub : b - 1 + 1 = b := Nat.sub_add_cancel hb
          generalize (b - 1 + 1) = m at hsub ⊢; subst hsub; rfl
        rw [hLast] at hFlowSplit; ext h
        have hFlow_h := congr_fun (hFlowSplit.symm.trans hFlowCur) h
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hFlow_h
        rw [setBatchLevelCoeffMatrix_def, Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec,
          setBatchLevelQDownShift_mulVec_one, Matrix.mulVec, dotProduct]
        simp only [Pi.one_apply, mul_one, sum_row_setBatchLevelQ0, Pi.neg_apply, Pi.add_apply]
        linarith
      have hDiagNeg : ∀ h : Fin (setBatchMaxActive c b i + 1),
          setBatchLevelCoeffMatrix c b lam mu alpha i h h < 0 := fun h ↦ by
        have hRow := congr_fun hA_mulVec h; rw [Matrix.mulVec, dotProduct] at hRow
        simp only [Pi.one_apply, mul_one, Pi.neg_apply, Pi.add_apply, Finset.sum_apply] at hRow
        have hRowSplit : ∑ k, setBatchLevelCoeffMatrix c b lam mu alpha i h k =
            setBatchLevelCoeffMatrix c b lam mu alpha i h h +
              ∑ k ∈ Finset.univ.filter (fun k : Fin (setBatchMaxActive c b i + 1) ↦ h < k),
                setBatchLevelCoeffMatrix c b lam mu alpha i h k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),
            ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.erase h) (p := (h < ·))]
          have hF : (Finset.univ.erase h).filter (h < ·) = Finset.univ.filter (h < ·) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and, and_iff_right_iff_imp]; exact ne_of_gt
          have hZ : ∑ k ∈ (Finset.univ.erase h).filter (fun k ↦ ¬h < k),
              setBatchLevelCoeffMatrix c b lam mu alpha i h k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [Finset.mem_filter, Finset.mem_erase] at hk
              exact hCoeff.1 h k (lt_of_le_of_ne (not_lt.mp hk.2) hk.1.1)
          rw [hF, hZ, add_zero]
        have hOffNN : 0 ≤ ∑ k ∈ Finset.univ.filter (h < ·),
            setBatchLevelCoeffMatrix c b lam mu alpha i h k :=
          Finset.sum_nonneg fun k hk ↦ hCoeff.2.1 h k (Finset.mem_filter.mp hk).2
        have hFlowSumNN : ∀ s ∈ Finset.range (b - 1),
            0 ≤ (setBatchLevelRateProd c b lam mu alpha i (s + 1) *ᵥ
              (fun w : Fin (setBatchMaxActive c b (i + (s + 1)) + 1) ↦ (w.1 : ℝ) * mu)) h :=
          fun s _ ↦ by
            rw [Matrix.mulVec, dotProduct]; exact Finset.sum_nonneg fun w _ ↦
              mul_nonneg (setBatchLevelRateProd_nonneg (fun j hj1 _ ↦ (hNext j hj1).2.1) h w)
                (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hmu))
        have hTailNN := Finset.sum_nonneg hFlowSumNN
        by_cases hh0 : 0 < h.1
        · linarith [mul_pos (Nat.cast_pos.mpr hh0) hmu]
        · have hhNN : 0 ≤ (h.1 : ℝ) * mu := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hmu)
          by_cases hm0 : 0 < setBatchMaxActive c b i
          · let k1 : Fin (setBatchMaxActive c b i + 1) := ⟨1, by omega⟩
            have hOffPos : 0 < ∑ k ∈ Finset.univ.filter (h < ·),
                setBatchLevelCoeffMatrix c b lam mu alpha i h k :=
              Finset.sum_pos' (fun k hk ↦ hCoeff.2.1 h k (Finset.mem_filter.mp hk).2)
                ⟨k1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, k1, Fin.lt_def]
                        omega, hCoeff.2.2 h k1 (by dsimp [k1]; omega)⟩
            linarith
          · have hib : i < b := by
              by_contra hge; have h1 : 1 ≤ setBatchMaxActive c b i := by
                rw [setBatchMaxActive_def]
                exact le_min ((Nat.le_div_iff_mul_le hb).mpr (by simpa using not_lt.mp hge)) hc
              omega
            let s0 : ℕ := b - 1 - i
            have hmb : setBatchMaxActive c b (i + (s0 + 1)) = 1 := by
              rw [show i + (s0 + 1) = b by omega, setBatchMaxActive_def, Nat.div_self hb,
                Nat.min_eq_left hc]
            let w1 : Fin (setBatchMaxActive c b (i + (s0 + 1)) + 1) := ⟨1, by omega⟩
            have hTerm_pos : 0 < (setBatchLevelRateProd c b lam mu alpha i (s0 + 1) *ᵥ
                (fun w : Fin (setBatchMaxActive c b (i + (s0 + 1)) + 1) ↦ (w.1 : ℝ) * mu)) h := by
              rw [Matrix.mulVec, dotProduct]; exact Finset.sum_pos' (fun w _ ↦
                mul_nonneg (setBatchLevelRateProd_nonneg (fun j hj1 _ ↦ (hNext j hj1).2.1) h w)
                  (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hmu)))
                ⟨w1, Finset.mem_univ w1, mul_pos
                  (setBatchLevelRateProd_pos_of_le (fun j hj1 _ ↦ (hNext j hj1).2.1)
                    (fun j hj1 _ ↦ (hNext j hj1).2.2) h w1 (by dsimp [w1]; omega))
                  (by dsimp [w1]; simpa using hmu)⟩
            linarith [Finset.sum_pos' hFlowSumNN ⟨s0, Finset.mem_range.mpr (by omega), hTerm_pos⟩]
      have hReq := setBatchLevelRateMatrix_of_le lam mu alpha hi1 hi_le
      have hTriR : ∀ u v, v.1 < u.1 → setBatchLevelRateMatrix c b lam mu alpha i u v = 0 :=
        fun u v hvu ↦ by rw [hReq]; exact setBatchForwardSubMatrix_apply_of_lt _ _ _ _ hvu
      have hNNR : ∀ u v, 0 ≤ setBatchLevelRateMatrix c b lam mu alpha i u v := fun u v ↦ by
        rw [hReq]; exact setBatchForwardSubMatrix_nonneg hlam hDiagNeg hCoeff.2.1 u v
      have hPosR : ∀ u v, u.1 ≤ v.1 → 0 < setBatchLevelRateMatrix c b lam mu alpha i u v :=
        fun u v huv ↦ by
          rw [hReq]
          exact setBatchForwardSubMatrix_pos_of_le hlam hDiagNeg hCoeff.2.1 hCoeff.2.2 huv
      have hRA : setBatchLevelRateMatrix c b lam mu alpha i *
          setBatchLevelCoeffMatrix c b lam mu alpha i =
          -(Matrix.of fun (j : Fin (setBatchMaxActive c b (i - 1) + 1))
            (h : Fin (setBatchMaxActive c b i + 1)) ↦ if j.1 = h.1 then lam else 0) := by
        rw [hReq]
        exact setBatchForwardSubMatrix_mul_eq_neg_Q1 _ _ _ _ hCoeff.1 fun h ↦ ne_of_lt (hDiagNeg h)
      have hFlowPrev : setBatchFlowVec c b lam mu alpha (i - 1) =
          lam • (1 : Fin (setBatchMaxActive c b (i - 1) + 1) → ℝ) := by
        have hRA1 := congr_arg (fun M ↦ M *ᵥ (1 : Fin (setBatchMaxActive c b i + 1) → ℝ)) hRA
        rw [← Matrix.mulVec_mulVec, hA_mulVec, Matrix.mulVec_neg, Matrix.mulVec_add,
          Matrix.mulVec_sum, Matrix.neg_mulVec] at hRA1
        have hQ1_one : (Matrix.of fun (j : Fin (setBatchMaxActive c b (i - 1) + 1))
              (h : Fin (setBatchMaxActive c b i + 1)) ↦ if j.1 = h.1 then lam else 0) *ᵥ
            (1 : Fin (setBatchMaxActive c b i + 1) → ℝ) =
            lam • (1 : Fin (setBatchMaxActive c b (i - 1) + 1) → ℝ) := by
          ext j; rw [Matrix.mulVec, dotProduct]
          simp only [Matrix.of_apply, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
          have hle := le_trans (Nat.le_of_lt_succ j.2) (setBatchMaxActive_mono c b (Nat.sub_le i 1))
          simpa only [eq_comm] using (sum_ite_fin_val hle lam).symm
        rw [hQ1_one] at hRA1
        have hLHS_eq :
            setBatchLevelRateMatrix c b lam mu alpha i *ᵥ
                (fun h : Fin (setBatchMaxActive c b i + 1) ↦ (h.1 : ℝ) * mu) +
              ∑ s ∈ Finset.range (b - 1), setBatchLevelRateMatrix c b lam mu alpha i *ᵥ
                (setBatchLevelRateProd c b lam mu alpha i (s + 1) *ᵥ
                  (fun w : Fin (setBatchMaxActive c b (i + (s + 1)) + 1) ↦ (w.1 : ℝ) * mu)) =
            setBatchFlowVec c b lam mu alpha (i - 1) := by
          have hi_eq : i = i - 1 + 1 := (Nat.sub_add_cancel hi1).symm
          have hMC : ∀ {j₁ j₂ : ℕ} (hj : j₁ = j₂) u₁ v₁ u₂ v₂, u₁.1 = u₂.1 → v₁.1 = v₂.1 →
              setBatchLevelRateMatrix c b lam mu alpha j₁ u₁ v₁ =
                setBatchLevelRateMatrix c b lam mu alpha j₂ u₂ v₂ := by
            intro _ _ hj _ _ _ _ hu hv; subst hj; cases Fin.ext hu; cases Fin.ext hv; rfl
          have hPC : ∀ {a₁ a₂ k : ℕ} (ha : a₁ = a₂) u₁ v₁ u₂ v₂, u₁.1 = u₂.1 → v₁.1 = v₂.1 →
              setBatchLevelRateProd c b lam mu alpha a₁ k u₁ v₁ =
                setBatchLevelRateProd c b lam mu alpha a₂ k u₂ v₂ := by
            intro _ _ _ ha _ _ _ _ hu hv; subst ha; cases Fin.ext hu; cases Fin.ext hv; rfl
          rw [setBatchFlowVec, sum_range_eq_sub_one' hb]; conv_rhs => rw [add_comm]
          have hT0 : setBatchLevelRateMatrix c b lam mu alpha i *ᵥ
                (fun h : Fin (setBatchMaxActive c b i + 1) ↦ (h.1 : ℝ) * mu) =
              setBatchLevelRateProd c b lam mu alpha (i - 1) (0 + 1) *ᵥ
                (fun w : Fin (setBatchMaxActive c b (i - 1 + (0 + 1)) + 1) ↦ (w.1 : ℝ) * mu) := by
            rw [setBatchLevelRateProd_mulVec_downVec_left, setBatchLevelRateProd_zero,
              Matrix.one_mulVec]; ext u; rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
            refine Fintype.sum_equiv
              (finCongr (congrArg (fun n ↦ setBatchMaxActive c b n + 1) hi_eq)) _ _ fun w ↦ ?_
            rw [setBatchLevelRateStep_apply]; exact congrArg (· * _) (hMC hi_eq _ _ _ _ rfl rfl)
          rw [hT0]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
          conv_rhs => rw [setBatchLevelRateProd_mulVec_downVec_left]
          ext u; rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
          refine Fintype.sum_equiv
            (finCongr (congrArg (fun n ↦ setBatchMaxActive c b n + 1) hi_eq)) _ _ fun w ↦ ?_
          rw [setBatchLevelRateStep_apply]; congr 1
          · exact hMC hi_eq _ _ _ _ rfl rfl
          · rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
            refine Fintype.sum_equiv
              (finCongr (congrArg (fun n ↦ setBatchMaxActive c b (n + (s + 1)) + 1) hi_eq))
              _ _ fun z ↦ congrArg (· * _) (hPC hi_eq _ _ _ _ rfl rfl)
        rw [hLHS_eq] at hRA1; exact neg_inj.mp hRA1
      exact ⟨hTriR, hNNR, hPosR, hDiagNeg, hRA, hFlowPrev⟩

section RateProps
variable {c b : ℕ} {lam mu alpha : ℝ}
  (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
  (hstab : lam < (c : ℝ) * (b : ℝ) * mu)
include hc hb hlam hmu halpha hstab

/-- Every non-homogeneous rate matrix $R^{(i)}$ ($i \ge 1$) is upper-trapezoidal. -/
theorem setBatchLevelRateMatrix_upperTriangular {i : ℕ} (hi : 1 ≤ i)
    (u : Fin (setBatchMaxActive c b (i - 1) + 1)) (v : Fin (setBatchMaxActive c b i + 1))
    (hvu : v.1 < u.1) : setBatchLevelRateMatrix c b lam mu alpha i u v = 0 :=
  (setBatchLevelRate_backward_invariant hc hb hlam hmu halpha hstab
    (c * b + 1 - i) i hi le_rfl).1 u v hvu
/-- Every entry of $R^{(i)}$ ($i \ge 1$) is nonnegative under the standing hypotheses. -/
theorem setBatchLevelRateMatrix_nonneg {i : ℕ} (hi : 1 ≤ i)
    (u : Fin (setBatchMaxActive c b (i - 1) + 1)) (v : Fin (setBatchMaxActive c b i + 1)) :
    0 ≤ setBatchLevelRateMatrix c b lam mu alpha i u v :=
  (setBatchLevelRate_backward_invariant hc hb hlam hmu halpha hstab
    (c * b + 1 - i) i hi le_rfl).2.1 u v
/-- Every entry of $R^{(i)}$ ($i \ge 1$) with $u \le v$ is strictly positive. -/
theorem setBatchLevelRateMatrix_pos_of_le {i : ℕ} (hi : 1 ≤ i)
    {u : Fin (setBatchMaxActive c b (i - 1) + 1)} {v : Fin (setBatchMaxActive c b i + 1)}
    (huv : u.1 ≤ v.1) : 0 < setBatchLevelRateMatrix c b lam mu alpha i u v :=
  (setBatchLevelRate_backward_invariant hc hb hlam hmu halpha hstab
    (c * b + 1 - i) i hi le_rfl).2.2.1 u v huv
/-- Every coefficient matrix $A^{(i)}$ ($i \ge 1$) has strictly negative diagonal entries. -/
theorem setBatchLevelCoeffMatrix_diag_neg {i : ℕ} (hi : 1 ≤ i)
    (h : Fin (setBatchMaxActive c b i + 1)) : setBatchLevelCoeffMatrix c b lam mu alpha i h h < 0 :=
  (setBatchLevelRate_backward_invariant hc hb hlam hmu halpha hstab
    (c * b + 1 - i) i hi le_rfl).2.2.2.1 h
/-- Linear system for $R^{(i+1)}$: for every $i \ge 0$, $R^{(i+1)} A^{(i+1)} = -Q_1^{(i)}$. -/
theorem setBatchLevelRateMatrix_mul_coeffMatrix (i : ℕ) :
    setBatchLevelRateStep c b lam mu alpha i * setBatchLevelCoeffMatrix c b lam mu alpha (i + 1) =
      -setBatchLevelQ1 c b lam i := by
  have h := (setBatchLevelRate_backward_invariant hc hb hlam hmu halpha hstab
    (c * b + 1 - (i + 1)) (i + 1) (Nat.succ_pos i) le_rfl).2.2.2.2.1
  ext u v
  simpa [Matrix.mul_apply, setBatchLevelRateStep_apply, setBatchLevelQ1_apply] using
    congr_fun (congr_fun h ⟨u.1, by rw [Nat.add_sub_cancel]; exact u.2⟩) v
/-- Rate-matrix equation: for every $i \ge 0$,
$Q_1^{(i)} + R^{(i+1)} Q_0^{(i+1)} + (R^{(i+1)} \prod_{s=1}^b R^{(i+1+s)}) Q_{-b}^{(i+1+b)} = O$.
-/
theorem setBatchLevelRateMatrix_rateEq (i : ℕ) :
    setBatchLevelQ1 c b lam i +
      setBatchLevelRateStep c b lam mu alpha i * setBatchLevelQ0 c b lam mu alpha (i + 1) +
      (setBatchLevelRateStep c b lam mu alpha i *
        setBatchLevelRateProd c b lam mu alpha (i + 1) b) *
        setBatchLevelQDownShift c b mu (i + 1) = 0 := by
  have h := setBatchLevelRateMatrix_mul_coeffMatrix hc hb hlam hmu halpha hstab i
  rw [setBatchLevelCoeffMatrix_def, Matrix.mul_add, ← Matrix.mul_assoc] at h
  rw [add_assoc, h, add_neg_cancel]
/-- Level-$0$ boundary equation: $Q_0^{(0)} + (\prod_{s=1}^b R^{(s)}) Q_{-b}^{(b)} = O$. -/
theorem setBatchLevel0_boundaryEq :
    setBatchLevelQ0 c b lam mu alpha 0 +
      setBatchLevelRateProd c b lam mu alpha 0 b * setBatchLevelQDownShift c b mu 0 = 0 := by
  have hFlow0 : setBatchFlowVec c b lam mu alpha 0 =
      lam • (1 : Fin (setBatchMaxActive c b 0 + 1) → ℝ) :=
    (setBatchLevelRate_backward_invariant hc hb hlam hmu halpha hstab
      (c * b + 1 - 1) 1 le_rfl le_rfl).2.2.2.2.2
  have hFlow0_single : setBatchLevelRateProd c b lam mu alpha 0 b *ᵥ
      (fun w : Fin (setBatchMaxActive c b (0 + b) + 1) ↦ (w.1 : ℝ) * mu) =
      lam • (1 : Fin (setBatchMaxActive c b 0 + 1) → ℝ) := by
    rw [setBatchFlowVec, sum_range_eq_sub_one hb] at hFlow0
    have hPrevZero : ∑ s ∈ Finset.range (b - 1),
        setBatchLevelRateProd c b lam mu alpha 0 (s + 1) *ᵥ
          (fun w : Fin (setBatchMaxActive c b (0 + (s + 1)) + 1) ↦ (w.1 : ℝ) * mu) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hm0 : setBatchMaxActive c b (0 + (s + 1)) = 0 := by
          rw [setBatchMaxActive_def, Nat.div_eq_of_lt (by have := Finset.mem_range.mp hs; omega),
            Nat.zero_min]
        have hvec0 : (fun w : Fin (setBatchMaxActive c b (0 + (s + 1)) + 1) ↦ (w.1 : ℝ) * mu) =
            0 := by ext w; have hw : w.1 = 0 := (by have := w.2; omega); simp [hw]
        rw [hvec0, Matrix.mulVec_zero]
    rw [hPrevZero, zero_add] at hFlow0
    have hsub : b - 1 + 1 = b := Nat.sub_add_cancel hb
    generalize (b - 1 + 1) = m at hsub hFlow0 ⊢; subst hsub; exact hFlow0
  have hMulOne : (setBatchLevelQ0 c b lam mu alpha 0 +
      setBatchLevelRateProd c b lam mu alpha 0 b * setBatchLevelQDownShift c b mu 0) *ᵥ
      (1 : Fin (setBatchMaxActive c b 0 + 1) → ℝ) = 0 := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, setBatchLevelQDownShift_mulVec_one,
      hFlow0_single]
    ext u; have hm0 := setBatchMaxActive_zero_right c b; have hu0 : u.1 = 0 := by have := u.2; omega
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp only [Pi.one_apply, mul_one, sum_row_setBatchLevelQ0, Pi.smul_apply, smul_eq_mul, hu0,
      Nat.cast_zero, zero_mul, add_zero, neg_add_cancel]
  ext u v; have hm0 := setBatchMaxActive_zero_right c b
  have hU : (Finset.univ : Finset (Fin (setBatchMaxActive c b 0 + 1))) = {v} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by have := x.2; have := v.2; omega)
  have hE := congr_fun hMulOne u
  rw [Matrix.mulVec, dotProduct, hU, Finset.sum_singleton, Pi.one_apply, mul_one,
    Pi.zero_apply] at hE; exact hE

end RateProps

/-! ### 5. Global Stationary Distribution $\boldsymbol{\pi}$ (`π Q = 0`, `π e = 1`) -/

/-- Unnormalized matrix-geometric stationary sequence $\tilde{\boldsymbol{\pi}}_0 = (1)$,
$\tilde{\boldsymbol{\pi}}_{i+1} = \tilde{\boldsymbol{\pi}}_i R^{(i+1)}$. -/
noncomputable def setBatchStationaryUnnorm (c b : ℕ) (lam mu alpha : ℝ) :
    (i : ℕ) → Fin (setBatchMaxActive c b i + 1) → ℝ
  | 0 => 1
  | i + 1 => vecMul (setBatchStationaryUnnorm c b lam mu alpha i)
      (setBatchLevelRateStep c b lam mu alpha i)
@[simp, grind =]
theorem setBatchStationaryUnnorm_zero (c b : ℕ) (lam mu alpha : ℝ) :
    setBatchStationaryUnnorm c b lam mu alpha 0 = 1 := by rfl
/-- Matrix-geometric recurrence $\tilde{\boldsymbol{\pi}}_{i+1} = \tilde{\boldsymbol{\pi}}_i
R^{(i+1)}$. -/
theorem setBatchStationaryUnnorm_succ (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    setBatchStationaryUnnorm c b lam mu alpha (i + 1) =
      vecMul (setBatchStationaryUnnorm c b lam mu alpha i)
        (setBatchLevelRateStep c b lam mu alpha i) := by rfl
/-- Multi-step recurrence $\tilde{\boldsymbol{\pi}}_{i+k} = \tilde{\boldsymbol{\pi}}_i
\prod_{s=1}^k R^{(i+s)}$. -/
theorem setBatchStationaryUnnorm_add (c b : ℕ) (lam mu alpha : ℝ) (i k : ℕ) :
    setBatchStationaryUnnorm c b lam mu alpha (i + k) =
      vecMul (setBatchStationaryUnnorm c b lam mu alpha i)
        (setBatchLevelRateProd c b lam mu alpha i k) := by
  induction k with
  | zero => simp [setBatchLevelRateProd_zero, Matrix.vecMul_one]
  | succ k ih =>
    change setBatchStationaryUnnorm c b lam mu alpha ((i + k) + 1) = _
    rw [setBatchStationaryUnnorm_succ, ih, setBatchLevelRateProd_succ, Matrix.vecMul_vecMul]

/-- Explicit normalization constant $Z = \sum_{i=0}^{cb-1} \tilde{\boldsymbol{\pi}}_i \mathbf{e} +
\tilde{\boldsymbol{\pi}}_{cb} (I - R)^{-1} \mathbf{e}$. -/
noncomputable def setBatchStationaryNormConst (c b : ℕ) (lam mu alpha : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (c * b),
    ∑ j : Fin (setBatchMaxActive c b i + 1), setBatchStationaryUnnorm c b lam mu alpha i j) +
  ∑ j : Fin (c + 1), ∑ u : Fin (setBatchMaxActive c b (c * b) + 1),
    setBatchStationaryUnnorm c b lam mu alpha (c * b) u *
      (1 - setBatchRateMatrix c b lam mu alpha)⁻¹ (toHomFin u) j
theorem setBatchStationaryNormConst_def (c b : ℕ) (lam mu alpha : ℝ) :
    setBatchStationaryNormConst c b lam mu alpha =
      (∑ i ∈ Finset.range (c * b),
        ∑ j : Fin (setBatchMaxActive c b i + 1), setBatchStationaryUnnorm c b lam mu alpha i j) +
      ∑ j : Fin (c + 1), ∑ u : Fin (setBatchMaxActive c b (c * b) + 1),
        setBatchStationaryUnnorm c b lam mu alpha (c * b) u *
          (1 - setBatchRateMatrix c b lam mu alpha)⁻¹
            ⟨u.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ u.2)
              (setBatchMaxActive_le_right c b (c * b)))⟩ j := by rfl

/-- Normalized global stationary distribution
$\boldsymbol{\pi}_i = Z^{-1} \tilde{\boldsymbol{\pi}}_i$ for `M/M/c/SET--BATCH`. -/
noncomputable def setBatchStationaryDist (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    Fin (setBatchMaxActive c b i + 1) → ℝ :=
  (setBatchStationaryNormConst c b lam mu alpha)⁻¹ • setBatchStationaryUnnorm c b lam mu alpha i
theorem setBatchStationaryDist_def (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    setBatchStationaryDist c b lam mu alpha i =
      (setBatchStationaryNormConst c b lam mu alpha)⁻¹ •
        setBatchStationaryUnnorm c b lam mu alpha i := by rfl
/-- Matrix-geometric recurrence $\boldsymbol{\pi}_{i+1} = \boldsymbol{\pi}_i R^{(i+1)}$. -/
theorem setBatchStationaryDist_succ (c b : ℕ) (lam mu alpha : ℝ) (i : ℕ) :
    setBatchStationaryDist c b lam mu alpha (i + 1) =
      vecMul (setBatchStationaryDist c b lam mu alpha i)
        (setBatchLevelRateStep c b lam mu alpha i) := by
  rw [setBatchStationaryDist_def, setBatchStationaryDist_def, setBatchStationaryUnnorm_succ,
    Matrix.smul_vecMul]

section StationaryProps
variable {c b : ℕ} {lam mu alpha : ℝ}
  (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
  (hstab : lam < (c : ℝ) * (b : ℝ) * mu)
include hc hb hlam hmu halpha hstab

/-- Every entry of $\tilde{\boldsymbol{\pi}}_i$ is strictly positive under the standing
hypotheses. -/
theorem setBatchStationaryUnnorm_pos (i : ℕ) (j : Fin (setBatchMaxActive c b i + 1)) :
    0 < setBatchStationaryUnnorm c b lam mu alpha i j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [setBatchStationaryUnnorm_succ, vecMul, dotProduct]
    let k0 : Fin (setBatchMaxActive c b i + 1) := ⟨0, Nat.zero_lt_succ _⟩
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (le_of_lt (ih k))
      (by rw [setBatchLevelRateStep_apply]
          exact setBatchLevelRateMatrix_nonneg hc hb hlam hmu halpha hstab (Nat.succ_pos i) _ j))
      ⟨k0, Finset.mem_univ k0, mul_pos (ih k0)
        (by rw [setBatchLevelRateStep_apply]
            exact setBatchLevelRateMatrix_pos_of_le hc hb hlam hmu halpha hstab
              (Nat.succ_pos i) (Nat.zero_le _))⟩
/-- Level-$0$ global balance for the unnormalized sequence:
$\tilde{\boldsymbol{\pi}}_0 Q_0^{(0)} + \tilde{\boldsymbol{\pi}}_b Q_{-b}^{(b)} = \mathbf{0}$.
-/
theorem setBatchStationaryUnnorm_balance_zero :
    vecMul (setBatchStationaryUnnorm c b lam mu alpha 0) (setBatchLevelQ0 c b lam mu alpha 0) +
      vecMul (setBatchStationaryUnnorm c b lam mu alpha (0 + b))
        (setBatchLevelQDownShift c b mu 0) = 0 := by
  rw [setBatchStationaryUnnorm_add c b lam mu alpha 0 b, Matrix.vecMul_vecMul,
    ← Matrix.vecMul_add, setBatchLevel0_boundaryEq hc hb hlam hmu halpha hstab, Matrix.vecMul_zero]
/-- Level-$(i + 1)$ global balance for the unnormalized sequence. -/
theorem setBatchStationaryUnnorm_balance_succ (i : ℕ) :
    vecMul (setBatchStationaryUnnorm c b lam mu alpha i) (setBatchLevelQ1 c b lam i) +
      vecMul (setBatchStationaryUnnorm c b lam mu alpha (i + 1))
        (setBatchLevelQ0 c b lam mu alpha (i + 1)) +
      vecMul (setBatchStationaryUnnorm c b lam mu alpha (i + 1 + b))
        (setBatchLevelQDownShift c b mu (i + 1)) = 0 := by
  have hRate := setBatchLevelRateMatrix_rateEq hc hb hlam hmu halpha hstab i
  rw [setBatchStationaryUnnorm_add c b lam mu alpha (i + 1) b,
    setBatchStationaryUnnorm_succ c b lam mu alpha i,
    Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    ← Matrix.vecMul_add, ← Matrix.vecMul_add, ← Matrix.mul_assoc, hRate, Matrix.vecMul_zero]
/-- The unnormalized level masses converge with exact sum `setBatchStationaryNormConst`. -/
theorem hasSum_setBatchStationaryUnnorm :
    HasSum
      (fun i : ℕ ↦
        ∑ j : Fin (setBatchMaxActive c b i + 1), setBatchStationaryUnnorm c b lam mu alpha i j)
      (setBatchStationaryNormConst c b lam mu alpha) := by
  have hPow := hasSum_setBatchRateMatrix_pow hc hb hlam hmu halpha hstab
  have hEntry : ∀ u v : Fin (c + 1),
      HasSum (fun k : ℕ ↦ ((setBatchRateMatrix c b lam mu alpha) ^ k) u v)
        ((1 - setBatchRateMatrix c b lam mu alpha)⁻¹ u v) :=
    fun u v ↦ Pi.hasSum.mp (Pi.hasSum.mp hPow u) v
  have hTail : HasSum
      (fun k : ℕ ↦ ∑ j : Fin (setBatchMaxActive c b (c * b + k) + 1),
        setBatchStationaryUnnorm c b lam mu alpha (c * b + k) j)
      (∑ j : Fin (c + 1), ∑ u : Fin (setBatchMaxActive c b (c * b) + 1),
        setBatchStationaryUnnorm c b lam mu alpha (c * b) u *
          (1 - setBatchRateMatrix c b lam mu alpha)⁻¹ (toHomFin u) j) := by
    have hEqTerm : ∀ k : ℕ,
        (∑ j : Fin (setBatchMaxActive c b (c * b + k) + 1),
          setBatchStationaryUnnorm c b lam mu alpha (c * b + k) j) =
        ∑ j : Fin (c + 1), ∑ u : Fin (setBatchMaxActive c b (c * b) + 1),
          setBatchStationaryUnnorm c b lam mu alpha (c * b) u *
            ((setBatchRateMatrix c b lam mu alpha) ^ k) (toHomFin u) j := fun k ↦ by
      rw [setBatchStationaryUnnorm_add]
      refine Fintype.sum_equiv (finCongr (by rw [setBatchMaxActive_eq_of_ge hb (by omega)]))
        _ _ fun j ↦ ?_
      rw [vecMul, dotProduct]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [setBatchLevelRateProd_of_ge lam mu alpha hb le_rfl k u j]; rfl
    simp_rw [hEqTerm]; exact hasSum_sum fun j _ ↦ hasSum_sum fun u _ ↦ (hEntry _ j).mul_left _
  rw [setBatchStationaryNormConst_def, ← hasSum_nat_add_iff' (c * b), add_sub_cancel_left]
  refine hTail.congr_fun fun k ↦ ?_
  have hcomm : c * b + k = k + c * b := Nat.add_comm (c * b) k
  generalize (c * b + k) = m at hcomm ⊢; subst hcomm; rfl
/-- The normalization constant $Z$ is strictly positive under the standing hypotheses. -/
theorem setBatchStationaryNormConst_pos :
    0 < setBatchStationaryNormConst c b lam mu alpha := by
  have hS := hasSum_setBatchStationaryUnnorm hc hb hlam hmu halpha hstab
  have h0 : 0 < ∑ j : Fin (setBatchMaxActive c b 0 + 1),
      setBatchStationaryUnnorm c b lam mu alpha 0 j :=
    Finset.sum_pos (fun j _ ↦ setBatchStationaryUnnorm_pos hc hb hlam hmu halpha hstab 0 j)
      ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
  exact lt_of_lt_of_le h0 <| hasSum_le (fun i ↦ by
    by_cases hi : i = 0
    · subst hi; exact le_rfl
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_nonneg fun j _ ↦
        le_of_lt (setBatchStationaryUnnorm_pos hc hb hlam hmu halpha hstab i j))
    (hasSum_ite_eq 0 (∑ j : Fin (setBatchMaxActive c b 0 + 1),
      setBatchStationaryUnnorm c b lam mu alpha 0 j)) hS
/-- Every entry $\pi_{j, i}$ of `setBatchStationaryDist` is strictly positive. -/
theorem setBatchStationaryDist_pos (i : ℕ) (j : Fin (setBatchMaxActive c b i + 1)) :
    0 < setBatchStationaryDist c b lam mu alpha i j := by
  rw [setBatchStationaryDist_def, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (setBatchStationaryNormConst_pos hc hb hlam hmu halpha hstab))
    (setBatchStationaryUnnorm_pos hc hb hlam hmu halpha hstab i j)
/-- Level-$0$ global balance
$\boldsymbol{\pi}_0 Q_0^{(0)} + \boldsymbol{\pi}_b Q_{-b}^{(b)} = 0$. -/
theorem setBatchStationaryDist_balance_zero :
    vecMul (setBatchStationaryDist c b lam mu alpha 0) (setBatchLevelQ0 c b lam mu alpha 0) +
      vecMul (setBatchStationaryDist c b lam mu alpha (0 + b))
        (setBatchLevelQDownShift c b mu 0) = 0 := by
  rw [setBatchStationaryDist_def, setBatchStationaryDist_def, Matrix.smul_vecMul,
    Matrix.smul_vecMul, ← smul_add,
    setBatchStationaryUnnorm_balance_zero hc hb hlam hmu halpha hstab, smul_zero]
/-- Level-$(i + 1)$ global balance $\boldsymbol{\pi}_i Q_1^{(i)} + \boldsymbol{\pi}_{i+1}
Q_0^{(i+1)} + \boldsymbol{\pi}_{i+1+b} Q_{-b}^{(i+1+b)} = 0$. -/
theorem setBatchStationaryDist_balance_succ (i : ℕ) :
    vecMul (setBatchStationaryDist c b lam mu alpha i) (setBatchLevelQ1 c b lam i) +
      vecMul (setBatchStationaryDist c b lam mu alpha (i + 1))
        (setBatchLevelQ0 c b lam mu alpha (i + 1)) +
      vecMul (setBatchStationaryDist c b lam mu alpha (i + 1 + b))
        (setBatchLevelQDownShift c b mu (i + 1)) = 0 := by
  rw [setBatchStationaryDist_def, setBatchStationaryDist_def, setBatchStationaryDist_def,
    Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, ← smul_add, ← smul_add,
    setBatchStationaryUnnorm_balance_succ hc hb hlam hmu halpha hstab i, smul_zero]
/-- Global normalization $\sum_{i=0}^\infty \boldsymbol{\pi}_i \mathbf{e} = 1$. -/
theorem hasSum_setBatchStationaryDist :
    HasSum
      (fun i : ℕ ↦
        ∑ j : Fin (setBatchMaxActive c b i + 1), setBatchStationaryDist c b lam mu alpha i j)
      1 := by
  have hS := (hasSum_setBatchStationaryUnnorm hc hb hlam hmu halpha hstab).mul_left
    (setBatchStationaryNormConst c b lam mu alpha)⁻¹
  have hZ : setBatchStationaryNormConst c b lam mu alpha ≠ 0 :=
    ne_of_gt (setBatchStationaryNormConst_pos hc hb hlam hmu halpha hstab)
  rw [inv_mul_cancel₀ hZ] at hS
  refine hS.congr_fun fun i ↦ ?_
  simp only [setBatchStationaryDist_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

end StationaryProps

end Papers.arxiv_2610_04881

