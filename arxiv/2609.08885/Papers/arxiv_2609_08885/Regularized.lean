module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "A $(\log n)^{1/4}$ Bound for
   the Komlós Problem", arXiv:2609.08885, https://arxiv.org/abs/2609.08885. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08885.Covariance
public import Papers.arxiv_2609_08885.Schedule

/-!
# Regularized Discrepancy, Moving Gradients, and Row Normalization Primitives

This module defines the two-valued sign carrier, alive coordinate size, cube position energy,
Bansal–Jiang regularized discrepancy, moving gradients, and multi-class row peeling and
normalization primitives for `arXiv:2609.08885`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08885.Sign`: two-valued sign carrier $\varepsilon \in \{+1, -1\}$.
* `Papers.arxiv_2609_08885.restrictVec`, `Papers.arxiv_2609_08885.aliveSize`,
  `Papers.arxiv_2609_08885.vecEnergy`: coordinate restriction $c \mathbf{1}_V$, alive squared
  mass $r_x(c)$, and cube position energy $\mathcal{E}_x(c)$.
* `Papers.arxiv_2609_08885.regDiscrepancy`, `Papers.arxiv_2609_08885.uncenteredRegDiscrepancy`,
  `Papers.arxiv_2609_08885.movingGrad`: centered and uncentered regularized discrepancies and
  moving gradient $e_c^\varepsilon(x)$, with exact quadratic step increment
  `regDiscrepancy_add_smul_sub` and buffered/hypercube gradient bounds
  `abs_movingGrad_le_of_buffer`, `abs_movingGrad_le_two_mul_abs`, `sum_sq_movingGrad_le_four_mul`.
* `Papers.arxiv_2609_08885.peelSet`, `Papers.arxiv_2609_08885.peelRemoved`,
  `Papers.arxiv_2609_08885.peelRetained`, `Papers.arxiv_2609_08885.NormOutcome`,
  `Papers.arxiv_2609_08885.NormResult`, `Papers.arxiv_2609_08885.normalizeFrom`: coordinate
  peeling and recursive multi-class row normalization.

## Source correspondence

Anchored to `arXiv:2609.08885`:

* `sections/restrictions.tex`: `restrictVec`,
  `aliveSize`, `vecEnergy`.
* `sections/restrictions.tex` and
  `sections/local-estimate.tex`: `Sign`, `regDiscrepancy`,
  `uncenteredRegDiscrepancy`, `movingGrad`, `regDiscrepancy_add_smul_sub`,
  `abs_movingGrad_le_of_buffer`, `abs_movingGrad_le_two_mul_abs`, `sum_sq_movingGrad_le_four_mul`.
* `sections/restrictions.tex`: `peelSet`, `peelRemoved`, `peelRetained`, `NormOutcome`,
  `NormResult`, `normalizeAux`, `normalizeFrom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08885

/-! ### Two-valued sign carrier -/

/-- Two-valued sign $\varepsilon \in \{+1, -1\}$ indexing the two signed records of each row
restriction. -/
inductive Sign : Type
  /-- Positive sign $+1$. -/
  | pos : Sign
  /-- Negative sign $-1$. -/
  | neg : Sign
  deriving DecidableEq

/-- Real value $\pm 1$ associated to a `Sign`. -/
def Sign.toReal : Sign → ℝ
  | .pos => 1
  | .neg => -1

@[simp, grind =]
lemma Sign.toReal_pos : Sign.pos.toReal = 1 := by rfl

@[simp, grind =]
lemma Sign.toReal_neg : Sign.neg.toReal = -1 := by rfl

/-- Every `Sign` maps to `1` or `-1` in `ℝ`. -/
theorem Sign.toReal_eq_one_or_neg_one (ε : Sign) : ε.toReal = 1 ∨ ε.toReal = -1 := by
  cases ε <;> simp

@[simp]
lemma Sign.abs_toReal (ε : Sign) : |ε.toReal| = 1 := by
  cases ε <;> norm_num

@[simp]
lemma Sign.sq_toReal (ε : Sign) : ε.toReal ^ 2 = 1 := by
  cases ε <;> norm_num

/-- Finite enumeration of `Sign = {.pos, .neg}`. -/
instance instFintypeSign : Fintype Sign where
  elems := {.pos, .neg}
  complete x := by cases x <;> simp

/-- Explicit finset enumeration of `Sign`. -/
theorem Sign.univ_eq : (Finset.univ : Finset Sign) = {.pos, .neg} := by rfl

@[simp]
lemma Sign.card_eq : Fintype.card Sign = 2 := by rfl

/-- Sum over `Sign` expands into the `.pos` and `.neg` summands. -/
theorem Sign.sum_univ {M : Type*} [AddCommMonoid M] (f : Sign → M) :
    ∑ ε : Sign, f ε = f .pos + f .neg := by
  change ∑ ε ∈ ({Sign.pos, Sign.neg} : Finset Sign), f ε = f .pos + f .neg
  rw [Finset.sum_pair (by decide)]

/-! ### Coordinate restriction, alive squared mass, and cube energy -/

/-- Coordinate restriction $c \mathbf{1}_V$ of a vector $c : J \to \mathbb{R}$ to
$V \subseteq J$. -/
noncomputable def restrictVec {J : Type*} (V : Finset J) (c : J → ℝ) (j : J) : ℝ := by
  classical exact if j ∈ V then c j else 0

lemma restrictVec_def {J : Type*} (V : Finset J) (c : J → ℝ) (j : J) [Decidable (j ∈ V)] :
    restrictVec V c j = if j ∈ V then c j else 0 := by
  dsimp only [restrictVec]
  split_ifs <;> rfl

@[simp, grind =]
lemma restrictVec_apply_mem {J : Type*} {V : Finset J} (c : J → ℝ) {j : J} (hj : j ∈ V) :
    restrictVec V c j = c j := by
  dsimp only [restrictVec]
  split_ifs
  rfl

@[simp, grind =]
lemma restrictVec_apply_notMem {J : Type*} {V : Finset J} (c : J → ℝ) {j : J} (hj : j ∉ V) :
    restrictVec V c j = 0 := by
  dsimp only [restrictVec]
  split_ifs
  rfl

/-- Every coordinate of `restrictVec V c` is either `0` or `c j`. -/
theorem restrictVec_eq_zero_or_self {J : Type*} (V : Finset J) (c : J → ℝ) (j : J) :
    restrictVec V c j = 0 ∨ restrictVec V c j = c j := by
  by_cases hj : j ∈ V
  · exact Or.inr (restrictVec_apply_mem c hj)
  · exact Or.inl (restrictVec_apply_notMem c hj)

/-- Coordinatewise absolute-value contraction under `restrictVec`. -/
theorem abs_restrictVec_le {J : Type*} (V : Finset J) (c : J → ℝ) (j : J) :
    |restrictVec V c j| ≤ |c j| := by
  by_cases hj : j ∈ V
  · rw [restrictVec_apply_mem c hj]
  · rw [restrictVec_apply_notMem c hj, abs_zero]
    exact abs_nonneg _

/-- Total squared Euclidean norm of `restrictVec V c` equals $\sum_{j \in V} c(j)^2$. -/
theorem sum_sq_restrictVec_eq {J : Type*} [Fintype J] (V : Finset J) (c : J → ℝ) :
    ∑ j : J, (restrictVec V c j) ^ 2 = ∑ j ∈ V, c j ^ 2 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ V)]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [restrictVec_apply_mem c hj]
  · intro j _ hj
    simp [restrictVec_apply_notMem c hj]

/-- Dot product against `restrictVec V c` sums over $V$. -/
theorem dotProduct_restrictVec_left {J : Type*} [Fintype J] (V : Finset J) (c v : J → ℝ) :
    restrictVec V c ⬝ᵥ v = ∑ j ∈ V, c j * v j := by
  classical
  change ∑ j : J, restrictVec V c j * v j = ∑ j ∈ V, c j * v j
  rw [← Finset.sum_subset (Finset.subset_univ V)]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [restrictVec_apply_mem c hj]
  · intro j _ hj
    simp [restrictVec_apply_notMem c hj]

/-- If $v$ vanishes outside $V$, then $\langle c \mathbf{1}_V, v \rangle = \langle c, v \rangle$. -/
theorem dotProduct_restrictVec_of_supp {J : Type*} [Fintype J] {V : Finset J} (c : J → ℝ)
    {v : J → ℝ} (hv : ∀ j ∉ V, v j = 0) :
    restrictVec V c ⬝ᵥ v = c ⬝ᵥ v := by
  classical
  rw [dotProduct_restrictVec_left]
  change ∑ j ∈ V, c j * v j = ∑ j : J, c j * v j
  refine Finset.sum_subset (Finset.subset_univ V) fun j _ hj ↦ ?_
  rw [hv j hj, mul_zero]

/-- Squared $\ell_2$ mass $r_x(c) = \sum_{j \in \mathrm{aliveSet}(\gamma, x)} c(j)^2$ on the
buffered alive coordinate set. -/
noncomputable def aliveSize {J : Type*} [Fintype J] (γ : ℝ) (x c : J → ℝ) : ℝ :=
  ∑ j ∈ aliveSet γ x, c j ^ 2

lemma aliveSize_def {J : Type*} [Fintype J] (γ : ℝ) (x c : J → ℝ) :
    aliveSize γ x c = ∑ j ∈ aliveSet γ x, c j ^ 2 := by rfl

/-- Alive squared mass is always nonnegative. -/
theorem aliveSize_nonneg {J : Type*} [Fintype J] (γ : ℝ) (x c : J → ℝ) :
    0 ≤ aliveSize γ x c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Alive squared mass is at most the full squared Euclidean norm $\sum_j c(j)^2$. -/
theorem aliveSize_le_sum_sq {J : Type*} [Fintype J] (γ : ℝ) (x c : J → ℝ) :
    aliveSize γ x c ≤ ∑ j : J, c j ^ 2 := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- For a vector supported on `aliveSet γ x`, its alive squared mass equals $\sum_j c(j)^2$. -/
theorem aliveSize_eq_sum_sq_of_supp {J : Type*} [Fintype J] {γ : ℝ} {x c : J → ℝ}
    (hc : ∀ j ∉ aliveSet γ x, c j = 0) :
    aliveSize γ x c = ∑ j : J, c j ^ 2 := by
  classical
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [hc j hj, sq, zero_mul]

/-- Squared Euclidean norm of `restrictVec (aliveSet γ x) c` equals `aliveSize γ x c`. -/
theorem sum_sq_restrictVec_aliveSet {J : Type*} [Fintype J] (γ : ℝ) (x c : J → ℝ) :
    ∑ j : J, (restrictVec (aliveSet γ x) c j) ^ 2 = aliveSize γ x c :=
  sum_sq_restrictVec_eq (aliveSet γ x) c

/-- Monotonicity of `aliveSize` when the alive set shrinks. -/
theorem aliveSize_mono_of_subset {J : Type*} [Fintype J] {γ : ℝ} {x y : J → ℝ}
    (hsub : aliveSet γ y ⊆ aliveSet γ x) (c : J → ℝ) :
    aliveSize γ y c ≤ aliveSize γ x c := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

/-- Cube position energy $\mathcal{E}_x(c) = \sum_{j \in J} c(j)^2 (1 - x(j)^2)$ of a vector $c$
at $x \in \mathbb{R}^J$. -/
def vecEnergy {J : Type*} [Fintype J] (x c : J → ℝ) : ℝ :=
  ∑ j : J, c j ^ 2 * (1 - x j ^ 2)

lemma vecEnergy_def {J : Type*} [Fintype J] (x c : J → ℝ) :
    vecEnergy x c = ∑ j : J, c j ^ 2 * (1 - x j ^ 2) := by rfl

/-- On $[-1, 1]^J$, `vecEnergy x c` is nonnegative. -/
theorem vecEnergy_nonneg_of_mem_cube {J : Type*} [Fintype J] {x : J → ℝ}
    (hx : x ∈ Set.Icc (-1 : J → ℝ) 1) (c : J → ℝ) :
    0 ≤ vecEnergy x c := by
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) ?_
  have hlo : -1 ≤ x j := (Set.mem_Icc.mp hx).1 j
  have hhi : x j ≤ 1 := (Set.mem_Icc.mp hx).2 j
  nlinarith

/-- For every $x \in \mathbb{R}^J$, $\mathcal{E}_x(c) \le \sum_j c(j)^2$. -/
theorem vecEnergy_le_sum_sq {J : Type*} [Fintype J] (x c : J → ℝ) :
    vecEnergy x c ≤ ∑ j : J, c j ^ 2 := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  nlinarith [sq_nonneg (c j), sq_nonneg (x j)]

/-- For $x, u \in [-1, 1]^J$, $|\mathcal{E}_x(c) - \mathcal{E}_u(c)| \le \sum_j c(j)^2$. -/
theorem abs_vecEnergy_sub_le_sum_sq {J : Type*} [Fintype J] {x u : J → ℝ}
    (hx : x ∈ Set.Icc (-1 : J → ℝ) 1) (hu : u ∈ Set.Icc (-1 : J → ℝ) 1) (c : J → ℝ) :
    |vecEnergy x c - vecEnergy u c| ≤ ∑ j : J, c j ^ 2 := by
  have hx0 := vecEnergy_nonneg_of_mem_cube hx c
  have hu0 := vecEnergy_nonneg_of_mem_cube hu c
  have hx1 := vecEnergy_le_sum_sq x c
  have hu1 := vecEnergy_le_sum_sq u c
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Regularized discrepancy, moving gradient, and exact increment -/

/-- Centered regularized discrepancy
$Z_c^\varepsilon(x) = \varepsilon \langle c, x - u \rangle + \beta (\mathcal{E}_x(c) -
\mathcal{E}_u(c))$ of a restriction $c$ born at $u$. -/
def regDiscrepancy {J : Type*} [Fintype J] (β : ℝ) (c u : J → ℝ) (ε : Sign) (x : J → ℝ) : ℝ :=
  ε.toReal * (c ⬝ᵥ (x - u)) + β * (vecEnergy x c - vecEnergy u c)

lemma regDiscrepancy_def {J : Type*} [Fintype J] (β : ℝ) (c u : J → ℝ) (ε : Sign) (x : J → ℝ) :
    regDiscrepancy β c u ε x =
      ε.toReal * (c ⬝ᵥ (x - u)) + β * (vecEnergy x c - vecEnergy u c) := by rfl

@[simp, grind =]
lemma regDiscrepancy_self {J : Type*} [Fintype J] (β : ℝ) (c u : J → ℝ) (ε : Sign) :
    regDiscrepancy β c u ε u = 0 := by
  simp [regDiscrepancy]

/-- Uncentered Bansal–Jiang regularized discrepancy
$Y_c^\varepsilon(x) = \varepsilon \langle c, x \rangle + \beta \mathcal{E}_x(c)$. -/
def uncenteredRegDiscrepancy {J : Type*} [Fintype J] (β : ℝ) (c : J → ℝ) (ε : Sign)
    (x : J → ℝ) : ℝ :=
  ε.toReal * (c ⬝ᵥ x) + β * vecEnergy x c

lemma uncenteredRegDiscrepancy_def {J : Type*} [Fintype J] (β : ℝ) (c : J → ℝ) (ε : Sign)
    (x : J → ℝ) :
    uncenteredRegDiscrepancy β c ε x = ε.toReal * (c ⬝ᵥ x) + β * vecEnergy x c := by rfl

/-- Centered regularized discrepancy equals $Y_c^\varepsilon(x) - Y_c^\varepsilon(u)$. -/
theorem regDiscrepancy_eq_uncentered_sub {J : Type*} [Fintype J] (β : ℝ) (c u : J → ℝ) (ε : Sign)
    (x : J → ℝ) :
    regDiscrepancy β c u ε x =
      uncenteredRegDiscrepancy β c ε x - uncenteredRegDiscrepancy β c ε u := by
  simp only [regDiscrepancy, uncenteredRegDiscrepancy, dotProduct_sub]
  ring

/-- Moving gradient $e_c^\varepsilon(x)(j) = \varepsilon c(j) - 2 \beta c(j)^2 x(j)$ of the
regularized discrepancy. -/
def movingGrad {J : Type*} (β : ℝ) (c : J → ℝ) (ε : Sign) (x : J → ℝ) (j : J) : ℝ :=
  ε.toReal * c j - 2 * β * c j ^ 2 * x j

lemma movingGrad_def {J : Type*} (β : ℝ) (c : J → ℝ) (ε : Sign) (x : J → ℝ) :
    movingGrad β c ε x = fun j ↦ ε.toReal * c j - 2 * β * c j ^ 2 * x j := by rfl

@[simp, grind =]
lemma movingGrad_apply {J : Type*} (β : ℝ) (c : J → ℝ) (ε : Sign) (x : J → ℝ) (j : J) :
    movingGrad β c ε x j = ε.toReal * c j - 2 * β * c j ^ 2 * x j := by rfl

/-- Exact quadratic step increment of regularized discrepancy along any direction $v$ and step $t$:
$Z_c^\varepsilon(x + t v) - Z_c^\varepsilon(x) = t \langle e_c^\varepsilon(x), v \rangle -
\beta t^2 \sum_j c(j)^2 v(j)^2$. -/
theorem regDiscrepancy_add_smul_sub {J : Type*} [Fintype J] (β : ℝ) (c u : J → ℝ) (ε : Sign)
    (x v : J → ℝ) (t : ℝ) :
    regDiscrepancy β c u ε (x + t • v) - regDiscrepancy β c u ε x =
      t * (movingGrad β c ε x ⬝ᵥ v) - β * t ^ 2 * ∑ j : J, c j ^ 2 * v j ^ 2 := by
  simp only [regDiscrepancy, vecEnergy, movingGrad, dotProduct, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  have hlin : ∑ j : J, c j * (x j + t * v j - u j) - ∑ j : J, c j * (x j - u j) =
      t * ∑ j : J, c j * v j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad : ∑ j : J, c j ^ 2 * (1 - (x j + t * v j) ^ 2) - ∑ j : J, c j ^ 2 * (1 - x j ^ 2) =
      -(2 * t * ∑ j : J, c j ^ 2 * x j * v j) - t ^ 2 * ∑ j : J, c j ^ 2 * v j ^ 2 := by
    calc ∑ j : J, c j ^ 2 * (1 - (x j + t * v j) ^ 2) - ∑ j : J, c j ^ 2 * (1 - x j ^ 2)
        = ∑ j : J, ((-2 * t) * (c j ^ 2 * x j * v j) - t ^ 2 * (c j ^ 2 * v j ^ 2)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (-2 * t) * ∑ j : J, c j ^ 2 * x j * v j - t ^ 2 * ∑ j : J, c j ^ 2 * v j ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = -(2 * t * ∑ j : J, c j ^ 2 * x j * v j) - t ^ 2 * ∑ j : J, c j ^ 2 * v j ^ 2 := by ring
  have hgrad : ∑ j : J, (ε.toReal * c j - 2 * β * c j ^ 2 * x j) * v j =
      ε.toReal * ∑ j : J, c j * v j - 2 * β * ∑ j : J, c j ^ 2 * x j * v j := by
    calc ∑ j : J, (ε.toReal * c j - 2 * β * c j ^ 2 * x j) * v j
        = ∑ j : J, (ε.toReal * (c j * v j) - 2 * β * (c j ^ 2 * x j * v j)) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ε.toReal * ∑ j : J, c j * v j - 2 * β * ∑ j : J, c j ^ 2 * x j * v j := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    (ε.toReal * ∑ j : J, c j * (x j + t * v j - u j) +
        β * (∑ j : J, c j ^ 2 * (1 - (x j + t * v j) ^ 2) - ∑ j : J, c j ^ 2 * (1 - u j ^ 2))) -
      (ε.toReal * ∑ j : J, c j * (x j - u j) +
        β * (∑ j : J, c j ^ 2 * (1 - x j ^ 2) - ∑ j : J, c j ^ 2 * (1 - u j ^ 2)))
      = ε.toReal * (∑ j : J, c j * (x j + t * v j - u j) - ∑ j : J, c j * (x j - u j)) +
          β * (∑ j : J, c j ^ 2 * (1 - (x j + t * v j) ^ 2) -
            ∑ j : J, c j ^ 2 * (1 - x j ^ 2)) := by ring
    _ = t * (∑ j : J, (ε.toReal * c j - 2 * β * c j ^ 2 * x j) * v j) -
          β * t ^ 2 * ∑ j : J, c j ^ 2 * v j ^ 2 := by
          rw [hlin, hquad, hgrad]
          ring

/-- Coordinatewise buffered gradient bound: when $0 \le \beta$, $2 \beta |c(j)| \le 1$, and
$|x(j)| \le 1 - \delta$ with $\delta \le 1$, one has $|e_c^\varepsilon(x)(j)| \le
(2 - \delta) |c(j)|$. -/
theorem abs_movingGrad_le_of_buffer {J : Type*} {β δ : ℝ} {c x : J → ℝ} (ε : Sign) {j : J}
    (hβ : 0 ≤ β) (hcap : 2 * β * |c j| ≤ 1) (hx : |x j| ≤ 1 - δ) (hδ1 : δ ≤ 1) :
    |movingGrad β c ε x j| ≤ (2 - δ) * |c j| := by
  have hx_nonneg : 0 ≤ 1 - δ := by linarith
  have hprod : 2 * β * |c j| * |x j| ≤ 1 - δ := by
    calc 2 * β * |c j| * |x j|
        ≤ 1 * (1 - δ) := mul_le_mul hcap hx (abs_nonneg _) zero_le_one
      _ = 1 - δ := one_mul _
  have hfactor : movingGrad β c ε x j = c j * (ε.toReal - 2 * β * c j * x j) := by
    rw [movingGrad_apply]; ring
  rw [hfactor, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have htri : |ε.toReal - 2 * β * c j * x j| ≤ |ε.toReal| + |2 * β * c j * x j| := abs_sub _ _
  have hterm : |2 * β * c j * x j| = 2 * β * |c j| * |x j| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hβ)]
  rw [Sign.abs_toReal, hterm] at htri
  linarith

/-- Pointwise hypercube gradient bound $|e_c^\varepsilon(x)(j)| \le 2 |c(j)|$ when $0 \le \beta$,
$2 \beta |c(j)| \le 1$, and $|x(j)| \le 1$. -/
theorem abs_movingGrad_le_two_mul_abs {J : Type*} {β : ℝ} {c x : J → ℝ} (ε : Sign) {j : J}
    (hβ : 0 ≤ β) (hcap : 2 * β * |c j| ≤ 1) (hx : |x j| ≤ 1) :
    |movingGrad β c ε x j| ≤ 2 * |c j| := by
  simpa using abs_movingGrad_le_of_buffer ε hβ hcap (δ := 0) (by simpa using hx) zero_le_one

/-- Squared Euclidean norm bound $\sum_j e_c^\varepsilon(x)(j)^2 \le 4 s$ on $[-1, 1]^J$ when
$0 \le \beta$, $\forall j, 2 \beta |c(j)| \le 1$, and $\sum_j c(j)^2 \le s$. -/
theorem sum_sq_movingGrad_le_four_mul {J : Type*} [Fintype J] {β s : ℝ} {c x : J → ℝ} (ε : Sign)
    (hβ : 0 ≤ β) (hcap : ∀ j : J, 2 * β * |c j| ≤ 1)
    (hx : x ∈ Set.Icc (-1 : J → ℝ) 1) (hcsq : ∑ j : J, c j ^ 2 ≤ s) :
    ∑ j : J, (movingGrad β c ε x j) ^ 2 ≤ 4 * s := by
  calc ∑ j : J, (movingGrad β c ε x j) ^ 2
      ≤ ∑ j : J, 4 * c j ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hxj : |x j| ≤ 1 := abs_le.mpr ⟨(Set.mem_Icc.mp hx).1 j, (Set.mem_Icc.mp hx).2 j⟩
        have habs := abs_movingGrad_le_two_mul_abs ε hβ (hcap j) hxj
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        calc (movingGrad β c ε x j) ^ 2 ≤ (2 * |c j|) ^ 2 := hsq
          _ = 4 * |c j| ^ 2 := by ring
          _ = 4 * c j ^ 2 := by rw [sq_abs]
    _ = 4 * ∑ j : J, c j ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * s := mul_le_mul_of_nonneg_left hcsq (by norm_num)

/-! ### Peeling and multi-class normalization -/

/-- Set of large-magnitude coordinates $T = \{j \in V : |v(j)| > s / B\}$ removed during peeling. -/
noncomputable def peelSet {J : Type*} (s B : ℝ) (V : Finset J) (v : J → ℝ) : Finset J := by
  classical exact V.filter (fun j ↦ s / B < |v j|)

lemma peelSet_def {J : Type*} (s B : ℝ) (V : Finset J) (v : J → ℝ)
    [DecidablePred (fun j ↦ s / B < |v j|)] :
    peelSet s B V v = V.filter (fun j ↦ s / B < |v j|) := by
  ext j; classical simp [peelSet]

@[simp, grind =]
lemma mem_peelSet_iff {J : Type*} {s B : ℝ} {V : Finset J} {v : J → ℝ} {j : J} :
    j ∈ peelSet s B V v ↔ j ∈ V ∧ s / B < |v j| := by
  classical simp [peelSet]

/-- `peelSet s B V v` is always a subset of $V$. -/
theorem peelSet_subset {J : Type*} (s B : ℝ) (V : Finset J) (v : J → ℝ) :
    peelSet s B V v ⊆ V := by
  intro j hj; exact (mem_peelSet_iff.mp hj).1

/-- Peeled vector $t = v \mathbf{1}_T$ containing coordinates above cutoff $s / B$. -/
noncomputable def peelRemoved {J : Type*} (s B : ℝ) (V : Finset J) (v : J → ℝ) : J → ℝ :=
  restrictVec (peelSet s B V v) v

lemma peelRemoved_def {J : Type*} (s B : ℝ) (V : Finset J) (v : J → ℝ) :
    peelRemoved s B V v = restrictVec (peelSet s B V v) v := by rfl

/-- Retained vector $c = v \mathbf{1}_{V \setminus T}$ with coordinate magnitudes at most
$s / B$. -/
noncomputable def peelRetained {J : Type*} (s B : ℝ) (V : Finset J) (v : J → ℝ) : J → ℝ := by
  classical exact restrictVec (V \ peelSet s B V v) v

@[simp]
lemma peelRetained_apply_mem {J : Type*} {s B : ℝ} {V : Finset J} {v : J → ℝ} {j : J}
    (hjV : j ∈ V) (hjT : ¬ s / B < |v j|) :
    peelRetained s B V v j = v j := by
  classical
  change restrictVec (V \ peelSet s B V v) v j = v j
  exact restrictVec_apply_mem v (Finset.mem_sdiff.mpr ⟨hjV, fun h ↦ hjT (mem_peelSet_iff.mp h).2⟩)

@[simp]
lemma peelRetained_apply_of_gt {J : Type*} {s B : ℝ} {V : Finset J} {v : J → ℝ} {j : J}
    (hjT : s / B < |v j|) :
    peelRetained s B V v j = 0 := by
  classical
  change restrictVec (V \ peelSet s B V v) v j = 0
  refine restrictVec_apply_notMem v fun h ↦ ?_
  obtain ⟨hjV, hnot⟩ := Finset.mem_sdiff.mp h
  exact hnot (mem_peelSet_iff.mpr ⟨hjV, hjT⟩)

@[simp]
lemma peelRetained_apply_notMem {J : Type*} {s B : ℝ} {V : Finset J} {v : J → ℝ} {j : J}
    (hjV : j ∉ V) :
    peelRetained s B V v j = 0 := by
  classical
  change restrictVec (V \ peelSet s B V v) v j = 0
  exact restrictVec_apply_notMem v fun h ↦ hjV (Finset.mem_sdiff.mp h).1

lemma peelRetained_def {J : Type*} (s B : ℝ) (V : Finset J) (v : J → ℝ) [DecidableEq J] :
    peelRetained s B V v = restrictVec (V \ peelSet s B V v) v := by
  ext j
  by_cases hjV : j ∈ V
  · by_cases hjT : s / B < |v j|
    · have hnot : j ∉ V \ peelSet s B V v := fun h ↦
        (Finset.mem_sdiff.mp h).2 (mem_peelSet_iff.mpr ⟨hjV, hjT⟩)
      rw [peelRetained_apply_of_gt hjT, restrictVec_apply_notMem v hnot]
    · have hmem : j ∈ V \ peelSet s B V v :=
        Finset.mem_sdiff.mpr ⟨hjV, fun h ↦ hjT (mem_peelSet_iff.mp h).2⟩
      rw [peelRetained_apply_mem hjV hjT, restrictVec_apply_mem v hmem]
  · have hnot : j ∉ V \ peelSet s B V v := fun h ↦ hjV (Finset.mem_sdiff.mp h).1
    rw [peelRetained_apply_notMem hjV, restrictVec_apply_notMem v hnot]

/-- Residual output of normalizing a vector across classes up to cutoff $K$. -/
inductive NormOutcome (J : Type*) : Type _
  /-- Active restriction $c$ born in size class $k$. -/
  | active (k : ℕ) (c : J → ℝ) : NormOutcome J
  /-- Terminal residual $r$ after passing class $K$. -/
  | terminal (r : J → ℝ) : NormOutcome J

/-- Residual vector extracted from a `NormOutcome`. -/
def NormOutcome.vec {J : Type*} : NormOutcome J → (J → ℝ)
  | .active _ c => c
  | .terminal r => r

@[simp, grind =]
lemma NormOutcome.vec_active {J : Type*} (k : ℕ) (c : J → ℝ) :
    (NormOutcome.active k c).vec = c := by rfl

@[simp, grind =]
lemma NormOutcome.vec_terminal {J : Type*} (r : J → ℝ) :
    (NormOutcome.terminal r).vec = r := by rfl

/-- Output of the finite row normalization procedure: peeled `(class, vector)` pairs, the active or
terminal residual, and the count of classes examined. -/
structure NormResult (J : Type*) where
  /-- Peeled `(classIdx, vec)` pairs produced in strictly increasing class order. -/
  peels : List (ℕ × (J → ℝ))
  /-- Final active class restriction or terminal residual. -/
  outcome : NormOutcome J
  /-- Number of classes examined before stopping. -/
  classesExamined : ℕ

/-- Structural recursion for normalizing $v$ on $V$ for `rem` remaining classes starting at $k$. -/
noncomputable def normalizeAux {J : Type*} [Fintype J] (B : ℕ → ℝ) (V : Finset J) :
    ℕ → ℕ → (J → ℝ) → NormResult J
  | 0, _, v => { peels := [], outcome := .terminal v, classesExamined := 0 }
  | rem + 1, k, v => by
      classical
      exact if ∑ j : J, v j ^ 2 ≤ classSize (k + 1) then
        let res := normalizeAux B V rem (k + 1) v
        { peels := res.peels, outcome := res.outcome, classesExamined := res.classesExamined + 1 }
      else
        let t := peelRemoved (classSize k) (B k) V v
        let c := peelRetained (classSize k) (B k) V v
        if classSize (k + 1) < ∑ j : J, c j ^ 2 then
          { peels := [(k, t)], outcome := .active k c, classesExamined := 1 }
        else
          let res := normalizeAux B V rem (k + 1) c
          { peels := (k, t) :: res.peels
            outcome := res.outcome
            classesExamined := res.classesExamined + 1 }

@[simp]
lemma normalizeAux_zero {J : Type*} [Fintype J] (B : ℕ → ℝ) (V : Finset J) (k : ℕ) (v : J → ℝ) :
    normalizeAux B V 0 k v =
      { peels := [], outcome := .terminal v, classesExamined := 0 } := by rfl

lemma normalizeAux_succ_of_le {J : Type*} [Fintype J] (B : ℕ → ℝ) (V : Finset J) (rem k : ℕ)
    {v : J → ℝ} (hle : ∑ j : J, v j ^ 2 ≤ classSize (k + 1)) :
    normalizeAux B V (rem + 1) k v =
      let res := normalizeAux B V rem (k + 1) v
      { peels := res.peels, outcome := res.outcome,
        classesExamined := res.classesExamined + 1 } := by
  dsimp only [normalizeAux]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]

lemma normalizeAux_succ_of_gt_active {J : Type*} [Fintype J] (B : ℕ → ℝ) (V : Finset J) (rem k : ℕ)
    {v : J → ℝ} (hgt : ¬ ∑ j : J, v j ^ 2 ≤ classSize (k + 1))
    (hc : classSize (k + 1) < ∑ j : J, (peelRetained (classSize k) (B k) V v j) ^ 2) :
    normalizeAux B V (rem + 1) k v =
      { peels := [(k, peelRemoved (classSize k) (B k) V v)]
        outcome := .active k (peelRetained (classSize k) (B k) V v)
        classesExamined := 1 } := by
  dsimp only [normalizeAux]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, ite_eq_left_iff.mpr fun h ↦ absurd hc h]

lemma normalizeAux_succ_of_gt_cont {J : Type*} [Fintype J] (B : ℕ → ℝ) (V : Finset J) (rem k : ℕ)
    {v : J → ℝ} (hgt : ¬ ∑ j : J, v j ^ 2 ≤ classSize (k + 1))
    (hc : ¬ classSize (k + 1) < ∑ j : J, (peelRetained (classSize k) (B k) V v j) ^ 2) :
    normalizeAux B V (rem + 1) k v =
      let res := normalizeAux B V rem (k + 1) (peelRetained (classSize k) (B k) V v)
      { peels := (k, peelRemoved (classSize k) (B k) V v) :: res.peels
        outcome := res.outcome
        classesExamined := res.classesExamined + 1 } := by
  dsimp only [normalizeAux]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, ite_eq_right_iff.mpr fun h ↦ absurd h hc]

/-- Normalize a residual $v$ supported on $V$ starting at class $p \in \{0, \dots, K + 1\}$ with
cutoff $K$ and positive class thresholds $B$. -/
noncomputable def normalizeFrom {J : Type*} [Fintype J] (K : ℕ) (B : ℕ → ℝ) (p : ℕ)
    (V : Finset J) (v : J → ℝ) : NormResult J :=
  normalizeAux B V (K + 1 - p) p v

lemma normalizeFrom_def {J : Type*} [Fintype J] (K : ℕ) (B : ℕ → ℝ) (p : ℕ)
    (V : Finset J) (v : J → ℝ) :
    normalizeFrom K B p V v = normalizeAux B V (K + 1 - p) p v := by rfl

end Papers.arxiv_2609_08885
