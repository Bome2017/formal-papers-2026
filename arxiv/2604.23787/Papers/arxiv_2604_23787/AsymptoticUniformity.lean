module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Hu, "A note on The asymptotic
   uniform distribution of subset sums", arXiv:2604.23787, https://arxiv.org/abs/2604.23787.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2604_23787.BinomialBounds
public import Papers.arxiv_2604_23787.ExplicitFormula

/-!
# Asymptotic Uniform Distribution of Subset Sums in Finite Abelian Groups

This file combines the Li-Wan explicit subset-sum formula (`ExplicitFormula.lean`) with the
binomial ratio and convex logarithmic error bounds (`BinomialBounds.lean`) to prove the main
asymptotic uniform distribution theorem of Yilong Hu (`arXiv:2604.23787`) in Lean with standard
axioms.

For any finite abelian group $G$ of order $n = |G|$ and subset size $k \in \mathbb{N}$, we define
the extremal subset-sum counts
$$
  \min_{b \in G} N(k, b) \quad \text{and} \quad \max_{b \in G} N(k, b),
$$
prove sharp pointwise and relative error bounds around the main term $\binom{n}{k} / n$, establish
strict positivity of $\max_{b \in G} N(k, b)$ for all $k \le n$ and of $\min_{b \in G} N(k, b)$
whenever $n \ge 257$ and $4 \le k \le \lfloor n / 2 \rfloor + 1$ (and symmetrically for
$4 \le k \le n - 4$), and deduce that
$$
  \lim_{n \to \infty} \frac{\min_{b \in G} N(k, b)}{\max_{b \in G} N(k, b)} = 1
$$
uniformly over all finite abelian groups $G$ of order $n$ and all subset sizes
$4 \le k \le \lfloor n / 2 \rfloor + 1$ (as well as $4 \le k \le n - 4$). Finally, we instantiate
the main theorems on concrete cyclic and non-cyclic families of finite abelian groups and prove
that asymptotic uniform distribution fails at $k = 2$ along elementary $2$-groups
$(\mathbb{Z}/2\mathbb{Z})^m$.

## Main declarations

* `Papers.arxiv_2604_23787.minSubsetSumCount` and
  `Papers.arxiv_2604_23787.maxSubsetSumCount`: the minimum and maximum $k$-subset sum counts
  $\min_{b \in G} N(k, b)$ and $\max_{b \in G} N(k, b)$ over $G$.
* `Papers.arxiv_2604_23787.minSubsetSumCount_equiv`,
  `Papers.arxiv_2604_23787.maxSubsetSumCount_equiv`,
  `Papers.arxiv_2604_23787.minSubsetSumCount_card_sub`, and
  `Papers.arxiv_2604_23787.maxSubsetSumCount_card_sub`: invariance under additive group
  isomorphisms and complementation symmetry $k \leftrightarrow |G| - k$.
* `Papers.arxiv_2604_23787.abs_subsetSumCount_sub_main_term_le_choose_half` and
  `Papers.arxiv_2604_23787.abs_subsetSumCount_sub_div_main_term_le_uniformRatioUpper`: pointwise
  and relative error bounds combining character-order orthogonality with reduced binomial bounds.
* `Papers.arxiv_2604_23787.uniformRatioUpper_lt_one_of_ge`,
  `Papers.arxiv_2604_23787.minSubsetSumCount_pos_of_card_ge`, and
  `Papers.arxiv_2604_23787.subsetSumCount_pos_of_card_ge`: quantitative threshold $n \ge 257$
  ensuring strict positivity of $N(k, b)$ for every target $b \in G$.
* `Papers.arxiv_2604_23787.uniform_sup_limit_min_div_max_subsetSumCount` and
  `Papers.arxiv_2604_23787.uniform_limit_min_div_max_subsetSumCount`: uniform $\varepsilon$-$N_0$
  formulations of the main asymptotic uniform distribution theorem over all finite abelian groups.
* `Papers.arxiv_2604_23787.tendsto_min_div_max_subsetSumCount_one_of_tendsto_card` and
  `Papers.arxiv_2604_23787.tendsto_min_div_max_subsetSumCount_one`: `Filter.Tendsto` formulations
  along general families $G_i$ with $|G_i| \to \infty$ and order-indexed sequences $|G_n| = n$,
  together with full-range symmetric corollaries over $4 \le k \le n - 4$.
* `Papers.arxiv_2604_23787.tendsto_cyclic_zmod_four`,
  `Papers.arxiv_2604_23787.tendsto_noncyclic_prod_half_add_one`, and
  `Papers.arxiv_2604_23787.not_tendsto_elementary_two_group_two`: concrete cyclic and non-cyclic
  group-family benchmarks and failure of asymptotic uniform distribution at $k = 2$ on
  $(\mathbb{Z}/2\mathbb{Z})^m$.

## Source correspondence

* Lines 141-145: statement of the main asymptotic uniform distribution theorem for
  $\min_{b \in G} N(k, b) / \max_{b \in G} N(k, b)$ over $4 \le k \le \lfloor n / 2 \rfloor + 1$
  (where the source writes $|N(k, b)|$ for the nonnegative count $N(k, b)$).
* Lines 153-162: deduction of the main theorem from the $r = 1$ main term $\binom{n}{k} / n$, the
  $r \ge 2$ error bound, and the asymptotic vanishing of $n k^2 \binom{n/2}{k/2} / \binom{n}{k}$.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2604_23787

/-! ### Section 1: Extremal subset-sum counts `minSubsetSumCount` and `maxSubsetSumCount` -/

/-- The minimum number $\min_{b \in G} N(k, b)$ of $k$-element subsets of a finite abelian group
$G$ summing to a prescribed target $b \in G$. -/
noncomputable def minSubsetSumCount (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (subsetSumCount G k)

/-- The maximum number $\max_{b \in G} N(k, b)$ of $k$-element subsets of a finite abelian group
$G$ summing to a prescribed target $b \in G$. -/
noncomputable def maxSubsetSumCount (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (subsetSumCount G k)

/-- Definitional characterization of `minSubsetSumCount` as the infimum of `subsetSumCount G k`
over `Finset.univ`. -/
lemma minSubsetSumCount_def (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    minSubsetSumCount G k = Finset.univ.inf' Finset.univ_nonempty (subsetSumCount G k) := by
  rfl

/-- Definitional characterization of `maxSubsetSumCount` as the supremum of `subsetSumCount G k`
over `Finset.univ`. -/
lemma maxSubsetSumCount_def (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    maxSubsetSumCount G k = Finset.univ.sup' Finset.univ_nonempty (subsetSumCount G k) := by
  rfl

/-- For every target $b \in G$, `minSubsetSumCount G k` is at most `subsetSumCount G k b`. -/
lemma minSubsetSumCount_le (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) (b : G) :
    minSubsetSumCount G k ≤ subsetSumCount G k b := by
  rw [minSubsetSumCount_def]
  exact Finset.inf'_le (subsetSumCount G k) (Finset.mem_univ b)

/-- For every target $b \in G$, `subsetSumCount G k b` is at most `maxSubsetSumCount G k`. -/
lemma le_maxSubsetSumCount (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) (b : G) :
    subsetSumCount G k b ≤ maxSubsetSumCount G k := by
  rw [maxSubsetSumCount_def]
  exact Finset.le_sup' (subsetSumCount G k) (Finset.mem_univ b)

/-- Lower-bound universal property of `minSubsetSumCount`. -/
lemma le_minSubsetSumCount_iff {G : Type*} [AddCommGroup G] [Fintype G] {k m : ℕ} :
    m ≤ minSubsetSumCount G k ↔ ∀ b : G, m ≤ subsetSumCount G k b := by
  rw [minSubsetSumCount_def, Finset.le_inf'_iff]
  simp

/-- Upper-bound universal property of `maxSubsetSumCount`. -/
lemma maxSubsetSumCount_le_iff {G : Type*} [AddCommGroup G] [Fintype G] {k m : ℕ} :
    maxSubsetSumCount G k ≤ m ↔ ∀ b : G, subsetSumCount G k b ≤ m := by
  rw [maxSubsetSumCount_def, Finset.sup'_le_iff]
  simp

/-- There exists an element $b \in G$ attaining the minimum subset-sum count
`minSubsetSumCount G k`. -/
lemma exists_subsetSumCount_eq_min (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    ∃ b : G, subsetSumCount G k b = minSubsetSumCount G k := by
  rw [minSubsetSumCount_def]
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (subsetSumCount G k)
  exact ⟨b, hb.symm⟩

/-- There exists an element $b \in G$ attaining the maximum subset-sum count
`maxSubsetSumCount G k`. -/
lemma exists_subsetSumCount_eq_max (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    ∃ b : G, subsetSumCount G k b = maxSubsetSumCount G k := by
  rw [maxSubsetSumCount_def]
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (subsetSumCount G k)
  exact ⟨b, hb.symm⟩

/-- The minimum subset-sum count never exceeds the maximum subset-sum count. -/
lemma minSubsetSumCount_le_maxSubsetSumCount (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    minSubsetSumCount G k ≤ maxSubsetSumCount G k :=
  (minSubsetSumCount_le G k 0).trans (le_maxSubsetSumCount G k 0)

/-- When $k > |G|$, the minimum subset-sum count vanishes. -/
@[simp, grind =]
lemma minSubsetSumCount_of_gt_card {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk : Fintype.card G < k) :
    minSubsetSumCount G k = 0 := by
  apply Nat.eq_zero_of_le_zero
  calc
    minSubsetSumCount G k ≤ subsetSumCount G k 0 := minSubsetSumCount_le G k 0
    _ = 0 := subsetSumCount_of_gt_card hk 0

/-- When $k > |G|$, the maximum subset-sum count vanishes. -/
@[simp, grind =]
lemma maxSubsetSumCount_of_gt_card {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk : Fintype.card G < k) :
    maxSubsetSumCount G k = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxSubsetSumCount_le_iff]
  intro b
  rw [subsetSumCount_of_gt_card hk b]

/-- At $k = 0$, the maximum subset-sum count over any finite abelian group $G$ equals $1$. -/
@[simp, grind =]
lemma maxSubsetSumCount_zero (G : Type*) [AddCommGroup G] [Fintype G] :
    maxSubsetSumCount G 0 = 1 := by
  classical
  apply le_antisymm
  · rw [maxSubsetSumCount_le_iff]
    intro b
    rw [subsetSumCount_zero]
    split_ifs <;> omega
  · calc
      1 = subsetSumCount G 0 0 := (subsetSumCount_zero_zero G).symm
      _ ≤ maxSubsetSumCount G 0 := le_maxSubsetSumCount G 0 0

/-- In any nontrivial finite abelian group $G$, $\min_{b \in G} N(0, b) = 0$. -/
@[simp, grind =]
lemma minSubsetSumCount_zero_of_nontrivial (G : Type*) [AddCommGroup G] [Fintype G]
    [Nontrivial G] :
    minSubsetSumCount G 0 = 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_ne (0 : G)
  apply Nat.eq_zero_of_le_zero
  calc
    minSubsetSumCount G 0 ≤ subsetSumCount G 0 b := minSubsetSumCount_le G 0 b
    _ = 0 := by simp [subsetSumCount_zero, hb]

/-- Natural-number average lower bound: $|G| \cdot \min_{b \in G} N(k, b) \le \binom{|G|}{k}$. -/
theorem card_mul_minSubsetSumCount_le_choose (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Fintype.card G * minSubsetSumCount G k ≤ (Fintype.card G).choose k := by
  calc
    Fintype.card G * minSubsetSumCount G k
        = ∑ _b : G, minSubsetSumCount G k := by simp
    _ ≤ ∑ b : G, subsetSumCount G k b := Finset.sum_le_sum fun b _ ↦ minSubsetSumCount_le G k b
    _ = (Fintype.card G).choose k := sum_subsetSumCount_eq_choose G k

/-- Natural-number average upper bound: $\binom{|G|}{k} \le |G| \cdot \max_{b \in G} N(k, b)$. -/
theorem choose_le_card_mul_maxSubsetSumCount (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    (Fintype.card G).choose k ≤ Fintype.card G * maxSubsetSumCount G k := by
  calc
    (Fintype.card G).choose k
        = ∑ b : G, subsetSumCount G k b := (sum_subsetSumCount_eq_choose G k).symm
    _ ≤ ∑ _b : G, maxSubsetSumCount G k := Finset.sum_le_sum fun b _ ↦ le_maxSubsetSumCount G k b
    _ = Fintype.card G * maxSubsetSumCount G k := by simp

/-- Real average lower bound: $\min_{b \in G} N(k, b) \le \binom{|G|}{k} / |G|$. -/
theorem minSubsetSumCount_le_choose_div_card (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    (minSubsetSumCount G k : ℝ) ≤
      ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hn_pos, mul_comm]
  exact_mod_cast card_mul_minSubsetSumCount_le_choose G k

/-- Real average upper bound: $\binom{|G|}{k} / |G| \le \max_{b \in G} N(k, b)$. -/
theorem choose_div_card_le_maxSubsetSumCount (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ) ≤
      (maxSubsetSumCount G k : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hn_pos, mul_comm]
  exact_mod_cast choose_le_card_mul_maxSubsetSumCount G k

/-- For every subset size $k \le |G|$, there is at least one $k$-subset of $G$, so
$\max_{b \in G} N(k, b) > 0$. This ensures the denominator in
$\min_{b \in G} N(k, b) / \max_{b \in G} N(k, b)$ never vanishes for $k \le |G|$. -/
theorem maxSubsetSumCount_pos_of_le_card (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk : k ≤ Fintype.card G) :
    0 < maxSubsetSumCount G k := by
  have hpos : 0 < (Fintype.card G).choose k := Nat.choose_pos hk
  have hmul : 0 < Fintype.card G * maxSubsetSumCount G k :=
    lt_of_lt_of_le hpos (choose_le_card_mul_maxSubsetSumCount G k)
  exact Nat.pos_of_mul_pos_left hmul

/-- `minSubsetSumCount` is invariant under additive group isomorphisms. -/
theorem minSubsetSumCount_equiv {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) (k : ℕ) :
    minSubsetSumCount G k = minSubsetSumCount H k := by
  apply le_antisymm
  · rw [le_minSubsetSumCount_iff]
    intro y
    calc
      minSubsetSumCount G k ≤ subsetSumCount G k (e.symm y) :=
        minSubsetSumCount_le G k (e.symm y)
      _ = subsetSumCount H k (e (e.symm y)) := (subsetSumCount_equiv e k (e.symm y)).symm
      _ = subsetSumCount H k y := by rw [e.apply_symm_apply]
  · rw [le_minSubsetSumCount_iff]
    intro x
    calc
      minSubsetSumCount H k ≤ subsetSumCount H k (e x) := minSubsetSumCount_le H k (e x)
      _ = subsetSumCount G k x := subsetSumCount_equiv e k x

/-- `maxSubsetSumCount` is invariant under additive group isomorphisms. -/
theorem maxSubsetSumCount_equiv {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) (k : ℕ) :
    maxSubsetSumCount G k = maxSubsetSumCount H k := by
  apply le_antisymm
  · rw [maxSubsetSumCount_le_iff]
    intro x
    calc
      subsetSumCount G k x = subsetSumCount H k (e x) := (subsetSumCount_equiv e k x).symm
      _ ≤ maxSubsetSumCount H k := le_maxSubsetSumCount H k (e x)
  · rw [maxSubsetSumCount_le_iff]
    intro y
    calc
      subsetSumCount H k y = subsetSumCount H k (e (e.symm y)) := by rw [e.apply_symm_apply]
      _ = subsetSumCount G k (e.symm y) := subsetSumCount_equiv e k (e.symm y)
      _ ≤ maxSubsetSumCount G k := le_maxSubsetSumCount G k (e.symm y)

/-- Complementation symmetry of `minSubsetSumCount`: for $k \le |G|$,
$\min_{b \in G} N(|G| - k, b) = \min_{b \in G} N(k, b)$. -/
theorem minSubsetSumCount_card_sub (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk : k ≤ Fintype.card G) :
    minSubsetSumCount G (Fintype.card G - k) = minSubsetSumCount G k := by
  apply le_antisymm
  · rw [le_minSubsetSumCount_iff]
    intro b
    calc
      minSubsetSumCount G (Fintype.card G - k)
          ≤ subsetSumCount G (Fintype.card G - k) ((∑ x : G, x) - b) :=
            minSubsetSumCount_le G (Fintype.card G - k) ((∑ x : G, x) - b)
      _ = subsetSumCount G k b := subsetSumCount_card_sub G hk b
  · rw [le_minSubsetSumCount_iff]
    intro b
    have hinv : (∑ x : G, x) - ((∑ x : G, x) - b) = b := sub_sub_cancel _ _
    calc
      minSubsetSumCount G k ≤ subsetSumCount G k ((∑ x : G, x) - b) :=
        minSubsetSumCount_le G k ((∑ x : G, x) - b)
      _ = subsetSumCount G (Fintype.card G - k) ((∑ x : G, x) - ((∑ x : G, x) - b)) :=
        (subsetSumCount_card_sub G hk ((∑ x : G, x) - b)).symm
      _ = subsetSumCount G (Fintype.card G - k) b := by rw [hinv]

/-- Complementation symmetry of `maxSubsetSumCount`: for $k \le |G|$,
$\max_{b \in G} N(|G| - k, b) = \max_{b \in G} N(k, b)$. -/
theorem maxSubsetSumCount_card_sub (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk : k ≤ Fintype.card G) :
    maxSubsetSumCount G (Fintype.card G - k) = maxSubsetSumCount G k := by
  apply le_antisymm
  · rw [maxSubsetSumCount_le_iff]
    intro b
    have hinv : (∑ x : G, x) - ((∑ x : G, x) - b) = b := sub_sub_cancel _ _
    calc
      subsetSumCount G (Fintype.card G - k) b
          = subsetSumCount G (Fintype.card G - k) ((∑ x : G, x) - ((∑ x : G, x) - b)) := by
            rw [hinv]
      _ = subsetSumCount G k ((∑ x : G, x) - b) :=
            subsetSumCount_card_sub G hk ((∑ x : G, x) - b)
      _ ≤ maxSubsetSumCount G k := le_maxSubsetSumCount G k ((∑ x : G, x) - b)
  · rw [maxSubsetSumCount_le_iff]
    intro b
    calc
      subsetSumCount G k b
          = subsetSumCount G (Fintype.card G - k) ((∑ x : G, x) - b) :=
            (subsetSumCount_card_sub G hk b).symm
      _ ≤ maxSubsetSumCount G (Fintype.card G - k) :=
            le_maxSubsetSumCount G (Fintype.card G - k) ((∑ x : G, x) - b)

/-! ### Section 2: Pointwise, relative, and extremal error bounds -/

/-- Sharp character-partition error bound: for every finite abelian group $G$, subset size
$k \le |G|$, and target $b \in G$,
$$
  \left|N(k, b) - \frac{\binom{|G|}{k}}{|G|}\right|
    \le \frac{|G| - 1}{|G|} \binom{\lfloor |G|/2 \rfloor}{\lfloor k/2 \rfloor}.
$$ -/
theorem abs_subsetSumCount_sub_main_term_le_sub_one_div_card_mul_choose_half
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ} (hk : k ≤ Fintype.card G) (b : G) :
    |(subsetSumCount G k b : ℝ) -
        ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)| ≤
      (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) *
        (((Fintype.card G / 2).choose (k / 2) : ℕ) : ℝ) := by
  set n := Fintype.card G
  set D := (Nat.gcd n k).divisors.erase 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [subsetSumCount_sub_main_term G k b, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
  have hterm :
      ∀ r ∈ D,
        |(-1 : ℝ) ^ (k + k / r) * (((n / r).choose (k / r) : ℕ) : ℝ) *
            (subsetSumPhi G r b : ℝ)| ≤
          (((n / 2).choose (k / 2) : ℕ) : ℝ) * |(subsetSumPhi G r b : ℝ)| := by
    intro r hr
    have hr_div : r ∈ (Nat.gcd n k).divisors := Finset.mem_of_mem_erase hr
    have hr_ne1 : r ≠ 1 := Finset.ne_of_mem_erase hr
    have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr_div
    have hr2 : 2 ≤ r := by omega
    have hrg : r ∣ Nat.gcd n k := Nat.dvd_of_mem_divisors hr_div
    have hrn : r ∣ n := dvd_trans hrg (Nat.gcd_dvd_left n k)
    have hrk : r ∣ k := dvd_trans hrg (Nat.gcd_dvd_right n k)
    have hchoose :
        (((n / r).choose (k / r) : ℕ) : ℝ) ≤ (((n / 2).choose (k / 2) : ℕ) : ℝ) := by
      exact_mod_cast choose_div_le_choose_half hk hr2 hrn hrk
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right hchoose (abs_nonneg _)
  have hphi_sum : (∑ r ∈ D, |(subsetSumPhi G r b : ℝ)|) ≤ (n : ℝ) - 1 := by
    have hZ := sum_erase_one_abs_subsetSumPhi_le G k b
    have hR : (((∑ r ∈ D, |subsetSumPhi G r b|) : ℤ) : ℝ) ≤ (((n : ℤ) - 1 : ℤ) : ℝ) :=
      Int.cast_le.mpr hZ
    simpa only [Int.cast_sum, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hR
  calc
    (1 / (n : ℝ)) *
        |∑ r ∈ D, (-1 : ℝ) ^ (k + k / r) * (((n / r).choose (k / r) : ℕ) : ℝ) *
          (subsetSumPhi G r b : ℝ)|
        ≤ (1 / (n : ℝ)) *
            ∑ r ∈ D, |(-1 : ℝ) ^ (k + k / r) * (((n / r).choose (k / r) : ℕ) : ℝ) *
              (subsetSumPhi G r b : ℝ)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (n : ℝ)) * ∑ r ∈ D, (((n / 2).choose (k / 2) : ℕ) : ℝ) *
          |(subsetSumPhi G r b : ℝ)| := by
          gcongr with r hr
          exact hterm r hr
    _ = (1 / (n : ℝ)) * ((((n / 2).choose (k / 2) : ℕ) : ℝ) *
          ∑ r ∈ D, |(subsetSumPhi G r b : ℝ)|) := by
          rw [← Finset.mul_sum]
    _ ≤ (1 / (n : ℝ)) * ((((n / 2).choose (k / 2) : ℕ) : ℝ) * ((n : ℝ) - 1)) := by
          gcongr
    _ = (((n : ℝ) - 1) / (n : ℝ)) * (((n / 2).choose (k / 2) : ℕ) : ℝ) := by
          ring

/-- Pointwise error bound for all $k \le |G|$:
$|N(k, b) - \binom{|G|}{k} / |G|| \le \binom{\lfloor |G|/2 \rfloor}{\lfloor k/2 \rfloor}$. -/
theorem abs_subsetSumCount_sub_main_term_le_choose_half
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ} (hk : k ≤ Fintype.card G) (b : G) :
    |(subsetSumCount G k b : ℝ) -
        ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)| ≤
      (((Fintype.card G / 2).choose (k / 2) : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfrac : ((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    linarith
  calc
    |(subsetSumCount G k b : ℝ) -
        ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)|
        ≤ (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) *
            (((Fintype.card G / 2).choose (k / 2) : ℕ) : ℝ) :=
          abs_subsetSumCount_sub_main_term_le_sub_one_div_card_mul_choose_half G hk b
    _ ≤ 1 * (((Fintype.card G / 2).choose (k / 2) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
    _ = (((Fintype.card G / 2).choose (k / 2) : ℕ) : ℝ) := one_mul _

/-- Weakened pointwise error bound with linear factor $k$ for $1 \le k \le |G|$:
$|N(k, b) - \binom{|G|}{k} / |G|| \le k \binom{\lfloor |G|/2 \rfloor}{\lfloor k/2 \rfloor}$. -/
theorem abs_subsetSumCount_sub_main_term_le_mul_choose_half
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card G)
    (b : G) :
    |(subsetSumCount G k b : ℝ) -
        ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)| ≤
      (k : ℝ) * (((Fintype.card G / 2).choose (k / 2) : ℕ) : ℝ) := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  calc
    |(subsetSumCount G k b : ℝ) -
        ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)|
        ≤ 1 * (((Fintype.card G / 2).choose (k / 2) : ℕ) : ℝ) := by
          rw [one_mul]
          exact abs_subsetSumCount_sub_main_term_le_choose_half G hk b
    _ ≤ (k : ℝ) * (((Fintype.card G / 2).choose (k / 2) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hk1R (Nat.cast_nonneg _)

/-- Weakened pointwise error bound with factor $k^2$ for $1 \le k \le |G|$:
$|N(k, b) - \binom{|G|}{k} / |G|| \le k^2 \binom{\lfloor |G|/2 \rfloor}{\lfloor k/2 \rfloor}$. -/
theorem abs_subsetSumCount_sub_main_term_le_sq_mul_choose_half
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card G)
    (b : G) :
    |(subsetSumCount G k b : ℝ) -
        ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)| ≤
      (k : ℝ) ^ 2 * (((Fintype.card G / 2).choose (k / 2) : ℕ) : ℝ) := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hsq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  exact (abs_subsetSumCount_sub_main_term_le_mul_choose_half G hk1 hk b).trans
    (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))

/-- Uniform relative error bound over $4 \le k \le \lfloor |G|/2 \rfloor + 1$:
$$
  \frac{|N(k, b) - \binom{|G|}{k} / |G||}{\binom{|G|}{k} / |G|}
    \le \mathrm{uniformRatioUpper}(|G|).
$$ -/
theorem abs_subsetSumCount_sub_div_main_term_le_uniformRatioUpper
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G / 2 + 1) (b : G) :
    |(subsetSumCount G k b : ℝ) -
        ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)| /
      (((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)) ≤
      uniformRatioUpper (Fintype.card G) := by
  set n := Fintype.card G
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : (0 : ℝ) < ((n.choose k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hmain_pos : (0 : ℝ) < ((n.choose k : ℕ) : ℝ) / (n : ℝ) := div_pos hc_pos hn_pos
  calc
    |(subsetSumCount G k b : ℝ) - ((n.choose k : ℕ) : ℝ) / (n : ℝ)| /
        (((n.choose k : ℕ) : ℝ) / (n : ℝ))
        ≤ ((k : ℝ) ^ 2 * (((n / 2).choose (k / 2) : ℕ) : ℝ)) /
            (((n.choose k : ℕ) : ℝ) / (n : ℝ)) := by
          exact div_le_div_of_nonneg_right
            (abs_subsetSumCount_sub_main_term_le_sq_mul_choose_half G hk1 hkn b) hmain_pos.le
    _ = ((n : ℝ) * (k : ℝ) ^ 2 * (((n / 2).choose (k / 2) : ℕ) : ℝ)) /
          ((n.choose k : ℕ) : ℝ) := by
          field_simp [hn_pos.ne', hc_pos.ne']
    _ ≤ uniformRatioUpper n := mul_sq_choose_half_div_choose_le_uniformRatioUpper hk_lo hk_hi

/-- Multiplicative pointwise error bound over $4 \le k \le \lfloor |G|/2 \rfloor + 1$:
$|N(k, b) - \binom{|G|}{k} / |G|| \le (\binom{|G|}{k} / |G|) \cdot \mathrm{uniformRatioUpper}(|G|)$.
-/
theorem abs_subsetSumCount_sub_main_term_le_main_term_mul_uniformRatioUpper
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G / 2 + 1) (b : G) :
    |(subsetSumCount G k b : ℝ) -
        ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)| ≤
      (((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)) *
        uniformRatioUpper (Fintype.card G) := by
  have hkn : k ≤ Fintype.card G := by omega
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : (0 : ℝ) < (((Fintype.card G).choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hmain_pos : (0 : ℝ) < ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ) :=
    div_pos hc_pos hn_pos
  exact (div_le_iff₀' hmain_pos).mp
    (abs_subsetSumCount_sub_div_main_term_le_uniformRatioUpper G hk_lo hk_hi b)

/-- Lower envelope bound on `minSubsetSumCount` for $4 \le k \le \lfloor |G|/2 \rfloor + 1$:
$(\binom{|G|}{k} / |G|) (1 - \mathrm{uniformRatioUpper}(|G|)) \le \min_{b \in G} N(k, b)$. -/
theorem main_term_mul_one_sub_uniformRatioUpper_le_minSubsetSumCount
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G / 2 + 1) :
    (((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)) *
        (1 - uniformRatioUpper (Fintype.card G)) ≤
      (minSubsetSumCount G k : ℝ) := by
  obtain ⟨b, hb⟩ := exists_subsetSumCount_eq_min G k
  rw [← hb]
  have habs := abs_subsetSumCount_sub_main_term_le_main_term_mul_uniformRatioUpper G hk_lo hk_hi b
  have hlow := (abs_sub_le_iff.mp habs).2
  linarith

/-- Upper envelope bound on `maxSubsetSumCount` for $4 \le k \le \lfloor |G|/2 \rfloor + 1$:
$\max_{b \in G} N(k, b) \le (\binom{|G|}{k} / |G|) (1 + \mathrm{uniformRatioUpper}(|G|))$. -/
theorem maxSubsetSumCount_le_main_term_mul_one_add_uniformRatioUpper
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G / 2 + 1) :
    (maxSubsetSumCount G k : ℝ) ≤
      (((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)) *
        (1 + uniformRatioUpper (Fintype.card G)) := by
  obtain ⟨b, hb⟩ := exists_subsetSumCount_eq_max G k
  rw [← hb]
  have habs := abs_subsetSumCount_sub_main_term_le_main_term_mul_uniformRatioUpper G hk_lo hk_hi b
  have hhigh := (abs_sub_le_iff.mp habs).1
  linarith

/-! ### Section 3: Strict positivity and quantitative surjectivity threshold ($|G| \ge 257$) -/

/-- Whenever `uniformRatioUpper |G| < 1` and $4 \le k \le \lfloor |G|/2 \rfloor + 1$, the minimum
subset-sum count is strictly positive: every element of $G$ is a sum of a $k$-element subset. -/
theorem minSubsetSumCount_pos_of_uniformRatioUpper_lt_one
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G / 2 + 1)
    (hu : uniformRatioUpper (Fintype.card G) < 1) :
    0 < minSubsetSumCount G k := by
  have hkn : k ≤ Fintype.card G := by omega
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : (0 : ℝ) < (((Fintype.card G).choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hmain_pos : (0 : ℝ) < ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ) :=
    div_pos hc_pos hn_pos
  have hpos_rhs :
      0 < (((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)) *
        (1 - uniformRatioUpper (Fintype.card G)) :=
    mul_pos hmain_pos (sub_pos.mpr hu)
  have hle := main_term_mul_one_sub_uniformRatioUpper_le_minSubsetSumCount G hk_lo hk_hi
  exact Nat.cast_pos.mp (lt_of_lt_of_le hpos_rhs hle)

/-- Quantitative geometric decay helper: for every integer $m \ge 64$,
$(4m + 5)^3 (2 / 3)^m < 1$. -/
private lemma poly_mul_two_thirds_pow_lt_one {m : ℕ} (hm : 64 ≤ m) :
    (4 * (m : ℝ) + 5) ^ 3 * (2 / 3 : ℝ) ^ m < 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero =>
    push_cast
    norm_num
  | succ d ih =>
    set x : ℝ := 4 * ((64 + d : ℕ) : ℝ) + 5
    have hx : 261 ≤ x := by
      dsimp [x]
      have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      push_cast
      linarith
    have hstep_poly : (x + 4) ^ 3 * (2 / 3 : ℝ) ≤ x ^ 3 := by
      set y : ℝ := x - 261
      have hy : 0 ≤ y := sub_nonneg.mpr hx
      have hxy : x = y + 261 := by dsimp [y]; ring
      rw [hxy]
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      have hy3 : 0 ≤ y * y ^ 2 := mul_nonneg hy hy2
      nlinarith
    have hx_next : 4 * ((64 + (d + 1) : ℕ) : ℝ) + 5 = x + 4 := by
      dsimp [x]
      push_cast
      ring
    have hpow_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ (64 + d) := by positivity
    rw [hx_next, ← Nat.add_assoc, pow_succ]
    calc
      (x + 4) ^ 3 * ((2 / 3 : ℝ) ^ (64 + d) * (2 / 3 : ℝ))
          = ((x + 4) ^ 3 * (2 / 3 : ℝ)) * (2 / 3 : ℝ) ^ (64 + d) := by ring
      _ ≤ x ^ 3 * (2 / 3 : ℝ) ^ (64 + d) :=
          mul_le_mul_of_nonneg_right hstep_poly hpow_pos.le
      _ < 1 := ih

/-- Exact sharp quantitative threshold: for every integer $n \ge 257$,
`uniformRatioUpper n < 1`. -/
theorem uniformRatioUpper_lt_one_of_ge {n : ℕ} (hn : 257 ≤ n) :
    uniformRatioUpper n < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn257 : (257 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [uniformRatioUpper_def, max_lt_iff]
  constructor
  · rw [errorBoundTerm_four hn_pos, div_lt_one hn_pos]
    linarith
  · rw [errorBoundTerm_half_add_one hn_pos]
    set m : ℕ := n / 4
    have hm64 : 64 ≤ m := by omega
    have hnm_lo : 4 * m ≤ n := Nat.mul_div_le n 4
    have hnm_hi : n ≤ 4 * m + 3 := by omega
    have hnm_loR : 4 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm_lo
    have hnm_hiR : (n : ℝ) ≤ 4 * (m : ℝ) + 3 := by exact_mod_cast hnm_hi
    have hpoly : (n : ℝ) * (((n : ℝ) + 2) / 2) ^ 2 ≤ (4 * (m : ℝ) + 5) ^ 3 := by
      have hf1 : (n : ℝ) ≤ 4 * (m : ℝ) + 5 := by linarith
      have hf2 : ((n : ℝ) + 2) / 2 ≤ 4 * (m : ℝ) + 5 := by linarith
      have hsq : (((n : ℝ) + 2) / 2) ^ 2 ≤ (4 * (m : ℝ) + 5) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hf2 2
      calc
        (n : ℝ) * (((n : ℝ) + 2) / 2) ^ 2
            ≤ (4 * (m : ℝ) + 5) * (4 * (m : ℝ) + 5) ^ 2 :=
              mul_le_mul hf1 hsq (by positivity) (by positivity)
        _ = (4 * (m : ℝ) + 5) ^ 3 := by ring
    have hbase : ((n : ℝ) + 2) / (2 * (n : ℝ)) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hexp : (m : ℝ) ≤ ((n : ℝ) + 2) / 4 := by linarith
    have hrpow :
        (((n : ℝ) + 2) / (2 * (n : ℝ))) ^ (((n : ℝ) + 2) / 4) ≤ (2 / 3 : ℝ) ^ m := by
      calc
        (((n : ℝ) + 2) / (2 * (n : ℝ))) ^ (((n : ℝ) + 2) / 4)
            ≤ (2 / 3 : ℝ) ^ (((n : ℝ) + 2) / 4) :=
              Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ ≤ (2 / 3 : ℝ) ^ (m : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
        _ = (2 / 3 : ℝ) ^ m := Real.rpow_natCast _ _
    calc
      (n : ℝ) * (((n : ℝ) + 2) / 2) ^ 2 *
          (((n : ℝ) + 2) / (2 * (n : ℝ))) ^ (((n : ℝ) + 2) / 4)
          ≤ (4 * (m : ℝ) + 5) ^ 3 * (2 / 3 : ℝ) ^ m :=
            mul_le_mul hpoly hrpow (by positivity) (by positivity)
      _ < 1 := poly_mul_two_thirds_pow_lt_one hm64

/-- Sharpness of $N_0 = 257$ for `uniformRatioUpper`: for every $1 \le n \le 256$,
$1 \le \mathrm{uniformRatioUpper}(n)$. -/
theorem one_le_uniformRatioUpper_of_le {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 256) :
    1 ≤ uniformRatioUpper n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn256 : (n : ℝ) ≤ 256 := by exact_mod_cast hn
  rw [uniformRatioUpper_def]
  refine le_trans ?_ (le_max_left _ _)
  rw [errorBoundTerm_four hn_pos, one_le_div hn_pos]
  exact hn256

/-- Quantitative subset-sum surjectivity: in any finite abelian group $G$ of order $|G| \ge 257$,
$\min_{b \in G} N(k, b) \ge 1$ for every $4 \le k \le \lfloor |G|/2 \rfloor + 1$. -/
theorem minSubsetSumCount_pos_of_card_ge (G : Type*) [AddCommGroup G] [Fintype G]
    (hcard : 257 ≤ Fintype.card G) {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G / 2 + 1) :
    0 < minSubsetSumCount G k :=
  minSubsetSumCount_pos_of_uniformRatioUpper_lt_one G hk_lo hk_hi
    (uniformRatioUpper_lt_one_of_ge hcard)

/-- In any finite abelian group $G$ of order $|G| \ge 257$, every element $b \in G$ can be written
as the sum of a $k$-element subset of $G$ whenever $4 \le k \le \lfloor |G|/2 \rfloor + 1$. -/
theorem subsetSumCount_pos_of_card_ge (G : Type*) [AddCommGroup G] [Fintype G]
    (hcard : 257 ≤ Fintype.card G) {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G / 2 + 1) (b : G) :
    0 < subsetSumCount G k b :=
  lt_of_lt_of_le (minSubsetSumCount_pos_of_card_ge G hcard hk_lo hk_hi)
    (minSubsetSumCount_le G k b)

/-! ### Section 4: Ratio sandwich and main asymptotic uniform distribution theorems -/

/-- For every finite abelian group $G$ and every $k \le |G|$, the ratio
$\min_{b \in G} N(k, b) / \max_{b \in G} N(k, b)$ lies in $[0, 1]$. -/
theorem min_div_max_subsetSumCount_le_one (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    (minSubsetSumCount G k : ℝ) / (maxSubsetSumCount G k : ℝ) ≤ 1 := by
  by_cases hmax : maxSubsetSumCount G k = 0
  · simp [hmax]
  · have hpos : (0 : ℝ) < (maxSubsetSumCount G k : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmax)
    rw [div_le_one hpos]
    exact_mod_cast minSubsetSumCount_le_maxSubsetSumCount G k

/-- Exact rational envelope lower bound on $\min_{b \in G} N(k, b) / \max_{b \in G} N(k, b)$ over
$4 \le k \le \lfloor |G|/2 \rfloor + 1$:
$$
  \frac{1 - \mathrm{uniformRatioUpper}(|G|)}{1 + \mathrm{uniformRatioUpper}(|G|)}
    \le \frac{\min_{b \in G} N(k, b)}{\max_{b \in G} N(k, b)}.
$$ -/
theorem one_sub_div_one_add_uniformRatioUpper_le_min_div_max
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G / 2 + 1) :
    (1 - uniformRatioUpper (Fintype.card G)) / (1 + uniformRatioUpper (Fintype.card G)) ≤
      (minSubsetSumCount G k : ℝ) / (maxSubsetSumCount G k : ℝ) := by
  set n := Fintype.card G
  set η := uniformRatioUpper n
  set M := ((n.choose k : ℕ) : ℝ) / (n : ℝ)
  have hkn : k ≤ n := by omega
  have hη_nonneg : 0 ≤ η := uniformRatioUpper_nonneg n
  have h1η_pos : 0 < 1 + η := by linarith
  have hmax_pos : (0 : ℝ) < (maxSubsetSumCount G k : ℝ) :=
    Nat.cast_pos.mpr (maxSubsetSumCount_pos_of_le_card G hkn)
  have hmin_nonneg : (0 : ℝ) ≤ (minSubsetSumCount G k : ℝ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ h1η_pos hmax_pos]
  by_cases hη1 : 1 - η ≤ 0
  · have hneg : (1 - η) * (maxSubsetSumCount G k : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hη1 hmax_pos.le
    exact hneg.trans (mul_nonneg hmin_nonneg h1η_pos.le)
  · push Not at hη1
    have hmin_le := main_term_mul_one_sub_uniformRatioUpper_le_minSubsetSumCount G hk_lo hk_hi
    have hmax_le := maxSubsetSumCount_le_main_term_mul_one_add_uniformRatioUpper G hk_lo hk_hi
    calc
      (1 - η) * (maxSubsetSumCount G k : ℝ)
          ≤ (1 - η) * (M * (1 + η)) :=
            mul_le_mul_of_nonneg_left hmax_le hη1.le
      _ = (M * (1 - η)) * (1 + η) := by ring
      _ ≤ (minSubsetSumCount G k : ℝ) * (1 + η) :=
            mul_le_mul_of_nonneg_right hmin_le h1η_pos.le

/-- Quantitative uniform bound on the deviation of $\min / \max$ from $1$ over
$4 \le k \le \lfloor |G|/2 \rfloor + 1$:
$$
  \left|\frac{\min_{b \in G} N(k, b)}{\max_{b \in G} N(k, b)} - 1\right|
    \le 2 \cdot \mathrm{uniformRatioUpper}(|G|).
$$ -/
theorem abs_min_div_max_subsetSumCount_sub_one_le
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G / 2 + 1) :
    |((minSubsetSumCount G k : ℝ) / (maxSubsetSumCount G k : ℝ)) - 1| ≤
      2 * uniformRatioUpper (Fintype.card G) := by
  set η := uniformRatioUpper (Fintype.card G)
  have hη_nonneg : 0 ≤ η := uniformRatioUpper_nonneg (Fintype.card G)
  have h1η_pos : 0 < 1 + η := by linarith
  have hhi := min_div_max_subsetSumCount_le_one G k
  have hlo := one_sub_div_one_add_uniformRatioUpper_le_min_div_max G hk_lo hk_hi
  rw [abs_sub_le_iff]
  constructor
  · linarith
  · have hgap : 1 - (1 - η) / (1 + η) ≤ 2 * η := by
      have hident : 1 - (1 - η) / (1 + η) = (2 * η) / (1 + η) := by
        field_simp [h1η_pos.ne']
        ring
      rw [hident, div_le_iff₀ h1η_pos]
      nlinarith
    linarith

/-- Uniform supremum $\varepsilon$-$N_0$ form of the asymptotic uniform distribution of subset
sums: for every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for **every** finite
abelian group $G$ with $|G| \ge N_0$ and **every** subset size
$4 \le k \le \lfloor |G|/2 \rfloor + 1$,
$\left|\frac{\min_{b \in G} N(k, b)}{\max_{b \in G} N(k, b)} - 1\right| < \varepsilon$. -/
theorem uniform_sup_limit_min_div_max_subsetSumCount :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (G : Type*) [AddCommGroup G] [Fintype G],
      N₀ ≤ Fintype.card G → ∀ k : ℕ, 4 ≤ k → k ≤ Fintype.card G / 2 + 1 →
        |((minSubsetSumCount G k : ℝ) / (maxSubsetSumCount G k : ℝ)) - 1| < ε := by
  intro ε hε
  have h2u : Filter.Tendsto (fun n : ℕ ↦ 2 * uniformRatioUpper n) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul tendsto_uniformRatioUpper_zero
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h2u.eventually (Iio_mem_nhds hε))
  refine ⟨N₀, fun G _ _ hG k hk_lo hk_hi ↦ ?_⟩
  exact lt_of_le_of_lt (abs_min_div_max_subsetSumCount_sub_one_le G hk_lo hk_hi)
    (hN₀ (Fintype.card G) hG)

/-- Uniform $\varepsilon$-$N_0$ limit over all finite abelian groups for any subset-size function
$k : \mathbb{N} \to \mathbb{N}$ satisfying $4 \le k(n) \le \lfloor n/2 \rfloor + 1$ for all
$n \ge 6$ (the exact threshold at which $[4, \lfloor n/2 \rfloor + 1]$ becomes nonempty). -/
theorem uniform_limit_min_div_max_subsetSumCount (k : ℕ → ℕ)
    (hk : ∀ n : ℕ, 6 ≤ n → 4 ≤ k n ∧ k n ≤ n / 2 + 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (G : Type*) [AddCommGroup G] [Fintype G],
      N₀ ≤ Fintype.card G →
        |((minSubsetSumCount G (k (Fintype.card G)) : ℝ) /
            (maxSubsetSumCount G (k (Fintype.card G)) : ℝ)) - 1| < ε := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := uniform_sup_limit_min_div_max_subsetSumCount ε hε
  refine ⟨max N₁ 6, fun G _ _ hG ↦ ?_⟩
  have hG1 : N₁ ≤ Fintype.card G := le_trans (le_max_left N₁ 6) hG
  have hG6 : 6 ≤ Fintype.card G := le_trans (le_max_right N₁ 6) hG
  obtain ⟨hk_lo, hk_hi⟩ := hk (Fintype.card G) hG6
  exact hN₁ G hG1 (k (Fintype.card G)) hk_lo hk_hi

/-- Uniform $\varepsilon$-$N_0$ limit over all finite abelian groups for any subset-size function
$k : \mathbb{N} \to \mathbb{N}$ eventually satisfying $4 \le k(n) \le \lfloor n/2 \rfloor + 1$. -/
theorem uniform_eventually_limit_min_div_max_subsetSumCount (k : ℕ → ℕ)
    (hk : ∀ᶠ n in Filter.atTop, 4 ≤ k n ∧ k n ≤ n / 2 + 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (G : Type*) [AddCommGroup G] [Fintype G],
      N₀ ≤ Fintype.card G →
        |((minSubsetSumCount G (k (Fintype.card G)) : ℝ) /
            (maxSubsetSumCount G (k (Fintype.card G)) : ℝ)) - 1| < ε := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := uniform_sup_limit_min_div_max_subsetSumCount ε hε
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hk
  refine ⟨max N₁ N₂, fun G _ _ hG ↦ ?_⟩
  obtain ⟨hk_lo, hk_hi⟩ := hN₂ (Fintype.card G) (le_trans (le_max_right N₁ N₂) hG)
  exact hN₁ G (le_trans (le_max_left N₁ N₂) hG) (k (Fintype.card G)) hk_lo hk_hi

/-- General filter `Tendsto` formulation of asymptotic uniform distribution along an arbitrary
indexed family of finite abelian groups $G_i$ with $|G_i| \to \infty$ and index-dependent subset
sizes $k_i$ eventually satisfying $4 \le k_i \le \lfloor |G_i|/2 \rfloor + 1$. -/
theorem tendsto_min_div_max_subsetSumCount_one_of_eventually_range
    {ι : Type*} {l : Filter ι}
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (hcard : Filter.Tendsto (fun i ↦ Fintype.card (G i)) l Filter.atTop)
    (k : ι → ℕ)
    (hk : ∀ᶠ i in l, 4 ≤ k i ∧ k i ≤ Fintype.card (G i) / 2 + 1) :
    Filter.Tendsto
      (fun i ↦ (minSubsetSumCount (G i) (k i) : ℝ) /
        (maxSubsetSumCount (G i) (k i) : ℝ))
      l (nhds 1) := by
  have h2u :
      Filter.Tendsto (fun i ↦ 2 * uniformRatioUpper (Fintype.card (G i))) l (nhds 0) := by
    have hbase : Filter.Tendsto (fun n : ℕ ↦ 2 * uniformRatioUpper n) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_uniformRatioUpper_zero
    exact hbase.comp hcard
  have hlo_lim :
      Filter.Tendsto (fun i ↦ 1 - 2 * uniformRatioUpper (Fintype.card (G i))) l (nhds 1) := by
    simpa using tendsto_const_nhds.sub h2u
  have hhi_lim :
      Filter.Tendsto (fun i ↦ 1 + 2 * uniformRatioUpper (Fintype.card (G i))) l (nhds 1) := by
    simpa using tendsto_const_nhds.add h2u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hk] with i hi
    have habs := abs_min_div_max_subsetSumCount_sub_one_le (G i) hi.1 hi.2
    linarith [(abs_sub_le_iff.mp habs).2]
  · filter_upwards [hk] with i hi
    have habs := abs_min_div_max_subsetSumCount_sub_one_le (G i) hi.1 hi.2
    linarith [(abs_sub_le_iff.mp habs).1]

/-- Filter `Tendsto` formulation of the main theorem along any family of finite abelian groups
$G_i$ whose order $|G_i|$ tends to $\infty$, with $k := k(n)$ a function of group order $n$. -/
theorem tendsto_min_div_max_subsetSumCount_one_of_tendsto_card
    {ι : Type*} {l : Filter ι}
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (hcard : Filter.Tendsto (fun i ↦ Fintype.card (G i)) l Filter.atTop)
    (k : ℕ → ℕ)
    (hk : ∀ᶠ n in Filter.atTop, 4 ≤ k n ∧ k n ≤ n / 2 + 1) :
    Filter.Tendsto
      (fun i ↦ (minSubsetSumCount (G i) (k (Fintype.card (G i))) : ℝ) /
        (maxSubsetSumCount (G i) (k (Fintype.card (G i))) : ℝ))
      l (nhds 1) :=
  tendsto_min_div_max_subsetSumCount_one_of_eventually_range G hcard
    (fun i ↦ k (Fintype.card (G i))) (hcard.eventually hk)

/-- Order-indexed `Filter.Tendsto` formulation of the main theorem: for any sequence of finite
abelian groups $G_n$ eventually having order $|G_n| = n$ and any function $k : \mathbb{N} \to
\mathbb{N}$ eventually satisfying $4 \le k(n) \le \lfloor n / 2 \rfloor + 1$,
$$
  \lim_{n \to \infty} \frac{\min_{b \in G_n} N(k(n), b)}{\max_{b \in G_n} N(k(n), b)} = 1.
$$ -/
theorem tendsto_min_div_max_subsetSumCount_one
    (G : ℕ → Type*) [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)]
    (hcard : ∀ᶠ n in Filter.atTop, Fintype.card (G n) = n)
    (k : ℕ → ℕ)
    (hk_lo : ∀ᶠ n in Filter.atTop, 4 ≤ k n)
    (hk_hi : ∀ᶠ n in Filter.atTop, k n ≤ n / 2 + 1) :
    Filter.Tendsto
      (fun n ↦ (minSubsetSumCount (G n) (k n) : ℝ) /
        (maxSubsetSumCount (G n) (k n) : ℝ))
      Filter.atTop (nhds 1) := by
  have hcard_tendsto : Filter.Tendsto (fun n ↦ Fintype.card (G n)) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.congr' (hcard.mono fun n hn ↦ hn.symm)
  refine tendsto_min_div_max_subsetSumCount_one_of_eventually_range G hcard_tendsto k ?_
  filter_upwards [hcard, hk_lo, hk_hi] with n hn hlo hhi
  rw [hn]
  exact ⟨hlo, hhi⟩

/-! ### Section 5: Symmetric full-range corollaries ($4 \le k \le |G| - 4$) -/

/-- By complementation symmetry $k \leftrightarrow |G| - k$, the uniform error bound
$|\min / \max - 1| \le 2 \cdot \mathrm{uniformRatioUpper}(|G|)$ extends across the full symmetric
interval $4 \le k \le |G| - 4$. -/
theorem abs_min_div_max_subsetSumCount_sub_one_le_of_symm_range
    (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G - 4) :
    |((minSubsetSumCount G k : ℝ) / (maxSubsetSumCount G k : ℝ)) - 1| ≤
      2 * uniformRatioUpper (Fintype.card G) := by
  by_cases hhalf : k ≤ Fintype.card G / 2 + 1
  · exact abs_min_div_max_subsetSumCount_sub_one_le G hk_lo hhalf
  · have hkn : k ≤ Fintype.card G := by omega
    have hcomp_lo : 4 ≤ Fintype.card G - k := by omega
    have hcomp_hi : Fintype.card G - k ≤ Fintype.card G / 2 + 1 := by omega
    rw [← minSubsetSumCount_card_sub G hkn, ← maxSubsetSumCount_card_sub G hkn]
    exact abs_min_div_max_subsetSumCount_sub_one_le G hcomp_lo hcomp_hi

/-- Quantitative subset-sum surjectivity over the full symmetric range: for $|G| \ge 257$ and
$4 \le k \le |G| - 4$, every element of $G$ is representable as the sum of a $k$-element subset. -/
theorem minSubsetSumCount_pos_of_card_ge_symm (G : Type*) [AddCommGroup G] [Fintype G]
    (hcard : 257 ≤ Fintype.card G) {k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ Fintype.card G - 4) :
    0 < minSubsetSumCount G k := by
  by_cases hhalf : k ≤ Fintype.card G / 2 + 1
  · exact minSubsetSumCount_pos_of_card_ge G hcard hk_lo hhalf
  · have hkn : k ≤ Fintype.card G := by omega
    have hcomp_lo : 4 ≤ Fintype.card G - k := by omega
    have hcomp_hi : Fintype.card G - k ≤ Fintype.card G / 2 + 1 := by omega
    rw [← minSubsetSumCount_card_sub G hkn]
    exact minSubsetSumCount_pos_of_card_ge G hcard hcomp_lo hcomp_hi

/-- Uniform supremum $\varepsilon$-$N_0$ limit over the full symmetric range
$4 \le k \le |G| - 4$. -/
theorem uniform_sup_limit_min_div_max_subsetSumCount_symm :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (G : Type*) [AddCommGroup G] [Fintype G],
      N₀ ≤ Fintype.card G → ∀ k : ℕ, 4 ≤ k → k ≤ Fintype.card G - 4 →
        |((minSubsetSumCount G k : ℝ) / (maxSubsetSumCount G k : ℝ)) - 1| < ε := by
  intro ε hε
  have h2u : Filter.Tendsto (fun n : ℕ ↦ 2 * uniformRatioUpper n) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul tendsto_uniformRatioUpper_zero
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h2u.eventually (Iio_mem_nhds hε))
  refine ⟨N₀, fun G _ _ hG k hk_lo hk_hi ↦ ?_⟩
  exact lt_of_le_of_lt (abs_min_div_max_subsetSumCount_sub_one_le_of_symm_range G hk_lo hk_hi)
    (hN₀ (Fintype.card G) hG)

/-- Symmetric full-range `Tendsto` theorem along any family $G_i$ with $|G_i| \to \infty$ and
$4 \le k(n) \le n - 4$ eventually. -/
theorem tendsto_min_div_max_subsetSumCount_one_of_tendsto_card_symm
    {ι : Type*} {l : Filter ι}
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (hcard : Filter.Tendsto (fun i ↦ Fintype.card (G i)) l Filter.atTop)
    (k : ℕ → ℕ)
    (hk : ∀ᶠ n in Filter.atTop, 4 ≤ k n ∧ k n ≤ n - 4) :
    Filter.Tendsto
      (fun i ↦ (minSubsetSumCount (G i) (k (Fintype.card (G i))) : ℝ) /
        (maxSubsetSumCount (G i) (k (Fintype.card (G i))) : ℝ))
      l (nhds 1) := by
  have h2u :
      Filter.Tendsto (fun i ↦ 2 * uniformRatioUpper (Fintype.card (G i))) l (nhds 0) := by
    have hbase : Filter.Tendsto (fun n : ℕ ↦ 2 * uniformRatioUpper n) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_uniformRatioUpper_zero
    exact hbase.comp hcard
  have hlo_lim :
      Filter.Tendsto (fun i ↦ 1 - 2 * uniformRatioUpper (Fintype.card (G i))) l (nhds 1) := by
    simpa using tendsto_const_nhds.sub h2u
  have hhi_lim :
      Filter.Tendsto (fun i ↦ 1 + 2 * uniformRatioUpper (Fintype.card (G i))) l (nhds 1) := by
    simpa using tendsto_const_nhds.add h2u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hcard.eventually hk] with i hi
    have habs := abs_min_div_max_subsetSumCount_sub_one_le_of_symm_range (G i) hi.1 hi.2
    linarith [(abs_sub_le_iff.mp habs).2]
  · filter_upwards [hcard.eventually hk] with i hi
    have habs := abs_min_div_max_subsetSumCount_sub_one_le_of_symm_range (G i) hi.1 hi.2
    linarith [(abs_sub_le_iff.mp habs).1]

/-- Symmetric full-range order-indexed `Tendsto` theorem for $|G_n| = n$ eventually and
$4 \le k(n) \le n - 4$ eventually. -/
theorem tendsto_min_div_max_subsetSumCount_one_symm
    (G : ℕ → Type*) [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)]
    (hcard : ∀ᶠ n in Filter.atTop, Fintype.card (G n) = n)
    (k : ℕ → ℕ)
    (hk_lo : ∀ᶠ n in Filter.atTop, 4 ≤ k n)
    (hk_hi : ∀ᶠ n in Filter.atTop, k n ≤ n - 4) :
    Filter.Tendsto
      (fun n ↦ (minSubsetSumCount (G n) (k n) : ℝ) /
        (maxSubsetSumCount (G n) (k n) : ℝ))
      Filter.atTop (nhds 1) := by
  have hcard_tendsto : Filter.Tendsto (fun n ↦ Fintype.card (G n)) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.congr' (hcard.mono fun n hn ↦ hn.symm)
  refine (tendsto_min_div_max_subsetSumCount_one_of_tendsto_card_symm G hcard_tendsto k ?_).congr'
    ?_
  · filter_upwards [hk_lo, hk_hi] with n hlo hhi
    exact ⟨hlo, hhi⟩
  · filter_upwards [hcard] with n hn
    rw [hn]

/-! ### Section 6: Concrete group-family benchmarks and failure at $k = 2$ -/

/-- Concrete cyclic benchmark at the lower endpoint $k(n) = 4$ along
$G_n = \mathbb{Z}/((n - 1) + 1)\mathbb{Z}$ (which has exact order $n$ for all $n \ge 1$). -/
theorem tendsto_cyclic_zmod_four :
    Filter.Tendsto
      (fun n : ℕ ↦ (minSubsetSumCount (ZMod (n - 1 + 1)) 4 : ℝ) /
        (maxSubsetSumCount (ZMod (n - 1 + 1)) 4 : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_min_div_max_subsetSumCount_one (fun n ↦ ZMod (n - 1 + 1)) ?_ (fun _ ↦ 4) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [ZMod.card, Nat.sub_add_cancel hn]
  · exact Filter.Eventually.of_forall fun _ ↦ le_rfl
  · filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    omega

/-- Concrete cyclic benchmark at the upper endpoint $k(n) = \lfloor n / 2 \rfloor + 1$ along
$G_n = \mathbb{Z}/((n - 1) + 1)\mathbb{Z}$. -/
theorem tendsto_cyclic_zmod_half_add_one :
    Filter.Tendsto
      (fun n : ℕ ↦ (minSubsetSumCount (ZMod (n - 1 + 1)) (n / 2 + 1) : ℝ) /
        (maxSubsetSumCount (ZMod (n - 1 + 1)) (n / 2 + 1) : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_min_div_max_subsetSumCount_one
    (fun n ↦ ZMod (n - 1 + 1)) ?_ (fun n ↦ n / 2 + 1) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [ZMod.card, Nat.sub_add_cancel hn]
  · filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    omega
  · exact Filter.Eventually.of_forall fun _ ↦ le_rfl

/-- Every group in the family $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2(m+1)\mathbb{Z}$ is
genuinely non-cyclic, since every element is annihilated by $2(m + 1) < 4(m + 1)$. -/
theorem not_isAddCyclic_zmod_two_prod (m : ℕ) :
    ¬ IsAddCyclic (ZMod 2 × ZMod (2 * (m + 1))) := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_zsmul_surjective
  have hann : ∀ x : ZMod 2 × ZMod (2 * (m + 1)), (2 * (m + 1)) • x = 0 := by
    rintro ⟨a, b⟩
    ext
    · change (2 * (m + 1)) • a = 0
      rw [mul_comm, mul_smul]
      have ha2 : (2 : ℕ) • a = 0 := by
        rw [nsmul_eq_mul, Nat.cast_ofNat]
        have hchar : (2 : ZMod 2) = 0 := rfl
        rw [hchar, zero_mul]
      rw [ha2, smul_zero]
    · change (2 * (m + 1)) • b = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hord_le : addOrderOf g ≤ 2 * (m + 1) :=
    addOrderOf_le_of_nsmul_eq_zero (by omega) (hann g)
  have hcard : Fintype.card (ZMod 2 × ZMod (2 * (m + 1))) = 4 * (m + 1) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  have hord_eq : addOrderOf g = Fintype.card (ZMod 2 × ZMod (2 * (m + 1))) := by
    rw [← Nat.card_eq_fintype_card, addOrderOf_eq_card_of_forall_mem_zmultiples]
    intro x
    obtain ⟨z, rfl⟩ := hg x
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, rfl⟩
  omega

/-- Concrete non-cyclic benchmark at $k(n) = 4$ along the non-cyclic product family
$H_m = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2(m + 1)\mathbb{Z}$. -/
theorem tendsto_noncyclic_prod_four :
    Filter.Tendsto
      (fun m : ℕ ↦ (minSubsetSumCount (ZMod 2 × ZMod (2 * (m + 1))) 4 : ℝ) /
        (maxSubsetSumCount (ZMod 2 × ZMod (2 * (m + 1))) 4 : ℝ))
      Filter.atTop (nhds 1) := by
  have hcard :
      Filter.Tendsto (fun m : ℕ ↦ Fintype.card (ZMod 2 × ZMod (2 * (m + 1))))
        Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with m hm
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    omega
  refine tendsto_min_div_max_subsetSumCount_one_of_tendsto_card
    (fun m ↦ ZMod 2 × ZMod (2 * (m + 1))) hcard (fun _ ↦ 4) ?_
  filter_upwards [Filter.eventually_ge_atTop 6] with n hn
  exact ⟨le_rfl, by omega⟩

/-- Concrete non-cyclic benchmark at $k(n) = \lfloor n / 2 \rfloor + 1$ along the non-cyclic
product family $H_m = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2(m + 1)\mathbb{Z}$. -/
theorem tendsto_noncyclic_prod_half_add_one :
    Filter.Tendsto
      (fun m : ℕ ↦
        (minSubsetSumCount (ZMod 2 × ZMod (2 * (m + 1)))
          (Fintype.card (ZMod 2 × ZMod (2 * (m + 1))) / 2 + 1) : ℝ) /
        (maxSubsetSumCount (ZMod 2 × ZMod (2 * (m + 1)))
          (Fintype.card (ZMod 2 × ZMod (2 * (m + 1))) / 2 + 1) : ℝ))
      Filter.atTop (nhds 1) := by
  have hcard :
      Filter.Tendsto (fun m : ℕ ↦ Fintype.card (ZMod 2 × ZMod (2 * (m + 1))))
        Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with m hm
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    omega
  refine tendsto_min_div_max_subsetSumCount_one_of_tendsto_card
    (fun m ↦ ZMod 2 × ZMod (2 * (m + 1))) hcard (fun n ↦ n / 2 + 1) ?_
  filter_upwards [Filter.eventually_ge_atTop 6] with n hn
  exact ⟨by omega, le_rfl⟩

/-- In any elementary $2$-group $(\mathbb{Z}/2\mathbb{Z})^m$, no $2$-element subset sums to $0$,
because $x + y = 0$ forces $x = y$ in characteristic $2$. -/
theorem subsetSumCount_two_zero_elementary_two_group (m : ℕ) :
    subsetSumCount (Fin m → ZMod 2) 2 0 = 0 := by
  classical
  rw [subsetSumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hsum
  rw [Finset.mem_powersetCard] at hS
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS.2
  rw [Finset.sum_pair hxy] at hsum
  apply hxy
  ext i
  have hi : x i + y i = 0 := by
    simpa using congrFun hsum i
  have hdouble : y i + y i = 0 := by
    have htwo : (2 : ZMod 2) = 0 := rfl
    calc
      y i + y i = 2 * y i := (two_mul (y i)).symm
      _ = 0 := by rw [htwo, zero_mul]
  calc
    x i = x i + (y i + y i) := by rw [hdouble, add_zero]
    _ = (x i + y i) + y i := (add_assoc _ _ _).symm
    _ = y i := by rw [hi, zero_add]

/-- Consequently, $\min_{b \in (\mathbb{Z}/2\mathbb{Z})^m} N(2, b) = 0$ for every $m \in
\mathbb{N}$. -/
@[simp]
theorem minSubsetSumCount_two_elementary_two_group (m : ℕ) :
    minSubsetSumCount (Fin m → ZMod 2) 2 = 0 := by
  apply Nat.eq_zero_of_le_zero
  calc
    minSubsetSumCount (Fin m → ZMod 2) 2 ≤ subsetSumCount (Fin m → ZMod 2) 2 0 :=
      minSubsetSumCount_le (Fin m → ZMod 2) 2 0
    _ = 0 := subsetSumCount_two_zero_elementary_two_group m

/-- For $m \ge 1$, the maximum $2$-subset sum count on $(\mathbb{Z}/2\mathbb{Z})^m$ is strictly
positive, while the minimum vanishes. -/
theorem maxSubsetSumCount_two_elementary_two_group_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < maxSubsetSumCount (Fin m → ZMod 2) 2 := by
  apply maxSubsetSumCount_pos_of_le_card
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm

/-- Failure of asymptotic uniform distribution at $k = 2$: along the elementary $2$-groups
$E_m = (\mathbb{Z}/2\mathbb{Z})^m$ of orders $2^m \to \infty$, the ratio
$\min_{b \in E_m} N(2, b) / \max_{b \in E_m} N(2, b)$ is identically $0$ and therefore does not
converge to $1$. -/
theorem not_tendsto_elementary_two_group_two :
    Filter.Tendsto (fun m : ℕ ↦ Fintype.card (Fin m → ZMod 2)) Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto
        (fun m : ℕ ↦ (minSubsetSumCount (Fin m → ZMod 2) 2 : ℝ) /
          (maxSubsetSumCount (Fin m → ZMod 2) 2 : ℝ))
        Filter.atTop (nhds 1) := by
  constructor
  · rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with m hm
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact le_trans hm (Nat.le_of_lt (Nat.lt_two_pow_self))
  · intro hlim
    have hzero :
        (fun m : ℕ ↦ (minSubsetSumCount (Fin m → ZMod 2) 2 : ℝ) /
          (maxSubsetSumCount (Fin m → ZMod 2) 2 : ℝ)) = fun _ ↦ (0 : ℝ) := by
      ext m
      simp
    rw [hzero] at hlim
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h01

end Papers.arxiv_2604_23787
