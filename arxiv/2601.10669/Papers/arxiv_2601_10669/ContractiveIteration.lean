module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, "On Necessary and
   Sufficient Conditions for Fixed Point Convergence: A Contractive Iteration Principle",
   arXiv:2601.10669 (v1), https://arxiv.org/abs/2601.10669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Universal Iterative Contraction Maps and Fixed-Point Characterization

Formalization of Sections 2 and 3 of Vasil Zhelinski, *On Necessary and Sufficient Conditions for
Fixed Point Convergence: A Contractive Iteration Principle* (`arXiv:2601.10669v1`).

## Main declarations

- `IsUniversalIterativeContraction`: universal iterative contraction predicate on a metric space
  with constant $k \in [0, 1)$, together with `selfStep`, `selfOrbitSequence`, and `orbitBound`,
  as well as witness-parametric counterparts `selfOrbitSeqOf` and `orbitBoundOf`.
- `dist_selfOrbitSeqOf_add_le`, `sSup_dist_selfOrbitSeqOf_le`,
  `IsUniversalIterativeContraction.sSup_dist_selfOrbitSequence_le`,
  `IsUniversalIterativeContraction.cauchySeq_iterate`: quantitative tail bounds along any
  self-contractive iterate subsequence and Cauchy property of all orbits.
- `IsUniversalIterativeContraction.exists_forall_tendsto_iterate`,
  `IsUniversalIterativeContraction.isFixedPt_of_tendsto_iterate`: existence of a common limit for
  all orbits in a nonempty complete metric space and invariance of that limit under $T$.
- `sInf_dist_pos_of_tendsto`, `isUniversalIterativeContraction_of_tendsto_iterate`: positive
  separation of any non-limit point from a convergent sequence and converse criterion showing that
  global convergence to a unique fixed point implies universal iterative contractivity for every
  $k \in (0, 1)$.
- `universalIterativeContraction_iff_existsUnique_fixedPt`: characterization of universal
  iterative contractions on nonempty complete metric spaces via existence of a unique globally
  attracting fixed point.
- `exists_closed_cover_universalIterativeContraction_iff`: characterization of pointwise orbit
  convergence to (not necessarily unique) fixed points via closed $T$-invariant complete covers.
- `dist_fixedPt_selfOrbitSeqOf_le`, `dist_fixedPt_iterate_of_le`,
  `sSup_dist_fixedPt_iterate_of_le`,
  `IsUniversalIterativeContraction.dist_fixedPt_selfOrbitSequence_le`,
  `IsUniversalIterativeContraction.sSup_dist_fixedPt_iterate_le`: quantitative a priori error
  estimates $\mathrm{dist}(\alpha, T^{[p_n]} x) \le k^n M_x$ and
  $\sup_{i \ge p_n} \mathrm{dist}(\alpha, T^{[i]} x) \le 2 k^n M_x$.

## Source correspondence

- `arXiv:2601.10669v1`, `Zhelinski.tex`
- Definition 1:
  `IsUniversalIterativeContraction`
- Theorem 5: `universalIterativeContraction_iff_existsUnique_fixedPt`
- Theorem 6: `exists_closed_cover_universalIterativeContraction_iff`
- Theorem 7: `dist_fixedPt_selfOrbitSeqOf_le`, `dist_fixedPt_iterate_of_le`,
  `sSup_dist_fixedPt_iterate_of_le`,
  `IsUniversalIterativeContraction.dist_fixedPt_selfOrbitSequence_le`,
  `IsUniversalIterativeContraction.sSup_dist_fixedPt_iterate_le`
- Lemma 1: `dist_selfOrbitSeqOf_add_le`, `sSup_dist_selfOrbitSeqOf_le`,
  `IsUniversalIterativeContraction.sSup_dist_selfOrbitSequence_le`,
  `IsUniversalIterativeContraction.cauchySeq_iterate`
- Lemma 2: `IsUniversalIterativeContraction.exists_forall_tendsto_iterate`
- Lemma 3: `IsUniversalIterativeContraction.isFixedPt_of_tendsto_iterate`
- Corollary 1: `sInf_dist_pos_of_tendsto`
- Lemma 4: `isUniversalIterativeContraction_of_tendsto_iterate`
-/

@[expose] public section

namespace Papers.arxiv_2601_10669

open Filter Function Set
open scoped Topology NNReal

section DefinitionAndAPI

/-- A self-mapping $T : X \to X$ on a metric space is a *universal iterative contraction map*
with constant $k \in [0, 1)$ if:
1. for every pair of distinct points $x, y \in X$, there exists $N \ge 1$ such that
   $\mathrm{dist}(T^{[N]} x, T^{[N]} y) \le k\,\mathrm{dist}(x, y)$; and
2. for every $x \in X$, there exists $N \ge 1$ such that for all $n \ge 1$,
   $\mathrm{dist}(T^{[N]} x, T^{[N + n]} x) \le k\,\mathrm{dist}(x, T^{[n]} x)$. -/
def IsUniversalIterativeContraction {X : Type*} [MetricSpace X] (k : ℝ) (T : X → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧
    (∀ x y : X, x ≠ y → ∃ N : ℕ, 0 < N ∧ dist (T^[N] x) (T^[N] y) ≤ k * dist x y) ∧
    (∀ x : X, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n →
      dist (T^[N] x) (T^[N + n] x) ≤ k * dist x (T^[n] x))

/-- Unfolding identity for `IsUniversalIterativeContraction`. -/
lemma isUniversalIterativeContraction_def {X : Type*} [MetricSpace X] (k : ℝ) (T : X → X) :
    IsUniversalIterativeContraction k T =
      (0 ≤ k ∧ k < 1 ∧
        (∀ x y : X, x ≠ y → ∃ N : ℕ, 0 < N ∧ dist (T^[N] x) (T^[N] y) ≤ k * dist x y) ∧
        (∀ x : X, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n →
          dist (T^[N] x) (T^[N + n] x) ≤ k * dist x (T^[n] x))) :=
  rfl

/-- Unfolding equivalence for `IsUniversalIterativeContraction`. -/
@[simp, grind =]
lemma isUniversalIterativeContraction_iff {X : Type*} [MetricSpace X] {k : ℝ} {T : X → X} :
    IsUniversalIterativeContraction k T ↔
      0 ≤ k ∧ k < 1 ∧
        (∀ x y : X, x ≠ y → ∃ N : ℕ, 0 < N ∧ dist (T^[N] x) (T^[N] y) ≤ k * dist x y) ∧
        (∀ x : X, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n →
          dist (T^[N] x) (T^[N + n] x) ≤ k * dist x (T^[n] x)) :=
  Iff.rfl

/-- Every Banach contraction `ContractingWith K T` is a universal iterative contraction with
constant `k` whenever `(K : ℝ) ≤ k < 1`. -/
theorem isUniversalIterativeContraction_of_contractingWith {X : Type*} [MetricSpace X]
    {K : ℝ≥0} {T : X → X} (hT : ContractingWith K T) {k : ℝ} (hKk : (K : ℝ) ≤ k) (hk1 : k < 1) :
    IsUniversalIterativeContraction k T := by
  refine ⟨K.coe_nonneg.trans hKk, hk1, fun x y _ ↦ ⟨1, Nat.one_pos, ?_⟩,
    fun x ↦ ⟨1, Nat.one_pos, fun n _ ↦ ?_⟩⟩
  · simpa only [iterate_one] using
      (hT.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hKk dist_nonneg)
  · rw [iterate_one, add_comm 1 n, iterate_succ_apply']
    exact (hT.dist_le_mul x (T^[n] x)).trans (mul_le_mul_of_nonneg_right hKk dist_nonneg)

/-- Recursive subsequence indices $p_0 = 0$, $p_{n+1} = p_n + N(T^{[p_n]} x)$ for an explicit
step-size witness $N : X \to \mathbb{N}$. -/
def selfOrbitSeqOf {X : Type*} (T : X → X) (N : X → ℕ) (x : X) : ℕ → ℕ
  | 0 => 0
  | n + 1 => selfOrbitSeqOf T N x n + N (T^[selfOrbitSeqOf T N x n] x)

@[simp]
lemma selfOrbitSeqOf_zero {X : Type*} (T : X → X) (N : X → ℕ) (x : X) :
    selfOrbitSeqOf T N x 0 = 0 :=
  rfl

lemma selfOrbitSeqOf_succ {X : Type*} (T : X → X) (N : X → ℕ) (x : X) (n : ℕ) :
    selfOrbitSeqOf T N x (n + 1) =
      selfOrbitSeqOf T N x n + N (T^[selfOrbitSeqOf T N x n] x) :=
  rfl

lemma selfOrbitSeqOf_strictMono {X : Type*} (T : X → X) {N : X → ℕ}
    (hNpos : ∀ y, 0 < N y) (x : X) :
    StrictMono (selfOrbitSeqOf T N x) :=
  strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_add_of_pos_right (hNpos (T^[selfOrbitSeqOf T N x n] x))

lemma le_selfOrbitSeqOf {X : Type*} (T : X → X) {N : X → ℕ}
    (hNpos : ∀ y, 0 < N y) (x : X) (n : ℕ) :
    n ≤ selfOrbitSeqOf T N x n :=
  (selfOrbitSeqOf_strictMono T hNpos x).id_le n

/-- Orbit majorant $M_x = \max\bigl(\{\mathrm{dist}(x, T^{[m]} x) : 0 \le m < N(x)\} \cup
\bigl\{\frac{1}{1 - k} \mathrm{dist}(T^{[N(x)]} x, x)\bigr\}\bigr)$ for an explicit step-size
witness $N : X \to \mathbb{N}$. -/
noncomputable def orbitBoundOf {X : Type*} [MetricSpace X] (k : ℝ) (T : X → X) (N : X → ℕ)
    (hNpos : ∀ y, 0 < N y) (x : X) : ℝ :=
  max
    (Finset.sup' (Finset.range (N x)) ⟨0, Finset.mem_range.mpr (hNpos x)⟩
      (fun m ↦ dist x (T^[m] x)))
    ((1 - k)⁻¹ * dist (T^[N x] x) x)

lemma orbitBoundOf_nonneg {X : Type*} [MetricSpace X] {k : ℝ} (hk1 : k < 1)
    (T : X → X) {N : X → ℕ} (hNpos : ∀ y, 0 < N y) (x : X) :
    0 ≤ orbitBoundOf k T N hNpos x := by
  refine le_max_of_le_right (mul_nonneg ?_ dist_nonneg)
  exact inv_nonneg.mpr (sub_nonneg.mpr hk1.le)

lemma dist_le_orbitBoundOf_of_lt {X : Type*} [MetricSpace X] (k : ℝ) (T : X → X) {N : X → ℕ}
    (hNpos : ∀ y, 0 < N y) (x : X) {m : ℕ} (hm : m < N x) :
    dist x (T^[m] x) ≤ orbitBoundOf k T N hNpos x :=
  le_max_of_le_left
    (Finset.le_sup' (fun j ↦ dist x (T^[j] x)) (Finset.mem_range.mpr hm))

lemma inv_one_sub_mul_dist_le_orbitBoundOf {X : Type*} [MetricSpace X] (k : ℝ) (T : X → X)
    {N : X → ℕ} (hNpos : ∀ y, 0 < N y) (x : X) :
    (1 - k)⁻¹ * dist (T^[N x] x) x ≤ orbitBoundOf k T N hNpos x :=
  le_max_of_le_right le_rfl

namespace IsUniversalIterativeContraction

variable {X : Type*} [MetricSpace X] {k : ℝ} {T : X → X}

lemma nonneg (hT : IsUniversalIterativeContraction k T) : 0 ≤ k := hT.1

lemma lt_one (hT : IsUniversalIterativeContraction k T) : k < 1 := hT.2.1

lemma exists_pair_iterate (hT : IsUniversalIterativeContraction k T) {x y : X} (hxy : x ≠ y) :
    ∃ N : ℕ, 0 < N ∧ dist (T^[N] x) (T^[N] y) ≤ k * dist x y :=
  hT.2.2.1 x y hxy

lemma exists_self_iterate (hT : IsUniversalIterativeContraction k T) (x : X) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, dist (T^[N] x) (T^[N + n] x) ≤ k * dist x (T^[n] x) := by
  obtain ⟨N, hN, hbound⟩ := hT.2.2.2 x
  refine ⟨N, hN, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact hbound n hn

/-- Chosen self-contraction iterate order $N_x^x \ge 1$ at $x \in X$. -/
noncomputable def selfStep (hT : IsUniversalIterativeContraction k T) (x : X) : ℕ :=
  Classical.choose (hT.exists_self_iterate x)

lemma selfStep_pos (hT : IsUniversalIterativeContraction k T) (x : X) : 0 < hT.selfStep x :=
  (Classical.choose_spec (hT.exists_self_iterate x)).1

lemma dist_selfStep_add_le (hT : IsUniversalIterativeContraction k T) (x : X) (n : ℕ) :
    dist (T^[hT.selfStep x] x) (T^[hT.selfStep x + n] x) ≤ k * dist x (T^[n] x) :=
  (Classical.choose_spec (hT.exists_self_iterate x)).2 n

/-- Recursive subsequence indices $p_0 = 0$, $p_{n+1} = p_n + N_{T^{[p_n]} x}^{T^{[p_n]} x}$. -/
noncomputable def selfOrbitSequence (hT : IsUniversalIterativeContraction k T) (x : X) : ℕ → ℕ :=
  selfOrbitSeqOf T hT.selfStep x

@[simp]
lemma selfOrbitSequence_zero (hT : IsUniversalIterativeContraction k T) (x : X) :
    hT.selfOrbitSequence x 0 = 0 :=
  rfl

lemma selfOrbitSequence_succ (hT : IsUniversalIterativeContraction k T) (x : X) (n : ℕ) :
    hT.selfOrbitSequence x (n + 1) =
      hT.selfOrbitSequence x n + hT.selfStep (T^[hT.selfOrbitSequence x n] x) :=
  rfl

lemma selfOrbitSequence_strictMono (hT : IsUniversalIterativeContraction k T) (x : X) :
    StrictMono (hT.selfOrbitSequence x) :=
  selfOrbitSeqOf_strictMono T hT.selfStep_pos x

lemma le_selfOrbitSequence (hT : IsUniversalIterativeContraction k T) (x : X) (n : ℕ) :
    n ≤ hT.selfOrbitSequence x n :=
  le_selfOrbitSeqOf T hT.selfStep_pos x n

/-- Orbit majorant $M_x = \max\bigl(\{\mathrm{dist}(x, T^{[m]} x) : 0 \le m < N_x^x\} \cup
\bigl\{\frac{1}{1 - k} \mathrm{dist}(T^{[N_x^x]} x, x)\bigr\}\bigr)$. -/
noncomputable def orbitBound (hT : IsUniversalIterativeContraction k T) (x : X) : ℝ :=
  orbitBoundOf k T hT.selfStep hT.selfStep_pos x

lemma orbitBound_nonneg (hT : IsUniversalIterativeContraction k T) (x : X) :
    0 ≤ hT.orbitBound x :=
  orbitBoundOf_nonneg hT.lt_one T hT.selfStep_pos x

lemma dist_le_orbitBound_of_lt (hT : IsUniversalIterativeContraction k T) (x : X) {m : ℕ}
    (hm : m < hT.selfStep x) : dist x (T^[m] x) ≤ hT.orbitBound x :=
  dist_le_orbitBoundOf_of_lt k T hT.selfStep_pos x hm

lemma inv_one_sub_mul_dist_le_orbitBound (hT : IsUniversalIterativeContraction k T) (x : X) :
    (1 - k)⁻¹ * dist (T^[hT.selfStep x] x) x ≤ hT.orbitBound x :=
  inv_one_sub_mul_dist_le_orbitBoundOf k T hT.selfStep_pos x

end IsUniversalIterativeContraction

end DefinitionAndAPI

section AuxiliaryResults

variable {X : Type*} [MetricSpace X] {k : ℝ} {T : X → X}

private lemma dist_step_add_le {N : X → ℕ}
    (hNcontr : ∀ y n, 0 < n → dist (T^[N y] y) (T^[N y + n] y) ≤ k * dist y (T^[n] y))
    (y : X) (n : ℕ) :
    dist (T^[N y] y) (T^[N y + n] y) ≤ k * dist y (T^[n] y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact hNcontr y n hn

private lemma dist_mul_step_add_le {N : X → ℕ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hNcontr : ∀ y n, 0 < n → dist (T^[N y] y) (T^[N y + n] y) ≤ k * dist y (T^[n] y))
    (x : X) :
    ∀ n m : ℕ,
      dist x (T^[n * N x + m] x) ≤
        k ^ n * dist x (T^[m] x) + (1 - k ^ n) / (1 - k) * dist (T^[N x] x) x
  | 0, m => by simp
  | n + 1, m => by
    have hk1pos : 0 < 1 - k := sub_pos.mpr hk1
    have hidx : (n + 1) * N x + m = N x + (n * N x + m) := by ring
    calc
      dist x (T^[(n + 1) * N x + m] x)
          = dist x (T^[N x + (n * N x + m)] x) := by rw [hidx]
      _ ≤ dist x (T^[N x] x) + dist (T^[N x] x) (T^[N x + (n * N x + m)] x) :=
          dist_triangle _ _ _
      _ ≤ dist (T^[N x] x) x + k * dist x (T^[n * N x + m] x) := by
          rw [dist_comm x (T^[N x] x)]
          gcongr
          exact dist_step_add_le hNcontr x (n * N x + m)
      _ ≤ dist (T^[N x] x) x +
            k * (k ^ n * dist x (T^[m] x) +
              (1 - k ^ n) / (1 - k) * dist (T^[N x] x) x) := by
          gcongr
          exact dist_mul_step_add_le hk0 hk1 hNcontr x n m
      _ = k ^ (n + 1) * dist x (T^[m] x) +
            (1 - k ^ (n + 1)) / (1 - k) * dist (T^[N x] x) x := by
          have hfrac : 1 + k * ((1 - k ^ n) / (1 - k)) = (1 - k ^ (n + 1)) / (1 - k) := by
            field_simp [hk1pos.ne']
            ring
          calc
            dist (T^[N x] x) x +
                k * (k ^ n * dist x (T^[m] x) +
                  (1 - k ^ n) / (1 - k) * dist (T^[N x] x) x)
                = (k * k ^ n) * dist x (T^[m] x) +
                    (1 + k * ((1 - k ^ n) / (1 - k))) * dist (T^[N x] x) x := by ring
            _ = k ^ (n + 1) * dist x (T^[m] x) +
                  (1 - k ^ (n + 1)) / (1 - k) * dist (T^[N x] x) x := by
                rw [← pow_succ', hfrac]

private lemma dist_iterate_le_orbitBoundOf {N : X → ℕ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hNpos : ∀ y, 0 < N y)
    (hNcontr : ∀ y n, 0 < n → dist (T^[N y] y) (T^[N y + n] y) ≤ k * dist y (T^[n] y))
    (x : X) (i : ℕ) : dist x (T^[i] x) ≤ orbitBoundOf k T N hNpos x := by
  have hN : 0 < N x := hNpos x
  have hdiv : i = (i / N x) * N x + i % N x := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod i (N x)).symm
  have hrem : i % N x < N x := Nat.mod_lt i hN
  have hpow0 : 0 ≤ k ^ (i / N x) := pow_nonneg hk0 _
  have hpow1 : k ^ (i / N x) ≤ 1 := pow_le_one₀ hk0 hk1.le
  have hremBound : dist x (T^[i % N x] x) ≤ orbitBoundOf k T N hNpos x :=
    dist_le_orbitBoundOf_of_lt k T hNpos x hrem
  have hstepBound : (1 - k)⁻¹ * dist (T^[N x] x) x ≤ orbitBoundOf k T N hNpos x :=
    inv_one_sub_mul_dist_le_orbitBoundOf k T hNpos x
  rw [hdiv]
  calc
    dist x (T^[(i / N x) * N x + i % N x] x)
        ≤ k ^ (i / N x) * dist x (T^[i % N x] x) +
            (1 - k ^ (i / N x)) / (1 - k) * dist (T^[N x] x) x :=
        dist_mul_step_add_le hk0 hk1 hNcontr x (i / N x) (i % N x)
    _ = k ^ (i / N x) * dist x (T^[i % N x] x) +
          (1 - k ^ (i / N x)) * ((1 - k)⁻¹ * dist (T^[N x] x) x) := by
        rw [div_eq_mul_inv]
        ring
    _ ≤ k ^ (i / N x) * orbitBoundOf k T N hNpos x +
          (1 - k ^ (i / N x)) * orbitBoundOf k T N hNpos x := by
        gcongr
    _ = orbitBoundOf k T N hNpos x := by ring

/-- **Lemma 1 (pointwise tail bound for explicit step witness)**: Along the recursive subsequence
$p_n$ generated by an explicit self-contraction witness $N : X \to \mathbb{N}$,
$\mathrm{dist}(T^{[p_n]} x, T^{[p_n + j]} x) \le k^n M_x$ for all $n, j \in \mathbb{N}_0$. -/
theorem dist_selfOrbitSeqOf_add_le {N : X → ℕ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hNpos : ∀ y, 0 < N y)
    (hNcontr : ∀ y n, 0 < n → dist (T^[N y] y) (T^[N y + n] y) ≤ k * dist y (T^[n] y))
    (x : X) :
    ∀ n j : ℕ,
      dist (T^[selfOrbitSeqOf T N x n] x) (T^[selfOrbitSeqOf T N x n + j] x) ≤
        k ^ n * orbitBoundOf k T N hNpos x
  | 0, j => by
    simpa using dist_iterate_le_orbitBoundOf hk0 hk1 hNpos hNcontr x j
  | n + 1, j => by
    set p := selfOrbitSeqOf T N x n
    set y := T^[p] x
    have hstep : selfOrbitSeqOf T N x (n + 1) = p + N y := rfl
    have hiter1 : T^[p + N y] x = T^[N y] y := by
      rw [add_comm p, iterate_add_apply]
    have hiter2 : T^[p + N y + j] x = T^[N y + j] y := by
      rw [add_assoc, add_comm p, iterate_add_apply]
    have hiter3 : T^[p + j] x = T^[j] y := by
      rw [add_comm p, iterate_add_apply]
    calc
      dist (T^[selfOrbitSeqOf T N x (n + 1)] x) (T^[selfOrbitSeqOf T N x (n + 1) + j] x)
          = dist (T^[N y] y) (T^[N y + j] y) := by rw [hstep, hiter1, hiter2]
      _ ≤ k * dist y (T^[j] y) := dist_step_add_le hNcontr y j
      _ = k * dist (T^[p] x) (T^[p + j] x) := by rw [hiter3]
      _ ≤ k * (k ^ n * orbitBoundOf k T N hNpos x) :=
          mul_le_mul_of_nonneg_left
            (dist_selfOrbitSeqOf_add_le hk0 hk1 hNpos hNcontr x n j) hk0
      _ = k ^ (n + 1) * orbitBoundOf k T N hNpos x := by ring

/-- **Lemma 1 (quantitative bound for explicit step witness)**: Along the recursive subsequence
$p_n$ generated by an explicit self-contraction witness $N : X \to \mathbb{N}$,
$\sup_{i \ge p_n} \mathrm{dist}(T^{[p_n]} x, T^{[i]} x) \le k^n M_x$. -/
theorem sSup_dist_selfOrbitSeqOf_le {N : X → ℕ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hNpos : ∀ y, 0 < N y)
    (hNcontr : ∀ y n, 0 < n → dist (T^[N y] y) (T^[N y + n] y) ≤ k * dist y (T^[n] y))
    (x : X) (n : ℕ) :
    sSup {d : ℝ | ∃ i ≥ selfOrbitSeqOf T N x n,
      d = dist (T^[selfOrbitSeqOf T N x n] x) (T^[i] x)} ≤
      k ^ n * orbitBoundOf k T N hNpos x := by
  refine csSup_le ⟨0, selfOrbitSeqOf T N x n, le_rfl, by simp⟩ ?_
  rintro d ⟨i, hi, rfl⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact dist_selfOrbitSeqOf_add_le hk0 hk1 hNpos hNcontr x n j

namespace IsUniversalIterativeContraction

/-- **Lemma 1 (quantitative bound)**: Along the recursive subsequence $p_n$,
$\sup_{i \ge p_n} \mathrm{dist}(T^{[p_n]} x, T^{[i]} x) \le k^n M_x$. -/
theorem sSup_dist_selfOrbitSequence_le (hT : IsUniversalIterativeContraction k T) (x : X) (n : ℕ) :
    sSup {d : ℝ | ∃ i ≥ hT.selfOrbitSequence x n,
      d = dist (T^[hT.selfOrbitSequence x n] x) (T^[i] x)} ≤ k ^ n * hT.orbitBound x :=
  sSup_dist_selfOrbitSeqOf_le hT.nonneg hT.lt_one hT.selfStep_pos
    (fun y m _ ↦ hT.dist_selfStep_add_le y m) x n

/-- **Lemma 1 (Cauchy property)**: For every $x \in X$, the Picard orbit $\{T^{[n]} x\}_{n \ge 0}$
is a Cauchy sequence. -/
theorem cauchySeq_iterate (hT : IsUniversalIterativeContraction k T) (x : X) :
    CauchySeq (fun n ↦ T^[n] x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k ^ n * hT.orbitBound x < ε / 2 := by
    by_cases hM : hT.orbitBound x = 0
    · exact ⟨0, by simp [hM, half_pos hε]⟩
    · have hMpos : 0 < hT.orbitBound x := lt_of_le_of_ne (hT.orbitBound_nonneg x) (Ne.symm hM)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hMpos) hT.lt_one
      exact ⟨n, (lt_div_iff₀ hMpos).mp hn⟩
  refine ⟨hT.selfOrbitSequence x n, fun i hi j hj ↦ ?_⟩
  obtain ⟨di, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨dj, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hbound : ∀ d, dist (T^[hT.selfOrbitSequence x n] x) (T^[hT.selfOrbitSequence x n + d] x) ≤
      k ^ n * hT.orbitBound x :=
    dist_selfOrbitSeqOf_add_le hT.nonneg hT.lt_one hT.selfStep_pos
      (fun y m _ ↦ hT.dist_selfStep_add_le y m) x n
  linarith [dist_triangle_left (T^[hT.selfOrbitSequence x n + di] x)
    (T^[hT.selfOrbitSequence x n + dj] x) (T^[hT.selfOrbitSequence x n] x), hbound di, hbound dj]

private noncomputable def pairStep (hT : IsUniversalIterativeContraction k T) (x y : X) : ℕ := by
  classical
  exact if hxy : x = y then 1 else Classical.choose (hT.exists_pair_iterate hxy)

private lemma pairStep_pos (hT : IsUniversalIterativeContraction k T) (x y : X) :
    0 < hT.pairStep x y := by
  classical
  dsimp [pairStep]; split_ifs with hxy
  · exact Nat.one_pos
  · exact (Classical.choose_spec (hT.exists_pair_iterate hxy)).1

private lemma dist_pairStep_le (hT : IsUniversalIterativeContraction k T) (x y : X) :
    dist (T^[hT.pairStep x y] x) (T^[hT.pairStep x y] y) ≤ k * dist x y := by
  classical
  dsimp [pairStep]; split_ifs with hxy
  · subst hxy; simp
  · exact (Classical.choose_spec (hT.exists_pair_iterate hxy)).2

private noncomputable def pairOrbitSequence (hT : IsUniversalIterativeContraction k T)
    (x y : X) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      hT.pairOrbitSequence x y n +
        hT.pairStep (T^[hT.pairOrbitSequence x y n] x) (T^[hT.pairOrbitSequence x y n] y)

private lemma pairOrbitSequence_strictMono (hT : IsUniversalIterativeContraction k T) (x y : X) :
    StrictMono (hT.pairOrbitSequence x y) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_add_of_pos_right (hT.pairStep_pos _ _)

private lemma dist_pairOrbitSequence_le (hT : IsUniversalIterativeContraction k T) (x y : X) :
    ∀ n : ℕ, dist (T^[hT.pairOrbitSequence x y n] x) (T^[hT.pairOrbitSequence x y n] y) ≤
      k ^ n * dist x y
  | 0 => by simp [pairOrbitSequence]
  | n + 1 => by
    set p := hT.pairOrbitSequence x y n
    set N := hT.pairStep (T^[p] x) (T^[p] y)
    calc
      dist (T^[p + N] x) (T^[p + N] y)
          = dist (T^[N] (T^[p] x)) (T^[N] (T^[p] y)) := by
            rw [add_comm p, iterate_add_apply, iterate_add_apply]
      _ ≤ k * dist (T^[p] x) (T^[p] y) := hT.dist_pairStep_le _ _
      _ ≤ k * (k ^ n * dist x y) :=
          mul_le_mul_of_nonneg_left (dist_pairOrbitSequence_le hT x y n) hT.nonneg
      _ = k ^ (n + 1) * dist x y := by ring

private lemma eq_of_tendsto_iterate (hT : IsUniversalIterativeContraction k T) {x y x' y' : X}
    (hx : Tendsto (fun n ↦ T^[n] x) atTop (𝓝 x'))
    (hy : Tendsto (fun n ↦ T^[n] y) atTop (𝓝 y')) : x' = y' := by
  have hq : Tendsto (hT.pairOrbitSequence x y) atTop atTop :=
    (hT.pairOrbitSequence_strictMono x y).tendsto_atTop
  have hpow : Tendsto (fun n ↦ k ^ n * dist x y) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hT.nonneg hT.lt_one).mul_const (dist x y)
  have hdistZero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ dist_nonneg) (hT.dist_pairOrbitSequence_le x y)
  exact dist_eq_zero.mp (tendsto_nhds_unique ((hx.comp hq).dist (hy.comp hq)) hdistZero)

/-- **Lemma 2**: On a nonempty complete metric space, if $T$ is a universal iterative contraction
map, there exists $\alpha \in X$ such that $\lim_{n \to \infty} T^{[n]} x = \alpha$ for every
$x \in X$. -/
theorem exists_forall_tendsto_iterate [CompleteSpace X] [Nonempty X]
    (hT : IsUniversalIterativeContraction k T) :
    ∃ α : X, ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate x₀)
  refine ⟨α, fun x ↦ ?_⟩
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate x)
  rwa [hT.eq_of_tendsto_iterate hx' hα] at hx'

/-- **Lemma 3**: On a complete metric space, if $T$ is a universal iterative contraction map and
$\lim_{n \to \infty} T^{[n]} x = \alpha$ for some $x \in X$, then $\alpha$ is a fixed point of
$T$. -/
theorem isFixedPt_of_tendsto_iterate [CompleteSpace X]
    (hT : IsUniversalIterativeContraction k T) {x α : X}
    (hα : Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α)) : IsFixedPt T α := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨α₀, hlim⟩ := hT.exists_forall_tendsto_iterate
  obtain rfl : α = α₀ := tendsto_nhds_unique hα (hlim x)
  have hlimα := hlim α
  set N := hT.selfStep α
  have hN : 0 < N := hT.selfStep_pos α
  have hshiftLim : Tendsto (fun n ↦ T^[N + n] α) atTop (𝓝 α) := by
    simpa only [add_comm N] using (tendsto_add_atTop_iff_nat N).mpr hlimα
  have hboundLim : Tendsto (fun n ↦ k * dist α (T^[n] α)) atTop (𝓝 0) := by
    simpa only [dist_self, mul_zero] using ((tendsto_const_nhds (x := α)).dist hlimα).const_mul k
  have hdistZero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hboundLim
    (fun _ ↦ dist_nonneg) (fun n ↦ hT.dist_selfStep_add_le α n)
  have hfixN : T^[N] α = α :=
    dist_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.dist hshiftLim) hdistZero)
  by_contra hnotfix
  have hcycle : ∀ m : ℕ, T^[m * N + 1] α = T α := fun m ↦
    Nat.rec (by simp) (fun m ih ↦ by
      rw [show (m + 1) * N + 1 = (m * N + 1) + N by ring, iterate_add_apply, hfixN, ih]) m
  have hmono : StrictMono (fun m : ℕ ↦ m * N + 1) :=
    strictMono_nat_of_lt_succ fun m ↦ by nlinarith
  have hconst : Tendsto (fun _ : ℕ ↦ T α) atTop (𝓝 α) := by
    simpa only [Function.comp_def, hcycle] using hlimα.comp hmono.tendsto_atTop
  exact hnotfix (tendsto_nhds_unique (tendsto_const_nhds (x := T α)) hconst)

end IsUniversalIterativeContraction

/-- **Corollary 1**: If a sequence $\{x_n\}_{n \ge 0}$ in a metric space converges to $x'$ and
$y \neq x'$, then $\inf\{\mathrm{dist}(y, x_n) : n \in \mathbb{N}_0,\, x_n \neq y\} > 0$. -/
theorem sInf_dist_pos_of_tendsto {u : ℕ → X} {x' y : X}
    (hu : Tendsto u atTop (𝓝 x')) (hy : y ≠ x') :
    0 < sInf {d : ℝ | ∃ n : ℕ, u n ≠ y ∧ d = dist y (u n)} := by
  classical
  let D : Set ℝ := {d : ℝ | ∃ n : ℕ, u n ≠ y ∧ d = dist y (u n)}
  set δ : ℝ := dist y x' / 2
  have hδ : 0 < δ := half_pos (dist_pos.mpr hy)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu δ hδ
  have htail : ∀ n ≥ N, δ ≤ dist y (u n) := fun n hn ↦ by
    linarith [hN n hn, dist_triangle y (u n) x', show dist y x' = 2 * δ by ring]
  have hDne : D.Nonempty := ⟨dist y (u N), N, fun heq ↦ by
    have := htail N le_rfl; rw [heq, dist_self] at this; linarith, rfl⟩
  let S₀ : Finset ℕ := (Finset.range N).filter (fun n ↦ u n ≠ y)
  by_cases hS₀ : S₀.Nonempty
  · set m : ℝ := S₀.inf' hS₀ (fun n ↦ dist y (u n))
    have hm : 0 < m := by
      rw [Finset.lt_inf'_iff]
      exact fun n hn ↦ dist_pos.mpr (Finset.mem_filter.mp hn).2.symm
    refine lt_of_lt_of_le (lt_min hδ hm) (le_csInf hDne ?_)
    rintro d ⟨n, hne, rfl⟩
    by_cases hnN : N ≤ n
    · exact (min_le_left δ m).trans (htail n hnN)
    · exact (min_le_right δ m).trans (Finset.inf'_le (fun j ↦ dist y (u j))
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hnN), hne⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hS₀
    refine lt_of_lt_of_le hδ (le_csInf hDne ?_)
    rintro d ⟨n, hne, rfl⟩
    refine htail n (Nat.le_of_not_lt fun hlt ↦ Finset.notMem_empty n ?_)
    rw [← hS₀]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne⟩

/-- **Lemma 4**: If $\alpha \in X$ is a fixed point of $T : X \to X$ on a metric space and
$\lim_{n \to \infty} T^{[n]} x = \alpha$ for all $x \in X$, then $T$ is a universal iterative
contraction map for every $k \in (0, 1)$. -/
theorem isUniversalIterativeContraction_of_tendsto_iterate {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    {T : X → X} {α : X} (hfix : IsFixedPt T α)
    (hlim : ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α)) :
    IsUniversalIterativeContraction k T := by
  have hshift : ∀ x y : X, y ≠ α →
      ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, dist (T^[N] y) (T^[N + n] x) ≤ k * dist y (T^[n] x) := by
    intro x y hy
    let D : Set ℝ := {d : ℝ | ∃ n : ℕ, T^[n] x ≠ y ∧ d = dist y (T^[n] x)}
    set M : ℝ := sInf D
    have hMpos : 0 < M := sInf_dist_pos_of_tendsto (hlim x) hy
    have hDbdd : BddBelow D := ⟨0, by rintro d ⟨n, _, rfl⟩; exact dist_nonneg⟩
    have heps : 0 < k * M / 2 := half_pos (mul_pos hk0 hMpos)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hlim x) (k * M / 2) heps
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hlim y) (k * M / 2) heps
    set N : ℕ := max (max N₁ N₂) 1
    refine ⟨N, lt_of_lt_of_le Nat.one_pos (le_max_right _ _), fun n ↦ ?_⟩
    by_cases hxn : T^[n] x = y
    · rw [iterate_add_apply, hxn, dist_self]; exact mul_nonneg hk0.le dist_nonneg
    · have hyDist := hN₂ N ((le_max_right N₁ N₂).trans (le_max_left _ 1))
      have hxDist : dist α (T^[N + n] x) < k * M / 2 := by
        rw [dist_comm]
        exact hN₁ (N +
          n) (((le_max_left N₁ N₂).trans (le_max_left _ 1)).trans (Nat.le_add_right N n))
      have hleKM : dist (T^[N] y) (T^[N + n] x) ≤ k * M := by
        linarith [dist_triangle (T^[N] y) α (T^[N + n] x)]
      exact hleKM.trans (mul_le_mul_of_nonneg_left (csInf_le hDbdd ⟨n, hxn, rfl⟩) hk0.le)
  refine ⟨hk0.le, hk1, ?_, ?_⟩
  · intro x y hxy
    by_cases hy : y = α
    · subst y
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hlim x) (k * dist x α)
        (mul_pos hk0 (dist_pos.mpr hxy))
      refine ⟨max N₀ 1, lt_of_lt_of_le Nat.one_pos (le_max_right _ _), ?_⟩
      rw [hfix.iterate (max N₀ 1)]
      exact (hN₀ (max N₀ 1) (le_max_left _ _)).le
    · obtain ⟨N, hN, hbound⟩ := hshift x y hy
      exact ⟨N, hN, by simpa only [add_zero, iterate_zero, id_eq, dist_comm] using hbound 0⟩
  · intro x
    by_cases hx : x = α
    · subst x
      refine ⟨1, Nat.one_pos, fun n _ ↦ ?_⟩
      rw [hfix.iterate 1, hfix.iterate (1 + n), dist_self]
      exact mul_nonneg hk0.le dist_nonneg
    · obtain ⟨N, hN, hbound⟩ := hshift x x hx
      exact ⟨N, hN, fun n _ ↦ hbound n⟩

end AuxiliaryResults

section MainTheorems

variable {X : Type*} [MetricSpace X]

/-- **Theorem 5**: On a nonempty complete metric space $(X, \rho)$, for any $k \in (0, 1)$, a
self-map $T : X \to X$ is a universal iterative contraction with constant $k$ if and only if
$T$ has a unique fixed point $\alpha \in X$ and $\lim_{n \to \infty} T^{[n]} x = \alpha$ for
every $x \in X$. -/
theorem universalIterativeContraction_iff_existsUnique_fixedPt [CompleteSpace X] [Nonempty X]
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (T : X → X) :
    IsUniversalIterativeContraction k T ↔
      ∃ α : X, IsFixedPt T α ∧ (∀ β : X, IsFixedPt T β → β = α) ∧
        ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α) := by
  constructor
  · intro hT
    obtain ⟨α, hlim⟩ := hT.exists_forall_tendsto_iterate
    refine ⟨α, hT.isFixedPt_of_tendsto_iterate (hlim α), fun β hβ ↦ ?_, hlim⟩
    have hβlim : Tendsto (fun n ↦ T^[n] β) atTop (𝓝 β) := by
      simpa only [show (fun n ↦ T^[n] β) = fun _ ↦ β from funext fun n ↦ (hβ.iterate n).eq] using
        (tendsto_const_nhds (x := β) (f := atTop))
    exact tendsto_nhds_unique hβlim (hlim β)
  · rintro ⟨α, hfix, _, hlim⟩
    exact isUniversalIterativeContraction_of_tendsto_iterate hk0 hk1 hfix hlim

/-- **Theorem 6**: On a metric space $(X, \rho)$, for any $k \in (0, 1)$, there exists a closed
cover $\mathcal{C}$ of $X$ such that every $S \in \mathcal{C}$ is $T$-invariant, complete, and
such that $T|_S$ is a universal iterative contraction with constant $k$, if and only if for every
$x \in X$ the sequence $\{T^{[n]} x\}_{n \ge 0}$ converges to a fixed point of $T$ in $X$. -/
theorem exists_closed_cover_universalIterativeContraction_iff
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (T : X → X) :
    (∃ 𝒞 : Set (Set X), ⋃₀ 𝒞 = Set.univ ∧
        ∀ S ∈ 𝒞, IsClosed S ∧
          ∃ hS : Set.MapsTo T S S, IsComplete S ∧
            IsUniversalIterativeContraction k (hS.restrict T S S)) ↔
      ∀ x : X, ∃ α : X, IsFixedPt T α ∧ Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α) := by
  constructor
  · rintro ⟨𝒞, hcov, h𝒞⟩ x
    obtain ⟨S, hS𝒞, hxS⟩ := Set.mem_sUnion.mp (by rw [hcov]; exact Set.mem_univ x)
    obtain ⟨_, hmap, hcomp, hrestr⟩ := h𝒞 S hS𝒞
    have : CompleteSpace S := hcomp.completeSpace_coe
    have : Nonempty S := ⟨⟨x, hxS⟩⟩
    obtain ⟨α, hαfix, _, hαlim⟩ :=
      (universalIterativeContraction_iff_existsUnique_fixedPt hk0 hk1
        (hmap.restrict T S S)).mp hrestr
    refine ⟨α.1, congrArg Subtype.val hαfix, ?_⟩
    have hval : (fun n ↦ T^[n] x) = fun n ↦ ((hmap.restrict T S S)^[n] ⟨x, hxS⟩).1 := by
      ext n; induction n with
      | zero => rfl
      | succ n ih => simp only [iterate_succ_apply', MapsTo.val_restrict_apply, ih]
    rw [hval]
    exact (continuous_subtype_val.tendsto α).comp (hαlim ⟨x, hxS⟩)
  · intro hconv
    choose l hlfix hllim using hconv
    let S : X → Set X := fun x ↦ Set.range (fun n : ℕ ↦ T^[n] x) ∪ {l x}
    refine ⟨Set.range S, by
      ext x; simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_univ, iff_true]
      exact ⟨x, Or.inl ⟨0, rfl⟩⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hmap : Set.MapsTo T (S x) (S x) := by
      rintro y (⟨n, rfl⟩ | rfl)
      · exact Or.inl ⟨n + 1, iterate_succ_apply' T n x⟩
      · exact Or.inr (hlfix x).eq
    have hcomp : IsCompact (S x) := by
      classical
      rw [isCompact_iff_finite_subcover]
      intro ι U hUopen hUcov
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hUcov (Or.inr rfl))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((hllim x).eventually ((hUopen i₀).mem_nhds hi₀))
      have hfin : ∀ n ∈ Finset.range N, ∃ i : ι, T^[n] x ∈ U i := fun n _ ↦
        Set.mem_iUnion.mp (hUcov (Or.inl ⟨n, rfl⟩))
      choose idx hidx using hfin
      refine ⟨insert i₀ ((Finset.range N).attach.image fun j ↦ idx j.1 j.2), ?_⟩
      rintro y (⟨n, rfl⟩ | rfl)
      · by_cases hnN : N ≤ n
        · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hN n hnN⟩
        · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hnN)
          exact Set.mem_iUnion₂.mpr ⟨idx n hmem, Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⟨n, hmem⟩, Finset.mem_attach _ _, rfl⟩), hidx n hmem⟩
      · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
    refine ⟨hcomp.isClosed, hmap, hcomp.isComplete,
      isUniversalIterativeContraction_of_tendsto_iterate hk0 hk1
        (α := ⟨l x, Or.inr rfl⟩) (Subtype.ext (hlfix x)) ?_⟩
    rintro ⟨u, hu⟩
    rw [tendsto_subtype_rng]
    have hval : (fun n ↦ ((hmap.restrict T (S x) (S x))^[n] ⟨u, hu⟩).1) = fun n ↦ T^[n] u := by
      ext n; induction n with
      | zero => rfl
      | succ n ih => simp only [iterate_succ_apply', MapsTo.val_restrict_apply, ih]
    rw [hval]
    rcases hu with ⟨m, rfl⟩ | rfl
    · simpa only [show (fun n ↦ T^[n] (T^[m] x)) = fun n ↦ T^[n + m] x from
        funext fun n ↦ (iterate_add_apply T n m x).symm] using
        (tendsto_add_atTop_iff_nat m).mpr (hllim x)
    · simpa only [show (fun n ↦ T^[n] (l x)) = fun _ ↦ l x from
        funext fun n ↦ ((hlfix x).iterate n).eq] using tendsto_const_nhds

/-- **Theorem 7 (subsequence error estimate for explicit step witness)**: For an explicit
self-contraction witness $N : X \to \mathbb{N}$ with constant $k \in [0, 1)$, if
$\alpha = \lim_{n \to \infty} T^{[n]} x$, then
$\mathrm{dist}(\alpha, T^{[p_n]} x) \le k^n M_x$ for every $n \in \mathbb{N}_0$. -/
theorem dist_fixedPt_selfOrbitSeqOf_le {k : ℝ} {T : X → X} {N : X → ℕ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hNpos : ∀ y, 0 < N y)
    (hNcontr : ∀ y n, 0 < n → dist (T^[N y] y) (T^[N y + n] y) ≤ k * dist y (T^[n] y))
    {x α : X} (hα : Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α)) (n : ℕ) :
    dist α (T^[selfOrbitSeqOf T N x n] x) ≤ k ^ n * orbitBoundOf k T N hNpos x := by
  have hshift : Tendsto (fun j ↦ T^[selfOrbitSeqOf T N x n + j] x) atTop (𝓝 α) := by
    simpa only [add_comm (selfOrbitSeqOf T N x n)] using
      (tendsto_add_atTop_iff_nat (selfOrbitSeqOf T N x n)).mpr hα
  have hdistLim :
      Tendsto (fun j ↦ dist (T^[selfOrbitSeqOf T N x n] x) (T^[selfOrbitSeqOf T N x n + j] x))
        atTop (𝓝 (dist (T^[selfOrbitSeqOf T N x n] x) α)) :=
    tendsto_const_nhds.dist hshift
  rw [dist_comm]
  exact le_of_tendsto' hdistLim fun j ↦
    dist_selfOrbitSeqOf_add_le hk0 hk1 hNpos hNcontr x n j

/-- **Theorem 7 (pointwise tail error estimate for explicit step witness)**: Under the hypotheses
of Theorem 7 for an explicit self-contraction witness $N : X \to \mathbb{N}$,
$\mathrm{dist}(\alpha, T^{[i]} x) \le 2 k^n M_x$ for every $i \ge p_n$. -/
theorem dist_fixedPt_iterate_of_le {k : ℝ} {T : X → X} {N : X → ℕ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hNpos : ∀ y, 0 < N y)
    (hNcontr : ∀ y n, 0 < n → dist (T^[N y] y) (T^[N y + n] y) ≤ k * dist y (T^[n] y))
    {x α : X} (hα : Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α)) (n : ℕ) :
    ∀ i ≥ selfOrbitSeqOf T N x n,
      dist α (T^[i] x) ≤ 2 * k ^ n * orbitBoundOf k T N hNpos x := by
  intro i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h1 := dist_fixedPt_selfOrbitSeqOf_le hk0 hk1 hNpos hNcontr hα n
  have h2 := dist_selfOrbitSeqOf_add_le hk0 hk1 hNpos hNcontr x n j
  calc
    dist α (T^[selfOrbitSeqOf T N x n + j] x)
        ≤ dist α (T^[selfOrbitSeqOf T N x n] x) +
            dist (T^[selfOrbitSeqOf T N x n] x) (T^[selfOrbitSeqOf T N x n + j] x) :=
        dist_triangle _ _ _
    _ ≤ k ^ n * orbitBoundOf k T N hNpos x + k ^ n * orbitBoundOf k T N hNpos x :=
        add_le_add h1 h2
    _ = 2 * k ^ n * orbitBoundOf k T N hNpos x := by ring

/-- **Theorem 7 (tail supremum error estimate for explicit step witness)**: Under the hypotheses
of Theorem 7 for an explicit self-contraction witness $N : X \to \mathbb{N}$,
$\sup_{i \ge p_n} \mathrm{dist}(\alpha, T^{[i]} x) \le 2 k^n M_x$ for every $n \in \mathbb{N}_0$. -/
theorem sSup_dist_fixedPt_iterate_of_le {k : ℝ} {T : X → X} {N : X → ℕ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hNpos : ∀ y, 0 < N y)
    (hNcontr : ∀ y n, 0 < n → dist (T^[N y] y) (T^[N y + n] y) ≤ k * dist y (T^[n] y))
    {x α : X} (hα : Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α)) (n : ℕ) :
    sSup {d : ℝ | ∃ i ≥ selfOrbitSeqOf T N x n, d = dist α (T^[i] x)} ≤
      2 * k ^ n * orbitBoundOf k T N hNpos x := by
  refine csSup_le ⟨dist α (T^[selfOrbitSeqOf T N x n] x),
    selfOrbitSeqOf T N x n, le_rfl, rfl⟩ ?_
  rintro d ⟨i, hi, rfl⟩
  exact dist_fixedPt_iterate_of_le hk0 hk1 hNpos hNcontr hα n i hi

/-- **Theorem 7 (subsequence error estimate)**: On a metric space, if $T$ is a
universal iterative contraction map with constant $k$ and $\alpha = \lim_{n \to \infty} T^{[n]} x$,
then $\mathrm{dist}(\alpha, T^{[p_n]} x) \le k^n M_x$ for every $n \in \mathbb{N}_0$. -/
theorem IsUniversalIterativeContraction.dist_fixedPt_selfOrbitSequence_le
    {k : ℝ} {T : X → X} (hT : IsUniversalIterativeContraction k T) {x α : X}
    (hα : Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α)) (n : ℕ) :
    dist α (T^[hT.selfOrbitSequence x n] x) ≤ k ^ n * hT.orbitBound x :=
  dist_fixedPt_selfOrbitSeqOf_le hT.nonneg hT.lt_one hT.selfStep_pos
    (fun y m _ ↦ hT.dist_selfStep_add_le y m) hα n

/-- **Theorem 7 (tail supremum error estimate)**: Under the hypotheses of Theorem 7,
$\sup_{i \ge p_n} \mathrm{dist}(\alpha, T^{[i]} x) \le 2 k^n M_x$ for every $n \in \mathbb{N}_0$. -/
theorem IsUniversalIterativeContraction.sSup_dist_fixedPt_iterate_le
    {k : ℝ} {T : X → X} (hT : IsUniversalIterativeContraction k T) {x α : X}
    (hα : Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α)) (n : ℕ) :
    sSup {d : ℝ | ∃ i ≥ hT.selfOrbitSequence x n, d = dist α (T^[i] x)} ≤
      2 * k ^ n * hT.orbitBound x :=
  sSup_dist_fixedPt_iterate_of_le hT.nonneg hT.lt_one hT.selfStep_pos
    (fun y m _ ↦ hT.dist_selfStep_add_le y m) hα n

end MainTheorems

end Papers.arxiv_2601_10669
