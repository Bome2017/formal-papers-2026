module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper De Bock, "Computing lower
   expectations with respect to total variation distance and chi-squared divergence balls",
   arXiv:2605.30091, https://arxiv.org/abs/2605.30091. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# General Setting for Lower Expectations over Divergence Balls

This module formalizes the general finite-space setting of Jasper De Bock, *"Computing lower
expectations with respect to total variation distance and chi-squared divergence balls"*
(`arXiv:2605.30091`): expectations $E_p(f)$, lower expectations $\underline{E}_{\mathcal{M}}(f)$,
divergence balls $B_d(p, \delta)$ over probability mass functions (`ProbabilityTheory.IsProbDist`),
compactness of the probability simplex, attainment of lower expectations on compact ambiguity sets,
and monotone enumeration of a finite space with respect to $f$.

## Main declarations

- `Papers.arxiv_2605_30091.expectation`: expectation
  $E_p(f) = \sum_{x \in \mathcal{X}} p(x) f(x)$.
- `Papers.arxiv_2605_30091.lowerExpectation`: lower expectation
  $\underline{E}_{\mathcal{M}}(f) = \inf_{p \in \mathcal{M}} E_p(f)$.
- `Papers.arxiv_2605_30091.divergenceBall`: divergence ball
  $B_d(p, \delta) = \{q \in \Sigma_{\mathcal{X}} \mid d(q, p) \le \delta\}$.
- `Papers.arxiv_2605_30091.sortedEquiv`: canonical sorting equivalence
  $\mathrm{Fin}\,|\mathcal{X}| \simeq \mathcal{X}$ making $f \circ e$ monotone.
- `Papers.arxiv_2605_30091.abel_sum_nonneg`: Abel summation lower-bound lemma used in
  total-variation optimality.

## Source correspondence

Corresponds to Section 2 (`General setting`) of `lowerexpectations.tex` (`arXiv:2605.30091`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2605_30091

section ExpectationAndBalls

variable {X : Type*} [Fintype X]

/-- The expectation $E_p(f) = \sum_{x \in \mathcal{X}} p(x) f(x)$ of a real-valued function $f$
with respect to weights $p : \mathcal{X} \to \mathbb{R}$. -/
noncomputable def expectation (p f : X → ℝ) : ℝ :=
  ∑ x : X, p x * f x

/-- Unfolding formula for `expectation`. -/
lemma expectation_def (p f : X → ℝ) :
    expectation p f = ∑ x : X, p x * f x :=
  rfl

/-- Evaluation formula for `expectation`. -/
@[simp, grind =]
lemma expectation_apply (p f : X → ℝ) :
    expectation p f = ∑ x : X, p x * f x :=
  rfl

/-- Expectation of a constant function under a probability distribution equals that constant. -/
lemma expectation_const {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p) (c : ℝ) :
    expectation p (fun _ ↦ c) = c := by
  rw [expectation_apply, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- Expectation is monotone in the integrand under nonnegative weights. -/
lemma expectation_le_expectation {p f g : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hfg : ∀ x, f x ≤ g x) :
    expectation p f ≤ expectation p g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) (hp x)

/-- Expectation is linear in the probability weights. -/
lemma expectation_add_weights (p q f : X → ℝ) :
    expectation (p + q) f = expectation p f + expectation q f := by
  simp [expectation_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar-multiplication rule in the probability weights for `expectation`. -/
lemma expectation_smul_weights (a : ℝ) (p f : X → ℝ) :
    expectation (a • p) f = a * expectation p f := by
  simp [expectation_apply, mul_assoc, Finset.mul_sum]

/-- Lower bound of `expectation p f` by the minimum of `f` on nonempty finite spaces. -/
lemma inf'_le_expectation [Nonempty X] {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (f : X → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f ≤ expectation p f := by
  calc
    Finset.univ.inf' Finset.univ_nonempty f
      = expectation p (fun _ ↦ Finset.univ.inf' Finset.univ_nonempty f) :=
          (expectation_const hp _).symm
    _ ≤ expectation p f :=
          expectation_le_expectation hp.nonneg fun x ↦ Finset.inf'_le f (Finset.mem_univ x)

/-- Upper bound of `expectation p f` by the maximum of `f` on nonempty finite spaces. -/
lemma expectation_le_sup' [Nonempty X] {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (f : X → ℝ) :
    expectation p f ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  calc
    expectation p f
      ≤ expectation p (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty f) :=
          expectation_le_expectation hp.nonneg fun x ↦ Finset.le_sup' f (Finset.mem_univ x)
    _ = Finset.univ.sup' Finset.univ_nonempty f := expectation_const hp _

/-- Continuity of `p ↦ expectation p f` on `X → ℝ` in the product topology. -/
@[fun_prop]
lemma continuous_expectation (f : X → ℝ) : Continuous (fun p : X → ℝ ↦ expectation p f) := by
  simp only [expectation_def]
  fun_prop

/-- The lower expectation $\underline{E}_{\mathcal{M}}(f) = \inf_{p \in \mathcal{M}} E_p(f)$
of $f : \mathcal{X} \to \mathbb{R}$ with respect to a set $\mathcal{M}$ of distributions. -/
noncomputable def lowerExpectation (M : Set (X → ℝ)) (f : X → ℝ) : ℝ :=
  sInf ((fun p ↦ expectation p f) '' M)

/-- Unfolding formula for `lowerExpectation`. -/
lemma lowerExpectation_def (M : Set (X → ℝ)) (f : X → ℝ) :
    lowerExpectation M f = sInf ((fun p ↦ expectation p f) '' M) :=
  rfl

/-- For any subset of the probability simplex on a nonempty finite type, the set of expected
values `{expectation p f | p ∈ M}` is bounded below. -/
lemma bddBelow_expectation_image [Nonempty X] {M : Set (X → ℝ)}
    (hM : ∀ p ∈ M, ProbabilityTheory.IsProbDist p) (f : X → ℝ) :
    BddBelow ((fun p ↦ expectation p f) '' M) :=
  ⟨Finset.univ.inf' Finset.univ_nonempty f, by
    rintro _ ⟨p, hp, rfl⟩
    exact inf'_le_expectation (hM p hp) f⟩

/-- For any member $p \in \mathcal{M}$ of a probability ambiguity set, the lower expectation is at
most $E_p(f)$. -/
lemma lowerExpectation_le_expectation [Nonempty X] {M : Set (X → ℝ)}
    (hM : ∀ p ∈ M, ProbabilityTheory.IsProbDist p) {p : X → ℝ} (hp : p ∈ M) (f : X → ℝ) :
    lowerExpectation M f ≤ expectation p f :=
  csInf_le (bddBelow_expectation_image hM f) ⟨p, hp, rfl⟩

/-- Every common lower bound on $E_p(f)$ over a nonempty set $\mathcal{M}$ bounds
`lowerExpectation M f` from below. -/
lemma le_lowerExpectation_of_forall {M : Set (X → ℝ)} (hMne : M.Nonempty) (f : X → ℝ)
    {c : ℝ} (hc : ∀ p ∈ M, c ≤ expectation p f) :
    c ≤ lowerExpectation M f :=
  le_csInf (hMne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hc p hp)

/-- Antitonicity of `lowerExpectation M f` in the ambiguity set `M` (on nonempty probability sets).
-/
lemma lowerExpectation_antitone [Nonempty X] {M₁ M₂ : Set (X → ℝ)} (hM₁ : M₁.Nonempty)
    (hM₂ : ∀ p ∈ M₂, ProbabilityTheory.IsProbDist p) (hsub : M₁ ⊆ M₂) (f : X → ℝ) :
    lowerExpectation M₂ f ≤ lowerExpectation M₁ f :=
  le_lowerExpectation_of_forall hM₁ f fun _ hp ↦
    lowerExpectation_le_expectation hM₂ (hsub hp) f

/-- If $p^* \in \mathcal{M}$ minimizes $q \mapsto E_q(f)$ on $\mathcal{M}$, then
`lowerExpectation M f = expectation p^* f`. -/
lemma lowerExpectation_eq_expectation_of_isMinOn [Nonempty X] {M : Set (X → ℝ)}
    (hM : ∀ p ∈ M, ProbabilityTheory.IsProbDist p) {p : X → ℝ} (hp : p ∈ M) (f : X → ℝ)
    (hmin : IsMinOn (fun q ↦ expectation q f) M p) :
    lowerExpectation M f = expectation p f :=
  le_antisymm (lowerExpectation_le_expectation hM hp f)
    (le_lowerExpectation_of_forall ⟨p, hp⟩ f fun _ hq ↦ hmin hq)

/-- The set of all finite probability distributions $\{p : \mathcal{X} \to \mathbb{R} \mid
\mathrm{IsProbDist}\,p\}$ is compact in the product topology. -/
lemma isCompact_isProbDist : IsCompact {p : X → ℝ | ProbabilityTheory.IsProbDist p} := by
  have heq : {p : X → ℝ | ProbabilityTheory.IsProbDist p} =
      (⋂ x : X, {p : X → ℝ | 0 ≤ p x}) ∩ {p : X → ℝ | ∑ x : X, p x = 1} := by
    ext p
    simp [ProbabilityTheory.isProbDist_iff]
  have hclosed : IsClosed {p : X → ℝ | ProbabilityTheory.IsProbDist p} := by
    rw [heq]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact (isCompact_univ_pi fun _ : X ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed fun _ hp x _ ↦ hp.mem_Icc x

/-- On any nonempty compact ambiguity set $\mathcal{M}$, the infimum defining `lowerExpectation M f`
is attained at some $p^* \in \mathcal{M}$. -/
lemma exists_isMinOn_expectation_of_isCompact {M : Set (X → ℝ)} (hMc : IsCompact M)
    (hMne : M.Nonempty) (f : X → ℝ) :
    ∃ p ∈ M, IsMinOn (fun q ↦ expectation q f) M p :=
  hMc.exists_isMinOn hMne (continuous_expectation f).continuousOn

/-- The divergence ball $B_d(p, \delta) = \{q \in \Sigma_{\mathcal{X}} \mid d(q, p) \le \delta\}$
around $p$ of radius $\delta$ with respect to divergence $d$. -/
def divergenceBall (d : (X → ℝ) → (X → ℝ) → ℝ) (p : X → ℝ) (δ : ℝ) : Set (X → ℝ) :=
  {q | ProbabilityTheory.IsProbDist q ∧ d q p ≤ δ}

/-- Unfolding formula for `divergenceBall`. -/
lemma divergenceBall_def (d : (X → ℝ) → (X → ℝ) → ℝ) (p : X → ℝ) (δ : ℝ) :
    divergenceBall d p δ = {q | ProbabilityTheory.IsProbDist q ∧ d q p ≤ δ} :=
  rfl

/-- Membership characterization for `divergenceBall`. -/
@[simp, grind =]
lemma mem_divergenceBall_iff {d : (X → ℝ) → (X → ℝ) → ℝ} {p q : X → ℝ} {δ : ℝ} :
    q ∈ divergenceBall d p δ ↔ ProbabilityTheory.IsProbDist q ∧ d q p ≤ δ :=
  Iff.rfl

/-- Monotonicity of `divergenceBall` in the radius $\delta$. -/
lemma divergenceBall_mono {d : (X → ℝ) → (X → ℝ) → ℝ} {p : X → ℝ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    divergenceBall d p δ₁ ⊆ divergenceBall d p δ₂ :=
  fun _ hq ↦ ⟨hq.1, hq.2.trans hδ⟩

/-- Every probability distribution $p$ belongs to `divergenceBall d p δ` whenever
$d(p, p) \le \delta$. -/
lemma self_mem_divergenceBall {d : (X → ℝ) → (X → ℝ) → ℝ} {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {δ : ℝ} (hdiag : d p p ≤ δ) :
    p ∈ divergenceBall d p δ :=
  ⟨hp, hdiag⟩

end ExpectationAndBalls

section SortingAndHelpers

variable {X : Type*}

/-- Canonical bijection `Fin (Fintype.card X) ≃ X` ordering the elements of a finite type $X$
so that $f \circ \mathrm{sortedEquiv}\,f$ is non-decreasing. -/
noncomputable def sortedEquiv [Fintype X] (f : X → ℝ) : Fin (Fintype.card X) ≃ X :=
  (Tuple.sort (f ∘ (Fintype.equivFin X).symm)).trans (Fintype.equivFin X).symm

/-- Unfolding formula for `sortedEquiv`. -/
lemma sortedEquiv_def [Fintype X] (f : X → ℝ) :
    sortedEquiv f = (Tuple.sort (f ∘ (Fintype.equivFin X).symm)).trans (Fintype.equivFin X).symm :=
  rfl

/-- Composition with `sortedEquiv f` yields a monotone function `Fin (Fintype.card X) → ℝ`. -/
lemma monotone_comp_sortedEquiv [Fintype X] (f : X → ℝ) : Monotone (f ∘ sortedEquiv f) := by
  have heq : f ∘ sortedEquiv f =
      (f ∘ (Fintype.equivFin X).symm) ∘ Tuple.sort (f ∘ (Fintype.equivFin X).symm) :=
    rfl
  rw [heq]
  exact Tuple.monotone_sort _

/-- Reindexing an expectation by an equivalence $e : \mathrm{Fin}\,n \simeq \mathcal{X}$. -/
lemma expectation_eq_sum_comp [Fintype X] {n : ℕ} (e : Fin n ≃ X) (p f : X → ℝ) :
    expectation p f = ∑ i : Fin n, p (e i) * f (e i) := by
  rw [expectation_apply]
  exact (Equiv.sum_comp e fun x ↦ p x * f x).symm

/-- Abel summation lower bound: if $d : \mathrm{Fin}\,n \to \mathbb{R}$ sums to $0$, every prefix
sum $\sum_{j \le k} d_j$ is nonpositive, and $g : \mathrm{Fin}\,n \to \mathbb{R}$ is monotone,
then $0 \le \sum_{i} d_i g_i$. -/
lemma abel_sum_nonneg {n : ℕ} {d g : Fin n → ℝ} (hsum : ∑ i : Fin n, d i = 0)
    (hpref : ∀ k : Fin n, ∑ j : Fin n with j ≤ k, d j ≤ 0) (hg : Monotone g) :
    0 ≤ ∑ i : Fin n, d i * g i := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    let d' : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then d ⟨k, hk⟩ else 0
    let g' : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then g ⟨k, hk⟩ else 0
    let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), d' j
    have hS_eq : ∀ k : Fin (m + 1), S k.1 = ∑ j : Fin (m + 1) with j ≤ k, d j := by
      intro k
      dsimp only [S]
      have hflt : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ k) =
          (Finset.range (k.1 + 1)).attach.map
            ⟨fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp j.2) k.isLt⟩,
              fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff, Fin.le_def]
        refine ⟨fun hj ↦ ⟨j.1, Nat.lt_succ_of_le hj, rfl⟩, ?_⟩
        rintro ⟨a, ha, rfl⟩
        exact Nat.lt_succ_iff.mp ha
      rw [hflt, Finset.sum_map, ← Finset.sum_attach (Finset.range (k.1 + 1)) d']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjlt : j.1 < m + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.mp j.2) k.isLt
      exact dite_eq_left hjlt
    have hS_le : ∀ k : ℕ, k ≤ m → S k ≤ 0 := fun k hk ↦ by
      rw [hS_eq ⟨k, Nat.lt_succ_of_le hk⟩]
      exact hpref ⟨k, Nat.lt_succ_of_le hk⟩
    have hS_last : S m = 0 := by
      rw [hS_eq ⟨m, Nat.lt_succ_self m⟩]
      have huniv : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ ⟨m, Nat.lt_succ_self m⟩) =
          Finset.univ := by
        ext j
        simp [Fin.le_def, Nat.lt_succ_iff.mp j.isLt]
      rw [huniv, hsum]
    have hid : ∀ k : ℕ,
        ∑ i ∈ Finset.range (k + 1), d' i * g' i =
          S k * g' k - ∑ j ∈ Finset.range k, S j * (g' (j + 1) - g' j) := by
      intro k
      induction k with
      | zero => simp [S]
      | succ k ih =>
        have hSk : d' (k + 1) = S (k + 1) - S k := by
          simp [S, Finset.sum_range_succ]
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hSk]
        ring
    have hsum_eq : ∑ i : Fin (m + 1), d i * g i = ∑ i ∈ Finset.range (m + 1), d' i * g' i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ d' i * g' i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [d', g', Nat.lt_succ_iff.mp i.isLt]
    rw [hsum_eq, hid m, hS_last, zero_mul, zero_sub, neg_nonneg]
    refine Finset.sum_nonpos fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    have hj0 : j < m + 1 := Nat.lt_succ_of_lt hjlt
    have hj1 : j + 1 < m + 1 := Nat.add_lt_add_right hjlt 1
    have hmono : 0 ≤ g' (j + 1) - g' j := by
      simp only [g', hj0, hj1, dite_true, sub_nonneg]
      exact hg (Fin.mk_le_mk.mpr (Nat.le_succ j))
    exact mul_nonpos_of_nonpos_of_nonneg (hS_le j hjlt.le) hmono

end SortingAndHelpers

end Papers.arxiv_2605_30091
