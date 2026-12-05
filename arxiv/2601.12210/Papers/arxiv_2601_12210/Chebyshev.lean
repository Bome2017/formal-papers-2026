module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
"Solvability of the Output Corridor Control Problem by Pulse-Modulated Feedback",
arXiv:2601.12210 (v2), https://arxiv.org/abs/2601.12210.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2601_12210/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Exponential Polynomial Root Bound (Chebyshev System Lemma)

This module formalizes exponential polynomials
$$\varrho(t) = \sum_{j=1}^n c_j \mathrm{e}^{t \alpha_j}$$
and proves the root bound from the theory of Chebyshev systems: when the exponents
$\alpha_1, \ldots, \alpha_n \in \mathbb{R}$ are pairwise distinct and $\sum_{i=1}^n |c_i| > 0$,
the equation $\varrho(t) = 0$ has at most $n - 1$ real solutions.

## Main declarations

* `Papers.arxiv_2601_12210.expPoly`: the exponential polynomial
  $\varrho(t) = \sum_{j=1}^n c_j \mathrm{e}^{t \alpha_j}$.
* `Papers.arxiv_2601_12210.hasDerivAt_expPoly`: the derivative of `expPoly α c` at `t` is
  `expPoly α (fun j ↦ c j * α j) t`.
* `Papers.arxiv_2601_12210.sum_abs_pos_iff_exists_ne_zero`: $\sum_{i=1}^n |c_i| > 0$ holds if
  and only if at least one coefficient $c_i$ is nonzero.
* `Papers.arxiv_2601_12210.card_roots_expPoly_le`: any finite set of real roots of a
  nontrivial exponential polynomial with pairwise distinct exponents has cardinality at most
  $n - 1$.
* `Papers.arxiv_2601_12210.finite_roots_expPoly`: the set of real roots of a nontrivial
  exponential polynomial with pairwise distinct exponents is finite.
* `Papers.arxiv_2601_12210.ncard_roots_expPoly_le`: the number of real roots of a nontrivial
  exponential polynomial with pairwise distinct exponents is at most $n - 1$.
* `Papers.arxiv_2601_12210.eq_or_eq_of_expPoly_fin3_eq_zero`: a nontrivial 3-term exponential
  polynomial with pairwise distinct exponents that vanishes at two distinct real points
  $t_1 \ne t_2$ has no other real roots.

## Source correspondence

* `Papers.arxiv_2601_12210.card_roots_expPoly_le`,
  `Papers.arxiv_2601_12210.finite_roots_expPoly`,
  `Papers.arxiv_2601_12210.ncard_roots_expPoly_le`: Lemma 1 (`\label{lem:chebysh}`,
  Section 6.1 of `solvability-arxiv.tex`).
-/

public section

namespace Papers.arxiv_2601_12210

/-- The exponential polynomial $\varrho(t) = \sum_{j=1}^n c_j \mathrm{e}^{t \alpha_j}$
associated with exponent vector $\alpha : \mathrm{Fin}\, n \to \mathbb{R}$ and coefficient vector
$c : \mathrm{Fin}\, n \to \mathbb{R}$. -/
noncomputable def expPoly {n : ℕ} (α c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin n, c j * Real.exp (t * α j)

/-- Unfolding equation for `expPoly` as a function of $t$. -/
theorem expPoly_def {n : ℕ} (α c : Fin n → ℝ) :
    expPoly α c = fun t ↦ ∑ j : Fin n, c j * Real.exp (t * α j) := by
  rfl

@[simp, grind =]
theorem expPoly_apply {n : ℕ} (α c : Fin n → ℝ) (t : ℝ) :
    expPoly α c t = ∑ j : Fin n, c j * Real.exp (t * α j) := by
  rfl

/-- The derivative of the exponential polynomial $\sum_{j=1}^n c_j \mathrm{e}^{t \alpha_j}$ at $t$
is the exponential polynomial $\sum_{j=1}^n (c_j \alpha_j) \mathrm{e}^{t \alpha_j}$. -/
theorem hasDerivAt_expPoly {n : ℕ} (α c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (expPoly α c) (expPoly α (fun j ↦ c j * α j) t) t := by
  rw [expPoly_def, expPoly_apply]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hlin : HasDerivAt (fun s : ℝ ↦ s * α j) (α j) t := by
    simpa using (hasDerivAt_id t).mul_const (α j)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s * α j)) (Real.exp (t * α j) * α j) t :=
    hlin.exp
  convert hexp.const_mul (c j) using 1
  ring

/-- Every exponential polynomial `expPoly α c` is differentiable on $\mathbb{R}$. -/
theorem differentiable_expPoly {n : ℕ} (α c : Fin n → ℝ) :
    Differentiable ℝ (expPoly α c) :=
  fun t ↦ (hasDerivAt_expPoly α c t).differentiableAt

/-- Every exponential polynomial `expPoly α c` is continuous on $\mathbb{R}$. -/
theorem continuous_expPoly {n : ℕ} (α c : Fin n → ℝ) :
    Continuous (expPoly α c) :=
  (differentiable_expPoly α c).continuous

@[simp]
theorem deriv_expPoly {n : ℕ} (α c : Fin n → ℝ) (t : ℝ) :
    deriv (expPoly α c) t = expPoly α (fun j ↦ c j * α j) t :=
  (hasDerivAt_expPoly α c t).deriv

/-- For a vector $c : \mathrm{Fin}\, n \to \mathbb{R}$, the sum of absolute values
$\sum_{i=1}^n |c_i|$ is strictly positive if and only if at least one coefficient $c_i$ is
nonzero. -/
theorem sum_abs_pos_iff_exists_ne_zero {n : ℕ} {c : Fin n → ℝ} :
    0 < ∑ i : Fin n, |c i| ↔ ∃ i : Fin n, c i ≠ 0 := by
  have hnonneg : 0 ≤ ∑ i : Fin n, |c i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg (c i)
  rw [lt_iff_le_and_ne, and_iff_right hnonneg, ne_comm, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (c i))]
  simp

private lemma exists_finset_roots_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (S : Finset ℝ) (hS : ∀ t ∈ S, f t = 0) :
    ∃ S' : Finset ℝ, (∀ t ∈ S', f' t = 0) ∧ (∀ t ∈ S', ∃ x ∈ S, t < x) ∧
      S.card ≤ S'.card + 1 := by
  induction S using Finset.induction_on_max with
  | empty =>
    exact ⟨∅, by simp, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨S', hS'₀, hS'_lt, hS'_card⟩ :=
      ih (fun t ht ↦ hS t (Finset.mem_insert_of_mem ht))
    have ha_not_mem : a ∉ S := fun haS ↦ lt_irrefl a (ha a haS)
    by_cases hS_ne : S.Nonempty
    · let b := S.max' hS_ne
      have hb_mem : b ∈ S := Finset.max'_mem S hS_ne
      have hba : b < a := ha b hb_mem
      have hcont : Continuous f :=
        continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
      have hfb : f b = 0 := hS b (Finset.mem_insert_of_mem hb_mem)
      have hfa : f a = 0 := hS a (Finset.mem_insert_self a S)
      obtain ⟨c, ⟨hbc, hca⟩, hfc⟩ :=
        exists_hasDerivAt_eq_zero hba hcont.continuousOn (hfb.trans hfa.symm)
          (fun x _ ↦ hf x)
      have hc_not_mem : c ∉ S' := by
        intro hcS'
        obtain ⟨x, hxS, hcx⟩ := hS'_lt c hcS'
        exact not_le_of_gt hbc (le_trans (le_of_lt hcx) (Finset.le_max' S x hxS))
      refine ⟨insert c S', ?_, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htS'
        · exact hfc
        · exact hS'₀ t htS'
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htS'
        · exact ⟨a, Finset.mem_insert_self a S, hca⟩
        · obtain ⟨x, hxS, htx⟩ := hS'_lt t htS'
          exact ⟨x, Finset.mem_insert_of_mem hxS, htx⟩
      · rw [Finset.card_insert_of_notMem ha_not_mem, Finset.card_insert_of_notMem hc_not_mem]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne]
      exact ⟨∅, by simp, by simp, by simp⟩

/-- **Chebyshev system root bound for exponential polynomials (finite-set version)**:
if $\alpha_1, \ldots, \alpha_n \in \mathbb{R}$ are pairwise distinct and
$\sum_{i=1}^n |c_i| > 0$, then any finite set $S \subset \mathbb{R}$ of solutions to
$\sum_{j=1}^n c_j \mathrm{e}^{t \alpha_j} = 0$ has cardinality at most $n - 1$. -/
theorem card_roots_expPoly_le {n : ℕ} {α c : Fin n → ℝ}
    (hα : Function.Injective α) (hc : 0 < ∑ i : Fin n, |c i|)
    (S : Finset ℝ) (hS : ∀ t ∈ S, expPoly α c t = 0) :
    S.card ≤ n - 1 := by
  induction n generalizing S with
  | zero =>
    simp at hc
  | succ n ih =>
    obtain ⟨i₀, hc₀⟩ := sum_abs_pos_iff_exists_ne_zero.mp hc
    let α' : Fin n → ℝ := fun j ↦ α (i₀.succAbove j) - α i₀
    let c₀ : Fin n → ℝ := fun j ↦ c (i₀.succAbove j)
    let c' : Fin n → ℝ := fun j ↦ c₀ j * α' j
    let f : ℝ → ℝ := fun t ↦ c i₀ + expPoly α' c₀ t
    have h_factor (t : ℝ) : expPoly α c t = Real.exp (t * α i₀) * f t := by
      simp only [expPoly_apply, f]
      rw [Fin.sum_univ_succAbove _ i₀, mul_add, mul_comm (Real.exp (t * α i₀)) (c i₀),
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c₀, α']
      rw [mul_left_comm (Real.exp (t * α i₀)), ← Real.exp_add]
      ring_nf
    have hf_roots : ∀ t ∈ S, f t = 0 := by
      intro t ht
      have h0 : Real.exp (t * α i₀) * f t = 0 := by
        rw [← h_factor t, hS t ht]
      exact (mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _)
    have hα'_ne (j : Fin n) : α' j ≠ 0 := by
      dsimp only [α']
      rw [sub_ne_zero]
      exact fun h ↦ Fin.succAbove_ne i₀ j (hα h)
    have hα'_inj : Function.Injective α' := by
      intro j₁ j₂ h
      dsimp only [α'] at h
      exact Fin.succAbove_right_injective (hα (sub_left_inj.mp h))
    by_cases hc' : 0 < ∑ j : Fin n, |c' j|
    · have hn : n ≠ 0 := by
        rintro rfl
        simp at hc'
      have hf_deriv (t : ℝ) : HasDerivAt f (expPoly α' c' t) t := by
        simpa [f] using (hasDerivAt_expPoly α' c₀ t).const_add (c i₀)
      obtain ⟨S', hS'₀, -, hS'_card⟩ := exists_finset_roots_of_hasDerivAt hf_deriv S hf_roots
      have hS'_le : S'.card ≤ n - 1 := ih hα'_inj hc' S' hS'₀
      omega
    · have hc'_zero : ∀ j : Fin n, c' j = 0 := by
        have hsum_le : ∑ j : Fin n, |c' j| ≤ 0 := not_lt.mp hc'
        have hsum_nonneg : 0 ≤ ∑ j : Fin n, |c' j| :=
          Finset.sum_nonneg fun j _ ↦ abs_nonneg (c' j)
        have hsum_eq : ∑ j : Fin n, |c' j| = 0 := le_antisymm hsum_le hsum_nonneg
        intro j
        have habs : |c' j| = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ abs_nonneg (c' k))).mp hsum_eq j
            (Finset.mem_univ j)
        exact abs_eq_zero.mp habs
      have hc₀_zero (j : Fin n) : c₀ j = 0 :=
        (mul_eq_zero.mp (hc'_zero j)).resolve_right (hα'_ne j)
      have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have hft : f t = 0 := hf_roots t ht
        have hexp0 : expPoly α' c₀ t = 0 := by
          simp [expPoly_apply, hc₀_zero]
        rw [ show f t = c i₀ + expPoly α' c₀ t from rfl, hexp0, add_zero] at hft
        exact hc₀ hft
      simp [hS_empty]

/-- Variant of `card_roots_expPoly_le` stated with the hypothesis `∃ i, c i ≠ 0`. -/
theorem card_roots_expPoly_le_of_exists_ne_zero {n : ℕ} {α c : Fin n → ℝ}
    (hα : Function.Injective α) (hc : ∃ i : Fin n, c i ≠ 0)
    (S : Finset ℝ) (hS : ∀ t ∈ S, expPoly α c t = 0) :
    S.card ≤ n - 1 :=
  card_roots_expPoly_le hα (sum_abs_pos_iff_exists_ne_zero.mpr hc) S hS

/-- **Chebyshev system finiteness of roots**: if $\alpha_1, \ldots, \alpha_n \in \mathbb{R}$ are
pairwise distinct and $\sum_{i=1}^n |c_i| > 0$, then the set of real solutions to
$\sum_{j=1}^n c_j \mathrm{e}^{t \alpha_j} = 0$ is finite. -/
theorem finite_roots_expPoly {n : ℕ} {α c : Fin n → ℝ}
    (hα : Function.Injective α) (hc : 0 < ∑ i : Fin n, |c i|) :
    {t : ℝ | expPoly α c t = 0}.Finite := by
  by_contra hinf
  change {t : ℝ | expPoly α c t = 0}.Infinite at hinf
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq n
  have hle : S.card ≤ n - 1 :=
    card_roots_expPoly_le hα hc S (fun t ht ↦ hS_sub ht)
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hc
  omega

/-- **Chebyshev system root bound for exponential polynomials (set cardinality version)**:
if $\alpha_1, \ldots, \alpha_n \in \mathbb{R}$ are pairwise distinct and
$\sum_{i=1}^n |c_i| > 0$, then the equation $\sum_{j=1}^n c_j \mathrm{e}^{t \alpha_j} = 0$ has
at most $n - 1$ real solutions. -/
theorem ncard_roots_expPoly_le {n : ℕ} {α c : Fin n → ℝ}
    (hα : Function.Injective α) (hc : 0 < ∑ i : Fin n, |c i|) :
    {t : ℝ | expPoly α c t = 0}.ncard ≤ n - 1 := by
  have hfin := finite_roots_expPoly hα hc
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_roots_expPoly_le hα hc hfin.toFinset fun t ht ↦ (hfin.mem_toFinset.mp ht)

/-- A nontrivial 3-term exponential polynomial with pairwise distinct exponents has at most two
real roots: if it vanishes at two distinct points $t_1 \ne t_2$, then any root $t$ must equal
$t_1$ or $t_2$. -/
theorem eq_or_eq_of_expPoly_fin3_eq_zero {α c : Fin 3 → ℝ} {t₁ t₂ t : ℝ}
    (hα : Function.Injective α) (hc : 0 < ∑ i : Fin 3, |c i|)
    (ht₁ : expPoly α c t₁ = 0) (ht₂ : expPoly α c t₂ = 0) (ht₁₂ : t₁ ≠ t₂)
    (ht : expPoly α c t = 0) :
    t = t₁ ∨ t = t₂ := by
  by_contra! h
  rcases h with ⟨ht1, ht2⟩
  let S : Finset ℝ := {t, t₁, t₂}
  have hS : ∀ x ∈ S, expPoly α c x = 0 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ht
    · exact ht₁
    · exact ht₂
  have hle : S.card ≤ 3 - 1 := card_roots_expPoly_le hα hc S hS
  have hcard : S.card = 3 := by
    have hnot1 : t ∉ ({t₁, t₂} : Finset ℝ) := by
      simp [ht1, ht2]
    have hnot2 : t₁ ∉ ({t₂} : Finset ℝ) := by
      simp [ht₁₂]
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_singleton]
  omega

end Papers.arxiv_2601_12210
