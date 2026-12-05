module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19469.MultivariateKrawtchouk
import Mathlib.Logic.Equiv.Set

/-!
# Exchangeable Count-Space Random Walks

Formalizes exchangeable step distributions, grouped eigenvalues, count-space transition spectral
expansions, non-negativity characterization, and dual eigenvalue representations from Section 2
(`qexpansion`, `spectral:001`, `Generaltrans`, `characterize:00`, `spectral:0011`) and Subsection
4.6 (`kappa:01`) of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `nonzeroCounts`, `canonicalIndexVec`, `nonzeroCountSet`, `sum_fiber_counts_rootOfUnityPow`:
  nonzero-entry count vectors $l = (l_k)_{k \neq 0}$, canonical representatives $r_l$, and
  character sums over count fibers.
- `IsExchangeableProbDist`, `groupedEigenval`, `charFuncZMod_eq_groupedEigenval`: exchangeable
  step distributions on $\mathbb{Z}_q^d$ and grouped eigenvalues $\kappa_l$.
- `mvKrawtchouk_dual_orthog`, `countProb`, `countTransitionProb`, `countTransitionProb_eq`:
  dual orthogonality and Proposition `qexpansion` (`spectral:001`) giving the $t$-step count-space
  transition expansion.
- `groupedEigenval_eq_sum_countProb`, `groupedEigenval_dual`,
  `countTransitionProb_eq_expectation`, `krawtchoukExpansion_nonneg_iff`,
  `erratum_spectral0011_double_count`: Corollary `Generaltrans` (`characterize:00`,
  `spectral:0011`) and dual eigenvalue representation (`kappa:01`).

## Source correspondence

- `GaussianCircle21SPARevision.tex` lines 290–356 and lines
  1740–1756.

## Formalization notes

- Lines 350–354: the literal TeX writes
  $\mathfrak{p}(n; d)\mathbb{E}[1 + \sum_{|l| \le d} h_l^2 Q_l(V) Q_l(m) \overline{Q_l(n)}]$,
  double-counting the $l = 0$ mode $1$; `countTransitionProb_eq_expectation` omits the spurious
  `1 +` and `erratum_spectral0011_double_count` proves the literal formula evaluates to $3/2 \neq 1$
  at $q = 2, d = 1, m = n = (0, 1)$ with $V = 0$.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Matrix

public section

/-! ### 1. Nonzero Count Vectors, Exchangeable Step Distributions, and Grouped Eigenvalues -/

lemma nonzeroCounts_eq_restrictNonzero {q d : ℕ} (r : Fin d → ZMod q) :
    nonzeroCounts r = restrictNonzero (counts r) := by
  ext k; simp [nonzeroCounts_apply, restrictNonzero_apply]

lemma sum_nonzeroCounts_le {q d : ℕ} [NeZero q] (r : Fin d → ZMod q) :
    ∑ k : {k : ZMod q // k ≠ 0}, nonzeroCounts r k ≤ d := by
  rw [nonzeroCounts_eq_restrictNonzero]
  exact sum_restrictNonzero_le (sum_counts r)

lemma extendZero_nonzeroCounts {q d : ℕ} [NeZero q] (r : Fin d → ZMod q) :
    extendZero d (nonzeroCounts r) = counts r := by
  rw [nonzeroCounts_eq_restrictNonzero]
  exact extendZero_restrictNonzero (sum_counts r)

/-- Canonical representative $r_l \in \mathbb{Z}_q^d$ having $d - |l|$ zero entries and $l_k$
entries equal to $k$ for each $k \neq 0$, whenever $|l| \le d$
(`GaussianCircle21SPARevision.tex:322-337`). -/
noncomputable def canonicalIndexVec (q d : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    Fin d → ZMod q :=
  let e : Fin d ≃ Σ j : ZMod q, Fin (extendZero d l j) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, sum_extendZero hl])).symm
  fun i ↦ (e i).1

lemma counts_canonicalIndexVec {q d : ℕ} [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    counts (canonicalIndexVec q d l hl) = extendZero d l := by
  ext j; dsimp only [canonicalIndexVec]
  set e : Fin d ≃ Σ j' : ZMod q, Fin (extendZero d l j') :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, sum_extendZero hl])).symm
  rw [counts_apply, ← Fintype.card_subtype]
  let f : {i : Fin d // (e i).1 = j} → Fin (extendZero d l j) := fun x ↦ x.2 ▸ (e x.1).2
  have hinj : ∀ (x y : Σ j' : ZMod q, Fin (extendZero d l j')) (hx : x.1 = j) (hy : y.1 = j),
      (hx ▸ x.2 : Fin (extendZero d l j)) = (hy ▸ y.2) → x = y := by
    rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ h₁ h₂; dsimp at h₁ h₂; subst h₁; subst h₂; rintro rfl; rfl
  have happ : ∀ (a : Fin (extendZero d l j)) (x : Σ j' : ZMod q, Fin (extendZero d l j'))
      (hx : x = ⟨j, a⟩), ((by rw [hx] : x.1 = j) ▸ x.2 : Fin (extendZero d l j)) = a := by
    rintro a _ rfl; rfl
  simpa using Fintype.card_congr (Equiv.ofBijective f
    ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ heq ↦ Subtype.ext (e.injective (hinj _ _ h₁ h₂ heq)),
      fun a ↦ ⟨⟨e.symm ⟨j, a⟩, by rw [e.apply_symm_apply]⟩,
        happ a _ (e.apply_symm_apply ⟨j, a⟩)⟩⟩)

lemma nonzeroCounts_canonicalIndexVec {q d : ℕ} [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    nonzeroCounts (canonicalIndexVec q d l hl) = l := by
  rw [nonzeroCounts_eq_restrictNonzero, counts_canonicalIndexVec, restrictNonzero_extendZero]

/-- The finite index set of nonzero-entry count vectors $l : \{k \in \mathbb{Z}_q \mid k \neq 0\}
\to \mathbb{N}$ satisfying $|l| = \sum_{k \neq 0} l_k \le d$. -/
def nonzeroCountSet (q d : ℕ) [NeZero q] : Finset ({k : ZMod q // k ≠ 0} → ℕ) :=
  Finset.univ.image (nonzeroCounts (q := q) (d := d))

lemma mem_nonzeroCountSet_iff {q d : ℕ} [NeZero q] (l : {k : ZMod q // k ≠ 0} → ℕ) :
    l ∈ nonzeroCountSet q d ↔ ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d := by
  simp only [nonzeroCountSet, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ sum_nonzeroCounts_le r,
    fun hl ↦ ⟨canonicalIndexVec q d l hl, nonzeroCounts_canonicalIndexVec l hl⟩⟩

lemma card_fiber_nonzeroCounts {q d : ℕ} [NeZero q]
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    (Finset.univ.filter fun r : Fin d → ZMod q ↦ nonzeroCounts r = l).card =
      Nat.multinomial Finset.univ (extendZero d l) := by
  have hfilt : (Finset.univ.filter fun r : Fin d → ZMod q ↦ nonzeroCounts r = l) =
      Finset.univ.filter fun r : Fin d → ZMod q ↦ counts r = extendZero d l := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by rw [← h, extendZero_nonzeroCounts],
      fun h ↦ by rw [nonzeroCounts_eq_restrictNonzero, h, restrictNonzero_extendZero]⟩
  rw [hfilt, card_fiber_counts (sum_extendZero hl)]

/-- **Fiber character sum**: for any $r \in \mathbb{Z}_q^d$ and $m \in \mathcal{P}_{d,q}$,
$\sum_{x : \mathrm{counts}(x) = m} \theta_1^{x \cdot r} = \binom{d}{m} h_{\mathrm{nonzeroCounts}(r)}
Q_{\mathrm{nonzeroCounts}(r)}(m; (\theta_k))$ (`GaussianCircle21SPARevision.tex:304-318`). -/
theorem sum_fiber_counts_rootOfUnityPow {q d : ℕ} [NeZero q]
    (r : Fin d → ZMod q) {m : ZMod q → ℕ} (hm : ∑ j : ZMod q, m j = d) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
      rootOfUnityPow q (innerZMod x r) =
    (Nat.multinomial Finset.univ m : ℂ) *
      (mvKrawtchoukScale q d (nonzeroCounts r) : ℂ) *
      mvKrawtchouk q (nonzeroCounts r) m := by
  rw [nonzeroCounts_eq_restrictNonzero]
  exact sum_fiber_counts_rootOfUnityPow_restrict r hm

/-- A probability distribution $p$ on $\mathbb{Z}_q^d$ is exchangeable if $p(v \circ \sigma) = p(v)$
for every coordinate permutation $\sigma \in S_d$ (`GaussianCircle21SPARevision.tex:288, 291`). -/
def IsExchangeableProbDist (q d : ℕ) [NeZero q] (p : (Fin d → ZMod q) → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist p ∧
    ∀ (σ : Equiv.Perm (Fin d)) (v : Fin d → ZMod q), p (v ∘ σ) = p v

theorem isExchangeableProbDist_iff (q d : ℕ) [NeZero q] (p : (Fin d → ZMod q) → ℝ) :
    IsExchangeableProbDist q d p ↔
      ProbabilityTheory.IsProbDist p ∧
        ∀ (σ : Equiv.Perm (Fin d)) (v : Fin d → ZMod q), p (v ∘ σ) = p v := Iff.rfl

lemma IsExchangeableProbDist.isProbDist {q d : ℕ} [NeZero q] {p : (Fin d → ZMod q) → ℝ}
    (hp : IsExchangeableProbDist q d p) : ProbabilityTheory.IsProbDist p := hp.1

lemma IsExchangeableProbDist.perm_invariant {q d : ℕ} [NeZero q] {p : (Fin d → ZMod q) → ℝ}
    (hp : IsExchangeableProbDist q d p) (σ : Equiv.Perm (Fin d)) (v : Fin d → ZMod q) :
    p (v ∘ σ) = p v := hp.2 σ v

lemma IsExchangeableProbDist.eq_of_counts_eq {q d : ℕ} [NeZero q] {p : (Fin d → ZMod q) → ℝ}
    (hp : IsExchangeableProbDist q d p) {v w : Fin d → ZMod q}
    (hvw : counts v = counts w) : p v = p w := by
  let e : ∀ j : ZMod q, {k : Fin d // v k = j} ≃ {k : Fin d // w k = j} := fun j ↦
    Classical.choice ⟨Fintype.equivOfCardEq (by
      simpa [counts_apply, Fintype.card_subtype] using congrFun hvw j)⟩
  let σ : Equiv.Perm (Fin d) := Equiv.ofFiberEquiv e
  have hcomp : w ∘ σ = v := funext fun k ↦ (e (v k) ⟨k, rfl⟩).2
  rw [← hcomp, hp.perm_invariant σ w]

/-- The grouped eigenvalue $\kappa_l = \mathbb{E}[\theta_1^{V \cdot r_l}]$ indexed by
nonzero-entry counts $l : \{k \in \mathbb{Z}_q \mid k \neq 0\} \to \mathbb{N}$
(`GaussianCircle21SPARevision.tex:320-337`). -/
noncomputable def groupedEigenval {q d : ℕ} [NeZero q] (p : (Fin d → ZMod q) → ℝ)
    (l : {k : ZMod q // k ≠ 0} → ℕ) : ℂ :=
  if hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d then
    charFuncZMod p (canonicalIndexVec q d l hl)
  else 0

theorem groupedEigenval_def {q d : ℕ} [NeZero q] (p : (Fin d → ZMod q) → ℝ)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    groupedEigenval p l =
      if hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d then
        charFuncZMod p (canonicalIndexVec q d l hl)
      else 0 := (rfl)

lemma groupedEigenval_zero {q d : ℕ} [NeZero q] {p : (Fin d → ZMod q) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    groupedEigenval p 0 = 1 := by
  rw [groupedEigenval_def]
  split_ifs with h0
  · have hcan0 : canonicalIndexVec q d 0 h0 = 0 := by
      ext i; by_contra hne
      have hcnt : counts (canonicalIndexVec q d 0 h0) (canonicalIndexVec q d 0 h0 i) ≠ 0 := by
        rw [counts_apply, Finset.card_ne_zero]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rw [counts_canonicalIndexVec, extendZero_of_ne_zero _ _ hne] at hcnt; simp at hcnt
    rw [hcan0, charFuncZMod_def]
    simp only [innerZMod_zero_right, rootOfUnityPow_zero, mul_one, ← Complex.ofReal_sum]
    rw [(ProbabilityTheory.isProbDist_iff.mp hp).2, Complex.ofReal_one]
  · simp at h0

/-- When $p$ is exchangeable, $\hat{p}(r)$ depends on $r \in \mathbb{Z}_q^d$ only through
`nonzeroCounts r` (`GaussianCircle21SPARevision.tex:320-330`). -/
theorem charFuncZMod_eq_groupedEigenval {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : IsExchangeableProbDist q d p)
    (r : Fin d → ZMod q) :
    charFuncZMod p r = groupedEigenval p (nonzeroCounts r) := by
  rw [groupedEigenval_def]
  split_ifs with hl
  swap; · exact absurd (sum_nonzeroCounts_le r) hl
  set r₀ := canonicalIndexVec q d (nonzeroCounts r) hl
  have hcnt : counts r₀ = counts r := by rw [counts_canonicalIndexVec, extendZero_nonzeroCounts]
  let e : ∀ j : ZMod q, {k : Fin d // r k = j} ≃ {k : Fin d // r₀ k = j} := fun j ↦
    Classical.choice ⟨Fintype.equivOfCardEq (by
      simpa [counts_apply, Fintype.card_subtype] using (congrFun hcnt j).symm)⟩
  let σ : Equiv.Perm (Fin d) := Equiv.ofFiberEquiv e
  have hr_comp : r₀ ∘ σ = r := funext fun k ↦ (e (r k) ⟨k, rfl⟩).2
  let φ : (Fin d → ZMod q) ≃ (Fin d → ZMod q) :=
    { toFun := (· ∘ σ), invFun := (· ∘ σ.symm),
      left_inv := fun _ ↦ funext fun _ ↦ by simp,
      right_inv := fun _ ↦ funext fun _ ↦ by simp }
  rw [charFuncZMod_def, charFuncZMod_def]
  refine (Equiv.sum_comp φ
    (fun v : Fin d → ZMod q ↦ (p v : ℂ) * rootOfUnityPow q (innerZMod v r))).symm.trans ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change (p (v ∘ σ) : ℂ) * rootOfUnityPow q (innerZMod (v ∘ σ) r) = _
  rw [hp.perm_invariant σ v]; congr 2; rw [← hr_comp]
  simp only [innerZMod_def, Function.comp_apply]
  exact Equiv.sum_comp σ (fun k : Fin d ↦ v k * r₀ k)

/-! ### 2. Dual Orthogonality and Proposition `qexpansion` (`spectral:001`) -/

lemma orthog_zero_left_sum {q d : ℕ} [NeZero q]
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    (∑ n ∈ Finset.piAntidiag Finset.univ d,
      (uniformMultinomialProb q d n : ℂ) * star (mvKrawtchouk q l n)) =
    if l = 0 then 1 else 0 := by
  have h1 : (∑ n ∈ Finset.piAntidiag Finset.univ d,
      (uniformMultinomialProb q d n : ℂ) * star (mvKrawtchouk q l n)) =
      ∑ n ∈ Finset.piAntidiag Finset.univ d,
        (uniformMultinomialProb q d n : ℂ) * mvKrawtchouk q 0 n * star (mvKrawtchouk q l n) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [mvKrawtchouk_zero_left, mul_one]
  rw [h1, mvKrawtchouk_orthog (by simp) hl]
  by_cases hl0 : l = 0
  · subst hl0; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hl0)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)]

lemma orthog_inner_sum {q d : ℕ} [NeZero q]
    {l l' : {k : ZMod q // k ≠ 0} → ℕ}
    (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d)
    (hl' : ∑ k : {k : ZMod q // k ≠ 0}, l' k ≤ d) :
    (∑ v ∈ Finset.piAntidiag Finset.univ d,
      (uniformMultinomialProb q d v : ℂ) *
        star (mvKrawtchouk q l' v) * mvKrawtchouk q l v) =
    if l' = l then (mvKrawtchoukScale q d l : ℂ)⁻¹ else 0 := by
  have h1 : (∑ v ∈ Finset.piAntidiag Finset.univ d,
      (uniformMultinomialProb q d v : ℂ) *
        star (mvKrawtchouk q l' v) * mvKrawtchouk q l v) =
      ∑ v ∈ Finset.piAntidiag Finset.univ d,
        (uniformMultinomialProb q d v : ℂ) *
          mvKrawtchouk q l v * star (mvKrawtchouk q l' v) :=
    Finset.sum_congr rfl fun v _ ↦ by ring
  rw [h1, mvKrawtchouk_orthog hl hl']
  by_cases hll' : l' = l
  · subst hll'; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hll'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hll')]

/-- **Dual orthogonality** of multivariate Krawtchouk polynomials across indices $l$ with
$|l| \le d$: for $m, n \in \mathcal{P}_{d,q}$,
$\sum_{l : |l| \le d} h_l Q_l(m) \overline{Q_l(n)} = \delta_{m,n} \mathfrak{p}(n; d)^{-1}$. -/
theorem mvKrawtchouk_dual_orthog {q d : ℕ} [NeZero q]
    {m n : ZMod q → ℕ}
    (hm : m ∈ Finset.piAntidiag Finset.univ d)
    (hn : n ∈ Finset.piAntidiag Finset.univ d) :
    ∑ l ∈ nonzeroCountSet q d,
      (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) =
    if m = n then (uniformMultinomialProb q d n : ℂ)⁻¹ else 0 := by
  classical
  let ι := ↥(nonzeroCountSet q d)
  let A : Matrix ι ι ℂ := Matrix.of fun l₁ l₂ ↦
    (uniformMultinomialProb q d (extendZero d l₁.1) : ℂ) *
      mvKrawtchouk q l₂.1 (extendZero d l₁.1)
  let B : Matrix ι ι ℂ := Matrix.of fun l₂ l₁ ↦
    (mvKrawtchoukScale q d l₂.1 : ℂ) * star (mvKrawtchouk q l₂.1 (extendZero d l₁.1))
  have hBA : B * A = 1 := by
    ext l₁ l₂; simp only [Matrix.mul_apply, B, A, Matrix.of_apply, Matrix.one_apply]
    have hsum_eq : ∑ l : ι,
        ((mvKrawtchoukScale q d l₁.1 : ℂ) * star (mvKrawtchouk q l₁.1 (extendZero d l.1))) *
        ((uniformMultinomialProb q d (extendZero d l.1) : ℂ) *
          mvKrawtchouk q l₂.1 (extendZero d l.1)) =
        (mvKrawtchoukScale q d l₁.1 : ℂ) *
          ∑ m' ∈ Finset.piAntidiag Finset.univ d,
            (uniformMultinomialProb q d m' : ℂ) *
              star (mvKrawtchouk q l₁.1 m') * mvKrawtchouk q l₂.1 m' := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (l : ι) _ ↦ extendZero d l.1)
        (fun l _ ↦ extendZero_mem_piAntidiag ((mem_nonzeroCountSet_iff l.1).mp l.2))
        (fun a _ b _ heq ↦ Subtype.ext (by
          rw [← restrictNonzero_extendZero d a.1, heq, restrictNonzero_extendZero]))
        (fun m' hm' ↦ ⟨⟨restrictNonzero m',
            (mem_nonzeroCountSet_iff _).mpr
              (sum_restrictNonzero_le ((mem_piAntidiag_univ_iff m' d).mp hm'))⟩,
          Finset.mem_univ _,
          extendZero_restrictNonzero ((mem_piAntidiag_univ_iff m' d).mp hm')⟩)
        (fun _ _ ↦ by ring)
    rw [hsum_eq, orthog_inner_sum ((mem_nonzeroCountSet_iff l₂.1).mp l₂.2)
      ((mem_nonzeroCountSet_iff l₁.1).mp l₁.2)]
    by_cases h12 : l₁ = l₂
    · subst h12; simp [scale_mul_inv_self]
    · have h12' : l₁.1 ≠ l₂.1 := fun h ↦ h12 (Subtype.ext h)
      simp [h12, h12']
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  let lm : ι := ⟨restrictNonzero m,
    (mem_nonzeroCountSet_iff _).mpr (sum_restrictNonzero_le ((mem_piAntidiag_univ_iff m d).mp hm))⟩
  let ln : ι := ⟨restrictNonzero n,
    (mem_nonzeroCountSet_iff _).mpr (sum_restrictNonzero_le ((mem_piAntidiag_univ_iff n d).mp hn))⟩
  have hlm_ext : extendZero d lm.1 = m :=
    extendZero_restrictNonzero ((mem_piAntidiag_univ_iff m d).mp hm)
  have hln_ext : extendZero d ln.1 = n :=
    extendZero_restrictNonzero ((mem_piAntidiag_univ_iff n d).mp hn)
  have hentry := congrFun (congrFun hAB lm) ln
  simp only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply, hlm_ext, hln_ext] at hentry
  have hpull : ∑ l : ι,
      ((uniformMultinomialProb q d m : ℂ) * mvKrawtchouk q l.1 m) *
        ((mvKrawtchoukScale q d l.1 : ℂ) * star (mvKrawtchouk q l.1 n)) =
      (uniformMultinomialProb q d m : ℂ) *
        ∑ l ∈ nonzeroCountSet q d,
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (nonzeroCountSet q d)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull] at hentry
  have hm_ne : (uniformMultinomialProb q d m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (uniformMultinomialProb_pos m))
  by_cases hmn : m = n
  · subst hmn
    have hlmn : lm = ln := Subtype.ext rfl
    rw [hlmn] at hentry; simp only [↓reduceIte] at hentry ⊢
    exact mul_left_cancel₀ hm_ne (hentry.trans (mul_inv_cancel₀ hm_ne).symm)
  · have hlm_ne : lm ≠ ln := fun h ↦ hmn (by rw [← hlm_ext, ← hln_ext, h])
    simp only [hlm_ne, hmn, ↓reduceIte] at hentry ⊢
    exact (mul_eq_zero.mp hentry).resolve_left hm_ne

/-- The count probability distribution $\mathbb{P}(\mathrm{counts}(V) = m) =
\sum_{v : \mathrm{counts}(v) = m} p(v)$ induced by a step distribution $p$ on $\mathbb{Z}_q^d$. -/
noncomputable def countProb {q d : ℕ} [NeZero q] (p : (Fin d → ZMod q) → ℝ) (m : ZMod q → ℕ) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ counts v = m), p v

theorem countProb_def {q d : ℕ} [NeZero q] (p : (Fin d → ZMod q) → ℝ) (m : ZMod q → ℕ) :
    countProb p m = ∑ v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ counts v = m), p v := (rfl)

lemma countProb_nonneg {q d : ℕ} [NeZero q] {p : (Fin d → ZMod q) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (m : ZMod q → ℕ) :
    0 ≤ countProb p m :=
  Finset.sum_nonneg fun v _ ↦ (ProbabilityTheory.isProbDist_iff.mp hp).1 v

lemma sum_countProb {q d : ℕ} [NeZero q] {p : (Fin d → ZMod q) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ∑ m ∈ Finset.piAntidiag Finset.univ d, countProb p m = 1 := by
  rw [← (ProbabilityTheory.isProbDist_iff.mp hp).2]
  exact Finset.sum_fiberwise_of_maps_to (fun v _ ↦ counts_mem_piAntidiag v) p

lemma countProb_eq_multinomial_mul_of_exchangeable {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : IsExchangeableProbDist q d p)
    {v : Fin d → ZMod q} {m : ZMod q → ℕ} (hv : counts v = m) :
    countProb p m = (Nat.multinomial Finset.univ m : ℝ) * p v := by
  rw [countProb_def, Finset.sum_congr rfl fun w hw ↦
      hp.eq_of_counts_eq ((Finset.mem_filter.mp hw).2.trans hv.symm),
    Finset.sum_const, card_fiber_counts (hv ▸ sum_counts v), nsmul_eq_mul]

/-- The $t$-step count-space transition probability $\mathbb{P}_t(n \mid m)$ obtained by
averaging the $t$-step circulant transition matrix $(P^t)_{xy}$ over
$\{x : \mathrm{counts}(x) = m\}$ and summing over $\{y : \mathrm{counts}(y) = n\}$
(`GaussianCircle21SPARevision.tex:292-299`). -/
noncomputable def countTransitionProb {q d : ℕ} [NeZero q] (p : (Fin d → ZMod q) → ℝ)
    (t : ℕ) (m n : ZMod q → ℕ) : ℝ :=
  if ∑ j : ZMod q, m j = d then
    ((Nat.multinomial Finset.univ m : ℝ))⁻¹ *
      ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
        ∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n),
          ((Matrix.of (fun a b : Fin d → ZMod q ↦ p (b - a))) ^ t) x y
  else 0

theorem countTransitionProb_def {q d : ℕ} [NeZero q] (p : (Fin d → ZMod q) → ℝ)
    (t : ℕ) (m n : ZMod q → ℕ) :
    countTransitionProb p t m n =
      if ∑ j : ZMod q, m j = d then
        ((Nat.multinomial Finset.univ m : ℝ))⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
            ∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n),
              ((Matrix.of (fun a b : Fin d → ZMod q ↦ p (b - a))) ^ t) x y
      else 0 := (rfl)

lemma countTransitionProb_nonneg {q d : ℕ} [NeZero q] {p : (Fin d → ZMod q) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (t : ℕ) (m n : ZMod q → ℕ) :
    0 ≤ countTransitionProb p t m n := by
  rw [countTransitionProb_def]
  split_ifs with hm
  · have hP : ProbabilityTheory.IsStochasticMatrix
        (Matrix.of (fun a b : Fin d → ZMod q ↦ p (b - a))) := by
      rw [ProbabilityTheory.isStochasticMatrix_iff]
      refine ⟨fun a b ↦ (ProbabilityTheory.isProbDist_iff.mp hp).1 (b - a), fun a ↦ ?_⟩
      calc ∑ b : Fin d → ZMod q, (Matrix.of (fun u v ↦ p (v - u))) a b
          = ∑ v : Fin d → ZMod q, p v := Equiv.sum_comp (Equiv.subRight a) p
        _ = 1 := (ProbabilityTheory.isProbDist_iff.mp hp).2
    have hPt : ProbabilityTheory.IsStochasticMatrix
        ((Matrix.of (fun a b : Fin d → ZMod q ↦ p (b - a))) ^ t) := by
      induction t with
      | zero => simpa using ProbabilityTheory.isStochasticMatrix_one
      | succ k ih => rw [pow_succ]; exact ih.mul hP
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hPt.nonneg x y)
  · exact le_rfl

lemma sum_nonzeroCountSet_eq_one_add {q d : ℕ} [NeZero q]
    (f : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ) (hf0 : f 0 = 1) :
    ∑ l ∈ nonzeroCountSet q d, f l =
      1 + ∑ l ∈ (nonzeroCountSet q d).filter
        (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k), f l := by
  rw [← Finset.sum_filter_add_sum_filter_not (nonzeroCountSet q d)
    (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k), add_comm]
  congr 1
  have hfilt0 : (nonzeroCountSet q d).filter
      (fun l ↦ ¬ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k) = {0} := by
    ext l
    simp only [Finset.mem_filter, mem_nonzeroCountSet_iff, Finset.mem_singleton, not_lt,
      Nat.le_zero]
    exact ⟨fun ⟨_, h0⟩ ↦ funext fun k ↦ Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_univ k),
      fun h ↦ by subst h; simp⟩
  rw [hfilt0, Finset.sum_singleton, hf0]

/-- Complex-valued $t$-step count-space spectral expansion for any exchangeable step distribution
`p` and any $m, n \in \mathcal{P}_{d,q}$ (`GaussianCircle21SPARevision.tex:293-299`). -/
theorem countTransitionProb_eq_complex {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : IsExchangeableProbDist q d p) (t : ℕ)
    {m n : ZMod q → ℕ}
    (hm : m ∈ Finset.piAntidiag Finset.univ d)
    (hn : n ∈ Finset.piAntidiag Finset.univ d) :
    (countTransitionProb p t m n : ℂ) =
      (uniformMultinomialProb q d n : ℂ) *
        (1 + ∑ l ∈ (nonzeroCountSet q d).filter
            (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
          groupedEigenval p l ^ t * (mvKrawtchoukScale q d l : ℂ) *
            mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by
  have hm_sum : ∑ j : ZMod q, m j = d := (mem_piAntidiag_univ_iff m d).mp hm
  have hn_sum : ∑ j : ZMod q, n j = d := (mem_piAntidiag_univ_iff n d).mp hn
  have hm_ne : (Nat.multinomial Finset.univ m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _))
  rw [countTransitionProb_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm_sum h),
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  simp_rw [Complex.ofReal_sum]
  have hpow : ∀ x y : Fin d → ZMod q,
      (((Matrix.of (fun a b : Fin d → ZMod q ↦ p (b - a))) ^ t) x y : ℂ) =
        (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q,
          groupedEigenval p (nonzeroCounts r) ^ t *
            rootOfUnityPow q (innerZMod x r) * star (rootOfUnityPow q (innerZMod y r)) := by
    intro x y
    rw [circulantMatrix_pow (charFuncZMod p) (Matrix.of (fun a b : Fin d → ZMod q ↦ p (b - a)))
      (fun a b ↦ circulantKernel_of_charFuncZMod p a b) t x y, circulantKernel_def]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [charFuncZMod_eq_groupedEigenval hp r, innerZMod_sub_left, rootOfUnityPow_sub, mul_assoc]
  simp_rw [hpow, ← Finset.mul_sum]
  have hfib_sum : ∀ r : Fin d → ZMod q,
      (∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
        ∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n),
          groupedEigenval p (nonzeroCounts r) ^ t *
            rootOfUnityPow q (innerZMod x r) * star (rootOfUnityPow q (innerZMod y r))) =
      groupedEigenval p (nonzeroCounts r) ^ t *
        ((Nat.multinomial Finset.univ m : ℂ) *
          (mvKrawtchoukScale q d (nonzeroCounts r) : ℂ) *
          mvKrawtchouk q (nonzeroCounts r) m) *
        star ((Nat.multinomial Finset.univ n : ℂ) *
          (mvKrawtchoukScale q d (nonzeroCounts r) : ℂ) *
          mvKrawtchouk q (nonzeroCounts r) n) := by
    intro r
    have hpull_y : ∀ x : Fin d → ZMod q,
        (∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n),
          groupedEigenval p (nonzeroCounts r) ^ t *
            rootOfUnityPow q (innerZMod x r) * star (rootOfUnityPow q (innerZMod y r))) =
        groupedEigenval p (nonzeroCounts r) ^ t * rootOfUnityPow q (innerZMod x r) *
          star (∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n),
            rootOfUnityPow q (innerZMod y r)) := fun x ↦ by rw [star_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ ↦ hpull_y x, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_fiber_counts_rootOfUnityPow r hm_sum, sum_fiber_counts_rootOfUnityPow r hn_sum]
  have hgroup_term : ∀ l ∈ nonzeroCountSet q d,
      (∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
        groupedEigenval p (nonzeroCounts r) ^ t *
          ((Nat.multinomial Finset.univ m : ℂ) *
            (mvKrawtchoukScale q d (nonzeroCounts r) : ℂ) *
            mvKrawtchouk q (nonzeroCounts r) m) *
          star ((Nat.multinomial Finset.univ n : ℂ) *
            (mvKrawtchoukScale q d (nonzeroCounts r) : ℂ) *
            mvKrawtchouk q (nonzeroCounts r) n)) =
      (Nat.multinomial Finset.univ m : ℂ) * (Nat.multinomial Finset.univ n : ℂ) *
        (groupedEigenval p l ^ t * (mvKrawtchoukScale q d l : ℂ) *
          mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by
    intro l hl
    have hl_le : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d := (mem_nonzeroCountSet_iff l).mp hl
    rw [Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2],
      Finset.sum_const, card_fiber_nonzeroCounts hl_le, nsmul_eq_mul]
    have hmult : (Nat.multinomial Finset.univ (extendZero d l) : ℂ) =
        (mvKrawtchoukScale q d l : ℂ)⁻¹ :=
      by exact_mod_cast (mvKrawtchoukScale_inv_eq_multinomial hl_le).symm
    have hstar : star ((Nat.multinomial Finset.univ n : ℂ) *
        (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l n) =
        star (mvKrawtchouk q l n) *
          ((mvKrawtchoukScale q d l : ℂ) * (Nat.multinomial Finset.univ n : ℂ)) := by
      simp only [star_mul, star_natCast, Complex.star_def, Complex.conj_ofReal]
    rw [hmult, hstar]
    calc (mvKrawtchoukScale q d l : ℂ)⁻¹ *
          (groupedEigenval p l ^ t *
            ((Nat.multinomial Finset.univ m : ℂ) *
              (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m) *
            (star (mvKrawtchouk q l n) *
              ((mvKrawtchoukScale q d l : ℂ) * (Nat.multinomial Finset.univ n : ℂ))))
        = ((mvKrawtchoukScale q d l : ℂ)⁻¹ * (mvKrawtchoukScale q d l : ℂ)) *
            ((Nat.multinomial Finset.univ m : ℂ) * (Nat.multinomial Finset.univ n : ℂ) *
              (groupedEigenval p l ^ t * (mvKrawtchoukScale q d l : ℂ) *
                mvKrawtchouk q l m * star (mvKrawtchouk q l n))) := by ring
      _ = _ := by rw [scale_inv_mul_self, one_mul]
  have hdouble_sum :
      (∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
        ∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n),
          ∑ r : Fin d → ZMod q,
            groupedEigenval p (nonzeroCounts r) ^ t *
              rootOfUnityPow q (innerZMod x r) * star (rootOfUnityPow q (innerZMod y r))) =
      (Nat.multinomial Finset.univ m : ℂ) * (Nat.multinomial Finset.univ n : ℂ) *
        (1 + ∑ l ∈ (nonzeroCountSet q d).filter
            (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
          groupedEigenval p l ^ t * (mvKrawtchoukScale q d l : ℂ) *
            mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_congr rfl fun r _ ↦ hfib_sum r,
      ← Finset.sum_fiberwise_of_maps_to (g := nonzeroCounts)
        (t := nonzeroCountSet q d) (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)),
      Finset.sum_congr rfl hgroup_term, ← Finset.mul_sum,
      sum_nonzeroCountSet_eq_one_add _ (by simp [groupedEigenval_zero hp.isProbDist])]
  rw [hdouble_sum, uniformMultinomialProb_def, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_pow]
  set S : ℂ := 1 + ∑ l ∈ (nonzeroCountSet q d).filter
      (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
    groupedEigenval p l ^ t * (mvKrawtchoukScale q d l : ℂ) *
      mvKrawtchouk q l m * star (mvKrawtchouk q l n)
  calc (Nat.multinomial Finset.univ m : ℂ)⁻¹ *
        ((1 / (q : ℂ) ^ d) *
          ((Nat.multinomial Finset.univ m : ℂ) * (Nat.multinomial Finset.univ n : ℂ) * S))
      = ((Nat.multinomial Finset.univ m : ℂ)⁻¹ * (Nat.multinomial Finset.univ m : ℂ)) *
          (((Nat.multinomial Finset.univ n : ℂ) / (q : ℂ) ^ d) * S) := by ring
    _ = ((Nat.multinomial Finset.univ n : ℂ) / (q : ℂ) ^ d) * S := by
        rw [inv_mul_cancel₀ hm_ne, one_mul]

/-- **Proposition `qexpansion` (`\label{qexpansion,spectral:001}`,
`GaussianCircle21SPARevision.tex:290-338`)**: for an exchangeable step distribution with real
grouped eigenvalues $(\kappa_l)$, the $t$-step count-space transition probability
$\mathbb{P}_t(n \mid m)$ has the multivariate Krawtchouk spectral expansion
$\mathfrak{p}(n; d) \left\{1 + \sum_{0 < |l| \le d}
\kappa_l^t h_l Q_l(m) \overline{Q_l(n)}\right\}$. -/
theorem countTransitionProb_eq {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : IsExchangeableProbDist q d p)
    (hreal : ∀ l ∈ nonzeroCountSet q d, (groupedEigenval p l).im = 0)
    (t : ℕ) {m n : ZMod q → ℕ}
    (hm : m ∈ Finset.piAntidiag Finset.univ d)
    (hn : n ∈ Finset.piAntidiag Finset.univ d) :
    (countTransitionProb p t m n : ℂ) =
      (uniformMultinomialProb q d n : ℂ) *
        (1 + ∑ l ∈ (nonzeroCountSet q d).filter
            (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
          ((groupedEigenval p l).re ^ t : ℂ) * (mvKrawtchoukScale q d l : ℂ) *
            mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by
  rw [countTransitionProb_eq_complex hp t hm hn]
  congr 2
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hκ : groupedEigenval p l = ((groupedEigenval p l).re : ℂ) :=
    Complex.ext rfl (hreal l (Finset.mem_filter.mp hl).1)
  conv_lhs => rw [hκ]

/-! ### 3. Corollary `Generaltrans` and Dual Eigenvalues (`kappa:01`) -/

/-- **Equation `(characterize:00)` / `(kappa:00)` (`GaussianCircle21SPARevision.tex:345, 1741`)**:
for any exchangeable step distribution $p$ and any $|l| \le d$,
$\kappa_l = h_l \sum_{m \in \mathcal{P}_{d,q}}
\mathbb{P}(\mathrm{counts}(V) = m) Q_l(m; (\theta_k))$. -/
theorem groupedEigenval_eq_sum_countProb {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : IsExchangeableProbDist q d p)
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    groupedEigenval p l =
      (mvKrawtchoukScale q d l : ℂ) *
        ∑ m ∈ Finset.piAntidiag Finset.univ d,
          (countProb p m : ℂ) * mvKrawtchouk q l m := by
  rw [groupedEigenval_def]
  split_ifs
  let r₀ := canonicalIndexVec q d l hl
  rw [charFuncZMod_def, ← Finset.sum_fiberwise_of_maps_to (g := counts)
    (t := Finset.piAntidiag Finset.univ d) (fun v _ ↦ counts_mem_piAntidiag v), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_ne : (Nat.multinomial Finset.univ m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _))
  have hconst : ∀ v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ counts v = m),
      (p v : ℂ) = (countProb p m : ℂ) * (Nat.multinomial Finset.univ m : ℂ)⁻¹ := by
    intro v hv
    have hcpC : (countProb p m : ℂ) = (Nat.multinomial Finset.univ m : ℂ) * (p v : ℂ) :=
      by exact_mod_cast countProb_eq_multinomial_mul_of_exchangeable hp (Finset.mem_filter.mp hv).2
    rw [hcpC, mul_comm (Nat.multinomial Finset.univ m : ℂ) _, mul_assoc,
      mul_inv_cancel₀ hm_ne, mul_one]
  rw [Finset.sum_congr rfl fun v hv ↦ by rw [hconst v hv], ← Finset.mul_sum,
    sum_fiber_counts_rootOfUnityPow r₀ ((mem_piAntidiag_univ_iff m d).mp hm),
    nonzeroCounts_canonicalIndexVec l hl]
  calc ((countProb p m : ℂ) * (Nat.multinomial Finset.univ m : ℂ)⁻¹) *
        ((Nat.multinomial Finset.univ m : ℂ) * (mvKrawtchoukScale q d l : ℂ) *
          mvKrawtchouk q l m)
      = ((Nat.multinomial Finset.univ m : ℂ)⁻¹ * (Nat.multinomial Finset.univ m : ℂ)) *
          ((mvKrawtchoukScale q d l : ℂ) * ((countProb p m : ℂ) * mvKrawtchouk q l m)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hm_ne, one_mul]

/-- **Equation `(kappa:01)` (`GaussianCircle21SPARevision.tex:1753-1756`)**: dual
representation of the grouped eigenvalues of an exchangeable step distribution $p$,
$\kappa_l = \sum_{m \in \mathcal{P}_{d,q}} \mathbb{P}(\mathrm{counts}(V) = m) h_{m^-}
Q_{m^-}(l^+; (\theta_j))$. -/
theorem groupedEigenval_dual {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : IsExchangeableProbDist q d p)
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    groupedEigenval p l =
      ∑ m ∈ Finset.piAntidiag Finset.univ d,
        (countProb p m : ℂ) * (mvKrawtchoukScale q d (restrictNonzero m) : ℂ) *
          mvKrawtchouk q (restrictNonzero m) (extendZero d l) := by
  rw [groupedEigenval_eq_sum_countProb hp hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdual := mvKrawtchouk_duality ((mem_piAntidiag_univ_iff m d).mp hm) hl
  have hrel : (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m =
      (mvKrawtchoukScale q d (restrictNonzero m) : ℂ) *
        mvKrawtchouk q (restrictNonzero m) (extendZero d l) := by
    calc (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m
        = (mvKrawtchoukScale q d l : ℂ) *
            ((mvKrawtchoukScale q d (restrictNonzero m) : ℂ) *
              ((mvKrawtchoukScale q d (restrictNonzero m) : ℂ)⁻¹ * mvKrawtchouk q l m)) := by
          rw [← mul_assoc (mvKrawtchoukScale q d (restrictNonzero m) : ℂ),
            scale_mul_inv_self, one_mul]
      _ = ((mvKrawtchoukScale q d l : ℂ) * (mvKrawtchoukScale q d l : ℂ)⁻¹) *
            ((mvKrawtchoukScale q d (restrictNonzero m) : ℂ) *
              mvKrawtchouk q (restrictNonzero m) (extendZero d l)) := by rw [hdual]; ring
      _ = _ := by rw [scale_mul_inv_self, one_mul]
  calc (mvKrawtchoukScale q d l : ℂ) * ((countProb p m : ℂ) * mvKrawtchouk q l m)
      = (countProb p m : ℂ) * ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m) := by ring
    _ = _ := by rw [hrel]; ring

/-- **Equation `(spectral:0011)` (`GaussianCircle21SPARevision.tex:350-354`)**: substituting
$\kappa_l = h_l \mathbb{E}[Q_l(n_V)]$ into the 1-step count-space transition expansion expresses
$\mathbb{P}_1(n \mid m)$ as an expectation over $v \in \mathcal{P}_{d,q}$. -/
theorem countTransitionProb_eq_expectation {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : IsExchangeableProbDist q d p)
    {m n : ZMod q → ℕ}
    (hm : m ∈ Finset.piAntidiag Finset.univ d)
    (hn : n ∈ Finset.piAntidiag Finset.univ d) :
    (countTransitionProb p 1 m n : ℂ) =
      (uniformMultinomialProb q d n : ℂ) *
        ∑ v ∈ Finset.piAntidiag Finset.univ d,
          (countProb p v : ℂ) *
            ∑ l ∈ nonzeroCountSet q d,
              ((mvKrawtchoukScale q d l : ℂ) ^ 2) *
                mvKrawtchouk q l v * mvKrawtchouk q l m * star (mvKrawtchouk q l n) := by
  rw [countTransitionProb_eq_complex hp 1 hm hn]
  congr 1
  rw [← sum_nonzeroCountSet_eq_one_add _ (by simp [groupedEigenval_zero hp.isProbDist])]
  have hsubst : ∀ l ∈ nonzeroCountSet q d,
      groupedEigenval p l ^ 1 * (mvKrawtchoukScale q d l : ℂ) *
        mvKrawtchouk q l m * star (mvKrawtchouk q l n) =
      ∑ v ∈ Finset.piAntidiag Finset.univ d,
        (countProb p v : ℂ) *
          (((mvKrawtchoukScale q d l : ℂ) ^ 2) *
            mvKrawtchouk q l v * mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by
    intro l hl
    rw [pow_one, groupedEigenval_eq_sum_countProb hp ((mem_nonzeroCountSet_iff l).mp hl)]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [Finset.sum_congr rfl hsubst, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Corollary `Generaltrans` (`\label{Generaltrans}`,
`GaussianCircle21SPARevision.tex:341-356`)**:
for eigenvalues $(\kappa_l)_{|l| \le d}$ with $\kappa_0 = 1$, the Krawtchouk kernel
$\mathfrak{p}(n; d) \left\{1 + \sum_{0 < |l| \le d} \kappa_l h_l Q_l(m) \overline{Q_l(n)}\right\}$
is real and non-negative on $\mathcal{P}_{d,q} \times \mathcal{P}_{d,q}$ if and only if
$\kappa_l = h_l \sum_{v \in \mathcal{P}_{d,q}} \pi(v) Q_l(v)$ for some probability distribution
$\pi$ on $\mathcal{P}_{d,q}$. -/
theorem krawtchoukExpansion_nonneg_iff {q d : ℕ} [NeZero q]
    (κ : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ) (hκ0 : κ 0 = 1) :
    (∀ m ∈ Finset.piAntidiag Finset.univ d, ∀ n ∈ Finset.piAntidiag Finset.univ d,
      let K := (uniformMultinomialProb q d n : ℂ) *
        (1 + ∑ l ∈ (nonzeroCountSet q d).filter
            (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
          κ l * (mvKrawtchoukScale q d l : ℂ) *
            mvKrawtchouk q l m * star (mvKrawtchouk q l n))
      K.im = 0 ∧ 0 ≤ K.re) ↔
    ∃ π : (ZMod q → ℕ) → ℝ,
      (∀ v ∈ Finset.piAntidiag Finset.univ d, 0 ≤ π v) ∧
      (∑ v ∈ Finset.piAntidiag Finset.univ d, π v = 1) ∧
      (∀ l ∈ nonzeroCountSet q d,
        κ l = (mvKrawtchoukScale q d l : ℂ) *
          ∑ v ∈ Finset.piAntidiag Finset.univ d, (π v : ℂ) * mvKrawtchouk q l v) := by
  have hrewrite : ∀ (m n : ZMod q → ℕ),
      (1 + ∑ l ∈ (nonzeroCountSet q d).filter
          (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
        κ l * (mvKrawtchoukScale q d l : ℂ) *
          mvKrawtchouk q l m * star (mvKrawtchouk q l n)) =
      ∑ l ∈ nonzeroCountSet q d,
        κ l * (mvKrawtchoukScale q d l : ℂ) *
          mvKrawtchouk q l m * star (mvKrawtchouk q l n) := fun m n ↦
    (sum_nonzeroCountSet_eq_one_add _ (by simp [hκ0])).symm
  constructor
  · intro hnonneg
    let m₀ : ZMod q → ℕ := Pi.single 0 d
    have hm₀ : m₀ ∈ Finset.piAntidiag Finset.univ d :=
      (mem_piAntidiag_univ_iff m₀ d).mpr (by simp [m₀])
    let π : (ZMod q → ℕ) → ℝ := fun n ↦
      ((uniformMultinomialProb q d n : ℂ) *
        (1 + ∑ l ∈ (nonzeroCountSet q d).filter
            (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
          κ l * (mvKrawtchoukScale q d l : ℂ) *
            mvKrawtchouk q l m₀ * star (mvKrawtchouk q l n))).re
    have hπ_complex : ∀ n ∈ Finset.piAntidiag Finset.univ d,
        (π n : ℂ) = (uniformMultinomialProb q d n : ℂ) *
          ∑ l ∈ nonzeroCountSet q d, κ l * star (mvKrawtchouk q l n) := by
      intro n hn
      have hC : (π n : ℂ) = (uniformMultinomialProb q d n : ℂ) *
          (1 + ∑ l ∈ (nonzeroCountSet q d).filter
              (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
            κ l * (mvKrawtchoukScale q d l : ℂ) *
              mvKrawtchouk q l m₀ * star (mvKrawtchouk q l n)) :=
        Complex.ext rfl (hnonneg m₀ hm₀ n hn).1.symm
      rw [hC, hrewrite m₀ n]
      congr 1
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [mvKrawtchouk_single_zero ((mem_nonzeroCountSet_iff l).mp hl),
          mul_assoc (κ l), scale_mul_inv_self, mul_one]
    refine ⟨π, fun n hn ↦ (hnonneg m₀ hm₀ n hn).2, ?_, ?_⟩
    · apply Complex.ofReal_injective
      rw [Complex.ofReal_sum, Complex.ofReal_one, Finset.sum_congr rfl hπ_complex]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have horth : ∀ l ∈ nonzeroCountSet q d,
          (∑ n ∈ Finset.piAntidiag Finset.univ d,
            (uniformMultinomialProb q d n : ℂ) * (κ l * star (mvKrawtchouk q l n))) =
          if l = 0 then 1 else 0 := by
        intro l hl
        have hpull : (∑ n ∈ Finset.piAntidiag Finset.univ d,
            (uniformMultinomialProb q d n : ℂ) * (κ l * star (mvKrawtchouk q l n))) =
            κ l * ∑ n ∈ Finset.piAntidiag Finset.univ d,
              (uniformMultinomialProb q d n : ℂ) * star (mvKrawtchouk q l n) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
        rw [hpull, orthog_zero_left_sum ((mem_nonzeroCountSet_iff l).mp hl)]
        by_cases hl0 : l = 0
        · subst hl0; simp [hκ0]
        · simp [hl0]
      rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd ((mem_nonzeroCountSet_iff _).mpr (by simp)) h)]
    · intro l hl
      have hl_le : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d := (mem_nonzeroCountSet_iff l).mp hl
      have hswap : (mvKrawtchoukScale q d l : ℂ) *
          ∑ v ∈ Finset.piAntidiag Finset.univ d, (π v : ℂ) * mvKrawtchouk q l v =
          ∑ l' ∈ nonzeroCountSet q d,
            ((mvKrawtchoukScale q d l : ℂ) * κ l') *
              ∑ v ∈ Finset.piAntidiag Finset.univ d,
                (uniformMultinomialProb q d v : ℂ) *
                  star (mvKrawtchouk q l' v) * mvKrawtchouk q l v := by
        rw [Finset.mul_sum]
        have h1 : ∀ v ∈ Finset.piAntidiag Finset.univ d,
            (mvKrawtchoukScale q d l : ℂ) * ((π v : ℂ) * mvKrawtchouk q l v) =
            ∑ l' ∈ nonzeroCountSet q d,
              ((mvKrawtchoukScale q d l : ℂ) * κ l') *
                ((uniformMultinomialProb q d v : ℂ) *
                  star (mvKrawtchouk q l' v) * mvKrawtchouk q l v) := by
          intro v hv
          rw [hπ_complex v hv, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l' _ ↦ by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun l' _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have horth : ∀ l' ∈ nonzeroCountSet q d,
          ((mvKrawtchoukScale q d l : ℂ) * κ l') *
            (∑ v ∈ Finset.piAntidiag Finset.univ d,
              (uniformMultinomialProb q d v : ℂ) *
                star (mvKrawtchouk q l' v) * mvKrawtchouk q l v) =
          if l' = l then κ l else 0 := by
        intro l' hl'
        rw [orthog_inner_sum hl_le ((mem_nonzeroCountSet_iff l').mp hl')]
        by_cases hll' : l' = l
        · subst hll'
          simp only [↓reduceIte]
          rw [mul_comm, ← mul_assoc, scale_inv_mul_self, one_mul]
        · simp [hll']
      rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hl h)]
  · rintro ⟨π, hπ_nonneg, hπ_sum, hκ_eq⟩ m hm n hn
    let p : (Fin d → ZMod q) → ℝ := fun v ↦
      π (counts v) / (Nat.multinomial Finset.univ (counts v) : ℝ)
    have hfib_pi : ∀ v₀ ∈ Finset.piAntidiag Finset.univ d,
        (∑ v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ counts v = v₀), p v) = π v₀ := by
      intro v₀ hv₀
      have hmult_ne : (Nat.multinomial Finset.univ v₀ : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _))
      have hcongr : ∑ v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ counts v = v₀), p v =
          ∑ _v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ counts v = v₀),
            (π v₀ / (Nat.multinomial Finset.univ v₀ : ℝ)) :=
        Finset.sum_congr rfl fun v hv ↦ by dsimp only [p]; rw [(Finset.mem_filter.mp hv).2]
      rw [hcongr, Finset.sum_const, card_fiber_counts ((mem_piAntidiag_univ_iff v₀ d).mp hv₀),
        nsmul_eq_mul, mul_div_cancel₀ _ hmult_ne]
    have hp_prob : ProbabilityTheory.IsProbDist p := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun v ↦ div_nonneg (hπ_nonneg _ (counts_mem_piAntidiag v)) (Nat.cast_nonneg _), ?_⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := counts)
        (t := Finset.piAntidiag Finset.univ d) (fun v _ ↦ counts_mem_piAntidiag v),
        Finset.sum_congr rfl hfib_pi, hπ_sum]
    have hp_exch : IsExchangeableProbDist q d p :=
      ⟨hp_prob, fun σ v ↦ by simp [p, counts_comp_equiv]⟩
    have hκ_match : ∀ l ∈ nonzeroCountSet q d, κ l = groupedEigenval p l := by
      intro l hl
      rw [hκ_eq l hl, groupedEigenval_eq_sum_countProb hp_exch ((mem_nonzeroCountSet_iff l).mp hl)]
      congr 1; exact Finset.sum_congr rfl fun v hv ↦ by rw [countProb_def, hfib_pi v hv]
    have hK_eq : (uniformMultinomialProb q d n : ℂ) *
        (1 + ∑ l ∈ (nonzeroCountSet q d).filter
            (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
          κ l * (mvKrawtchoukScale q d l : ℂ) *
            mvKrawtchouk q l m * star (mvKrawtchouk q l n)) =
        (countTransitionProb p 1 m n : ℂ) := by
      rw [countTransitionProb_eq_complex hp_exch 1 hm hn]
      congr 2
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [hκ_match l (Finset.mem_filter.mp hl).1, pow_one]
    dsimp only; rw [hK_eq]
    exact ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]; exact countTransitionProb_nonneg hp_prob 1 m n⟩

/-- **Source discrepancy (`GaussianCircle21SPARevision.tex:350-354`)**:
the literal formula adding `1 + ∑_{|l| ≤ d} ...` double-counts the $l = 0$ mode $1$, giving $3/2
\neq 1$ at $q = 2, d = 1, m = n = (0, 1), V = 0$ a.s., whereas `countTransitionProb_eq_expectation`
(without `1 +`) gives `1`. -/
theorem erratum_spectral0011_double_count :
    let m : ZMod 2 → ℕ := ![0, 1]
    let p : (Fin 1 → ZMod 2) → ℝ := Pi.single 0 1
    let trueExpectation : ℂ := (uniformMultinomialProb 2 1 m : ℂ) *
      ∑ v ∈ Finset.piAntidiag Finset.univ 1, (countProb p v : ℂ) *
        ∑ l ∈ nonzeroCountSet 2 1, ((mvKrawtchoukScale 2 1 l : ℂ) ^ 2) *
          mvKrawtchouk 2 l v * mvKrawtchouk 2 l m * star (mvKrawtchouk 2 l m)
    let literalSpectral0011 : ℂ := (uniformMultinomialProb 2 1 m : ℂ) *
      ∑ v ∈ Finset.piAntidiag Finset.univ 1, (countProb p v : ℂ) *
        (1 + ∑ l ∈ nonzeroCountSet 2 1, ((mvKrawtchoukScale 2 1 l : ℂ) ^ 2) *
          mvKrawtchouk 2 l v * mvKrawtchouk 2 l m * star (mvKrawtchouk 2 l m))
    countTransitionProb p 1 m m = 1 ∧ trueExpectation = 1 ∧
    literalSpectral0011 = 3 / 2 ∧ literalSpectral0011 ≠ (countTransitionProb p 1 m m : ℂ) := by
  let m : ZMod 2 → ℕ := ![0, 1]
  let p : (Fin 1 → ZMod 2) → ℝ := Pi.single 0 1
  have hp_prob : ProbabilityTheory.IsProbDist p :=
    (ProbabilityTheory.isProbDist_iff).mpr ⟨fun v ↦ by
      dsimp [p]; rw [Pi.single_apply]; split_ifs <;> norm_num, by simp [p]⟩
  have hp_exch : IsExchangeableProbDist 2 1 p := ⟨hp_prob, fun σ v ↦ by
    have hz : (v ∘ σ = 0) ↔ (v = 0) :=
      ⟨fun h ↦ funext fun i ↦ by obtain ⟨j, rfl⟩ := σ.surjective i; exact congrFun h j,
        fun h ↦ by subst h; rfl⟩
    simp [p, Pi.single_apply, hz]⟩
  have hm : m ∈ Finset.piAntidiag Finset.univ 1 := (mem_piAntidiag_univ_iff m 1).mpr (by decide)
  have hm_sum : ∑ j : ZMod 2, m j = 1 := by decide
  have hm_single : m = Pi.single 1 1 := by ext j; fin_cases j <;> decide
  have hmult_m : Nat.multinomial Finset.univ m = 1 := by rw [hm_single, Nat.multinomial_single]
  have hcnt_prob : countTransitionProb p 1 m m = 1 := by
    rw [countTransitionProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_sum h, hmult_m,
      Nat.cast_one, inv_one, one_mul]
    have hP1 : ∀ x y : Fin 1 → ZMod 2,
        ((Matrix.of (fun a b : Fin 1 → ZMod 2 ↦ p (b - a))) ^ 1) x y =
          if y = x then 1 else 0 := fun x y ↦ by
      rw [pow_one, Matrix.of_apply]; simp [p, Pi.single_apply, sub_eq_zero]
    have hsum_x : ∀ x ∈ Finset.univ.filter (fun x : Fin 1 → ZMod 2 ↦ counts x = m),
        (∑ y ∈ Finset.univ.filter (fun y : Fin 1 → ZMod 2 ↦ counts y = m),
          ((Matrix.of (fun a b : Fin 1 → ZMod 2 ↦ p (b - a))) ^ 1) x y) = 1 := fun x hx ↦ by
      rw [Finset.sum_congr rfl fun y _ ↦ hP1 x y, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    rw [Finset.sum_congr rfl hsum_x, Finset.sum_const, card_fiber_counts hm_sum, hmult_m, one_smul]
  have htrue : (uniformMultinomialProb 2 1 m : ℂ) *
      ∑ v ∈ Finset.piAntidiag Finset.univ 1, (countProb p v : ℂ) *
        ∑ l ∈ nonzeroCountSet 2 1, ((mvKrawtchoukScale 2 1 l : ℂ) ^ 2) *
          mvKrawtchouk 2 l v * mvKrawtchouk 2 l m * star (mvKrawtchouk 2 l m) = 1 := by
    rw [← countTransitionProb_eq_expectation hp_exch hm hm, hcnt_prob, Complex.ofReal_one]
  have hunif : (uniformMultinomialProb 2 1 m : ℂ) = 1 / 2 := by
    rw [uniformMultinomialProb_def, hmult_m]; push_cast; norm_num
  have hsum_cp : (∑ v ∈ Finset.piAntidiag Finset.univ 1, (countProb p v : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, sum_countProb hp_prob, Complex.ofReal_one]
  have hlit : (uniformMultinomialProb 2 1 m : ℂ) *
      ∑ v ∈ Finset.piAntidiag Finset.univ 1, (countProb p v : ℂ) *
        (1 + ∑ l ∈ nonzeroCountSet 2 1, ((mvKrawtchoukScale 2 1 l : ℂ) ^ 2) *
          mvKrawtchouk 2 l v * mvKrawtchouk 2 l m * star (mvKrawtchouk 2 l m)) = 3 / 2 := by
    have hsplit : ∀ v ∈ Finset.piAntidiag Finset.univ 1,
        (countProb p v : ℂ) * (1 + ∑ l ∈ nonzeroCountSet 2 1, ((mvKrawtchoukScale 2 1 l : ℂ) ^ 2) *
          mvKrawtchouk 2 l v * mvKrawtchouk 2 l m * star (mvKrawtchouk 2 l m)) =
        (countProb p v : ℂ) + (countProb p v : ℂ) * ∑ l ∈ nonzeroCountSet 2 1,
          ((mvKrawtchoukScale 2 1 l : ℂ) ^ 2) * mvKrawtchouk 2 l v *
            mvKrawtchouk 2 l m * star (mvKrawtchouk 2 l m) := fun v _ ↦ by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, mul_add, hsum_cp, mul_one, htrue,
      hunif]
    norm_num
  exact ⟨hcnt_prob, htrue, hlit, by rw [hlit, hcnt_prob, Complex.ofReal_one]; norm_num⟩

end

end Papers.arxiv_2602_19469
