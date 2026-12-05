module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Kumar, Sumandeep Kaur,
   "Irreducible $\mathbb Z_+$-modules over $\mathbb Z[\sqrt[m]{d_1},\sqrt[m]{d_2},\ldots,
   \sqrt[m]{d_r}]$", arXiv:2609.36904, https://arxiv.org/abs/2609.36904. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Cycle Matrix Intertwining and Cyclic Block Decomposition

This module formalizes the nonnegative integer matrix machinery from Section 2 (`Lemma 2.5`) and
Section 3 (`Theorem 3.1`) of Surender Kumar and Sumandeep Kaur (`arXiv:2609.36904`), repaired for
the exact arithmetic hypotheses identified in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2609_36904.IsNotPrimePower`: predicate asserting `0 < d` and for every prime
  `p ∣ m`, `d` is not a `p`-th power (`∀ a, a ^ p ≠ d`).
* `Papers.arxiv_2609_36904.cyclicMatrix`: the `m × m` superdiagonal-plus-corner cycle matrix
  determined by weights `b : Fin m → ℕ`.
* `Papers.arxiv_2609_36904.cyclicMatrix_intertwine_shift`: general characterization of
  `cyclicMatrix b₁ * A = A * cyclicMatrix b₂` for coprime `d₁, d₂` (`b₁, b₂` products equal
  `d₁`, nonzero entries of `A` divide `d₂`) via cyclic shifts `s : Fin m` matching `b₁` to `b₂`.
* `Papers.arxiv_2609_36904.cyclicMatrix_intertwine_eq_zero`: repaired `Lemma 2.5(1)` when `b₁`
  and `b₂` are not cyclic shifts of each other.
* `Papers.arxiv_2609_36904.cyclicMatrix_intertwine_isScalar`: repaired `Lemma 2.5(2)` when `b`
  is aperiodic under cyclic shifts (automatically satisfied under `IsNotPrimePower m d₁`).
* `Papers.arxiv_2609_36904.blockDiagCyclic`: block-diagonal matrix with `t` cyclic `m × m`
  blocks on `Fin (t * m)`.
* `Papers.arxiv_2609_36904.pow_eq_smul_one_decomp`: repaired `Theorem 3.1`: any `A : Matrix
  (Fin n) (Fin n) ℕ` satisfying `A ^ m = d • 1` with `IsNotPrimePower m d` has `n = t * m` and
  is permutation-conjugate to a block-diagonal matrix of `m × m` cyclic blocks of product `d`.

## Source correspondence

* Section 2, Lemma 2.5: `cyclicMatrix_intertwine_eq_zero`,
  `cyclicMatrix_intertwine_isScalar`
* Section 3, Theorem 3.1: `pow_eq_smul_one_decomp`

## Formalization Notes

* `Lemma 2.5`: both parts require stronger hypotheses when `m ≥ 2` (`b₁` and `b₂` not cyclic
  shifts in (1); `b` aperiodic under cyclic shifts in (2)). Counterexamples are provided in
  `Counterexamples.lean`.
* `Theorem 3.1`: `$m$-th power free` fails to imply `$n = m t$` when `m` is composite and `d` is
  a `p`-th power for a prime `p ∣ m` (e.g. `m = 4, d = 4`); repaired using `IsNotPrimePower m d`
  (which also makes the standing assumption `d ≥ 2` explicit when `m ≥ 2`).
-/

@[expose] public section

namespace Papers.arxiv_2609_36904

section CyclicMatrix

/-- Predicate stating that `0 < d` and `d` is not a `p`-th power for any prime `p` dividing `m`. -/
def IsNotPrimePower (m d : ℕ) : Prop :=
  0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ m → ∀ a : ℕ, a ^ p ≠ d

/-- Unfolding identity for `IsNotPrimePower`. -/
theorem isNotPrimePower_def (m d : ℕ) :
    IsNotPrimePower m d = (0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ m → ∀ a : ℕ, a ^ p ≠ d) :=
  rfl

/-- Characterization of `IsNotPrimePower`. -/
@[simp, grind =]
theorem isNotPrimePower_iff (m d : ℕ) :
    IsNotPrimePower m d ↔ 0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ m → ∀ a : ℕ, a ^ p ≠ d :=
  Iff.rfl

/-- Any prime `p` satisfies `IsNotPrimePower m p` for every `m`. -/
theorem isNotPrimePower_of_prime {m p : ℕ} (hp : p.Prime) : IsNotPrimePower m p := by
  refine ⟨hp.pos, fun q hq _ a ha ↦ ?_⟩
  have hdvd : a ∣ p := ha ▸ dvd_pow_self a hq.ne_zero
  rcases hp.eq_one_or_self_of_dvd a hdvd with rfl | hap
  · rw [one_pow] at ha
    exact hp.ne_one ha.symm
  · have hlt : a ^ 1 < a ^ q := Nat.pow_lt_pow_right (hap ▸ hp.one_lt) hq.one_lt
    rw [pow_one, ha, hap] at hlt
    exact (lt_irrefl p hlt).elim

/-- The `m × m` nonnegative cyclic weighted shift matrix with `b i` at entry `(i, i + 1)`. -/
def cyclicMatrix {m : ℕ} (b : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℕ :=
  Matrix.of fun i j ↦
    if h : 0 < m then
      let _ : NeZero m := ⟨h.ne'⟩
      if j = i + (1 : Fin m) then b i else 0
    else 0

@[simp]
theorem cyclicMatrix_apply {m : ℕ} [NeZero m] (b : Fin m → ℕ) (i j : Fin m) :
    cyclicMatrix b i j = if j = i + 1 then b i else 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  simp [cyclicMatrix, hm]

/-- Multiplication on the left by `cyclicMatrix b` shifts the row index by `+1` in `Fin m`. -/
theorem cyclicMatrix_mul_apply {m : ℕ} (hm : 0 < m) (b : Fin m → ℕ)
    (A : Matrix (Fin m) (Fin m) ℕ) (i j : Fin m) :
    let _ : NeZero m := ⟨hm.ne'⟩
    (cyclicMatrix b * A) i j = b i * A (i + 1) j := by
  let _ : NeZero m := ⟨hm.ne'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (i + 1)]
  · simp
  · intro k _ hk
    simp [hk]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Multiplication on the right by `cyclicMatrix b` shifts the column index by `-1` in
`Fin m`. -/
theorem mul_cyclicMatrix_apply {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℕ)
    (b : Fin m → ℕ) (i j : Fin m) :
    let _ : NeZero m := ⟨hm.ne'⟩
    (A * cyclicMatrix b) i j = A i (j - 1) * b (j - 1) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (j - 1)]
  · simp
  · intro k _ hk
    have hneq : j ≠ k + 1 := fun h ↦ hk (eq_sub_of_add_eq h.symm)
    simp [hneq]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Raising `cyclicMatrix b` to the `m`-th power yields `(∏ i, b i) • 1`. -/
theorem cyclicMatrix_pow_m {m : ℕ} (hm : 0 < m) (b : Fin m → ℕ) :
    cyclicMatrix b ^ m = (∏ i : Fin m, b i) • (1 : Matrix (Fin m) (Fin m) ℕ) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hof0 : Fin.ofNat m 0 = 0 := Fin.ext (by simp)
  have hof1 : Fin.ofNat m 1 = 1 := Fin.ext (by simp)
  have hof_add : ∀ a c : ℕ, Fin.ofNat m (a + c) = Fin.ofNat m a + Fin.ofNat m c := by
    intro a c
    exact Fin.ext (by simp [Fin.val_add])
  have hpow : ∀ k : ℕ, ∀ i j : Fin m,
      (cyclicMatrix b ^ k) i j =
        if j = i + Fin.ofNat m k then
          ∏ s ∈ Finset.range k, b (i + Fin.ofNat m s)
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply, hof0, add_zero]
      simp only [Finset.range_zero, Finset.prod_empty, eq_comm]
    | succ k ih =>
      intro i j
      rw [pow_succ', cyclicMatrix_mul_apply hm b (cyclicMatrix b ^ k) i j, ih (i + 1) j]
      have hidx : i + 1 + Fin.ofNat m k = i + Fin.ofNat m (k + 1) := by
        rw [hof_add k 1, hof1]
        abel
      by_cases hj : j = i + Fin.ofNat m (k + 1)
      · simp only [hj, ← hidx, ↓reduceIte]
        rw [Finset.prod_range_succ', hof0, add_zero, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun s _ ↦ congrArg b ?_
        rw [hof_add s 1, hof1]
        abel
      · have hj' : j ≠ i + 1 + Fin.ofNat m k := fun h ↦ hj (h.trans hidx)
        simp only [hj, hj', ↓reduceIte, mul_zero]
  ext i j
  rw [hpow m i j]
  have hm0 : Fin.ofNat m m = 0 := Fin.ext (by simp)
  rw [hm0, add_zero]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : j = i
  · subst hij
    simp only [↓reduceIte]
    let e : Fin m ≃ Fin m := Equiv.addLeft j
    have hprod :
        ∏ s ∈ Finset.range m, b (j + Fin.ofNat m s) = ∏ s : Fin m, b (j + s) := by
      rw [← Fin.prod_univ_eq_prod_range (fun s : ℕ ↦ b (j + Fin.ofNat m s)) m]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hs : Fin.ofNat m s.1 = s := Fin.ext (by simp)
      rw [hs]
    rw [hprod]
    exact Equiv.prod_comp e b
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

private theorem intertwine_step {m : ℕ} (hm : 0 < m) {d₁ d₂ : ℕ}
    (hcop : Nat.Coprime d₁ d₂) {b₁ b₂ : Fin m → ℕ}
    (hb₁ : ∏ i : Fin m, b₁ i = d₁) (hb₂ : ∏ i : Fin m, b₂ i = d₁)
    (hd₁ : 0 < d₁) {A : Matrix (Fin m) (Fin m) ℕ} (hA_dvd : ∀ i j, A i j ≠ 0 → A i j ∣ d₂)
    (hcomm : cyclicMatrix b₁ * A = A * cyclicMatrix b₂) (i j : Fin m) (hnz : A i j ≠ 0) :
    let _ : NeZero m := ⟨hm.ne'⟩
    b₁ i = b₂ j ∧ A (i + 1) (j + 1) = A i j := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have heq := congrFun (congrFun hcomm i) (j + 1)
  rw [cyclicMatrix_mul_apply hm b₁ A i (j + 1),
    mul_cyclicMatrix_apply hm A b₂ i (j + 1), add_sub_cancel_right] at heq
  have hdvd₁ : b₁ i ∣ d₁ := by
    rw [← hb₁]
    exact Finset.dvd_prod_of_mem b₁ (Finset.mem_univ i)
  have hdvd₂ : b₂ j ∣ d₁ := by
    rw [← hb₂]
    exact Finset.dvd_prod_of_mem b₂ (Finset.mem_univ j)
  have hA_cop₁ : Nat.Coprime (b₁ i) (A i j) :=
    (hcop.coprime_dvd_left hdvd₁).coprime_dvd_right (hA_dvd i j hnz)
  have hb₁_pos : 0 < b₁ i := Nat.pos_of_dvd_of_pos hdvd₁ hd₁
  have hb₂_pos : 0 < b₂ j := Nat.pos_of_dvd_of_pos hdvd₂ hd₁
  have hdiv₁ : b₁ i ∣ b₂ j := hA_cop₁.dvd_of_dvd_mul_left ⟨A (i + 1) (j + 1), heq.symm⟩
  have hdiv₂ : b₂ j ∣ b₁ i := by
    by_cases hnext : A (i + 1) (j + 1) = 0
    · rw [hnext, mul_zero, eq_comm, mul_eq_zero] at heq
      rcases heq with hA0 | hb₂0
      · exact absurd hA0 hnz
      · exact absurd hb₂0 hb₂_pos.ne'
    · have hA_cop' : Nat.Coprime (b₂ j) (A (i + 1) (j + 1)) :=
        (hcop.coprime_dvd_left hdvd₂).coprime_dvd_right (hA_dvd (i + 1) (j + 1) hnext)
      refine hA_cop'.dvd_of_dvd_mul_left ⟨A i j, ?_⟩
      calc
        A (i + 1) (j + 1) * b₁ i = b₁ i * A (i + 1) (j + 1) := mul_comm _ _
        _ = A i j * b₂ j := heq
        _ = b₂ j * A i j := mul_comm _ _
  have hbeq : b₁ i = b₂ j := Nat.dvd_antisymm hdiv₁ hdiv₂
  refine ⟨hbeq, ?_⟩
  rw [hbeq, mul_comm (A i j) (b₂ j)] at heq
  exact Nat.eq_of_mul_eq_mul_left hb₂_pos heq

/-- Shift-diagonal characterization of intertwining `cyclicMatrix b₁ * A = A * cyclicMatrix b₂`
under coprime `d₁, d₂` (`0 < d₁`). Every nonzero entry `(i, j)` of `A` forces `b₁` and `b₂` to
match along the cyclic shift `s = j - i` and forces the entire `s`-diagonal `k ↦ A k (k + s)` to
be constant. -/
theorem cyclicMatrix_intertwine_shift {m : ℕ} (hm : 0 < m) {d₁ d₂ : ℕ}
    (hcop : Nat.Coprime d₁ d₂) (hd₁ : 0 < d₁) {b₁ b₂ : Fin m → ℕ}
    (hb₁ : ∏ i : Fin m, b₁ i = d₁) (hb₂ : ∏ i : Fin m, b₂ i = d₁)
    {A : Matrix (Fin m) (Fin m) ℕ} (hA_dvd : ∀ i j, A i j ≠ 0 → A i j ∣ d₂)
    (hcomm : cyclicMatrix b₁ * A = A * cyclicMatrix b₂) (i j : Fin m) (hnz : A i j ≠ 0) :
    (∀ k : Fin m, b₁ k = b₂ (k + (j - i))) ∧ ∀ k : Fin m, A k (k + (j - i)) = A i j := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hof0 : Fin.ofNat m 0 = 0 := Fin.ext (by simp)
  have hof1 : Fin.ofNat m 1 = 1 := Fin.ext (by simp)
  have hof_add : ∀ a c : ℕ, Fin.ofNat m (a + c) = Fin.ofNat m a + Fin.ofNat m c := by
    intro a c
    exact Fin.ext (by simp [Fin.val_add])
  have hstep : ∀ s : ℕ,
      b₁ (i + Fin.ofNat m s) = b₂ (j + Fin.ofNat m s) ∧
        A (i + Fin.ofNat m s) (j + Fin.ofNat m s) = A i j := by
    intro s
    induction s with
    | zero =>
      simp only [hof0, add_zero]
      have h0 := intertwine_step hm hcop hb₁ hb₂ hd₁ hA_dvd hcomm i j hnz
      exact ⟨h0.1, trivial⟩
    | succ s ih =>
      have hnzs : A (i + Fin.ofNat m s) (j + Fin.ofNat m s) ≠ 0 := by
        rw [ih.2]; exact hnz
      have hnext := intertwine_step hm hcop hb₁ hb₂ hd₁ hA_dvd hcomm
        (i + Fin.ofNat m s) (j + Fin.ofNat m s) hnzs
      have hi_eq : i + Fin.ofNat m (s + 1) = i + Fin.ofNat m s + 1 := by
        rw [hof_add s 1, hof1, add_assoc]
      have hj_eq : j + Fin.ofNat m (s + 1) = j + Fin.ofNat m s + 1 := by
        rw [hof_add s 1, hof1, add_assoc]
      have hA_succ : A (i + Fin.ofNat m (s + 1)) (j + Fin.ofNat m (s + 1)) = A i j := by
        rw [hi_eq, hj_eq]
        exact hnext.2.trans ih.2
      have hnz_succ : A (i + Fin.ofNat m (s + 1)) (j + Fin.ofNat m (s + 1)) ≠ 0 := by
        rw [hA_succ]
        exact hnz
      have hnext2 := intertwine_step hm hcop hb₁ hb₂ hd₁ hA_dvd hcomm
        (i + Fin.ofNat m (s + 1)) (j + Fin.ofNat m (s + 1)) hnz_succ
      exact ⟨hnext2.1, hA_succ⟩
  have hk_step : ∀ k : Fin m,
      b₁ k = b₂ (k + (j - i)) ∧ A k (k + (j - i)) = A i j := by
    intro k
    have hfin_ki : Fin.ofNat m (k - i).1 = k - i := Fin.ext (by simp)
    have hk_rep : k = i + Fin.ofNat m (k - i).1 := by
      rw [hfin_ki, add_sub_cancel]
    have hkj : j + Fin.ofNat m (k - i).1 = k + (j - i) := by
      rw [hfin_ki]
      abel
    have hs := hstep (k - i).1
    rw [← hk_rep, hkj] at hs
    exact hs
  exact ⟨fun k ↦ (hk_step k).1, fun k ↦ (hk_step k).2⟩

/-- Repaired Lemma 2.5(1): if `b₁` and `b₂` are not cyclic shifts of each other (and `0 < d₁`
with `Coprime d₁ d₂`, nonzero entries of `A` dividing `d₂`), then `B₁ A = A B₂` forces `A = 0`. -/
theorem cyclicMatrix_intertwine_eq_zero {m : ℕ} (hm : 0 < m) {d₁ d₂ : ℕ}
    (hcop : Nat.Coprime d₁ d₂) (hd₁ : 0 < d₁) {b₁ b₂ : Fin m → ℕ}
    (hb₁ : ∏ i : Fin m, b₁ i = d₁) (hb₂ : ∏ i : Fin m, b₂ i = d₁)
    (hnot_shift : ∀ s : Fin m, ∃ k : Fin m, b₁ k ≠ b₂ (k + s))
    {A : Matrix (Fin m) (Fin m) ℕ} (hA_dvd : ∀ i j, A i j ≠ 0 → A i j ∣ d₂)
    (hcomm : cyclicMatrix b₁ * A = A * cyclicMatrix b₂) :
    A = 0 := by
  ext i j
  by_contra hnz
  obtain ⟨hb_shift, _⟩ :=
    cyclicMatrix_intertwine_shift hm hcop hd₁ hb₁ hb₂ hA_dvd hcomm i j hnz
  obtain ⟨k, hk⟩ := hnot_shift (j - i)
  exact hk (hb_shift k)

/-- Repaired Lemma 2.5(2): if `b` is aperiodic under nonzero cyclic shifts, then any `A` commuting
with `cyclicMatrix b` whose nonzero entries divide `d₂` coprime to `d₁` is a scalar matrix
`c • 1`. -/
theorem cyclicMatrix_intertwine_isScalar {m : ℕ} (hm : 0 < m) {d₁ d₂ : ℕ}
    (hcop : Nat.Coprime d₁ d₂) (hd₁ : 0 < d₁) {b : Fin m → ℕ}
    (hb : ∏ i : Fin m, b i = d₁)
    (haper : ∀ s : Fin m, s ≠ ⟨0, hm⟩ → ∃ k : Fin m, b k ≠ b (k + s))
    {A : Matrix (Fin m) (Fin m) ℕ} (hA_dvd : ∀ i j, A i j ≠ 0 → A i j ∣ d₂)
    (hcomm : cyclicMatrix b * A = A * cyclicMatrix b) :
    ∃ c : ℕ, A = c • (1 : Matrix (Fin m) (Fin m) ℕ) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let z0 : Fin m := ⟨0, hm⟩
  refine ⟨A z0 z0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases h0 : A z0 z0 = 0
    · have h1 : (A z0 z0 • (1 : Matrix (Fin m) (Fin m) ℕ)) i i = 0 := by simp [h0]
      rw [h1]
      by_contra hi0
      obtain ⟨_, hdiag⟩ := cyclicMatrix_intertwine_shift hm hcop hd₁ hb hb hA_dvd hcomm i i hi0
      have h0i := hdiag z0
      simp only [sub_self, add_zero] at h0i
      exact hi0 (h0i.symm.trans h0)
    · obtain ⟨_, hdiag⟩ :=
        cyclicMatrix_intertwine_shift hm hcop hd₁ hb hb hA_dvd hcomm z0 z0 h0
      have hi := hdiag i
      simp only [sub_self, add_zero] at hi
      simp [Matrix.smul_apply, hi]
  · have hzero : (A z0 z0 • (1 : Matrix (Fin m) (Fin m) ℕ)) i j = 0 := by
      simp [Matrix.smul_apply, hij]
    rw [hzero]
    by_contra hnz
    obtain ⟨hb_shift, _⟩ :=
      cyclicMatrix_intertwine_shift hm hcop hd₁ hb hb hA_dvd hcomm i j hnz
    have hs : j - i ≠ z0 := fun h ↦ hij (sub_eq_zero.mp (Fin.ext (by
      have := congrArg Fin.val h
      simpa [z0] using this))).symm
    obtain ⟨k, hk⟩ := haper (j - i) hs
    exact hk (hb_shift k)

/-- If `∏ k : Fin m, b k = d` and `IsNotPrimePower m d`, then `b` has no nonzero cyclic period:
every nonzero shift `s : Fin m` moves `b`. -/
theorem aperiodic_of_isNotPrimePower {m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d)
    {b : Fin m → ℕ} (hb : ∏ k : Fin m, b k = d) :
    ∀ s : Fin m, s ≠ ⟨0, hm⟩ → ∃ k : Fin m, b k ≠ b (k + s) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hof0 : Fin.ofNat m 0 = 0 := Fin.ext (by simp)
  have hof_add : ∀ a c : ℕ, Fin.ofNat m (a + c) = Fin.ofNat m a + Fin.ofNat m c := by
    intro a c
    exact Fin.ext (by simp [Fin.val_add])
  intro s hs
  by_contra hper
  push Not at hper
  let g := Nat.gcd m s.1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s.1 hm
  have hg_lt : g < m := by
    refine lt_of_le_of_ne (Nat.gcd_le_left s.1 hm) fun hgm ↦ ?_
    have hm_dvd : m ∣ s.1 := dvd_trans (dvd_of_eq hgm.symm) (Nat.gcd_dvd_right m s.1)
    have hs0 : s.1 = 0 := Nat.eq_zero_of_dvd_of_lt hm_dvd s.2
    exact hs (Fin.ext hs0)
  have hm_div : m / g > 1 := by
    have hmul : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m s.1)
    by_contra hle
    have hle' : m / g ≤ 1 := Nat.le_of_not_lt hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle' with h0 | h1
    · rw [h0, mul_zero] at hmul; omega
    · rw [h1, mul_one] at hmul; omega
  obtain ⟨p, hp_prime, hp_dvd_q⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hm_div)
  have hp_dvd_m : p ∣ m := dvd_trans hp_dvd_q (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m s.1))
  let t : ℕ := m / p
  have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd hm hp_dvd_m) hp_prime.pos
  have hpt : p * t = m := Nat.mul_div_cancel' hp_dvd_m
  have hg_dvd_t : g ∣ t := by
    have hm_g : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m s.1)).symm
    rcases hp_dvd_q with ⟨u, hu⟩
    have hmul : g * u * p = p * t := by
      calc
        g * u * p = g * (p * u) := by ring
        _ = g * (m / g) := by rw [← hu]
        _ = m := hm_g.symm
        _ = p * t := hpt.symm
    have ht_eq : t = g * u := by
      have : p * (g * u) = p * t := by rw [← hmul]; ring
      exact (Nat.mul_left_cancel hp_prime.pos this).symm
    exact ⟨u, ht_eq⟩
  have hb_shift_nat : ∀ n : ℕ, ∀ k : Fin m, b k = b (k + Fin.ofNat m (n * s.1)) := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      rw [ih k, hper (k + Fin.ofNat m (n * s.1))]
      congr 1
      rw [Nat.add_mul, one_mul, hof_add]
      have hcast_s : Fin.ofNat m s.1 = s := Fin.ext (by simp)
      rw [hcast_s, add_assoc]
  have hb_t_per : ∀ k : Fin m, b k = b (k + Fin.ofNat m t) := by
    intro k
    let x : ℤ := Int.gcdA m s.1
    let y : ℤ := Int.gcdB m s.1
    have hbez : (g : ℤ) = (m : ℤ) * x + (s.1 : ℤ) * y := by
      simpa [g, x, y] using Int.gcd_eq_gcd_ab m s.1
    let c : ℕ := (((t / g : ℕ) : ℤ) * y % (m : ℤ)).toNat
    have hc_mod : ((c * s.1 : ℕ) : ℤ) ≡ (t : ℤ) [ZMOD (m : ℤ)] := by
      have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
      have hc_eq : (c : ℤ) = (((t / g : ℕ) : ℤ) * y) % (m : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hm_pos.ne')
      have hdiv_t : g * (t / g) = t := Nat.mul_div_cancel' hg_dvd_t
      have hcong_y : (c : ℤ) * (s.1 : ℤ) ≡ ((t / g : ℕ) : ℤ) * ((s.1 : ℤ) * y) [ZMOD (m : ℤ)] := by
        rw [hc_eq]
        have h1 : (((((t / g : ℕ) : ℤ) * y) % (m : ℤ)) * (s.1 : ℤ)) ≡
            (((t / g : ℕ) : ℤ) * y) * (s.1 : ℤ) [ZMOD (m : ℤ)] :=
          (Int.mod_modEq _ _).mul_right (s.1 : ℤ)
        simpa [mul_assoc, mul_left_comm, mul_comm] using h1
      have hbez' : (s.1 : ℤ) * y ≡ (g : ℤ) [ZMOD (m : ℤ)] := by
        rw [Int.ModEq, show (s.1 : ℤ) * y = (g : ℤ) - (m : ℤ) * x by linarith]
        simp [Int.sub_emod]
      have hcong_g : ((t / g : ℕ) : ℤ) * ((s.1 : ℤ) * y) ≡ (t : ℤ) [ZMOD (m : ℤ)] := by
        have hmul := hbez'.mul_left ((t / g : ℕ) : ℤ)
        have ht_cast : ((t / g : ℕ) : ℤ) * (g : ℤ) = (t : ℤ) := by
          exact_mod_cast (mul_comm (t / g) g ▸ hdiv_t)
        rwa [ht_cast] at hmul
      exact_mod_cast hcong_y.trans hcong_g
    have hfin_eq : Fin.ofNat m (c * s.1) = Fin.ofNat m t := by
      apply Fin.ext
      simp only [Fin.val_ofNat]
      refine Int.natCast_inj.mp ?_
      rw [Int.natCast_emod, Int.natCast_emod]
      exact hc_mod
    rw [← hfin_eq]
    exact hb_shift_nat c k
  have hb_mul_t : ∀ q : ℕ, ∀ k : Fin m, b k = b (k + Fin.ofNat m (q * t)) := by
    intro q
    induction q with
    | zero => intro k; simp
    | succ q ih =>
      intro k
      rw [ih k, hb_t_per (k + Fin.ofNat m (q * t))]
      congr 1
      rw [Nat.add_mul, one_mul, hof_add, add_assoc]
  let e : Fin p × Fin t ≃ Fin m :=
    (finProdFinEquiv).trans (Fin.castOrderIso hpt).toEquiv
  have he_val : ∀ (q : Fin p) (r : Fin t),
      (e (q, r) : Fin m) = Fin.ofNat m r.1 + Fin.ofNat m (q.1 * t) := by
    intro q r
    apply Fin.ext
    have hqr : t * q.1 + r.1 < m := by
      calc t * q.1 + r.1 < t * q.1 + t := Nat.add_lt_add_left r.2 _
        _ = (q.1 + 1) * t := by ring
        _ ≤ p * t := Nat.mul_le_mul_right t q.2
        _ = m := hpt
    have hr_lt : r.1 < m := lt_of_lt_of_le r.2 (hpt ▸ Nat.le_mul_of_pos_left t hp_prime.pos)
    have hqt_lt : q.1 * t < m := by
      calc q.1 * t = t * q.1 := mul_comm _ _
        _ ≤ t * q.1 + r.1 := Nat.le_add_right _ _
        _ < m := hqr
    have lhs_val : (e (q, r)).1 = r.1 + t * q.1 := by
      simp [e, finProdFinEquiv]
    rw [lhs_val, Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hr_lt,
      Nat.mod_eq_of_lt hqt_lt, mul_comm q.1 t, Nat.mod_eq_of_lt (by omega)]
  have hprod_eq : (∏ r : Fin t, b (Fin.ofNat m r.1)) ^ p = d := by
    rw [← hb]
    have hcomp := (Equiv.prod_comp e b).symm
    rw [hcomp, Fintype.prod_prod_type]
    have hinner : ∀ q : Fin p, ∏ r : Fin t, b (e (q, r)) = ∏ r : Fin t, b (Fin.ofNat m r.1) := by
      intro q
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [he_val q r]
      exact (hb_mul_t q.1 (Fin.ofNat m r.1)).symm
    simp_rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact hd.2 p hp_prime hp_dvd_m (∏ r : Fin t, b (Fin.ofNat m r.1)) hprod_eq

end CyclicMatrix

section BlockCyclicDecomposition

/-- Block-diagonal matrix on `Fin (t * m)` consisting of `t` cyclic `m × m` blocks given by
`blocks : Fin t → Fin m → ℕ`. -/
def blockDiagCyclic {t m : ℕ} (blocks : Fin t → Fin m → ℕ) :
    Matrix (Fin (t * m)) (Fin (t * m)) ℕ :=
  Matrix.of fun idx₁ idx₂ ↦
    let p₁ := finProdFinEquiv.symm idx₁
    let p₂ := finProdFinEquiv.symm idx₂
    if p₁.1 = p₂.1 then cyclicMatrix (blocks p₁.1) p₁.2 p₂.2 else 0

@[simp]
theorem blockDiagCyclic_apply {t m : ℕ} (blocks : Fin t → Fin m → ℕ)
    (q₁ q₂ : Fin t) (r₁ r₂ : Fin m) :
    blockDiagCyclic blocks (finProdFinEquiv (q₁, r₁)) (finProdFinEquiv (q₂, r₂)) =
      if q₁ = q₂ then cyclicMatrix (blocks q₁) r₁ r₂ else 0 := by
  have hp₁ : finProdFinEquiv.symm (finProdFinEquiv (q₁, r₁)) = (q₁, r₁) :=
    finProdFinEquiv.symm_apply_apply (q₁, r₁)
  have hp₂ : finProdFinEquiv.symm (finProdFinEquiv (q₂, r₂)) = (q₂, r₂) :=
    finProdFinEquiv.symm_apply_apply (q₂, r₂)
  dsimp only [blockDiagCyclic, Matrix.of_apply]
  rw [hp₁, hp₂]

private theorem matrix_pow_smul_one_perm {n m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    {A : Matrix (Fin n) (Fin n) ℕ} (hpow : A ^ m = d • (1 : Matrix (Fin n) (Fin n) ℕ)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n,
      (A i j ≠ 0 ↔ j = σ i) ∧ A i (σ i) ≠ 0 := by
  have hm_pred : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  have hrow_unique : ∀ v : Fin n, ∃ x : Fin n, A v x ≠ 0 ∧ ∀ w : Fin n, w ≠ x → A v w = 0 := by
    intro v
    have hdiag : (A ^ m) v v = d := by simp [hpow]
    rw [← hm_pred, pow_succ', Matrix.mul_apply] at hdiag
    have hsum_ne : ∑ x : Fin n, A v x * (A ^ (m - 1)) x v ≠ 0 := by
      rw [hdiag]; exact hd.ne'
    obtain ⟨x, _, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hAvx : A v x ≠ 0 := left_ne_zero_of_mul hx_ne
    have hAxv : (A ^ (m - 1)) x v ≠ 0 := right_ne_zero_of_mul hx_ne
    refine ⟨x, hAvx, fun w hwx ↦ ?_⟩
    have hoff : (A ^ m) x w = 0 := by
      have : x ≠ w := Ne.symm hwx
      simp [hpow, this]
    rw [← hm_pred, pow_succ, Matrix.mul_apply] at hoff
    have hterm_zero := Finset.sum_eq_zero_iff.mp hoff v (Finset.mem_univ v)
    exact (mul_eq_zero.mp hterm_zero).resolve_left hAxv
  have hcol_unique : ∀ v : Fin n, ∃ y : Fin n, A y v ≠ 0 ∧ ∀ w : Fin n, w ≠ y → A w v = 0 := by
    intro v
    have hdiag : (A ^ m) v v = d := by simp [hpow]
    rw [← hm_pred, pow_succ, Matrix.mul_apply] at hdiag
    have hsum_ne : ∑ y : Fin n, (A ^ (m - 1)) v y * A y v ≠ 0 := by
      rw [hdiag]; exact hd.ne'
    obtain ⟨y, _, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hAvy : (A ^ (m - 1)) v y ≠ 0 := left_ne_zero_of_mul hy_ne
    have hAyv : A y v ≠ 0 := right_ne_zero_of_mul hy_ne
    refine ⟨y, hAyv, fun w hwy ↦ ?_⟩
    have hoff : (A ^ m) w y = 0 := by
      simp [hpow, hwy]
    rw [← hm_pred, pow_succ', Matrix.mul_apply] at hoff
    have hterm_zero := Finset.sum_eq_zero_iff.mp hoff v (Finset.mem_univ v)
    exact (mul_eq_zero.mp hterm_zero).resolve_right hAvy
  choose f hf_nz hf_zero using hrow_unique
  choose g hg_nz hg_zero using hcol_unique
  have hleft_inv : Function.LeftInverse g f := by
    intro v
    by_contra hne
    exact hf_nz v (hg_zero (f v) v (Ne.symm hne))
  have hright_inv : Function.RightInverse g f := by
    intro v
    by_contra hne
    exact hg_nz v (hf_zero (g v) v (Ne.symm hne))
  let σ : Equiv.Perm (Fin n) := ⟨f, g, hleft_inv, hright_inv⟩
  refine ⟨σ, fun i j ↦ ⟨⟨fun hnz ↦ ?_, fun hjeq ↦ hjeq ▸ hf_nz i⟩, hf_nz i⟩⟩
  by_contra hne
  exact hnz (hf_zero i j hne)

/-- For a matrix supported on a permutation `σ`, its `k`-th power has explicit entries along
`σ^[k]`. -/
private theorem perm_weighted_pow_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ℕ)
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : ∀ i j, A i j = if j = σ i then w i else 0) :
    ∀ k : ℕ, ∀ i j : Fin n,
      (A ^ k) i j =
        if j = (σ^[k] i) then ∏ s ∈ Finset.range k, w (σ^[s] i) else 0 := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp [Matrix.one_apply, eq_comm]
  | succ k ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · rw [hA i (σ i)]
      simp only [↓reduceIte, ih (σ i) j, Function.iterate_succ_apply]
      by_cases hj : j = σ^[k] (σ i)
      · simp only [hj, ↓reduceIte]
        rw [Finset.prod_range_succ']
        simp only [Function.iterate_zero, id_eq]
        rw [mul_comm]
        congr 1
      · simp [hj]
    · intro l _ hl
      rw [hA i l]
      simp [hl]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Every point has minimal period `m` under `σ` when `A ^ m = d • 1` and `IsNotPrimePower m d`. -/
private theorem minimalPeriod_eq_m {n m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d)
    (σ : Equiv.Perm (Fin n)) (w : Fin n → ℕ)
    (hprod : ∀ i : Fin n, ∏ s ∈ Finset.range m, w (σ^[s] i) = d)
    (hper_m : ∀ i : Fin n, σ^[m] i = i) :
    ∀ i : Fin n, Function.minimalPeriod σ i = m := by
  intro i
  have hm_per : Function.IsPeriodicPt σ m i := hper_m i
  have hr_dvd : Function.minimalPeriod σ i ∣ m :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hm_per
  have hr_pos : 0 < Function.minimalPeriod σ i :=
    Function.IsPeriodicPt.minimalPeriod_pos hm hm_per
  by_contra hr_ne
  have hr_lt : Function.minimalPeriod σ i < m :=
    lt_of_le_of_ne (Nat.le_of_dvd hm hr_dvd) hr_ne
  have hm_div : 1 < m / Function.minimalPeriod σ i := by
    have hmul : Function.minimalPeriod σ i * (m / Function.minimalPeriod σ i) = m :=
      Nat.mul_div_cancel' hr_dvd
    by_contra hle
    have hle' : m / Function.minimalPeriod σ i ≤ 1 := Nat.le_of_not_lt hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle' with h0 | h1
    · rw [h0, mul_zero] at hmul; omega
    · rw [h1, mul_one] at hmul; exact hr_ne hmul
  obtain ⟨p, hp_prime, hp_dvd_q⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hm_div)
  have hp_dvd_m : p ∣ m := dvd_trans hp_dvd_q (Nat.div_dvd_of_dvd hr_dvd)
  let t : ℕ := m / p
  have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd hm hp_dvd_m) hp_prime.pos
  have hpt : p * t = m := Nat.mul_div_cancel' hp_dvd_m
  have hr_dvd_t : Function.minimalPeriod σ i ∣ t := by
    have hm_r : m = Function.minimalPeriod σ i * (m / Function.minimalPeriod σ i) :=
      (Nat.mul_div_cancel' hr_dvd).symm
    rcases hp_dvd_q with ⟨u, hu⟩
    have hmul : Function.minimalPeriod σ i * u * p = p * t := by
      calc
        Function.minimalPeriod σ i * u * p = Function.minimalPeriod σ i * (p * u) := by ring
        _ = Function.minimalPeriod σ i * (m / Function.minimalPeriod σ i) := by rw [← hu]
        _ = m := hm_r.symm
        _ = p * t := hpt.symm
    have ht_eq : t = Function.minimalPeriod σ i * u := by
      have : p * (Function.minimalPeriod σ i * u) = p * t := by rw [← hmul]; ring
      exact (Nat.mul_left_cancel hp_prime.pos this).symm
    exact ⟨u, ht_eq⟩
  have hper_t : σ^[t] i = i :=
    (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hr_dvd_t).eq
  have hper_qt : ∀ q : ℕ, σ^[q * t] i = i := fun q ↦ by
    rw [mul_comm, Function.iterate_mul]
    exact (Function.IsFixedPt.iterate hper_t q).eq
  let e : Fin p × Fin t ≃ Fin m := (finProdFinEquiv).trans (Fin.castOrderIso hpt).toEquiv
  have hval : ∀ (q : Fin p) (r : Fin t), (e (q, r) : ℕ) = t * q.1 + r.1 := by
    intro q r
    simp only [e, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
      Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
    omega
  have hprod_d : (∏ r ∈ Finset.range t, w (σ^[r] i)) ^ p = d := by
    rw [← hprod i]
    have hprod_fin : ∏ k : Fin m, w (σ^[k.1] i) = ∏ s ∈ Finset.range m, w (σ^[s] i) := by
      rw [← Fin.prod_univ_eq_prod_range (fun s : ℕ ↦ w (σ^[s] i)) m]
    rw [← hprod_fin, ← Equiv.prod_comp e (fun k : Fin m ↦ w (σ^[k.1] i)), Fintype.prod_prod_type]
    have hinner : ∀ q : Fin p,
        ∏ r : Fin t, w (σ^[(e (q, r)).1] i) = ∏ r ∈ Finset.range t, w (σ^[r] i) := by
      intro q
      rw [← Fin.prod_univ_eq_prod_range (fun s : ℕ ↦ w (σ^[s] i)) t]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [hval q r, add_comm, mul_comm t q.1, Function.iterate_add_apply, hper_qt]
    simp_rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact hd.2 p hp_prime hp_dvd_m (∏ r ∈ Finset.range t, w (σ^[r] i)) hprod_d

/-- Repaired Theorem 3.1: if `0 < m`, `IsNotPrimePower m d`, and `A : Matrix (Fin n) (Fin n) ℕ`
satisfies `A ^ m = d • 1`, then `n = t * m`, and there exist `π : Equiv.Perm (Fin n)` and
`blocks : Fin t → Fin m → ℕ` with `∀ k, ∏ j, blocks k j = d` such that `P⁻¹ * A * P`
(written with `permMatrix π⁻¹` on the left and `permMatrix π` on the right) is block-diagonal
with cyclic blocks `blocks`. -/
theorem pow_eq_smul_one_decomp {n m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d)
    {A : Matrix (Fin n) (Fin n) ℕ} (hpow : A ^ m = d • (1 : Matrix (Fin n) (Fin n) ℕ)) :
    ∃ (t : ℕ) (hnt : n = t * m) (π : Equiv.Perm (Fin n)) (blocks : Fin t → Fin m → ℕ),
      (∀ k : Fin t, ∏ j : Fin m, blocks k j = d) ∧
      ((Equiv.Perm.permMatrix ℕ π⁻¹) * A * (Equiv.Perm.permMatrix ℕ π)).reindex
        (Fin.castOrderIso hnt).toEquiv (Fin.castOrderIso hnt).toEquiv =
          blockDiagCyclic blocks := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨σ, hσ⟩ := matrix_pow_smul_one_perm hm hd.1 hpow
  let w : Fin n → ℕ := fun i ↦ A i (σ i)
  have hA_eq : ∀ i j : Fin n, A i j = if j = σ i then w i else 0 := by
    intro i j
    by_cases hj : j = σ i
    · subst hj; simp [w]
    · simp only [hj, ↓reduceIte]
      by_contra hnz
      exact hj ((hσ i j).1.mp hnz)
  have hpow_m := perm_weighted_pow_apply σ w hA_eq m
  have hper_m : ∀ i : Fin n, σ^[m] i = i := by
    intro i
    have hdiag : (A ^ m) i i = d := by simp [hpow]
    rw [hpow_m i i] at hdiag
    by_cases heq : i = σ^[m] i
    · exact heq.symm
    · simp only [heq, ↓reduceIte] at hdiag
      exact absurd hdiag.symm hd.1.ne'
  have hprod : ∀ i : Fin n, ∏ s ∈ Finset.range m, w (σ^[s] i) = d := by
    intro i
    have hdiag : (A ^ m) i i = d := by
      simpa [Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun hpow i) i
    rw [hpow_m i i, hper_m i] at hdiag
    simp only [↓reduceIte] at hdiag
    exact hdiag
  have hmin : ∀ i : Fin n, Function.minimalPeriod σ i = m :=
    minimalPeriod_eq_m hm hd σ w hprod hper_m
  let R : Fin n → Fin n → Prop := fun i j ↦ ∃ s : ℕ, σ^[s] i = j
  have hR_equiv : Equivalence R := by
    refine ⟨fun i ↦ ⟨0, rfl⟩, fun {i j} ⟨s, hs⟩ ↦ ?_, fun {i j k} ⟨s, hs⟩ ⟨u, hu⟩ ↦ ?_⟩
    · refine ⟨(m - s % m) % m, ?_⟩
      rw [← hs, ← Function.iterate_add_apply]
      have hdiv : s = (s / m) * m + s % m := (Nat.div_add_mod' s m).symm
      have hper_q : ∀ q : ℕ, ∀ x : Fin n, σ^[q * m] x = x := fun q x ↦ by
        rw [mul_comm, Function.iterate_mul]
        exact (Function.IsFixedPt.iterate (hper_m x) q).eq
      by_cases hsm0 : s % m = 0
      · simp only [hsm0, Nat.sub_zero, Nat.mod_self, zero_add]
        have hs_eq : s = (s / m) * m := by
          conv_lhs => rw [hdiv, hsm0, add_zero]
        rw [hs_eq]
        exact hper_q (s / m) i
      · have hsm_lt : s % m < m := Nat.mod_lt s hm
        have hmod : (m - s % m) % m = m - s % m := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hsum : m - s % m + s = (s / m + 1) * m := by
          calc m - s % m + s = m - s % m + ((s / m) * m + s % m) := by rw [← hdiv]
            _ = (s / m) * m + (m - s % m + s % m) := by omega
            _ = (s / m) * m + m := by rw [Nat.sub_add_cancel hsm_lt.le]
            _ = (s / m + 1) * m := by ring
        rw [hsum]
        exact hper_q (s / m + 1) i
    · exact ⟨u + s, by rw [Function.iterate_add_apply, hs, hu]⟩
  let S : Setoid (Fin n) := ⟨R, hR_equiv⟩
  let Q := Quotient S
  have : Fintype Q := inferInstance
  let t : ℕ := Fintype.card Q
  let qEquiv : Q ≃ Fin t := Fintype.equivFin Q
  let rep : Fin t → Fin n := fun k ↦ Quotient.out (qEquiv.symm k)
  let orbFun : Fin t × Fin m → Fin n := fun kj ↦ σ^[kj.2.1] (rep kj.1)
  have horb_inj : Function.Injective orbFun := by
    intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
    have hk_eq : k₁ = k₂ := by
      have h1 : R (rep k₁) (orbFun (k₁, j₁)) := ⟨j₁.1, rfl⟩
      have h2 : R (rep k₂) (orbFun (k₂, j₂)) := ⟨j₂.1, rfl⟩
      rw [heq] at h1
      have hrel : R (rep k₁) (rep k₂) := hR_equiv.trans h1 (hR_equiv.symm h2)
      have hq : Quotient.mk S (rep k₁) = Quotient.mk S (rep k₂) := Quotient.sound hrel
      simp only [rep, Quotient.out_eq] at hq
      exact qEquiv.symm.injective hq
    subst hk_eq
    have hj_eq : j₁ = j₂ := by
      rcases le_total j₁.1 j₂.1 with hle | hle
      · have hiter : σ^[j₁.1] (σ^[j₂.1 - j₁.1] (rep k₁)) = σ^[j₁.1] (rep k₁) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle]
          exact heq.symm
        have hper : σ^[j₂.1 - j₁.1] (rep k₁) = rep k₁ :=
          (σ.injective.iterate j₁.1) hiter
        have hdvd : Function.minimalPeriod σ (rep k₁) ∣ (j₂.1 - j₁.1) :=
          Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
        rw [hmin (rep k₁)] at hdvd
        have hlt_m : j₂.1 - j₁.1 < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.2
        have hdiff0 : j₂.1 - j₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt_m
        exact Fin.ext (Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hdiff0))
      · have hiter : σ^[j₂.1] (σ^[j₁.1 - j₂.1] (rep k₁)) = σ^[j₂.1] (rep k₁) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle]
          exact heq
        have hper : σ^[j₁.1 - j₂.1] (rep k₁) = rep k₁ :=
          (σ.injective.iterate j₂.1) hiter
        have hdvd : Function.minimalPeriod σ (rep k₁) ∣ (j₁.1 - j₂.1) :=
          Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
        rw [hmin (rep k₁)] at hdvd
        have hlt_m : j₁.1 - j₂.1 < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2
        have hdiff0 : j₁.1 - j₂.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt_m
        exact Fin.ext (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hdiff0) hle)
    exact Prod.ext rfl hj_eq
  have horb_surj : Function.Surjective orbFun := by
    intro i
    let k : Fin t := qEquiv (Quotient.mk S i)
    have hrel : R (rep k) i := by
      have hq : Quotient.mk S (rep k) = Quotient.mk S i := by
        simp [rep, k]
      exact Quotient.exact hq
    rcases hrel with ⟨s, hs⟩
    have hsm : s % m < m := Nat.mod_lt s hm
    refine ⟨(k, ⟨s % m, hsm⟩), ?_⟩
    dsimp [orbFun]
    have hmod_eq : σ^[s % m] (rep k) = σ^[s] (rep k) := by
      have hdiv : s = (s / m) * m + s % m := (Nat.div_add_mod' s m).symm
      conv_rhs => rw [hdiv, add_comm, Function.iterate_add_apply, mul_comm, Function.iterate_mul,
        (Function.IsFixedPt.iterate (hper_m (rep k)) (s / m)).eq]
    rw [hmod_eq, hs]
  let orbEquiv : Fin t × Fin m ≃ Fin n := Equiv.ofBijective orbFun ⟨horb_inj, horb_surj⟩
  have hnt : n = t * m := by
    have hcard := Fintype.card_congr orbEquiv
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard.symm
  let castEquiv : Fin (t * m) ≃ Fin n := (Fin.castOrderIso hnt).toEquiv.symm
  let π' : Equiv.Perm (Fin n) := orbEquiv.symm.trans (finProdFinEquiv.trans castEquiv)
  let blocks : Fin t → Fin m → ℕ := fun k j ↦ w (orbEquiv (k, j))
  refine ⟨t, hnt, π', blocks, ?_, ?_⟩
  · intro k
    have hfin : ∏ j : Fin m, blocks k j = ∏ s ∈ Finset.range m, w (σ^[s] (rep k)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun s : ℕ ↦ w (σ^[s] (rep k))) m]
      rfl
    rw [hfin]
    exact hprod (rep k)
  · ext idx₁ idx₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    obtain ⟨⟨q₁, r₁⟩, hidx₁⟩ := finProdFinEquiv.surjective idx₁
    obtain ⟨⟨q₂, r₂⟩, hidx₂⟩ := finProdFinEquiv.surjective idx₂
    subst hidx₁ hidx₂
    rw [blockDiagCyclic_apply]
    have hconj : ∀ a b : Fin n,
        ((Equiv.Perm.permMatrix ℕ π'⁻¹) * A * (Equiv.Perm.permMatrix ℕ π')) a b =
          A (π'.symm a) (π'.symm b) := by
      intro a b
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (π'.symm a)]
      · have hL : (Equiv.Perm.permMatrix ℕ π'⁻¹) a (π'.symm a) = 1 := by
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
            Equiv.Perm.inv_def]
        rw [hL, one_mul, Matrix.mul_apply, Finset.sum_eq_single (π'.symm b)]
        · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        · intro x _ hx
          have hne : π' x ≠ b := fun h ↦ hx (π'.symm_apply_eq.mpr h.symm).symm
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro x _ hx
        have hne : π'.symm a ≠ x := fun h ↦ hx h.symm
        have hL0 : (Equiv.Perm.permMatrix ℕ π'⁻¹) a x = 0 := by
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
            Equiv.Perm.inv_def, hne]
        rw [hL0, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hsymm_eval : ∀ q r,
        π'.symm ((Fin.castOrderIso hnt).toEquiv.symm (finProdFinEquiv (q, r))) =
          orbEquiv (q, r) := by
      intro q r
      simp [π', castEquiv]
    rw [hconj, hsymm_eval, hsymm_eval, hA_eq]
    have hσ_orb : σ (orbEquiv (q₁, r₁)) = orbEquiv (q₁, r₁ + 1) := by
      change σ (σ^[r₁.1] (rep q₁)) = σ^[(r₁ + 1).1] (rep q₁)
      rw [← Function.iterate_succ_apply' σ r₁.1 (rep q₁)]
      by_cases hr_last : r₁.1 + 1 = m
      · have hfin0 : r₁ + 1 = 0 := Fin.ext (by simp [Fin.val_add, hr_last])
        rw [hfin0, Fin.val_zero, Nat.succ_eq_add_one, hr_last, hper_m]
        rfl
      · have hlt : r₁.1 + 1 < m := Nat.lt_of_le_of_ne r₁.2 hr_last
        have hfin_eq : (r₁ + 1).1 = r₁.1 + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
        rw [hfin_eq, Nat.succ_eq_add_one]
    rw [hσ_orb]
    by_cases hq : q₁ = q₂
    · subst hq
      simp only [↓reduceIte, cyclicMatrix_apply]
      have hinj : orbEquiv (q₁, r₂) = orbEquiv (q₁, r₁ + 1) ↔ r₂ = r₁ + 1 := by
        rw [orbEquiv.apply_eq_iff_eq, Prod.ext_iff]
        simp
      by_cases hr : r₂ = r₁ + 1
      · simp only [hr, ↓reduceIte]
        rfl
      · simp [hr, mt hinj.mp hr]
    · simp only [hq, ↓reduceIte]
      have hne : orbEquiv (q₂, r₂) ≠ orbEquiv (q₁, r₁ + 1) := by
        intro heq
        rw [orbEquiv.apply_eq_iff_eq, Prod.ext_iff] at heq
        exact hq heq.1.symm
      simp [hne]

end BlockCyclicDecomposition

end Papers.arxiv_2609_36904
