module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "Dense ascending waves: A
   resolution of the Alon-Spencer conjecture", arXiv:2608.21675,
   https://arxiv.org/abs/2608.21675. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Ascending Waves and the Dense-Set Wave Function

This module formalizes the foundational definitions of Section 1 of
Yaping Mao's paper *Dense ascending waves: A resolution of the Alon–Spencer conjecture*
(`arXiv:2608.21675`): ascending waves in $\mathbb{Z}$, splicing of compatible ascending waves,
the dense-set ascending-wave function $g(n)$, the Alon–Spencer conjecture, and
the Alon–Spencer upper bound $g(n) \le C (\log n)^2$.

## Main declarations

* `Papers.arxiv_2608_21675.IsAscendingWave`: strictly increasing finite sequence of integers
  with nondecreasing consecutive differences.
* `Papers.arxiv_2608_21675.spliceWaves`: concatenation of two ascending waves sharing a common
  endpoint, used in multiscale splicing.
* `Papers.arxiv_2608_21675.IccOne`: the discrete interval
  $[n] = \{1, \ldots, n\} \subseteq \mathbb{Z}$.
* `Papers.arxiv_2608_21675.HasHalfDensity`: density condition
  $A \subseteq [n]$ and $|A| \ge n / 2$.
* `Papers.arxiv_2608_21675.denseWaveNumber`: the extremal function $g(n)$.
* `Papers.arxiv_2608_21675.alonSpencerConjecture`: Conjecture 1.1,
  $g(n) = \Theta((\log n)^2)$.
* `Papers.arxiv_2608_21675.alon_spencer_upper_bound`: unconditional proof of the Alon–Spencer
  upper bound $g(n) \le C (\log n)^2$.

## Source correspondence

* Section 1: definitions of ascending waves, $g(n)$, and
  .
* Section 4: wave splicing operation (`spliceWaves`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_21675

/-- A finite sequence of integers $x_0 < x_1 < \cdots < x_m$ is an *ascending wave* if its
consecutive differences are nondecreasing: $x_t - x_{t-1} \le x_{t+1} - x_t$ for $1 \le t < m$. -/
def IsAscendingWave (xs : List ℤ) : Prop :=
  xs.IsChain (· < ·) ∧
    ∀ i : ℕ, (hi : i + 2 < xs.length) → xs[i + 1] - xs[i] ≤ xs[i + 2] - xs[i + 1]

lemma isAscendingWave_def (xs : List ℤ) :
    IsAscendingWave xs ↔
      xs.IsChain (· < ·) ∧
        ∀ i : ℕ, (hi : i + 2 < xs.length) → xs[i + 1] - xs[i] ≤ xs[i + 2] - xs[i + 1] :=
  Iff.rfl

@[simp]
lemma isAscendingWave_nil : IsAscendingWave [] :=
  ⟨List.isChain_nil, fun _ hi ↦ by simp at hi⟩

@[simp]
lemma isAscendingWave_singleton (x : ℤ) : IsAscendingWave [x] :=
  ⟨List.isChain_singleton x, fun _ hi ↦ by simp at hi⟩

lemma isAscendingWave_pair {x y : ℤ} (hxy : x < y) : IsAscendingWave [x, y] :=
  ⟨List.isChain_pair.mpr hxy, fun _ hi ↦ by simp at hi⟩

lemma IsAscendingWave.nodup {xs : List ℤ} (h : IsAscendingWave xs) : xs.Nodup :=
  (List.isChain_iff_pairwise.mp h.1).nodup

lemma IsAscendingWave.getElem_lt {xs : List ℤ} (h : IsAscendingWave xs)
    {i j : ℕ} (hij : i < j) (hj : j < xs.length) : xs[i] < xs[j] :=
  (List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp h.1)) i j (by omega) hj hij

lemma IsAscendingWave.getElem_le {xs : List ℤ} (h : IsAscendingWave xs)
    {i j : ℕ} (hij : i ≤ j) (hj : j < xs.length) : xs[i] ≤ xs[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (h.getElem_lt hlt hj)

lemma IsAscendingWave.diff_mono {xs : List ℤ} (h : IsAscendingWave xs)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < xs.length) :
    xs[i + 1] - xs[i] ≤ xs[j + 1] - xs[j] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : i + k + 2 < xs.length := by omega
    calc
      xs[i + 1] - xs[i] ≤ xs[i + k + 1] - xs[i + k] := ih (by omega) (by omega)
      _ ≤ xs[i + k + 2] - xs[i + k + 1] := h.2 (i + k) hk1

lemma IsAscendingWave.take {xs : List ℤ} (h : IsAscendingWave xs) (k : ℕ) :
    IsAscendingWave (xs.take k) := by
  refine ⟨h.1.prefix (List.take_prefix k xs), fun i hi ↦ ?_⟩
  rw [List.length_take] at hi
  have hi1 : i < k := by omega
  have hi2 : i + 1 < k := by omega
  have hi3 : i + 2 < k := by omega
  have hlen : i + 2 < xs.length := by omega
  simp only [List.getElem_take]
  exact h.2 i hlen

/-- Construct an ascending wave from a finite family `f : Fin (m + 1) → ℤ`. -/
lemma isAscendingWave_ofFn {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hstep : ∀ i : Fin m, f i.castSucc < f i.succ)
    (hdiff : ∀ i : ℕ, (hi : i + 2 < m + 1) →
      f ⟨i + 1, by omega⟩ - f ⟨i, by omega⟩ ≤ f ⟨i + 2, hi⟩ - f ⟨i + 1, by omega⟩) :
    IsAscendingWave (List.ofFn f) := by
  refine ⟨List.isChain_iff_getElem.mpr fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact hstep ⟨i, by omega⟩
  · simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact hdiff i hi

/-- The splice of two waves sharing an endpoint writes the common endpoint once. -/
def spliceWaves (xs ys : List ℤ) : List ℤ :=
  xs ++ ys.tail

lemma spliceWaves_def (xs ys : List ℤ) :
    spliceWaves xs ys = xs ++ ys.tail :=
  rfl

@[simp]
lemma spliceWaves_length {xs ys : List ℤ} (hys : 1 ≤ ys.length) :
    (spliceWaves xs ys).length = xs.length + ys.length - 1 := by
  simp only [spliceWaves, List.length_append, List.length_tail]
  omega

lemma spliceWaves_getElem_left {xs ys : List ℤ} {i : ℕ} (hi : i < xs.length) :
    (spliceWaves xs ys)[i]'(by
      simp only [spliceWaves, List.length_append]
      omega) = xs[i] := by
  simp only [spliceWaves, List.getElem_append_left hi]

lemma spliceWaves_getElem_right {xs ys : List ℤ} {j : ℕ} (hj0 : 1 ≤ j) (hj : j < ys.length) :
    (spliceWaves xs ys)[xs.length + j - 1]'(by
      simp only [spliceWaves, List.length_append, List.length_tail]
      omega) = ys[j] := by
  have h1 : ¬ (xs.length + j - 1 < xs.length) := by omega
  simp only [spliceWaves, List.getElem_append_right (Nat.not_lt.mp h1), List.getElem_tail]
  congr 1
  omega

/-- Splicing two ascending waves at a shared endpoint preserves the ascending-wave property
whenever the last difference of the first wave is at most the first difference of the second. -/
lemma IsAscendingWave.splice {xs ys : List ℤ}
    (hxs : IsAscendingWave xs) (hys : IsAscendingWave ys)
    (hxs_len : 2 ≤ xs.length) (hys_len : 2 ≤ ys.length)
    (hend : xs[xs.length - 1] = ys[0])
    (hcompat : xs[xs.length - 1] - xs[xs.length - 2] ≤ ys[1] - ys[0]) :
    IsAscendingWave (spliceWaves xs ys) := by
  have hlen : (spliceWaves xs ys).length = xs.length + ys.length - 1 :=
    spliceWaves_length (by omega)
  have get_eq : ∀ k : ℕ, (hk : k < xs.length + ys.length - 1) →
      (spliceWaves xs ys)[k]'(by omega) =
        if h : k < xs.length then xs[k] else ys[k - xs.length + 1]'(by omega) := by
    intro k hk
    split_ifs with h
    · exact spliceWaves_getElem_left h
    · have hj0 : 1 ≤ k - xs.length + 1 := by omega
      have hj : k - xs.length + 1 < ys.length := by omega
      have hidx : xs.length + (k - xs.length + 1) - 1 = k := by omega
      have haux := spliceWaves_getElem_right (xs := xs) hj0 hj
      simpa [hidx] using haux
  refine ⟨List.isChain_iff_getElem.mpr fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [hlen] at hi
    rw [get_eq i (by omega), get_eq (i + 1) (by omega)]
    by_cases h1 : i < xs.length
    · rw [dite_eq_left h1]
      by_cases h2 : i + 1 < xs.length
      · rw [dite_eq_left h2]
        exact hxs.getElem_lt (by omega) h2
      · rw [dite_eq_right h2]
        have h_eq1 : xs[i]'h1 = ys[0] := by
          calc
            xs[i]'h1 = xs[xs.length - 1] := by congr 1; omega
            _ = ys[0] := hend
        have h_eq2 : ys[i + 1 - xs.length + 1]'(by omega) = ys[1] := by congr 1; omega
        rw [h_eq1, h_eq2]
        exact hys.getElem_lt (by omega) (by omega)
    · have h2 : ¬ i + 1 < xs.length := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
      exact hys.getElem_lt (by omega) (by omega)
  · simp only [hlen] at hi
    rw [get_eq i (by omega), get_eq (i + 1) (by omega), get_eq (i + 2) (by omega)]
    by_cases h1 : i < xs.length
    · rw [dite_eq_left h1]
      by_cases h2 : i + 1 < xs.length
      · rw [dite_eq_left h2]
        by_cases h3 : i + 2 < xs.length
        · rw [dite_eq_left h3]
          exact hxs.2 i h3
        · rw [dite_eq_right h3]
          have h_eq0 : xs[i]'h1 = xs[xs.length - 2] := by congr 1; omega
          have h_eq1 : xs[i + 1]'h2 = xs[xs.length - 1] := by congr 1; omega
          have h_eq2 : ys[i + 2 - xs.length + 1]'(by omega) = ys[1] := by congr 1; omega
          rw [h_eq0, h_eq1, h_eq2]
          linarith
      · have h3 : ¬ i + 2 < xs.length := by omega
        rw [dite_eq_right h2, dite_eq_right h3]
        have h_eq0 : xs[i]'h1 = ys[0] := by
          calc
            xs[i]'h1 = xs[xs.length - 1] := by congr 1; omega
            _ = ys[0] := hend
        have h_eq1 : ys[i + 1 - xs.length + 1]'(by omega) = ys[0 + 1] := by congr 1; omega
        have h_eq2 : ys[i + 2 - xs.length + 1]'(by omega) = ys[0 + 2] := by congr 1; omega
        rw [h_eq0, h_eq1, h_eq2]
        exact hys.2 0 (by omega)
    · have h2 : ¬ i + 1 < xs.length := by omega
      have h3 : ¬ i + 2 < xs.length := by omega
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
      have h_eq1 : ys[i + 1 - xs.length + 1]'(by omega) = ys[(i - xs.length + 1) + 1] := by
        congr 1; omega
      have h_eq2 : ys[i + 2 - xs.length + 1]'(by omega) = ys[(i - xs.length + 1) + 2] := by
        congr 1; omega
      rw [h_eq1, h_eq2]
      exact hys.2 (i - xs.length + 1) (by omega)

/-- The discrete interval $[n] = \{1, \ldots, n\} \subseteq \mathbb{Z}$. -/
def IccOne (n : ℕ) : Finset ℤ :=
  Finset.Icc 1 (n : ℤ)

lemma iccOne_def (n : ℕ) : IccOne n = Finset.Icc 1 (n : ℤ) := rfl

@[simp]
lemma mem_iccOne {n : ℕ} {x : ℤ} : x ∈ IccOne n ↔ 1 ≤ x ∧ x ≤ n := by
  simp [IccOne]

@[simp]
lemma card_iccOne (n : ℕ) : (IccOne n).card = n := by
  simp [IccOne]

/-- A subset $A \subseteq [n]$ has density at least one half if $|A| \ge n / 2$. -/
def HasHalfDensity (n : ℕ) (A : Finset ℤ) : Prop :=
  A ⊆ IccOne n ∧ (n : ℝ) / 2 ≤ (A.card : ℝ)

lemma hasHalfDensity_def (n : ℕ) (A : Finset ℤ) :
    HasHalfDensity n A ↔ A ⊆ IccOne n ∧ (n : ℝ) / 2 ≤ (A.card : ℝ) :=
  Iff.rfl

lemma hasHalfDensity_iff_two_mul {n : ℕ} {A : Finset ℤ} :
    HasHalfDensity n A ↔ A ⊆ IccOne n ∧ n ≤ 2 * A.card := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h1 : (n : ℝ) ≤ (2 * A.card : ℕ) := by push_cast; linarith
    exact Nat.cast_le.mp h1
  · intro h
    have h1 : (n : ℝ) ≤ (2 * A.card : ℕ) := Nat.cast_le.mpr h
    push_cast at h1
    linarith

/-- Predicate asserting that $A$ contains an ascending wave of length $k$. -/
def ContainsWaveOfLength (A : Finset ℤ) (k : ℕ) : Prop :=
  ∃ xs : List ℤ, (∀ x ∈ xs, x ∈ A) ∧ IsAscendingWave xs ∧ xs.length = k

lemma containsWaveOfLength_def (A : Finset ℤ) (k : ℕ) :
    ContainsWaveOfLength A k ↔
      ∃ xs : List ℤ, (∀ x ∈ xs, x ∈ A) ∧ IsAscendingWave xs ∧ xs.length = k :=
  Iff.rfl

lemma ContainsWaveOfLength.mono {A : Finset ℤ} {k₁ k₂ : ℕ}
    (h : ContainsWaveOfLength A k₂) (hk : k₁ ≤ k₂) :
    ContainsWaveOfLength A k₁ := by
  rcases h with ⟨xs, hsub, hwave, rfl⟩
  refine ⟨xs.take k₁, fun x hx ↦ hsub x (List.mem_of_mem_take hx), hwave.take k₁, ?_⟩
  simp [List.length_take, hk]

lemma containsWaveOfLength_one_of_nonempty {A : Finset ℤ} (hA : A.Nonempty) :
    ContainsWaveOfLength A 1 := by
  rcases hA with ⟨a, ha⟩
  exact ⟨[a], by simp [ha], isAscendingWave_singleton a, rfl⟩

/-- Every ascending wave contained in a finite set $A$ has length at most $|A|$. -/
lemma wave_length_le_card {A : Finset ℤ} {xs : List ℤ}
    (hsub : ∀ x ∈ xs, x ∈ A) (hwave : IsAscendingWave xs) :
    xs.length ≤ A.card := by
  calc
    xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hwave.nodup).symm
    _ ≤ A.card := Finset.card_le_card fun x hx ↦ hsub x (List.mem_toFinset.mp hx)

/-- The dense-set ascending-wave function $g(n)$: the largest integer $k$ such that every
subset $A \subseteq [n]$ with $|A| \ge n / 2$ contains an ascending wave of length $k$. -/
noncomputable def denseWaveNumber (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ A : Finset ℤ, HasHalfDensity n A → ContainsWaveOfLength A k}

lemma denseWaveNumber_def (n : ℕ) :
    denseWaveNumber n =
      sSup {k : ℕ | ∀ A : Finset ℤ, HasHalfDensity n A → ContainsWaveOfLength A k} :=
  rfl

lemma denseWaveNumber_set_bddAbove (n : ℕ) :
    BddAbove {k : ℕ | ∀ A : Finset ℤ, HasHalfDensity n A → ContainsWaveOfLength A k} := by
  refine ⟨n, fun k hk ↦ ?_⟩
  have hfull : HasHalfDensity n (IccOne n) := by
    refine ⟨Finset.Subset.refl _, ?_⟩
    simp only [card_iccOne]
    linarith
  rcases hk (IccOne n) hfull with ⟨xs, hsub, hwave, rfl⟩
  calc
    xs.length ≤ (IccOne n).card := wave_length_le_card hsub hwave
    _ = n := card_iccOne n

lemma one_mem_denseWaveNumber_set {n : ℕ} (hn : 1 ≤ n) :
    1 ∈ {k : ℕ | ∀ A : Finset ℤ, HasHalfDensity n A → ContainsWaveOfLength A k} := by
  intro A hA
  have hpos : 0 < A.card := by
    have h2 := (hasHalfDensity_iff_two_mul.mp hA).2
    omega
  exact containsWaveOfLength_one_of_nonempty (Finset.card_pos.mp hpos)

/-- Every half-dense subset $A \subseteq [n]$ ($n \ge 1$) contains an ascending wave of length
`denseWaveNumber n`. -/
theorem denseWaveNumber_spec {n : ℕ} (hn : 1 ≤ n) {A : Finset ℤ} (hA : HasHalfDensity n A) :
    ContainsWaveOfLength A (denseWaveNumber n) :=
  Nat.sSup_mem ⟨1, one_mem_denseWaveNumber_set hn⟩ (denseWaveNumber_set_bddAbove n) A hA

/-- Lower bound criterion for $g(n)$. -/
theorem le_denseWaveNumber {n k : ℕ}
    (hk : ∀ A : Finset ℤ, HasHalfDensity n A → ContainsWaveOfLength A k) :
    k ≤ denseWaveNumber n :=
  le_csSup (denseWaveNumber_set_bddAbove n) hk

/-- Upper bound criterion for $g(n)$. -/
theorem denseWaveNumber_le {n k : ℕ} (hn : 1 ≤ n)
    (hno : ∃ A : Finset ℤ, HasHalfDensity n A ∧ ¬ ContainsWaveOfLength A (k + 1)) :
    denseWaveNumber n ≤ k := by
  by_contra hlt
  push Not at hlt
  rcases hno with ⟨A, hA, hnot⟩
  exact hnot ((denseWaveNumber_spec hn hA).mono hlt)

/-- Conjecture 1.1 of Alon and Spencer (1989): $g(n) = \Theta((\log n)^2)$. -/
def alonSpencerConjecture : Prop :=
  Asymptotics.IsTheta Filter.atTop
    (fun n : ℕ ↦ (denseWaveNumber n : ℝ))
    (fun n : ℕ ↦ (Real.log n) ^ 2)

lemma alonSpencerConjecture_def :
    alonSpencerConjecture ↔
      Asymptotics.IsTheta Filter.atTop
        (fun n : ℕ ↦ (denseWaveNumber n : ℝ))
        (fun n : ℕ ↦ (Real.log n) ^ 2) :=
  Iff.rfl

end Papers.arxiv_2608_21675
