module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
   "Kernel-Checked Frontier Certificates for Erdős Problem 414", arXiv:2609.22298 (v1),
   https://arxiv.org/abs/2609.22298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Interval
public import Mathlib.Logic.Function.Iterate

/-!
# Definitions for Erdős Problem 414 Frontier Certificates

This module defines the divisor-count function $\tau(n)$, the divisor-step map
$h(n) = n + \tau(n)$, the orbit-coalescence relation $a \sim b$ (`Coal`), the frontier crossing
set $F_N$, and Li's square-annular exit sets $E_k$ and active-deficit counts $a_k$ from Mian and
Siddique, *Kernel-Checked Frontier Certificates for Erdős Problem 414* (`arXiv:2609.22298v1`).
-/

public section

namespace Papers.arxiv_2609_22298

/-- The divisor-count function $\tau(n) = |\{d \in \mathbb{N} : d \mid n\}|$, defined on canonical
Mathlib divisor finsets `n.divisors.card`. -/
@[expose]
def tau (n : ℕ) : ℕ :=
  n.divisors.card

/-- Definitional unfolding of `tau`. -/
theorem tau_def (n : ℕ) : tau n = n.divisors.card := by
  rfl

/-- At $n = 0$, $\tau(0) = 0$. -/
@[simp]
theorem tau_zero : tau 0 = 0 := by
  simp [tau]

/-- At $n = 1$, $\tau(1) = 1$. -/
@[simp]
theorem tau_one : tau 1 = 1 := by
  simp [tau]

/-- For every positive integer $n$, $\tau(n) \ge 1$. -/
theorem tau_pos {n : ℕ} (hn : 0 < n) : 0 < tau n := by
  rw [tau_def, Finset.card_pos]
  exact ⟨1, Nat.one_mem_divisors.mpr (Nat.ne_of_gt hn)⟩

/-- Spiro's divisor-step map $h(n) = n + \tau(n) = n + |n.\mathrm{divisors}|$ from Erdős Problem
414 (`arXiv:2609.22298v1`, Section 1 and Section 2). -/
@[expose]
def h (n : ℕ) : ℕ :=
  n + n.divisors.card

/-- Definitional unfolding of `h` in terms of `n.divisors.card`. -/
theorem h_def (n : ℕ) : h n = n + n.divisors.card := by
  rfl

/-- Expression of `h n` in terms of `tau n`. -/
theorem h_eq_add_tau (n : ℕ) : h n = n + tau n := by
  rfl

/-- At $n = 0$, $h(0) = 0$. -/
@[simp]
theorem h_zero : h 0 = 0 := by
  simp [h]

/-- At $n = 1$, $h(1) = 2$. -/
@[simp]
theorem h_one : h 1 = 2 := by
  simp [h]

/-- For every $n \in \mathbb{N}$, $n \le h(n)$. -/
theorem le_h (n : ℕ) : n ≤ h n := by
  exact Nat.le_add_right n n.divisors.card

/-- For every positive integer $n$, $n < h(n)$. -/
theorem lt_h {n : ℕ} (hn : 0 < n) : n < h n := by
  rw [h_eq_add_tau]
  exact Nat.lt_add_of_pos_right (tau_pos hn)

/-- For every positive integer $n$, $0 < h(n)$. -/
theorem h_pos {n : ℕ} (hn : 0 < n) : 0 < h n :=
  Nat.lt_trans hn (lt_h hn)

/-- For every positive integer $n$ and iterate count $k$, $0 < h^{[k]}(n)$. -/
theorem iterate_h_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < (h^[k]) n := by
  induction k generalizing n with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (h_pos hn)

/-- For every $n \in \mathbb{N}$ and iterate count $k$, $n \le h^{[k]}(n)$. -/
theorem le_iterate_h (n k : ℕ) : n ≤ (h^[k]) n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact Nat.le_trans (le_h n) (ih (h n))

/-- Orbit coalescence relation $a \sim b$ (`Coal a b`): there exist $i, j \in \mathbb{N}$ such that
$h^{[i]}(a) = h^{[j]}(b)$ (`arXiv:2609.22298v1`, Section 2). -/
@[expose]
def Coal (a b : ℕ) : Prop :=
  ∃ i j : ℕ, (h^[i]) a = (h^[j]) b

/-- Definitional unfolding of `Coal`. -/
theorem coal_def (a b : ℕ) : Coal a b ↔ ∃ i j : ℕ, (h^[i]) a = (h^[j]) b := by
  rfl

/-- Every integer $n$ coalesces with its one-step successor $h(n)$. -/
theorem coal_h (n : ℕ) : Coal n (h n) := by
  exact ⟨1, 0, rfl⟩

/-- Every integer $n$ coalesces with any iterate $h^{[k]}(n)$ along its forward orbit. -/
theorem coal_iterate (n k : ℕ) : Coal n ((h^[k]) n) := by
  exact ⟨k, 0, rfl⟩

/-- The statement of Erdős Problem 414 (Spiro's divisor-step coalescence conjecture): every pair of
positive integers eventually shares an orbit point under $h(n) = n + \tau(n)$. -/
def ErdosProblem414Conjecture : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Coal a b

/-- Definitional unfolding of `ErdosProblem414Conjecture`. -/
@[simp]
theorem erdosProblem414Conjecture_iff :
    ErdosProblem414Conjecture ↔ ∀ a b : ℕ, 0 < a → 0 < b → Coal a b := by
  rfl

/-- Li's frontier crossing set $F_N = \{h(m) : m < N \text{ and } h(m) \ge N\}$ at level $N$
(`arXiv:2609.22298v1`, Section 3). -/
def crossingSet (N : ℕ) : Finset ℕ :=
  ((Finset.range N).filter (fun m => N ≤ h m)).image h

/-- Membership characterization for `crossingSet N`. -/
@[simp]
theorem mem_crossingSet {N x : ℕ} :
    x ∈ crossingSet N ↔ ∃ m < N, N ≤ h m ∧ h m = x := by
  simp only [crossingSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range, and_assoc]

/-- The active-deficit finset $\{1 \le j \le 2k - 2 : \tau(k^2 - j) \ge j\}$ at square annulus
level $k$ (`arXiv:2609.22298v1`, Section 6). -/
def activeDeficitFinset (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * k - 2)).filter (fun j => j ≤ tau (k ^ 2 - j))

/-- The active-deficit count $a_k = \#\{1 \le j \le 2k - 2 : \tau(k^2 - j) \ge j\}$
(`arXiv:2609.22298v1`, Section 6). -/
def activeDeficitCount (k : ℕ) : ℕ :=
  (activeDeficitFinset k).card

/-- Definitional unfolding of `activeDeficitCount`. -/
theorem activeDeficitCount_def (k : ℕ) :
    activeDeficitCount k = (activeDeficitFinset k).card := by
  rfl

/-- Li's square-annular exit set
$E_k = \{\tau(k^2 - j) - j : 1 \le j \le 2k - 2,\ \tau(k^2 - j) \ge j\}$
(`arXiv:2609.22298v1`, Section 6). -/
def exitSet (k : ℕ) : Finset ℕ :=
  (activeDeficitFinset k).image (fun j => tau (k ^ 2 - j) - j)

/-- Definitional unfolding of `exitSet`. -/
theorem exitSet_def (k : ℕ) :
    exitSet k = (activeDeficitFinset k).image (fun j => tau (k ^ 2 - j) - j) := by
  rfl

/-- The exit-set cardinality $|E_k|$ is bounded by the active-deficit count $a_k$
(`arXiv:2609.22298v1`, Section 6: "$|E_k| \le a_k$"). -/
theorem card_exitSet_le_activeDeficitCount (k : ℕ) :
    (exitSet k).card ≤ activeDeficitCount k := by
  exact Finset.card_image_le

end Papers.arxiv_2609_22298
