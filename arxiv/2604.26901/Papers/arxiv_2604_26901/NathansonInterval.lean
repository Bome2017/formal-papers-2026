module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Kerou Wen, "On the
   automorphisms of the power semigroups of a numerical semigroup", arXiv:2604.26901,
   https://arxiv.org/abs/2604.26901, DOI: https://doi.org/10.1112/tlm3.70030. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-!
# Nathanson's Fundamental Theorem of Additive Number Theory and Scaled Sumset Intervals

This module establishes the pointwise $n$-fold sumset calculus on finite subsets of $\mathbb{N}$
and proves Nathanson's Fundamental Theorem of Additive Number Theory (1972) on the asymptotic
interval structure of $n$-fold sumsets $n A$, together with its scaled interval corollary for
finite sets $A \subseteq \mathbb{N}$ with $0 \in A$ and $|A| \ge 3$ used in Tringali--Yan (2025,
Lemma 2.4) and in the automorphism rigidity of $\mathcal{P}_0(H)$ for numerical monoids $H$
(`arXiv:2604.26901`).

## Main declarations

- `Papers.arxiv_2604_26901.finsetNsmul`,
  `Papers.arxiv_2604_26901.coe_finsetNsmul`,
  `Papers.arxiv_2604_26901.finsetNsmul_add`,
  `Papers.arxiv_2604_26901.finsetNsmul_subset_finsetNsmul_of_le`.
- `Papers.arxiv_2604_26901.exists_bezout_finsetNsmul_of_gcd_eq_one`: Bézout unit-gap
  decomposition $P = Q + 1$ in repeated sumsets of a coprime finite subset of $\mathbb{N}$
  containing a positive element.
- `Papers.arxiv_2604_26901.exists_Icc_subset_finsetNsmul_of_gcd_eq_one`: Nathanson's asymptotic
  interval theorem $\llbracket C_1, n \max A - C_2 \rrbracket \subseteq n A$ for sufficiently
  large $n$.
- `Papers.arxiv_2604_26901.exists_scaled_Icc_subset_finsetNsmul_of_three_le_card`: scaled interval
  inclusion $g \cdot \llbracket C_1, n m' - C_2 \rrbracket \subseteq n A$ for $0 \in A$ and
  $|A| \ge 3$.

## Source correspondence

- Source paper: `sect_03.tex` (`arXiv:2604.26901`)
  - `\label{(0,x) fixed}` (`sect_03.tex:7-9, 18-22`, external prerequisite Nathanson 1972 /
    Tringali--Yan 2025, Lemma 2.4): `finsetNsmul`,
    `exists_bezout_finsetNsmul_of_gcd_eq_one`,
    `exists_Icc_subset_finsetNsmul_of_gcd_eq_one`,
    `exists_scaled_Icc_subset_finsetNsmul_of_three_le_card`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_26901

open scoped Pointwise

section PointwiseNsmul

/-- Pointwise $n$-fold sumset $n A = \underbrace{A + \cdots + A}_{n}$ of a finite subset
$A \subseteq \mathbb{N}$, defined recursively by $0 A = \{0\}$ and $(n + 1) A = n A + A$. -/
def finsetNsmul (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  match n with
  | 0 => {0}
  | n + 1 => finsetNsmul n A + A

/-- Definitional unfolding of `finsetNsmul`. -/
lemma finsetNsmul_def (n : ℕ) (A : Finset ℕ) :
    finsetNsmul n A = Nat.rec {0} (fun _ ih ↦ ih + A) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finsetNsmul, ih]

/-- Zero-fold sumset is `{0}`. -/
@[simp, grind =] lemma finsetNsmul_zero (A : Finset ℕ) : finsetNsmul 0 A = {0} := rfl

/-- Successor sumset `(n + 1) A = n A + A`. -/
@[simp, grind =] lemma finsetNsmul_succ (n : ℕ) (A : Finset ℕ) :
    finsetNsmul (n + 1) A = finsetNsmul n A + A := rfl

/-- One-fold sumset `1 A = A`. -/
lemma finsetNsmul_one (A : Finset ℕ) : finsetNsmul 1 A = A := by
  rw [finsetNsmul_succ, finsetNsmul_zero]
  exact zero_add A

/-- Coercion of `finsetNsmul n A` to `Set ℕ` coincides with pointwise `n • (A : Set ℕ)`. -/
@[simp, grind =] theorem coe_finsetNsmul (n : ℕ) (A : Finset ℕ) :
    (finsetNsmul n A : Set ℕ) = n • (A : Set ℕ) := by
  induction n with
  | zero =>
    rw [finsetNsmul_zero, zero_nsmul, Finset.coe_singleton]
    rfl
  | succ n ih =>
    rw [finsetNsmul_succ, Finset.coe_add, ih, succ_nsmul]

/-- Additive law $(m + n) A = m A + n A$ for pointwise `Finset ℕ` sumsets. -/
theorem finsetNsmul_add (m n : ℕ) (A : Finset ℕ) :
    finsetNsmul (m + n) A = finsetNsmul m A + finsetNsmul n A := by
  apply Finset.coe_injective
  simp only [coe_finsetNsmul, Finset.coe_add, add_nsmul]

/-- Monotonicity in the summand count when $0 \in A$: $m \le n \implies m A \subseteq n A$. -/
theorem finsetNsmul_subset_finsetNsmul_of_le {A : Finset ℕ} (h0 : 0 ∈ A) {m n : ℕ}
    (hmn : m ≤ n) : finsetNsmul m A ⊆ finsetNsmul n A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp only [add_zero, Finset.Subset.rfl]
  | succ k ih =>
    intro x hx
    rw [← add_assoc, finsetNsmul_succ]
    exact add_zero x ▸ Finset.add_mem_add (ih hx) h0

private lemma finsetNsmul_mono {s t : Finset ℕ} (hst : s ⊆ t) (n : ℕ) :
    finsetNsmul n s ⊆ finsetNsmul n t := by
  induction n with
  | zero => simp only [finsetNsmul_zero, Finset.Subset.rfl]
  | succ n ih =>
    rw [finsetNsmul_succ, finsetNsmul_succ]
    exact Finset.add_subset_add ih hst

private lemma mul_mem_finsetNsmul {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) (k : ℕ) :
    k * a ∈ finsetNsmul k A := by
  induction k with
  | zero => simp only [zero_mul, finsetNsmul_zero, Finset.mem_singleton]
  | succ k ih =>
    rw [Nat.succ_mul, finsetNsmul_succ]
    exact Finset.add_mem_add ih ha

private lemma mul_mem_finsetNsmul_mul {A : Finset ℕ} {r x : ℕ} (hx : x ∈ finsetNsmul r A)
    (k : ℕ) : k * x ∈ finsetNsmul (k * r) A := by
  induction k with
  | zero => simp only [zero_mul, finsetNsmul_zero, Finset.mem_singleton]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, finsetNsmul_add]
    exact Finset.add_mem_add ih hx

private lemma le_mul_max'_of_mem_finsetNsmul {A : Finset ℕ} (hne : A.Nonempty) :
    ∀ {n x : ℕ}, x ∈ finsetNsmul n A → x ≤ n * A.max' hne
  | 0, x, hx => by
    simp only [finsetNsmul_zero, Finset.mem_singleton] at hx
    omega
  | n + 1, x, hx => by
    rw [finsetNsmul_succ, Finset.mem_add] at hx
    rcases hx with ⟨y, hy, a, ha, rfl⟩
    have hy_le := le_mul_max'_of_mem_finsetNsmul hne hy
    have ha_le := Finset.le_max' A a ha
    rw [Nat.succ_mul]
    omega

end PointwiseNsmul

section BezoutSumset

private lemma exists_bezout_finsetNsmul_gcd (A : Finset ℕ) (hpos : ∃ a ∈ A, 0 < a) :
    ∃ P Q r₁ r₂ : ℕ, P = Q + A.gcd id ∧ P ∈ finsetNsmul r₁ A ∧ Q ∈ finsetNsmul r₂ A := by
  induction A using Finset.induction_on with
  | empty =>
    rcases hpos with ⟨_, hmem, _⟩
    exact absurd hmem (Finset.notMem_empty _)
  | @insert a s _ ih =>
    by_cases hs_pos : ∃ b ∈ s, 0 < b
    · obtain ⟨P₀, Q₀, u₁, u₂, hPQ₀, hP₀, hQ₀⟩ := ih hs_pos
      have hsub : s ⊆ insert a s := Finset.subset_insert a s
      have hP₀' : P₀ ∈ finsetNsmul u₁ (insert a s) := finsetNsmul_mono hsub u₁ hP₀
      have hQ₀' : Q₀ ∈ finsetNsmul u₂ (insert a s) := finsetNsmul_mono hsub u₂ hQ₀
      let g := (insert a s).gcd id
      let gₛ := s.gcd id
      have hg : g = Nat.gcd a gₛ := Finset.gcd_insert
      let x : ℤ := Nat.gcdA a gₛ
      let y : ℤ := Nat.gcdB a gₛ
      have hbez : (g : ℤ) = (a : ℤ) * x + (gₛ : ℤ) * y := by
        rw [hg]
        exact Int.gcd_eq_gcd_ab a gₛ
      let x₁ := x.toNat
      let x₂ := (-x).toNat
      let y₁ := y.toNat
      let y₂ := (-y).toNat
      have hx_eq : x = (x₁ : ℤ) - (x₂ : ℤ) := by omega
      have hy_eq : y = (y₁ : ℤ) - (y₂ : ℤ) := by omega
      refine ⟨x₁ * a + y₁ * P₀ + y₂ * Q₀, x₂ * a + y₁ * Q₀ + y₂ * P₀,
        x₁ + y₁ * u₁ + y₂ * u₂, x₂ + y₁ * u₂ + y₂ * u₁, ?_, ?_, ?_⟩
      · have hcast : ((x₁ * a + y₁ * P₀ + y₂ * Q₀ : ℕ) : ℤ) -
            ((x₂ * a + y₁ * Q₀ + y₂ * P₀ : ℕ) : ℤ) =
            (a : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) +
              ((P₀ : ℤ) - (Q₀ : ℤ)) * ((y₁ : ℤ) - (y₂ : ℤ)) := by
          push_cast
          ring
        have hPQ₀_int : (P₀ : ℤ) - (Q₀ : ℤ) = (gₛ : ℤ) := by omega
        rw [← hx_eq, hPQ₀_int, ← hy_eq, ← hbez] at hcast
        omega
      · rw [finsetNsmul_add, finsetNsmul_add]
        exact Finset.add_mem_add
          (Finset.add_mem_add (mul_mem_finsetNsmul (Finset.mem_insert_self a s) x₁)
            (mul_mem_finsetNsmul_mul hP₀' y₁))
          (mul_mem_finsetNsmul_mul hQ₀' y₂)
      · rw [finsetNsmul_add, finsetNsmul_add]
        exact Finset.add_mem_add
          (Finset.add_mem_add (mul_mem_finsetNsmul (Finset.mem_insert_self a s) x₂)
            (mul_mem_finsetNsmul_mul hQ₀' y₁))
          (mul_mem_finsetNsmul_mul hP₀' y₂)
    · push Not at hs_pos
      have ha_pos : 0 < a := by
        rcases hpos with ⟨x, hx, hx_pos⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hx_pos
        · exact absurd (hs_pos x hxs) (by omega)
      have hs_gcd : s.gcd id = 0 := Finset.gcd_eq_zero_iff.mpr fun b hb ↦ by
        have := hs_pos b hb
        simp only [id_eq]
        omega
      have hg : (insert a s).gcd id = a := by
        rw [Finset.gcd_insert, hs_gcd, id_eq, gcd_zero_right, normalize_eq]
      refine ⟨a, 0, 1, 0, by rw [hg, zero_add], ?_, ?_⟩
      · rw [finsetNsmul_one]
        exact Finset.mem_insert_self a s
      · rw [finsetNsmul_zero]
        exact Finset.mem_singleton_self 0

/-- **Bézout unit-gap decomposition**: if a finite subset $A \subseteq \mathbb{N}$ satisfies
$\gcd(A) = 1$ and contains a positive element, then there exist $P, Q, r_1, r_2 \in \mathbb{N}$
such that $P = Q + 1$, $P \in r_1 A$, and $Q \in r_2 A$. -/
theorem exists_bezout_finsetNsmul_of_gcd_eq_one {A : Finset ℕ} (hgcd : A.gcd id = 1)
    (hpos : ∃ a ∈ A, 0 < a) :
    ∃ P Q r₁ r₂ : ℕ, P = Q + 1 ∧ P ∈ finsetNsmul r₁ A ∧ Q ∈ finsetNsmul r₂ A := by
  simpa only [hgcd] using exists_bezout_finsetNsmul_gcd A hpos

end BezoutSumset

section NathansonInterval

/-- **Nathanson's Fundamental Theorem of Additive Number Theory**: for any finite subset
$A \subseteq \mathbb{N}$ with $0 \in A$ and $\gcd(A) = 1$, letting $m = \max A$, there exist
constants $C_1, C_2, N_0 \in \mathbb{N}$ such that for all $n \ge N_0$,
$\llbracket C_1, n m - C_2 \rrbracket \subseteq n A$ and every element of $n A$ is at most
$n m$. -/
theorem exists_Icc_subset_finsetNsmul_of_gcd_eq_one {A : Finset ℕ} (h0 : 0 ∈ A)
    (hgcd : A.gcd id = 1) (hne : A.Nonempty) :
    ∃ C₁ C₂ N₀ : ℕ, ∀ n ≥ N₀,
      Finset.Icc C₁ (n * A.max' hne - C₂) ⊆ finsetNsmul n A ∧
        ∀ x ∈ finsetNsmul n A, x ≤ n * A.max' hne := by
  set m := A.max' hne
  have hm_mem : m ∈ A := Finset.max'_mem A hne
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hA0 : A.gcd id = 0 := Finset.gcd_eq_zero_iff.mpr fun a ha ↦ by
      have := Finset.le_max' A a ha
      simp only [id_eq]
      omega
    omega
  obtain ⟨P, Q, r₁, r₂, hPQ, hP, hQ⟩ :=
    exists_bezout_finsetNsmul_of_gcd_eq_one hgcd ⟨m, hm_mem, by omega⟩
  let N₁ := m * max r₁ r₂
  have h_res : ∀ j < m, m * Q + j ∈ finsetNsmul N₁ A := by
    intro j hj
    have h_eq : m * Q + j = j * P + (m - j) * Q := by
      rw [hPQ]
      have h1 : j * (Q + 1) = j * Q + j := by ring
      have h2 : j * Q + (m - j) * Q = (j + (m - j)) * Q := by ring
      have h3 : j + (m - j) = m := Nat.add_sub_of_le (le_of_lt hj)
      rw [h1, add_right_comm (j * Q) j ((m - j) * Q), h2, h3]
    have h_mem : j * P + (m - j) * Q ∈ finsetNsmul (j * r₁ + (m - j) * r₂) A := by
      rw [finsetNsmul_add]
      exact Finset.add_mem_add (mul_mem_finsetNsmul_mul hP j) (mul_mem_finsetNsmul_mul hQ (m - j))
    have h_le : j * r₁ + (m - j) * r₂ ≤ N₁ := by
      have h1 : j * r₁ ≤ j * max r₁ r₂ := Nat.mul_le_mul_left j (le_max_left r₁ r₂)
      have h2 : (m - j) * r₂ ≤ (m - j) * max r₁ r₂ :=
        Nat.mul_le_mul_left (m - j) (le_max_right r₁ r₂)
      have h3 : j * max r₁ r₂ + (m - j) * max r₁ r₂ = (j + (m - j)) * max r₁ r₂ := by ring
      have h4 : j + (m - j) = m := Nat.add_sub_of_le (le_of_lt hj)
      rw [h4] at h3
      dsimp only [N₁]
      omega
    rw [h_eq]
    exact finsetNsmul_subset_finsetNsmul_of_le h0 h_le h_mem
  refine ⟨m * Q, (N₁ + 1) * m, N₁ + 1, fun n hn ↦ ⟨fun x hx ↦ ?_, ?_⟩⟩
  · rw [Finset.mem_Icc] at hx
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h_upper : x - m * Q ≤ q * m := by
      have h1 : (N₁ + 1 + q) * m - (N₁ + 1) * m = q * m := by
        have hmul : (N₁ + 1 + q) * m = (N₁ + 1) * m + q * m := by ring
        omega
      omega
    let d := x - m * Q
    let k := d / m
    let j := d % m
    have hj_lt : j < m := Nat.mod_lt d (by omega)
    have hd_eq : m * k + j = d := Nat.div_add_mod d m
    have hk_le : k ≤ q := by
      have hkm : k * m ≤ q * m := by
        have hkm' : k * m = m * k := mul_comm k m
        omega
      exact Nat.le_of_mul_le_mul_right hkm (by omega)
    have hk_mem : k * m ∈ finsetNsmul (1 + q) A :=
      finsetNsmul_subset_finsetNsmul_of_le h0 (by omega) (mul_mem_finsetNsmul hm_mem k)
    have hx_eq : x = (m * Q + j) + k * m := by
      have hkm : k * m = m * k := mul_comm k m
      omega
    rw [hx_eq, add_assoc, finsetNsmul_add]
    exact Finset.add_mem_add (h_res j hj_lt) hk_mem
  · intro x hx
    exact le_mul_max'_of_mem_finsetNsmul hne hx

/-- **Scaled Nathanson interval corollary**: for any finite subset $A \subseteq \mathbb{N}$
with $0 \in A$ and $|A| \ge 3$, letting $g = \gcd(A) \ge 1$, there exist $C_1, C_2, N_0, m'
\in \mathbb{N}$ with $m' \ge 2$ such that for all $n \ge N_0$, $g \cdot j \in n A$ for every
$j \in \llbracket C_1, n m' - C_2 \rrbracket$, and every element of $n A$ has the form $g \cdot j$
for some $j \le n m'$. -/
theorem exists_scaled_Icc_subset_finsetNsmul_of_three_le_card {A : Finset ℕ} (h0 : 0 ∈ A)
    (hcard : 3 ≤ A.card) :
    ∃ g C₁ C₂ N₀ m' : ℕ, 1 ≤ g ∧ 2 ≤ m' ∧
      ∀ n ≥ N₀,
        (∀ j ∈ Finset.Icc C₁ (n * m' - C₂), g * j ∈ finsetNsmul n A) ∧
          ∀ x ∈ finsetNsmul n A, ∃ j ≤ n * m', x = g * j := by
  let g := A.gcd id
  have hg_pos : 1 ≤ g := by
    by_contra hg0
    have hg_eq : g = 0 := by omega
    have hA_sub : A ⊆ {0} := fun a ha ↦ by
      have hdvd : g ∣ id a := Finset.gcd_dvd ha
      rw [hg_eq, zero_dvd_iff, id_eq] at hdvd
      exact Finset.mem_singleton.mpr hdvd
    have hcard_le : A.card ≤ 1 := (Finset.card_le_card hA_sub).trans (by simp)
    omega
  let A' := A.image (· / g)
  have h0' : 0 ∈ A' := Finset.mem_image.mpr ⟨0, h0, Nat.zero_div g⟩
  have hne' : A'.Nonempty := ⟨0, h0'⟩
  have hmul_div : ∀ a ∈ A, g * (a / g) = a := fun a ha ↦ Nat.mul_div_cancel' (Finset.gcd_dvd ha)
  have hinj : Set.InjOn (· / g) A := fun a ha b hb hab ↦ by
    dsimp only at hab
    rw [← hmul_div a ha, ← hmul_div b hb, hab]
  have hcard' : 3 ≤ A'.card := by
    rw [Finset.card_image_of_injOn hinj]
    exact hcard
  have hgcd' : A'.gcd id = 1 := by
    apply Nat.dvd_one.mp
    have hdvd_g : g * A'.gcd id ∣ g * 1 := by
      rw [mul_one]
      refine Finset.dvd_gcd fun a ha ↦ ?_
      have ha' : a / g ∈ A' := Finset.mem_image_of_mem (· / g) ha
      have hd : A'.gcd id ∣ a / g := Finset.gcd_dvd ha'
      calc
        g * A'.gcd id ∣ g * (a / g) := Nat.mul_dvd_mul_left g hd
        _ = id a := by simp only [id_eq, hmul_div a ha]
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < g)).mp hdvd_g
  set m' := A'.max' hne'
  have hm' : 2 ≤ m' := by
    by_contra hm_lt
    have hsub : A' ⊆ Finset.Icc 0 1 := fun b hb ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le b, by have := Finset.le_max' A' b hb; omega⟩
    have hcard_le : A'.card ≤ 2 := (Finset.card_le_card hsub).trans (by simp)
    omega
  have hscale_mem : ∀ n j, j ∈ finsetNsmul n A' → g * j ∈ finsetNsmul n A := by
    intro n
    induction n with
    | zero =>
      intro j hj
      simp only [finsetNsmul_zero, Finset.mem_singleton] at hj ⊢
      subst hj
      exact Nat.mul_zero g
    | succ n ih =>
      intro j hj
      rw [finsetNsmul_succ, Finset.mem_add] at hj ⊢
      rcases hj with ⟨j₁, hj₁, b, hb, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      exact ⟨g * j₁, ih j₁ hj₁, a, ha, by rw [Nat.mul_add, hmul_div a ha]⟩
  have hfactor : ∀ n x, x ∈ finsetNsmul n A → ∃ j ∈ finsetNsmul n A', x = g * j := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simp only [finsetNsmul_zero, Finset.mem_singleton] at hx ⊢
      exact ⟨0, rfl, by omega⟩
    | succ n ih =>
      intro x hx
      rw [finsetNsmul_succ, Finset.mem_add] at hx
      rcases hx with ⟨x₁, hx₁, a, ha, rfl⟩
      obtain ⟨j₁, hj₁, rfl⟩ := ih x₁ hx₁
      refine ⟨j₁ + a / g, ?_, ?_⟩
      · rw [finsetNsmul_succ]
        exact Finset.add_mem_add hj₁ (Finset.mem_image_of_mem (· / g) ha)
      · rw [Nat.mul_add, hmul_div a ha]
  obtain ⟨C₁, C₂, N₀, hN₀⟩ := exists_Icc_subset_finsetNsmul_of_gcd_eq_one h0' hgcd' hne'
  refine ⟨g, C₁, C₂, N₀, m', hg_pos, hm', fun n hn ↦ ⟨?_, ?_⟩⟩
  · intro j hj
    exact hscale_mem n j ((hN₀ n hn).1 hj)
  · intro x hx
    obtain ⟨j, hj_mem, rfl⟩ := hfactor n x hx
    exact ⟨j, (hN₀ n hn).2 j hj_mem, rfl⟩

end NathansonInterval

section BenchmarkFiniteSets

/-- Benchmark verification on $\{0, 2, 3\}$: the $2$-fold sumset $2 \{0, 2, 3\}$ contains the
integer interval $\llbracket 2, 6 \rrbracket$. -/
theorem Icc_subset_finsetNsmul_two_zero_two_three :
    Finset.Icc 2 6 ⊆ finsetNsmul 2 ({0, 2, 3} : Finset ℕ) := by
  decide

/-- Benchmark verification on $\{0, 3, 5\}$: the $4$-fold sumset $4 \{0, 3, 5\}$ contains the
integer interval $\llbracket 8, 16 \rrbracket$. -/
theorem Icc_subset_finsetNsmul_four_zero_three_five :
    Finset.Icc 8 16 ⊆ finsetNsmul 4 ({0, 3, 5} : Finset ℕ) := by
  decide

/-- Benchmark verification on $\{0, 2, 4\}$: every element of $2 \{0, 2, 4\}$ is divisible by
$\gcd(\{0, 2, 4\}) = 2$, and $2 \cdot \llbracket 0, 4 \rrbracket \subseteq 2 \{0, 2, 4\}$. -/
theorem finsetNsmul_two_zero_two_four_even_and_scaled_Icc :
    (∀ x ∈ finsetNsmul 2 ({0, 2, 4} : Finset ℕ), 2 ∣ x) ∧
      ∀ j ∈ Finset.Icc 0 4, 2 * j ∈ finsetNsmul 2 ({0, 2, 4} : Finset ℕ) := by
  decide

end BenchmarkFiniteSets

end Papers.arxiv_2604_26901
