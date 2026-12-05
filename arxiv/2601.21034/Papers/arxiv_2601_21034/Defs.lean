module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "A proof of Spence's formula
   using the reciprocity law for Dedekind sums", arXiv:2601.21034 (Spence_proof_Arxiv.tex,
   2026-01-28), https://arxiv.org/abs/2601.21034. Original paper copyright (c) 2026 Steven Brown,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holder is implied.
   See README.md. -/

public import PaperLib.NumberTheory.GaussSum.DedekindSum
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Core Definitions and Reduced Residue API for `arXiv:2601.21034`

This module defines the core mathematical objects from Steven Brown's paper *"A proof of Spence's
formula using the reciprocity law for Dedekind sums"* (`arXiv:2601.21034v1`,
`Spence_proof_Arxiv.tex`, 2026-01-28) inside `namespace Papers.arxiv_2601_21034`:

- `coprimeResidues`: the reduced residue set $\mathbb{U}(n) = \{a \in \{1, \dots, n\} :
  \gcd(a, n) = 1\}$.
- `coprimeSeq`: the strictly increasing enumeration $0 < a_1 < \cdots < a_{\varphi(n)} < n$
  indexed by `Fin n.totient`.
- `thetaSum` and `nuSum`: the Möbius floor and fractional-part sums
  $\theta_n(x) := \sum_{d \mid n} \mu(d) \lfloor x / d \rfloor$ and
  $\nu_n(x) := \sum_{d \mid n} \mu(d) \{x / d\}$.
- `spenceDedekindSum`: the auxiliary Dedekind double sum
  $S(n) := n \sum_{d_1 \mid n} \sum_{d_2 \mid n} \mu(d_1)\mu(d_2) s(n/d_1, n/d_2)$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius

namespace Papers.arxiv_2601_21034

/-! ### Reduced residue sets $\mathbb{U}(n)$ and ascending enumeration -/

/-- The finite set $\mathbb{U}(n) = \{a \in \{1, \dots, n\} : \gcd(a, n) = 1\}$.
For $n > 1$ this coincides with $\{a \in \mathbb{N} : 0 < a < n \land \gcd(a, n) = 1\}$,
and for $n = 1$ it equals $\{1\}$. -/
@[expose] def coprimeResidues (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun a ↦ a.Coprime n)

/-- Definitional unfolding of `coprimeResidues`. -/
theorem coprimeResidues_def (n : ℕ) :
    coprimeResidues n = (Finset.Icc 1 n).filter (fun a ↦ a.Coprime n) := rfl

/-- Membership characterization for `coprimeResidues`. -/
@[simp, grind =]
theorem mem_coprimeResidues {n a : ℕ} :
    a ∈ coprimeResidues n ↔ 1 ≤ a ∧ a ≤ n ∧ a.Coprime n := by
  simp [coprimeResidues, Finset.mem_Icc, and_assoc]

/-- For `1 < n`, `coprimeResidues n` equals the filter on `Finset.Ioo 0 n`. -/
theorem coprimeResidues_eq_filter_Ioo {n : ℕ} (hn : 1 < n) :
    coprimeResidues n = (Finset.Ioo 0 n).filter (fun a ↦ a.Coprime n) := by
  ext a
  simp only [mem_coprimeResidues, Finset.mem_filter, Finset.mem_Ioo]
  refine ⟨fun ⟨ha1, han, hcop⟩ ↦ ⟨⟨ha1, lt_of_le_of_ne han ?_⟩, hcop⟩,
    fun ⟨⟨ha0, han⟩, hcop⟩ ↦ ⟨ha0, han.le, hcop⟩⟩
  rintro rfl
  rw [Nat.coprime_self] at hcop
  omega

/-- For every `n : ℕ`, `coprimeResidues n` has cardinality `n.totient`. -/
theorem card_coprimeResidues (n : ℕ) :
    (coprimeResidues n).card = n.totient := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hlt
  · have hn : n = 0 := by omega
    subst hn
    decide
  · decide
  · have hEq : coprimeResidues n = (Finset.range n).filter (fun a ↦ n.Coprime a) := by
      ext a
      simp only [mem_coprimeResidues, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨_, han, hcop⟩ ↦ ⟨lt_of_le_of_ne han ?_, hcop.symm⟩,
        fun ⟨han, hcop⟩ ↦ ⟨Nat.pos_of_ne_zero ?_, han.le, hcop.symm⟩⟩
      · rintro rfl
        rw [Nat.coprime_self] at hcop
        omega
      · rintro rfl
        rw [Nat.coprime_zero_right] at hcop
        omega
    rw [hEq, Nat.totient_eq_card_coprime]

/-- Symmetry $a \in \mathbb{U}(n) \iff n - a \in \mathbb{U}(n)$ for `1 < n` and `a ≤ n`. -/
theorem sub_mem_coprimeResidues_iff {n a : ℕ} (hn : 1 < n) (ha : a ≤ n) :
    n - a ∈ coprimeResidues n ↔ a ∈ coprimeResidues n := by
  have hcop_iff : (n - a).Coprime n ↔ a.Coprime n := by
    have h1 : (n - a).gcd n = a.gcd n := by
      refine Nat.dvd_antisymm ?_ ?_
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have hsub := Nat.dvd_sub (Nat.gcd_dvd_right (n - a) n) (Nat.gcd_dvd_left (n - a) n)
        rwa [Nat.sub_sub_self ha] at hsub
      · exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right a n) (Nat.gcd_dvd_left a n))
          (Nat.gcd_dvd_right a n)
    simp [Nat.Coprime, h1]
  simp only [mem_coprimeResidues, hcop_iff]
  constructor
  · rintro ⟨hna1, _, hcop⟩
    have ha0 : 0 < a := by
      by_contra ha_le
      have : a = 0 := by omega
      subst this
      rw [Nat.coprime_zero_left] at hcop
      omega
    exact ⟨ha0, ha, hcop⟩
  · rintro ⟨ha1, _, hcop⟩
    refine ⟨?_, Nat.sub_le n a, hcop⟩
    by_contra hlt
    have : n - a = 0 := by omega
    have : a = n := by omega
    subst this
    rw [Nat.coprime_self] at hcop
    omega

/-- Reindexing a sum over `coprimeResidues n` by `a ↦ n - a` for `1 < n`. -/
theorem sum_coprimeResidues_sub {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 < n) (f : ℕ → M) :
    ∑ a ∈ coprimeResidues n, f (n - a) = ∑ a ∈ coprimeResidues n, f a := by
  refine Finset.sum_bij (fun a _ ↦ n - a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha
    exact (sub_mem_coprimeResidues_iff hn (mem_coprimeResidues.mp ha).2.1).mpr ha
  · intro a ha b hb hab
    have ha_le := (mem_coprimeResidues.mp ha).2.1
    have hb_le := (mem_coprimeResidues.mp hb).2.1
    omega
  · intro b hb
    have hb_le := (mem_coprimeResidues.mp hb).2.1
    refine ⟨n - b, (sub_mem_coprimeResidues_iff hn hb_le).mpr hb, by omega⟩

/-- The strictly increasing enumeration $0 < a_1 < \cdots < a_{\varphi(n)}$ of `coprimeResidues n`,
indexed by `Fin n.totient`. -/
@[expose] def coprimeSeq (n : ℕ) : Fin n.totient ↪o ℕ :=
  (coprimeResidues n).orderEmbOfFin (card_coprimeResidues n)

/-- Definitional unfolding of `coprimeSeq`. -/
theorem coprimeSeq_def (n : ℕ) :
    coprimeSeq n = (coprimeResidues n).orderEmbOfFin (card_coprimeResidues n) := rfl

/-- `coprimeSeq n` is strictly increasing. -/
theorem coprimeSeq_strictMono (n : ℕ) : StrictMono (coprimeSeq n) :=
  (coprimeSeq n).strictMono

/-- Every value of `coprimeSeq n` belongs to `coprimeResidues n`. -/
theorem coprimeSeq_mem (n : ℕ) (i : Fin n.totient) :
    coprimeSeq n i ∈ coprimeResidues n :=
  Finset.orderEmbOfFin_mem (coprimeResidues n) (card_coprimeResidues n) i

/-- Every value of `coprimeSeq n` is strictly positive. -/
theorem coprimeSeq_pos (n : ℕ) (i : Fin n.totient) :
    0 < coprimeSeq n i :=
  (mem_coprimeResidues.mp (coprimeSeq_mem n i)).1

/-- For `1 < n`, every value of `coprimeSeq n` is strictly less than `n`. -/
theorem coprimeSeq_lt {n : ℕ} (hn : 1 < n) (i : Fin n.totient) :
    coprimeSeq n i < n := by
  have hmem := coprimeSeq_mem n i
  rw [coprimeResidues_eq_filter_Ioo hn, Finset.mem_filter, Finset.mem_Ioo] at hmem
  exact hmem.1.2

/-- Every value of `coprimeSeq n` is coprime to `n`. -/
theorem coprimeSeq_coprime (n : ℕ) (i : Fin n.totient) :
    (coprimeSeq n i).Coprime n :=
  (mem_coprimeResidues.mp (coprimeSeq_mem n i)).2.2

/-- For `1 < n`, the range of `coprimeSeq n` is `{a : ℕ | 0 < a ∧ a < n ∧ a.Coprime n}`. -/
theorem mem_range_coprimeSeq_iff {n a : ℕ} (hn : 1 < n) :
    a ∈ Set.range (coprimeSeq n) ↔ 0 < a ∧ a < n ∧ a.Coprime n := by
  have hs := congrArg (SetLike.coe : Finset ℕ → Set ℕ)
    (Finset.map_orderEmbOfFin_univ (coprimeResidues n) (card_coprimeResidues n))
  rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, RelEmbedding.coe_toEmbedding,
    ← coprimeSeq_def] at hs
  rw [hs, SetLike.mem_coe, coprimeResidues_eq_filter_Ioo hn, Finset.mem_filter, Finset.mem_Ioo]
  tauto

/-- Summing `f` over `Fin n.totient` along `coprimeSeq` equals summing over
`coprimeResidues n`. -/
theorem sum_coprimeSeq_eq_sum_coprimeResidues {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) :
    ∑ i : Fin n.totient, f (coprimeSeq n i) = ∑ a ∈ coprimeResidues n, f a := by
  rw [← Finset.map_orderEmbOfFin_univ (coprimeResidues n) (card_coprimeResidues n),
    Finset.sum_map]
  rfl

/-! ### $\theta_n(x)$, $\nu_n(x)$, and $S(n)$ -/

/-- The Möbius floor sum $\theta_n(x) := \sum_{d \mid n} \mu(d)\,\lfloor x / d \rfloor$. -/
@[expose] noncomputable def thetaSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, (μ d : ℝ) * (⌊x / (d : ℝ)⌋ : ℝ)

/-- Definitional unfolding of `thetaSum`. -/
theorem thetaSum_def (n : ℕ) (x : ℝ) :
    thetaSum n x = ∑ d ∈ n.divisors, (μ d : ℝ) * (⌊x / (d : ℝ)⌋ : ℝ) := rfl

/-- The Möbius fractional-part sum $\nu_n(x) := \sum_{d \mid n} \mu(d)\,\{x / d\}$. -/
@[expose] noncomputable def nuSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, (μ d : ℝ) * Int.fract (x / (d : ℝ))

/-- Definitional unfolding of `nuSum`. -/
theorem nuSum_def (n : ℕ) (x : ℝ) :
    nuSum n x = ∑ d ∈ n.divisors, (μ d : ℝ) * Int.fract (x / (d : ℝ)) := rfl

/-- Auxiliary Dedekind double sum
$S(n) := n \sum_{d_1 \mid n} \sum_{d_2 \mid n} \mu(d_1) \mu(d_2) s(n/d_1, n/d_2)$. -/
@[expose] noncomputable def spenceDedekindSum (n : ℕ) : ℚ :=
  (n : ℚ) * ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
    (μ d₁ : ℚ) * (μ d₂ : ℚ) * GaussSum.dedekindSum ((n / d₁ : ℕ) : ℤ) ((n / d₂ : ℕ) : ℤ)

/-- Definitional unfolding of `spenceDedekindSum`. -/
theorem spenceDedekindSum_def (n : ℕ) :
    spenceDedekindSum n = (n : ℚ) * ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
      (μ d₁ : ℚ) * (μ d₂ : ℚ) *
        GaussSum.dedekindSum ((n / d₁ : ℕ) : ℤ) ((n / d₂ : ℕ) : ℤ) := rfl

end Papers.arxiv_2601_21034
