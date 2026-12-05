module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.MayerCombinatorics
public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Formal Mayer Cluster Series Recursions and Lagrange Inversion

Formalization of the recursive Mayer coefficient identities `(7.12)`–`(7.14)` and `(7.17)` together
with the formal power series and Lagrange–Bürmann inversion relations `(7.16)` and `(7.18)`–`(7.23)`
from Section 7 of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern
Exposition* (`arXiv:2608.10612v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».mayerGamma`, `Papers.«arxiv-2608.10612».mayerGamma_recurrence_iff`,
  `Papers.«arxiv-2608.10612».mayerGamma_recurrence_integral_iff`: equivalence between the recursive
  coefficient relation `(7.12)` and the explicit alternating cluster sum `(7.13)`.
* `Papers.«arxiv-2608.10612».coeffC_of_d`, `Papers.«arxiv-2608.10612».existsUnique_coeffC_of_d`:
  unique determination `(7.17)` of the normalization coefficients `C_{lp}` from the asymptotic
  limits `d_{lq}`.
* `Papers.«arxiv-2608.10612».mayerGSeries`, `Papers.«arxiv-2608.10612».mayerGSeries_eq_pow`,
  `Papers.«arxiv-2608.10612».mayerYSeries`, `Papers.«arxiv-2608.10612».mayerESeries`,
  `Papers.«arxiv-2608.10612».mayerYSeries_mul_mayerGSeries`,
  `Papers.«arxiv-2608.10612».mayerYSeries_eq_X_mul_mayerESeries`,
  `Papers.«arxiv-2608.10612».mayer_pow_series_7_22`: formal exponential generating series `(7.16)`,
  Lagrange inversion `(7.20)`, and the power law `E_l = E^l` (`(7.22)`).

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 7, lines 2664–2811):
  - `(7.12)`–`(7.14)`, `(7.17)`: `mayerGamma` through `existsUnique_coeffC_of_d`.
  - `(7.16)`, `(7.18)`–`(7.23)`: `mayerGSeries` through `mayer_pow_series_7_22`.

## Formalization notes

* Equation `(7.13)` (line 2709) prints `f_{l+q, p-q}(η₁, …, η_q; A)` omitting `ξ₁, …, ξ_{l-1}`;
  `mayerGamma_recurrence_integral_iff` uses `Fin.append ξ η` matching `(7.12)`.
  See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Real Set
open scoped PowerSeries PowerSeries.WithPiTopology Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteConfig3MPS (p : ℕ) :
    SigmaFinite (volume : Measure (Fin p → Space3)) := inferInstance

/-! ### 1. Formal Series Recursions `(7.12)`–`(7.14)` and `(7.17)` -/

/-- Formal expansion coefficient `Γ_{lp}(ξ)` matching `(7.13)`. -/
def mayerGamma (C : ℕ → ℕ → ℝ) (f : ℕ → (m : ℕ) → (Fin m → Space3) → ℝ)
    (l p : ℕ) (ξ : Fin l → Space3) : ℝ :=
  ∑ q ∈ Finset.range (p + 1),
    (-1 : ℝ) ^ q * (p.choose q : ℝ) * C (l + q) (p - q) * f q l ξ

theorem mayerGamma_def (C : ℕ → ℕ → ℝ) (f : ℕ → (m : ℕ) → (Fin m → Space3) → ℝ)
    (l p : ℕ) (ξ : Fin l → Space3) :
    mayerGamma C f l p ξ =
      ∑ q ∈ Finset.range (p + 1),
        (-1 : ℝ) ^ q * (p.choose q : ℝ) * C (l + q) (p - q) * f q l ξ := by
  unfold mayerGamma; rfl

@[simp]
theorem mayerGamma_zero (C : ℕ → ℕ → ℝ) (f : ℕ → (m : ℕ) → (Fin m → Space3) → ℝ)
    (l : ℕ) (ξ : Fin l → Space3) : mayerGamma C f l 0 ξ = C l 0 * f 0 l ξ := by
  simp [mayerGamma_def]

private lemma choose_mul_sub_eq_choose_mul (p q s : ℕ) (hqs : q ≤ s) :
    (p.choose q : ℝ) * ((p - q).choose (s - q) : ℝ) = (p.choose s : ℝ) * (s.choose q : ℝ) := by
  exact_mod_cast (Nat.choose_mul hqs).symm

private lemma mayerGamma_recurrence_eval (C : ℕ → ℕ → ℝ)
    (f : ℕ → (m : ℕ) → (Fin m → Space3) → ℝ)
    (J : (l q r : ℕ) → (Fin l → Space3) → ℝ)
    (hf0 : ∀ l ξ, f 0 l ξ = 1)
    (hf_rec : ∀ s, 1 ≤ s → ∀ l ξ,
      f s l ξ = ∑ q ∈ Finset.Icc 1 s,
        (-1 : ℝ) ^ (q - 1) * (s.choose q : ℝ) * J l q (s - q) ξ)
    (l p : ℕ) (_hp : 1 ≤ p) (ξ : Fin l → Space3) :
    mayerGamma C f l p ξ = C l p - ∑ q ∈ Finset.Icc 1 p,
      (p.choose q : ℝ) * ∑ r ∈ Finset.range (p - q + 1),
        ((-1 : ℝ) ^ r * ((p - q).choose r : ℝ) * C ((l + q) + r) ((p - q) - r)) *
          J l q r ξ := by
  have hinner : ∀ q ∈ Finset.Icc 1 p,
      (p.choose q : ℝ) * (∑ r ∈ Finset.range (p - q + 1),
        ((-1 : ℝ) ^ r * ((p - q).choose r : ℝ) * C ((l + q) + r) ((p - q) - r)) * J l q r ξ) =
        ∑ r ∈ Finset.range (p - q + 1),
          (-1 : ℝ) ^ r * ((p.choose q : ℝ) * ((p - q).choose r : ℝ)) *
            C (l + q + r) (p - q - r) * J l q r ξ := by
    intro q _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [Finset.sum_congr rfl hinner]
  have hshift : ∀ q ∈ Finset.Icc 1 p,
      (∑ r ∈ Finset.range (p - q + 1),
        (-1 : ℝ) ^ r * ((p.choose q : ℝ) * ((p - q).choose r : ℝ)) *
          C (l + q + r) (p - q - r) * J l q r ξ) =
        ∑ s ∈ Finset.Icc q p,
          (-1 : ℝ) ^ (s - q) * ((p.choose s : ℝ) * (s.choose q : ℝ)) *
            C (l + s) (p - s) * J l q (s - q) ξ := by
    intro q hq
    have hqp : q ≤ p := (Finset.mem_Icc.mp hq).2
    refine Finset.sum_nbij' (fun r ↦ q + r) (fun s ↦ s - q) ?_ ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
    · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
    · intro r _; omega
    · intro s hs; rw [Finset.mem_Icc] at hs; omega
    · intro r hr
      rw [Finset.mem_range] at hr
      have h1 : q + r - q = r := by omega
      have h2 : q ≤ q + r := by omega
      have h3 : p - (q + r) = p - q - r := by omega
      have h4 : l + (q + r) = l + q + r := by omega
      rw [h3, h4, ← choose_mul_sub_eq_choose_mul p q (q + r) h2, h1]
  rw [Finset.sum_congr rfl hshift]
  have hswap : (∑ q ∈ Finset.Icc 1 p, ∑ s ∈ Finset.Icc q p,
        (-1 : ℝ) ^ (s - q) * ((p.choose s : ℝ) * (s.choose q : ℝ)) *
          C (l + s) (p - s) * J l q (s - q) ξ) =
      ∑ s ∈ Finset.Icc 1 p, ∑ q ∈ Finset.Icc 1 s,
        (-1 : ℝ) ^ (s - q) * ((p.choose s : ℝ) * (s.choose q : ℝ)) *
          C (l + s) (p - s) * J l q (s - q) ξ := by
    let g (q s : ℕ) : ℝ := (-1 : ℝ) ^ (s - q) * ((p.choose s : ℝ) * (s.choose q : ℝ)) *
      C (l + s) (p - s) * J l q (s - q) ξ
    have hL : (∑ q ∈ Finset.Icc 1 p, ∑ s ∈ Finset.Icc q p, g q s) =
        ∑ q ∈ Finset.Icc 1 p, ∑ s ∈ Finset.Icc 1 p, if q ≤ s then g q s else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      rw [← Finset.sum_filter, show (Finset.Icc 1 p).filter (fun s ↦ q ≤ s) =
        Finset.Icc q p by ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
    have hR : (∑ s ∈ Finset.Icc 1 p, ∑ q ∈ Finset.Icc 1 s, g q s) =
        ∑ s ∈ Finset.Icc 1 p, ∑ q ∈ Finset.Icc 1 p, if q ≤ s then g q s else 0 := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsp : s ≤ p := (Finset.mem_Icc.mp hs).2
      rw [← Finset.sum_filter, show (Finset.Icc 1 p).filter (fun q ↦ q ≤ s) =
        Finset.Icc 1 s by ext q; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  have hsum_s : ∀ s ∈ Finset.Icc 1 p,
      (∑ q ∈ Finset.Icc 1 s, (-1 : ℝ) ^ (s - q) * ((p.choose s : ℝ) * (s.choose q : ℝ)) *
        C (l + s) (p - s) * J l q (s - q) ξ) =
      -((-1 : ℝ) ^ s * (p.choose s : ℝ) * C (l + s) (p - s) * f s l ξ) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [hf_rec s hs1 l ξ, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqs : q ≤ s := (Finset.mem_Icc.mp hq).2
    have hpow : (-1 : ℝ) ^ (s - q) * (-1 : ℝ) ^ q = (-1 : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hqs]
    have hqpow : (-1 : ℝ) ^ q = -((-1 : ℝ) ^ (q - 1)) := by
      nth_rw 1 [show q = (q - 1) + 1 by omega]; rw [pow_add]; ring
    have hsign : (-1 : ℝ) ^ (s - q) = -((-1 : ℝ) ^ s * (-1 : ℝ) ^ (q - 1)) := by
      have hsq : (-1 : ℝ) ^ (s - q) * (-1 : ℝ) ^ (q - 1) = -((-1 : ℝ) ^ s) := by
        calc (-1 : ℝ) ^ (s - q) * (-1 : ℝ) ^ (q - 1)
            = (-1 : ℝ) ^ (s - q) * (-((-1 : ℝ) ^ q)) := by rw [hqpow, neg_neg]
          _ = -((-1 : ℝ) ^ (s - q) * (-1 : ℝ) ^ q) := by ring
          _ = -((-1 : ℝ) ^ s) := by rw [hpow]
      calc (-1 : ℝ) ^ (s - q)
          = (-1 : ℝ) ^ (s - q) * ((-1 : ℝ) ^ (q - 1) * (-1 : ℝ) ^ (q - 1)) := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
        _ = ((-1 : ℝ) ^ (s - q) * (-1 : ℝ) ^ (q - 1)) * (-1 : ℝ) ^ (q - 1) := by ring
        _ = -((-1 : ℝ) ^ s * (-1 : ℝ) ^ (q - 1)) := by rw [hsq]; ring
    rw [hsign]; ring
  rw [Finset.sum_congr rfl hsum_s, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [mayerGamma_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero, Nat.sub_zero,
    hf0, mul_one, show Finset.Ico 1 (p + 1) = Finset.Icc 1 p by
      ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]

/-- Algebraic equivalence between the recursive form `(7.12)` and explicit sum `(7.13)` whenever
`f` satisfies the integral recurrence `f s l ξ = ∑_{q=1}^s (-1)^(q-1) \binom{s}{q} I_{lq}(f_{s-q})`
with `f 0 l ξ = 1`. -/
theorem mayerGamma_recurrence_iff (C : ℕ → ℕ → ℝ)
    (f : ℕ → (m : ℕ) → (Fin m → Space3) → ℝ)
    (Γ : (l p : ℕ) → (Fin l → Space3) → ℝ)
    (I : (l q : ℕ) → ((Fin (l + q) → Space3) → ℝ) → (Fin l → Space3) → ℝ)
    (hI_add : ∀ l q F₁ F₂ ξ, I l q (fun ζ ↦ F₁ ζ + F₂ ζ) ξ = I l q F₁ ξ + I l q F₂ ξ)
    (hI_smul : ∀ l q (c : ℝ) F ξ, I l q (fun ζ ↦ c * F ζ) ξ = c * I l q F ξ)
    (hf0 : ∀ l ξ, f 0 l ξ = 1)
    (hf_rec : ∀ s, 1 ≤ s → ∀ l ξ,
      f s l ξ = ∑ q ∈ Finset.Icc 1 s,
        (-1 : ℝ) ^ (q - 1) * (s.choose q : ℝ) * I l q (f (s - q) (l + q)) ξ) :
    ((∀ l ξ, Γ l 0 ξ = C l 0) ∧
      (∀ l p, 1 ≤ p → ∀ ξ, Γ l p ξ = C l p - ∑ q ∈ Finset.Icc 1 p,
        (p.choose q : ℝ) * I l q (Γ (l + q) (p - q)) ξ)) ↔
    (∀ l p ξ, Γ l p ξ = mayerGamma C f l p ξ) := by
  have hI_sum : ∀ {ι : Type} (s : Finset ι) (l q : ℕ) (c : ι → ℝ)
      (F : ι → (Fin (l + q) → Space3) → ℝ) (ξ : Fin l → Space3),
      I l q (fun ζ ↦ ∑ r ∈ s, c r * F r ζ) ξ = ∑ r ∈ s, c r * I l q (F r) ξ := by
    intro ι s l q c F ξ
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : I l q (fun _ ↦ (0 : ℝ)) ξ = 0 := by
        have h := hI_smul l q 0 (fun _ ↦ 0) ξ
        simpa using h
      simpa using h0
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [hI_add, hI_smul, ih]
  have hgamma_rec : ∀ l p, 1 ≤ p → ∀ ξ,
      mayerGamma C f l p ξ = C l p - ∑ q ∈ Finset.Icc 1 p,
        (p.choose q : ℝ) * I l q (mayerGamma C f (l + q) (p - q)) ξ := by
    intro l p hp ξ
    rw [mayerGamma_recurrence_eval C f (fun l q r ξ ↦ I l q (f r (l + q)) ξ) hf0 hf_rec l p hp ξ]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    have hm : mayerGamma C f (l + q) (p - q) = fun ζ ↦ ∑ r ∈ Finset.range (p - q + 1),
        ((-1 : ℝ) ^ r * ((p - q).choose r : ℝ) * C ((l + q) + r) ((p - q) - r)) *
          f r (l + q) ζ := by
      ext ζ; rw [mayerGamma_def]
    rw [hm, hI_sum]
  constructor
  · rintro ⟨h0, hrec⟩ l p
    induction p using Nat.strong_induction_on generalizing l with
    | ind p ih =>
      intro ξ
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · rw [h0, mayerGamma_zero, hf0, mul_one]
      · rw [hrec l p hp ξ, hgamma_rec l p hp ξ]
        congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hlt : p - q < p := by omega
        have heq : Γ (l + q) (p - q) = mayerGamma C f (l + q) (p - q) := by
          ext ζ; exact ih (p - q) hlt (l + q) ζ
        rw [heq]
  · intro hΓ
    refine ⟨fun l ξ ↦ ?_, fun l p hp ξ ↦ ?_⟩
    · rw [hΓ l 0 ξ, mayerGamma_zero, hf0, mul_one]
    · rw [hΓ l p ξ, hgamma_rec l p hp ξ]
      congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
      have heq : Γ (l + q) (p - q) = mayerGamma C f (l + q) (p - q) := by
        ext ζ; exact hΓ (l + q) (p - q) ζ
      rw [heq]

/-- Concrete Mayer integral specialization of `mayerGamma_recurrence_iff`. -/
theorem mayerGamma_recurrence_integral_iff (K : ℝ) (Φ : ℝ → ℝ) (A : ℝ) (C : ℕ → ℕ → ℝ)
    (f : ℕ → (m : ℕ) → (Fin m → Space3) → ℝ)
    (Γ : (l p : ℕ) → (Fin l → Space3) → ℝ)
    (hf0 : ∀ l ξ, f 0 l ξ = 1)
    (hf_rec : ∀ s, 1 ≤ s → ∀ l ξ,
      f s l ξ = ∑ q ∈ Finset.Icc 1 s, (-1 : ℝ) ^ (q - 1) * (s.choose q : ℝ) *
        ∫ η : Fin q → Space3, mayerhlp K Φ A ξ η * f (s - q) (l + q) (Fin.append ξ η))
    (hInt : ∀ l q r (ξ : Fin l → Space3),
      Integrable fun η : Fin q → Space3 ↦ mayerhlp K Φ A ξ η * f r (l + q) (Fin.append ξ η)) :
    ((∀ l ξ, Γ l 0 ξ = C l 0) ∧
      (∀ l p, 1 ≤ p → ∀ ξ, Γ l p ξ = C l p - ∑ q ∈ Finset.Icc 1 p, (p.choose q : ℝ) *
        ∫ η : Fin q → Space3, mayerhlp K Φ A ξ η * Γ (l + q) (p - q) (Fin.append ξ η))) ↔
    (∀ l p ξ, Γ l p ξ = mayerGamma C f l p ξ) := by
  let J (l q r : ℕ) (ξ : Fin l → Space3) : ℝ :=
    ∫ η : Fin q → Space3, mayerhlp K Φ A ξ η * f r (l + q) (Fin.append ξ η)
  have hI_gamma : ∀ l q k ξ,
      (∫ η : Fin q → Space3, mayerhlp K Φ A ξ η * mayerGamma C f (l + q) k (Fin.append ξ η)) =
        ∑ r ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ r * (k.choose r : ℝ) * C (l + q + r) (k - r)) * J l q r ξ := by
    intro l q k ξ
    have hfun : (fun η : Fin q → Space3 ↦
        mayerhlp K Φ A ξ η * mayerGamma C f (l + q) k (Fin.append ξ η)) =
        fun η ↦ ∑ r ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ r * (k.choose r : ℝ) * C (l + q + r) (k - r)) *
            (mayerhlp K Φ A ξ η * f r (l + q) (Fin.append ξ η)) := by
      ext η; rw [mayerGamma_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hfun, integral_finsetSum _ fun r _ ↦ (hInt l q r ξ).const_mul _]
    exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
  have hgamma_rec : ∀ l p, 1 ≤ p → ∀ ξ,
      mayerGamma C f l p ξ = C l p - ∑ q ∈ Finset.Icc 1 p, (p.choose q : ℝ) *
        ∫ η : Fin q → Space3, mayerhlp K Φ A ξ η *
          mayerGamma C f (l + q) (p - q) (Fin.append ξ η) := by
    intro l p hp ξ
    rw [mayerGamma_recurrence_eval C f J hf0 hf_rec l p hp ξ]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hI_gamma]
  constructor
  · rintro ⟨h0, hrec⟩ l p
    induction p using Nat.strong_induction_on generalizing l with
    | ind p ih =>
      intro ξ
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · rw [h0, mayerGamma_zero, hf0, mul_one]
      · rw [hrec l p hp ξ, hgamma_rec l p hp ξ]
        congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hlt : p - q < p := by omega
        have heq : Γ (l + q) (p - q) = mayerGamma C f (l + q) (p - q) := by
          ext ζ; exact ih (p - q) hlt (l + q) ζ
        rw [heq]
  · intro hΓ
    refine ⟨fun l ξ ↦ ?_, fun l p hp ξ ↦ ?_⟩
    · rw [hΓ l 0 ξ, mayerGamma_zero, hf0, mul_one]
    · rw [hΓ l p ξ, hgamma_rec l p hp ξ]
      congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
      have heq : Γ (l + q) (p - q) = mayerGamma C f (l + q) (p - q) := by
        ext ζ; exact hΓ (l + q) (p - q) ζ
      rw [heq]

/-- Unique recursive coefficient family `C_{lp}` solving `(7.17)` with `C_{l,0} = 1`. -/
def coeffC_of_d (d : ℕ → ℕ → ℝ) (l : ℕ) : ℕ → ℝ
  | 0 => 1
  | p + 1 =>
    -(d l 0)⁻¹ * ∑ r : Fin (p + 1),
      (-1 : ℝ) ^ (r.1 + 1) * ((p + 1).choose (r.1 + 1) : ℝ) * d l (r.1 + 1) *
        coeffC_of_d d (l + (r.1 + 1)) (p - r.1)

@[simp]
theorem coeffC_of_d_zero (d : ℕ → ℕ → ℝ) (l : ℕ) : coeffC_of_d d l 0 = 1 := by
  simp [coeffC_of_d]

theorem coeffC_of_d_succ (d : ℕ → ℕ → ℝ) (l p : ℕ) :
    coeffC_of_d d l (p + 1) = -(d l 0)⁻¹ * ∑ q ∈ Finset.Icc 1 (p + 1),
      (-1 : ℝ) ^ q * ((p + 1).choose q : ℝ) * d l q * coeffC_of_d d (l + q) (p + 1 - q) := by
  rw [coeffC_of_d]; congr 1
  refine Finset.sum_nbij' (fun r : Fin (p + 1) ↦ r.1 + 1)
    (fun q ↦ if hq : 1 ≤ q ∧ q ≤ p + 1 then ⟨q - 1, by omega⟩ else ⟨0, Nat.succ_pos p⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro r _; rw [Finset.mem_Icc]; omega
  · intro q _; exact Finset.mem_univ _
  · intro r _; ext; simp [Nat.succ_le_of_lt r.isLt]
  · intro q hq
    rw [Finset.mem_Icc] at hq
    simp only [hq, and_self, dite_eq_left]
    omega
  · intro r _; simp only [show p + 1 - (r.1 + 1) = p - r.1 by omega]

theorem coeffC_of_d_rec (d : ℕ → ℕ → ℝ) (hd0 : ∀ l, d l 0 ≠ 0) (l p : ℕ) (hp : 1 ≤ p) :
    ∑ q ∈ Finset.range (p + 1),
      (-1 : ℝ) ^ q * (p.choose q : ℝ) * d l q * coeffC_of_d d (l + q) (p - q) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (k + 1))]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero, Nat.sub_zero,
    show Finset.Ico 1 (k + 1 + 1) = Finset.Icc 1 (k + 1) by
      ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  rw [coeffC_of_d_succ, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (hd0 l), one_mul,
    neg_add_cancel]

/-- Uniqueness and existence of the coefficients `C_{lp}` solving `(7.17)` with `C_{l,0} = 1`. -/
theorem existsUnique_coeffC_of_d (d : ℕ → ℕ → ℝ) (hd0 : ∀ l, d l 0 ≠ 0) :
    ∃! C : ℕ → ℕ → ℝ, (∀ l, C l 0 = 1) ∧
      (∀ l p, 1 ≤ p → ∑ q ∈ Finset.range (p + 1),
        (-1 : ℝ) ^ q * (p.choose q : ℝ) * d l q * C (l + q) (p - q) = 0) := by
  refine ⟨coeffC_of_d d, ⟨coeffC_of_d_zero d, coeffC_of_d_rec d hd0⟩, ?_⟩
  rintro C ⟨hC0, hC_rec⟩
  ext l p
  induction p using Nat.strong_induction_on generalizing l with
  | ind p ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [hC0, coeffC_of_d_zero]
    · have h1 := hC_rec l p hp
      have h2 := coeffC_of_d_rec d hd0 l p hp
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p)] at h1 h2
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero, Nat.sub_zero]
        at h1 h2
      have htail : (∑ q ∈ Finset.Ico 1 (p + 1),
          (-1 : ℝ) ^ q * (p.choose q : ℝ) * d l q * C (l + q) (p - q)) =
          ∑ q ∈ Finset.Ico 1 (p + 1),
            (-1 : ℝ) ^ q * (p.choose q : ℝ) * d l q * coeffC_of_d d (l + q) (p - q) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
        rw [ih (p - q) (by omega) (l + q)]
      rw [htail] at h1
      exact mul_left_cancel₀ (hd0 l) (by linarith)

/-! ### 2. Formal Power Series & Lagrange Inversion `(7.16), (7.18)–(7.23)` -/

/-- Formal exponential generating series `G_l(y) = ∑_{p=0}^∞ ((-1)^p / p!) d_{lp} y^p` from
`(7.16)`. -/
def mayerGSeries (d : ℕ → ℕ → ℝ) (l : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun p ↦ ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * d l p

theorem mayerGSeries_def (d : ℕ → ℕ → ℝ) (l : ℕ) :
    mayerGSeries d l = PowerSeries.mk fun p ↦ ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * d l p := by
  unfold mayerGSeries; rfl

@[simp]
theorem coeff_mayerGSeries (d : ℕ → ℕ → ℝ) (l p : ℕ) :
    PowerSeries.coeff p (mayerGSeries d l) = ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * d l p :=
  PowerSeries.coeff_mk p _

@[simp]
theorem constantCoeff_mayerGSeries (d : ℕ → ℕ → ℝ) (l : ℕ) :
    PowerSeries.constantCoeff (mayerGSeries d l) = d l 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mayerGSeries]
  simp

/-- Power relation `(7.16)`: `G_l = G_1^l` under the convolution recurrence `(7.14)`. -/
theorem mayerGSeries_eq_pow (d : ℕ → ℕ → ℝ)
    (hd00 : d 0 0 = 1) (hd0 : ∀ p, 1 ≤ p → d 0 p = 0) (_hd_init : ∀ l, d l 0 = 1)
    (hd_conv : ∀ l p, d (l + 1) p = ∑ q ∈ Finset.range (p + 1),
      (p.choose q : ℝ) * d l (p - q) * d 1 q) (l : ℕ) :
    mayerGSeries d l = (mayerGSeries d 1) ^ l := by
  induction l with
  | zero =>
    ext p
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [hd00]
    · simp [hd0 p hp, hp.ne']
  | succ l ih =>
    rw [pow_succ, ← ih]
    ext p
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      coeff_mayerGSeries, hd_conv, Finset.mul_sum]
    refine Finset.sum_nbij' (fun q ↦ p - q) (fun q ↦ p - q) ?_ ?_ ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_range] at hq ⊢; omega
    · intro q hq; rw [Finset.mem_range] at hq ⊢; omega
    · intro q hq; rw [Finset.mem_range] at hq; omega
    · intro q hq; rw [Finset.mem_range] at hq; omega
    · intro q hq
      have hqp : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [coeff_mayerGSeries, coeff_mayerGSeries, show p - (p - q) = q by omega]
      have hchoose : ((p - q).factorial : ℝ) * (q.factorial : ℝ) * (p.choose q : ℝ) =
          (p.factorial : ℝ) := by
        exact_mod_cast (by
          rw [mul_assoc, mul_comm (q.factorial), ← mul_assoc, mul_comm _ (p.choose q),
            mul_assoc, mul_comm (p - q).factorial, ← mul_assoc,
            Nat.choose_mul_factorial_mul_factorial hqp])
      have hsign : (-1 : ℝ) ^ (p - q) * (-1 : ℝ) ^ q = (-1 : ℝ) ^ p := by
        rw [← pow_add, Nat.sub_add_cancel hqp]
      have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have hpqf : ((p - q).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - q))
      have hch_ne : (p.choose q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hqp).ne'
      rw [← hchoose, ← hsign]
      field_simp [hpf, hqf, hpqf, hch_ne]

/-- Formal Lagrange solution series `Y(z)` solving `Y(z) G_1(Y(z)) = z` from `(7.20)`. -/
def mayerYSeries (d : ℕ → ℕ → ℝ) : ℝ⟦X⟧ :=
  @dite ℝ⟦X⟧ (IsUnit (PowerSeries.constantCoeff (mayerGSeries d 1)⁻¹))
    (Classical.propDecidable _)
    (fun h ↦ PowerSeries.lagrangeSeries (mayerGSeries d 1)⁻¹ h)
    (fun _ ↦ 0)

theorem mayerYSeries_def (d : ℕ → ℕ → ℝ) :
    mayerYSeries d =
      @dite ℝ⟦X⟧ (IsUnit (PowerSeries.constantCoeff (mayerGSeries d 1)⁻¹))
        (Classical.propDecidable _)
        (fun h ↦ PowerSeries.lagrangeSeries (mayerGSeries d 1)⁻¹ h)
        (fun _ ↦ 0) := by
  unfold mayerYSeries; rfl

@[simp]
theorem constantCoeff_mayerYSeries (d : ℕ → ℕ → ℝ) :
    PowerSeries.constantCoeff (mayerYSeries d) = 0 := by
  classical
  rw [mayerYSeries_def]
  split_ifs with h
  · exact PowerSeries.constantCoeff_lagrangeSeries _ h
  · simp

/-- Quotient series `E_1(z) = G_1(Y(z))⁻¹` from `(7.20)`–`(7.22)`. -/
def mayerESeries (d : ℕ → ℕ → ℝ) : ℝ⟦X⟧ :=
  ((mayerGSeries d 1).subst (mayerYSeries d))⁻¹

theorem mayerESeries_def (d : ℕ → ℕ → ℝ) :
    mayerESeries d = ((mayerGSeries d 1).subst (mayerYSeries d))⁻¹ := by
  unfold mayerESeries; rfl

private lemma constantCoeff_subst_of_constantCoeff_zero {a f : ℝ⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (f.subst a) = PowerSeries.constantCoeff f := by
  have has : PowerSeries.HasSubst a := .of_constantCoeff_zero' ha
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' has]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro d hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    rw [smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ha,
      zero_pow (Nat.succ_ne_zero k), mul_zero]

/-- Implicit equation `(7.20)`: `Y * G_1(Y) = X` and uniqueness (`∃!`). -/
theorem mayerYSeries_mul_mayerGSeries (d : ℕ → ℕ → ℝ) (hd10 : d 1 0 ≠ 0) :
    (mayerYSeries d * (mayerGSeries d 1).subst (mayerYSeries d) = PowerSeries.X) ∧
      (∃! Y : ℝ⟦X⟧, PowerSeries.constantCoeff Y = 0 ∧
        Y * (mayerGSeries d 1).subst Y = PowerSeries.X) := by
  classical
  have hG0 : PowerSeries.constantCoeff (mayerGSeries d 1) ≠ 0 := by
    simpa [constantCoeff_mayerGSeries] using hd10
  have hinv_unit : IsUnit (PowerSeries.constantCoeff (mayerGSeries d 1)⁻¹) := by
    rw [PowerSeries.constantCoeff_inv, isUnit_iff_ne_zero]
    exact inv_ne_zero hG0
  have hY_eq : mayerYSeries d = PowerSeries.lagrangeSeries (mayerGSeries d 1)⁻¹ hinv_unit := by
    rw [mayerYSeries_def, dite_eq_left hinv_unit]
  have hinv_mul : (mayerGSeries d 1)⁻¹ * mayerGSeries d 1 = 1 :=
    PowerSeries.inv_mul_cancel _ hG0
  have hmul_iff : ∀ Y : ℝ⟦X⟧, PowerSeries.constantCoeff Y = 0 →
      (Y * (mayerGSeries d 1).subst Y = PowerSeries.X ↔
        Y = PowerSeries.X * ((mayerGSeries d 1)⁻¹).subst Y) := by
    intro Y hY0
    have hYs : PowerSeries.HasSubst Y := .of_constantCoeff_zero' hY0
    have h1 : ((mayerGSeries d 1)⁻¹).subst Y * (mayerGSeries d 1).subst Y = 1 := by
      rw [← PowerSeries.coe_substAlgHom hYs, ← map_mul, hinv_mul, map_one]
    constructor
    · intro h
      calc Y = Y * (((mayerGSeries d 1).subst Y) * ((mayerGSeries d 1)⁻¹).subst Y) := by
            rw [mul_comm ((mayerGSeries d 1).subst Y), h1, mul_one]
        _ = (Y * (mayerGSeries d 1).subst Y) * ((mayerGSeries d 1)⁻¹).subst Y := by rw [mul_assoc]
        _ = PowerSeries.X * ((mayerGSeries d 1)⁻¹).subst Y := by rw [h]
    · intro h
      calc Y * (mayerGSeries d 1).subst Y
          = (PowerSeries.X * ((mayerGSeries d 1)⁻¹).subst Y) *
              (mayerGSeries d 1).subst Y := by nth_rw 1 [h]
        _ = PowerSeries.X * (((mayerGSeries d 1)⁻¹).subst Y * (mayerGSeries d 1).subst Y) := by
            rw [mul_assoc]
        _ = PowerSeries.X := by rw [h1, mul_one]
  have hmain : mayerYSeries d * (mayerGSeries d 1).subst (mayerYSeries d) = PowerSeries.X := by
    rw [hmul_iff (mayerYSeries d) (constantCoeff_mayerYSeries d), hY_eq]
    exact PowerSeries.lagrangeSeries_eq_X_mul_subst _ hinv_unit
  refine ⟨hmain, mayerYSeries d, ⟨constantCoeff_mayerYSeries d, hmain⟩, ?_⟩
  rintro Y ⟨hY0, hYeq⟩
  rw [hY_eq, PowerSeries.eq_lagrangeSeries_iff]
  exact ⟨hY0, (hmul_iff Y hY0).mp hYeq⟩

/-- Relation `(7.20)`: `Y = X * E_1` and `constantCoeff (E_1) = 1` when `d_{1,0} = 1`. -/
theorem mayerYSeries_eq_X_mul_mayerESeries (d : ℕ → ℕ → ℝ) (hd10 : d 1 0 = 1) :
    mayerYSeries d = PowerSeries.X * mayerESeries d ∧
      PowerSeries.constantCoeff (mayerESeries d) = 1 := by
  have hd10_ne : d 1 0 ≠ 0 := by rw [hd10]; exact one_ne_zero
  have hmul := (mayerYSeries_mul_mayerGSeries d hd10_ne).1
  have hGsubst0 : PowerSeries.constantCoeff ((mayerGSeries d 1).subst (mayerYSeries d)) = 1 := by
    rw [constantCoeff_subst_of_constantCoeff_zero (constantCoeff_mayerYSeries d),
      constantCoeff_mayerGSeries, hd10]
  have hinv_mul : mayerESeries d * (mayerGSeries d 1).subst (mayerYSeries d) = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [hGsubst0]; exact one_ne_zero)
  refine ⟨?_, ?_⟩
  · calc mayerYSeries d
        = mayerYSeries d * ((mayerGSeries d 1).subst (mayerYSeries d) * mayerESeries d) := by
            rw [mul_comm _ (mayerESeries d), hinv_mul, mul_one]
      _ = (mayerYSeries d * (mayerGSeries d 1).subst (mayerYSeries d)) * mayerESeries d := by
            rw [mul_assoc]
      _ = PowerSeries.X * mayerESeries d := by rw [hmul]
  · rw [mayerESeries_def, PowerSeries.constantCoeff_inv, hGsubst0, inv_one]

/-- Formal power series identities `(7.18)`, `(7.19)`, `(7.22)`, and `(7.23)`:
Under `(7.14)` and `(7.17)` with `C_{l,0} = 1`, the exponential generating series
`E_l := PowerSeries.mk fun p ↦ C l p / (p ! : ℝ)` satisfies `(7.19)`, equals `(mayerESeries d)^l`
(`(7.22)`), equals `((mayerGSeries d l).subst (mayerYSeries d))⁻¹`, and admits the exact
Lagrange–Bürmann coefficient formula `(7.23)` for `1 ≤ l`. -/
theorem mayer_pow_series_7_22 (d C : ℕ → ℕ → ℝ)
    (hd00 : d 0 0 = 1) (hd0 : ∀ p, 1 ≤ p → d 0 p = 0) (hd_init : ∀ l, d l 0 = 1)
    (hd_conv : ∀ l p, d (l + 1) p = ∑ q ∈ Finset.range (p + 1),
      (p.choose q : ℝ) * d l (p - q) * d 1 q)
    (hC0 : ∀ l, C l 0 = 1)
    (hC_rec : ∀ l p, 1 ≤ p → ∑ q ∈ Finset.range (p + 1),
      (-1 : ℝ) ^ q * (p.choose q : ℝ) * d l q * C (l + q) (p - q) = 0) :
    let E : ℕ → ℝ⟦X⟧ := fun l ↦ PowerSeries.mk fun p ↦ C l p / (p.factorial : ℝ)
    (∀ l : ℕ, E l = (mayerESeries d) ^ l) ∧
    (∀ l : ℕ, (mayerGSeries d l).subst (mayerYSeries d) * E l = 1) ∧
    (∀ l : ℕ, E l = ((mayerGSeries d l).subst (mayerYSeries d))⁻¹) ∧
    (∀ l : ℕ, HasSum (fun q : ℕ ↦
      (((-1 : ℝ) ^ q / (q.factorial : ℝ)) * d l q) • (PowerSeries.X ^ q * E (l + q))) 1) ∧
    (∀ l p : ℕ, ∑ q ∈ Finset.range (p + 1),
      ((-1 : ℝ) ^ q / (q.factorial : ℝ) * d l q) * PowerSeries.coeff (p - q) (E (l + q)) =
        if p = 0 then 1 else 0) ∧
    (∀ l : ℕ, 1 ≤ l → ∀ p : ℕ,
      C l p = (p.factorial : ℝ) * ((l : ℝ) / ((p + l : ℕ) : ℝ)) *
        PowerSeries.coeff p (((mayerGSeries d 1)⁻¹) ^ (p + l))) := by
  classical
  dsimp only
  let E : ℕ → ℝ⟦X⟧ := fun l ↦ PowerSeries.mk fun p ↦ C l p / (p.factorial : ℝ)
  have hY0 : PowerSeries.constantCoeff (mayerYSeries d) = 0 := constantCoeff_mayerYSeries d
  have hYs : PowerSeries.HasSubst (mayerYSeries d) := .of_constantCoeff_zero' hY0
  have hYE := mayerYSeries_eq_X_mul_mayerESeries d (hd_init 1)
  have hG10 : PowerSeries.constantCoeff ((mayerGSeries d 1).subst (mayerYSeries d)) = 1 := by
    rw [constantCoeff_subst_of_constantCoeff_zero hY0, constantCoeff_mayerGSeries, hd_init 1]
  have hE1_mul : (mayerGSeries d 1).subst (mayerYSeries d) * mayerESeries d = 1 := by
    rw [mul_comm]; exact PowerSeries.inv_mul_cancel _ (by rw [hG10]; exact one_ne_zero)
  have hGl_subst : ∀ l : ℕ,
      (mayerGSeries d l).subst (mayerYSeries d) =
        ((mayerGSeries d 1).subst (mayerYSeries d)) ^ l :=
    fun l ↦ by
      rw [mayerGSeries_eq_pow d hd00 hd0 hd_init hd_conv l, ← PowerSeries.coe_substAlgHom hYs,
        map_pow, PowerSeries.coe_substAlgHom]
  have hGl_mul_pow : ∀ l : ℕ,
      (mayerGSeries d l).subst (mayerYSeries d) * (mayerESeries d) ^ l = 1 :=
    fun l ↦ by rw [hGl_subst l, ← mul_pow, hE1_mul, one_pow]
  let C' (l p : ℕ) : ℝ := (p.factorial : ℝ) * PowerSeries.coeff p ((mayerESeries d) ^ l)
  have hC'0 : ∀ l, C' l 0 = 1 := fun l ↦ by
    simp [C', PowerSeries.coeff_zero_eq_constantCoeff, hYE.2]
  have hsubst_coeff : ∀ l q : ℕ,
      PowerSeries.coeff q ((mayerGSeries d l).subst (mayerYSeries d)) =
        ∑ r ∈ Finset.range (q + 1),
          ((-1 : ℝ) ^ r / (r.factorial : ℝ) * d l r) *
            PowerSeries.coeff (q - r) ((mayerESeries d) ^ r) := by
    intro l q
    rw [PowerSeries.coeff_subst' hYs,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (q + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [coeff_mayerGSeries, smul_eq_mul, hYE.1, mul_pow, PowerSeries.coeff_X_pow_mul',
        ite_eq_left hrq]
    · intro r hr
      rw [Function.mem_support, ne_eq] at hr
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
      rw [hYE.1, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)] at hr
      exact hr (smul_zero _)
  have hmul_expand : ∀ l p : ℕ,
      PowerSeries.coeff p ((mayerGSeries d l).subst (mayerYSeries d) * (mayerESeries d) ^ l) =
        ∑ r ∈ Finset.range (p + 1),
          ((-1 : ℝ) ^ r / (r.factorial : ℝ) * d l r) *
            PowerSeries.coeff (p - r) ((mayerESeries d) ^ (l + r)) := by
    intro l p
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Nat.succ_eq_add_one]
    simp_rw [hsubst_coeff l, Finset.sum_mul]
    have hswap : (∑ k ∈ Finset.range (p + 1), ∑ r ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ r / (r.factorial : ℝ) * d l r) *
          PowerSeries.coeff (k - r) ((mayerESeries d) ^ r) *
          PowerSeries.coeff (p - k) ((mayerESeries d) ^ l)) =
        ∑ r ∈ Finset.range (p + 1), ((-1 : ℝ) ^ r / (r.factorial : ℝ) * d l r) *
          ∑ k ∈ Finset.Icc r p, PowerSeries.coeff (k - r) ((mayerESeries d) ^ r) *
            PowerSeries.coeff (p - k) ((mayerESeries d) ^ l) := by
      let term (k r : ℕ) : ℝ := ((-1 : ℝ) ^ r / (r.factorial : ℝ) * d l r) *
        PowerSeries.coeff (k - r) ((mayerESeries d) ^ r) *
        PowerSeries.coeff (p - k) ((mayerESeries d) ^ l)
      have hL : (∑ k ∈ Finset.range (p + 1), ∑ r ∈ Finset.range (k + 1), term k r) =
          ∑ k ∈ Finset.range (p + 1), ∑ r ∈ Finset.range (p + 1),
            if r ≤ k then term k r else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← Finset.sum_filter, show (Finset.range (p + 1)).filter (fun r ↦ r ≤ k) =
          Finset.range (k + 1) by ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega]
      have hR : (∑ r ∈ Finset.range (p + 1), ((-1 : ℝ) ^ r / (r.factorial : ℝ) * d l r) *
            ∑ k ∈ Finset.Icc r p, PowerSeries.coeff (k - r) ((mayerESeries d) ^ r) *
              PowerSeries.coeff (p - k) ((mayerESeries d) ^ l)) =
          ∑ r ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (p + 1),
            if r ≤ k then term k r else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Finset.mul_sum]
        have hcongr : (∑ k ∈ Finset.Icc r p, ((-1 : ℝ) ^ r / (r.factorial : ℝ) * d l r) *
            (PowerSeries.coeff (k - r) ((mayerESeries d) ^ r) *
              PowerSeries.coeff (p - k) ((mayerESeries d) ^ l))) =
            ∑ k ∈ Finset.Icc r p, term k r :=
          Finset.sum_congr rfl fun k _ ↦ by dsimp only [term]; ring
        have hfilt : (Finset.range (p + 1)).filter (fun k ↦ r ≤ k) = Finset.Icc r p := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        rw [hcongr, ← Finset.sum_filter, hfilt]
      rw [hL, hR, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    congr 1
    rw [add_comm l r, pow_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
    refine Finset.sum_nbij' (fun k ↦ k - r) (fun j ↦ r + j) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro j _; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [show p - r - (k - r) = p - k by omega]
  have hC'_rec : ∀ l p, 1 ≤ p → ∑ q ∈ Finset.range (p + 1),
      (-1 : ℝ) ^ q * (p.choose q : ℝ) * d l q * C' (l + q) (p - q) = 0 := by
    intro l p hp
    have hcoeff1 : PowerSeries.coeff p
        ((mayerGSeries d l).subst (mayerYSeries d) * (mayerESeries d) ^ l) = 0 := by
      rw [hGl_mul_pow l, PowerSeries.coeff_one, ite_eq_right (by omega : p ≠ 0)]
    rw [hmul_expand l p] at hcoeff1
    have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hmul := congrArg ((p.factorial : ℝ) * ·) hcoeff1
    rw [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqp : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hpqf : ((p - q).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - q))
    have hchoose : (q.factorial : ℝ) * ((p - q).factorial : ℝ) * (p.choose q : ℝ) =
        (p.factorial : ℝ) := by
      exact_mod_cast (by
        have h := Nat.choose_mul_factorial_mul_factorial hqp
        linarith)
    dsimp only [C']
    rw [← hchoose]; field_simp
  have hC_eq : C = C' := by
    obtain ⟨C0, _, huniq⟩ := existsUnique_coeffC_of_d d
      (fun l ↦ by rw [hd_init l]; exact one_ne_zero)
    exact (huniq C ⟨hC0, hC_rec⟩).trans (huniq C' ⟨hC'0, hC'_rec⟩).symm
  have hE_eq : ∀ l : ℕ, E l = (mayerESeries d) ^ l := fun l ↦ by
    ext p
    have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hp := congrFun (congrFun hC_eq l) p
    dsimp only [E, C'] at hp ⊢
    rw [PowerSeries.coeff_mk, hp, mul_comm (p.factorial : ℝ), mul_div_cancel_right₀ _ hpf]
  have hE_inv : ∀ l : ℕ, E l = ((mayerGSeries d l).subst (mayerYSeries d))⁻¹ := fun l ↦ by
    have hGl0 : PowerSeries.constantCoeff ((mayerGSeries d l).subst (mayerYSeries d)) = 1 := by
      rw [constantCoeff_subst_of_constantCoeff_zero hY0, constantCoeff_mayerGSeries, hd_init l]
    have hinv : ((mayerGSeries d l).subst (mayerYSeries d))⁻¹ *
        (mayerGSeries d l).subst (mayerYSeries d) = 1 :=
      PowerSeries.inv_mul_cancel _ (by rw [hGl0]; exact one_ne_zero)
    calc E l = (((mayerGSeries d l).subst (mayerYSeries d))⁻¹ *
            (mayerGSeries d l).subst (mayerYSeries d)) * E l := by rw [hinv, one_mul]
      _ = ((mayerGSeries d l).subst (mayerYSeries d))⁻¹ *
            ((mayerGSeries d l).subst (mayerYSeries d) * E l) := by rw [mul_assoc]
      _ = ((mayerGSeries d l).subst (mayerYSeries d))⁻¹ := by
            rw [hE_eq l, hGl_mul_pow l, mul_one]
  have hcoeff_719 : ∀ l p : ℕ, ∑ q ∈ Finset.range (p + 1),
      ((-1 : ℝ) ^ q / (q.factorial : ℝ) * d l q) * PowerSeries.coeff (p - q) (E (l + q)) =
        if p = 0 then 1 else 0 := fun l p ↦ by
    simp_rw [hE_eq]
    rw [← hmul_expand l p, hGl_mul_pow l, PowerSeries.coeff_one]
  refine ⟨hE_eq, ?_, hE_inv, ?_, hcoeff_719, ?_⟩
  · intro l
    change (mayerGSeries d l).subst (mayerYSeries d) * E l = 1
    rw [hE_eq l]; exact hGl_mul_pow l
  · intro l
    rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro p
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨Finset.range (p + 1), ?_⟩)
    intro s hs
    have hsub : (∑ q ∈ s, PowerSeries.coeff p
        (((((-1 : ℝ) ^ q / (q.factorial : ℝ)) * d l q) •
          (PowerSeries.X ^ q * E (l + q))))) =
        ∑ q ∈ Finset.range (p + 1), PowerSeries.coeff p
          (((((-1 : ℝ) ^ q / (q.factorial : ℝ)) * d l q) •
            (PowerSeries.X ^ q * E (l + q)))) := by
      refine (Finset.sum_subset hs ?_).symm
      intro q _ hq_not
      simp only [Finset.mem_range, not_lt] at hq_not
      rw [map_smul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]
    have hterm : (∑ q ∈ Finset.range (p + 1), PowerSeries.coeff p
        (((((-1 : ℝ) ^ q / (q.factorial : ℝ)) * d l q) •
          (PowerSeries.X ^ q * E (l + q))))) =
        ∑ q ∈ Finset.range (p + 1),
          ((-1 : ℝ) ^ q / (q.factorial : ℝ) * d l q) * PowerSeries.coeff (p - q) (E (l + q)) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqp : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hqp]
    dsimp only
    rw [map_sum, hsub, hterm, hcoeff_719 l p, PowerSeries.coeff_one]
  · intro l hl p
    have hG0 : PowerSeries.constantCoeff (mayerGSeries d 1) ≠ 0 := by
      rw [constantCoeff_mayerGSeries, hd_init 1]; exact one_ne_zero
    have hinv_unit : IsUnit (PowerSeries.constantCoeff (mayerGSeries d 1)⁻¹) := by
      rw [PowerSeries.constantCoeff_inv, isUnit_iff_ne_zero]
      exact inv_ne_zero hG0
    have hY_eq : mayerYSeries d = PowerSeries.lagrangeSeries (mayerGSeries d 1)⁻¹ hinv_unit := by
      rw [mayerYSeries_def, dite_eq_left hinv_unit]
    have hlag := PowerSeries.coeff_succ_lagrangeSeries_pow (mayerGSeries d 1)⁻¹ hinv_unit
      (k := l) (n := p + l - 1) hl (by omega)
    have hpl_succ : p + l - 1 + 1 = p + l := by omega
    rw [hpl_succ, Nat.add_sub_cancel, ← hY_eq] at hlag
    have hYl : (mayerYSeries d) ^ l = PowerSeries.X ^ l * (mayerESeries d) ^ l := by
      rw [hYE.1, mul_pow]
    have hcoeff_lhs : PowerSeries.coeff (p + l) ((mayerYSeries d) ^ l) =
        C l p / (p.factorial : ℝ) := by
      rw [hYl, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : l ≤ p + l),
        Nat.add_sub_cancel, ← hE_eq l]
      simp [E]
    have hrat : (algebraMap ℚ ℝ) ((l : ℚ) / ((p + l - 1 : ℕ) + 1)) =
        (l : ℝ) / ((p + l : ℕ) : ℝ) := by
      rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, hpl_succ]
      simp
    rw [hcoeff_lhs, hrat] at hlag
    have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    rw [div_eq_iff hpf] at hlag
    rw [hlag]; ring

end

end Papers.arxiv_2608_10612
