module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Tail Criteria, No-Go Audits,
   and Apéry-Type Certificate Obstructions for the Irrationality of e+π", arXiv:2606.17303 (v1),
   https://arxiv.org/abs/2606.17303v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Algebraic.Defs

import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Algebraic Context, Apéry-Type Certificate Criterion, and Arithmetic Obstruction Filters

This module formalizes Sections 1.1, 2, 5, and 6.2 of Runlong Yu, *"Tail Criteria, No-Go Audits,
and Apéry-Type Certificate Obstructions for the Irrationality of $e+\pi$"* (`arXiv:2606.17303v1`):

- **Transcendence disjunction** (`transcendental_rat_exp_add_pi_or_mul`): at least one of $e + \pi$
  and $e \pi$ is transcendental over $\mathbb{Q}$, proved from the transcendence of $e$ via the
  quadratic polynomial $X^2 - (e + \pi)X + e\pi$.
- **Apéry-type certificate framework** (`aperyLinearForm`, `IsAperyCertificateFor`,
  `IsAperyCertificate`, `irrational_of_isAperyCertificateFor`,
  `irrational_exp_add_pi_of_isAperyCertificate`): integer linear forms $L_n = A_n \alpha + B_n$
  satisfying $0 < |L_n| \to 0$ force $\alpha \notin \mathbb{Q}$, together with a concrete
  non-vacuity witness on $\alpha = e$ (`isAperyCertificateFor_exp_one`).
- **Denominator-clearing and no-go filters** (`denominatorClearedForm_eq`,
  `isAperyCertificateFor_of_denominatorClearing`, `isAperyCertificate_of_eventually_cleared`,
  `not_exists_subseq_isAperyCertificate_of_no_small_cleared`): rational linear forms
  $\Lambda_n = \alpha_n(e + \pi) + \beta_n$ with positive clearing denominators $D_n$ yield an
  Apéry-type certificate sequence precisely when $D_n \Lambda_n \ne 0$ and $D_n |\Lambda_n| \to 0$.
- **Crossed-approximation identity** (`crossedApproxLinearForm_eq`): algebraic identity combining
  rational approximations $p_j / q_j$ to $e$ and $4 P_k / Q_k$ to $\pi$ into a single integer
  linear form in $e + \pi$.

## Main declarations

- `Papers.arxiv_2606_17303.transcendental_rat_exp_add_pi_or_mul`
- `Papers.arxiv_2606_17303.aperyLinearForm`
- `Papers.arxiv_2606_17303.IsAperyCertificateFor`
- `Papers.arxiv_2606_17303.IsAperyCertificate`
- `Papers.arxiv_2606_17303.irrational_of_isAperyCertificateFor`
- `Papers.arxiv_2606_17303.irrational_exp_add_pi_of_isAperyCertificate`
- `Papers.arxiv_2606_17303.isAperyCertificateFor_exp_one`
- `Papers.arxiv_2606_17303.denominatorClearedForm_eq`
- `Papers.arxiv_2606_17303.isAperyCertificateFor_of_denominatorClearing`
- `Papers.arxiv_2606_17303.isAperyCertificate_of_eventually_cleared`
- `Papers.arxiv_2606_17303.not_exists_subseq_isAperyCertificate_of_no_small_cleared`
- `Papers.arxiv_2606_17303.crossedApproxLinearForm_eq`

## Source correspondence

- Section 1.1, Proposition 1.1:
  `transcendental_rat_exp_add_pi_or_mul`
- Section 2, Definition 2.1:
  `aperyLinearForm`, `IsAperyCertificateFor`, `IsAperyCertificate`
- Section 2, Lemma 2.2:
  `irrational_of_isAperyCertificateFor`, `irrational_exp_add_pi_of_isAperyCertificate`
- Section 5, Lemma 5.1:
  `denominatorClearedForm_eq`, `isAperyCertificateFor_of_denominatorClearing`,
  `isAperyCertificate_of_eventually_cleared`
- Section 5, Corollary 5.2:
  `not_exists_subseq_isAperyCertificate_of_no_small_cleared`
- Section 6.2, Equation: `crossedApproxLinearForm_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_17303

section AlgebraicContext

/-- At least one of $e + \pi$ and $e \pi$ is transcendental over $\mathbb{Q}$. If both were
algebraic over $\mathbb{Q}$, then $e$ would be a root of the monic quadratic
$X^2 - (e + \pi)X + e\pi$ over $\mathbb{Q}(e + \pi, e\pi)$ and hence algebraic over $\mathbb{Q}$,
contradicting the transcendence of $e$. -/
theorem transcendental_rat_exp_add_pi_or_mul :
    Transcendental ℚ (Real.exp 1 + Real.pi) ∨ Transcendental ℚ (Real.exp 1 * Real.pi) := by
  by_contra h
  push Not at h
  simp only [Transcendental, not_not] at h
  obtain ⟨hS, hP⟩ := h
  set S : ℝ := Real.exp 1 + Real.pi
  set P : ℝ := Real.exp 1 * Real.pi
  let E : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({S, P} : Set ℝ)
  have hE_alg : Algebra.IsAlgebraic ℚ E := by
    refine IntermediateField.isAlgebraic_adjoin fun x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact isAlgebraic_iff_isIntegral.mp hS
    · exact isAlgebraic_iff_isIntegral.mp hP
  have hS_mem : S ∈ E :=
    IntermediateField.subset_adjoin ℚ ({S, P} : Set ℝ) (by simp)
  have hP_mem : P ∈ E :=
    IntermediateField.subset_adjoin ℚ ({S, P} : Set ℝ) (by simp)
  let q : Polynomial E :=
    Polynomial.X ^ 2 - Polynomial.C ⟨S, hS_mem⟩ * Polynomial.X + Polynomial.C ⟨P, hP_mem⟩
  have hq_monic : q.Monic := by
    have hdeg : (Polynomial.C ⟨S, hS_mem⟩ * Polynomial.X - Polynomial.C ⟨P, hP_mem⟩ :
        Polynomial E).degree < ((2 : ℕ) : WithBot ℕ) := by
      compute_degree!
    have hq_eq : q = Polynomial.X ^ 2 -
        (Polynomial.C ⟨S, hS_mem⟩ * Polynomial.X - Polynomial.C ⟨P, hP_mem⟩) := by
      ring
    rw [hq_eq]
    exact Polynomial.monic_X_pow_sub hdeg
  have hq_root : Polynomial.aeval (Real.exp 1) q = 0 := by
    simp only [q, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    change (Real.exp 1) ^ 2 - S * Real.exp 1 + P = 0
    dsimp [S, P]
    ring
  have hexp_int : IsIntegral E (Real.exp 1) :=
    ⟨q, hq_monic, hq_root⟩
  exact Real.transcendental_rat_exp_one (hexp_int.trans_isAlgebraic ℚ)

end AlgebraicContext

section AperyCertificate

/-- The integer linear form $L = A \alpha + B$ attached to integers $A, B \in \mathbb{Z}$ and a
real target $\alpha \in \mathbb{R}$. -/
def aperyLinearForm (α : ℝ) (A B : ℤ) : ℝ :=
  (A : ℝ) * α + (B : ℝ)

/-- Definitional equality for `aperyLinearForm`. -/
theorem aperyLinearForm_def (α : ℝ) (A B : ℤ) :
    aperyLinearForm α A B = (A : ℝ) * α + (B : ℝ) :=
  rfl

/-- Unfolding lemma for `aperyLinearForm`. -/
@[simp, grind =]
theorem aperyLinearForm_apply (α : ℝ) (A B : ℤ) :
    aperyLinearForm α A B = (A : ℝ) * α + (B : ℝ) :=
  rfl

/-- A sequence of integer pairs $(A_n, B_n) \in \mathbb{Z}^2$ is an Apéry-type certificate sequence
for a real target $\alpha \in \mathbb{R}$ if the linear forms $L_n = A_n \alpha + B_n$ satisfy
$0 < |L_n|$ for every $n$ and $|L_n| \to 0$ as $n \to \infty$. -/
def IsAperyCertificateFor (α : ℝ) (A B : ℕ → ℤ) : Prop :=
  (∀ n, 0 < |aperyLinearForm α (A n) (B n)|) ∧
    Filter.Tendsto (fun n ↦ |aperyLinearForm α (A n) (B n)|) Filter.atTop (nhds 0)

/-- Definitional equality for `IsAperyCertificateFor`. -/
theorem isAperyCertificateFor_def (α : ℝ) (A B : ℕ → ℤ) :
    IsAperyCertificateFor α A B =
      ((∀ n, 0 < |aperyLinearForm α (A n) (B n)|) ∧
        Filter.Tendsto (fun n ↦ |aperyLinearForm α (A n) (B n)|) Filter.atTop (nhds 0)) :=
  rfl

/-- Unfolding equivalence for `IsAperyCertificateFor`. -/
@[simp, grind =]
theorem isAperyCertificateFor_iff {α : ℝ} {A B : ℕ → ℤ} :
    IsAperyCertificateFor α A B ↔
      (∀ n, 0 < |aperyLinearForm α (A n) (B n)|) ∧
        Filter.Tendsto (fun n ↦ |aperyLinearForm α (A n) (B n)|) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- A sequence $(A_n, B_n) \in \mathbb{Z}^2$ is an Apéry-type certificate sequence for $e + \pi$
if $L_n = A_n(e + \pi) + B_n$ satisfies $0 < |L_n| \to 0$. -/
def IsAperyCertificate (A B : ℕ → ℤ) : Prop :=
  IsAperyCertificateFor (Real.exp 1 + Real.pi) A B

/-- Definitional equality for `IsAperyCertificate`. -/
theorem isAperyCertificate_def (A B : ℕ → ℤ) :
    IsAperyCertificate A B = IsAperyCertificateFor (Real.exp 1 + Real.pi) A B :=
  rfl

/-- Unfolding equivalence for `IsAperyCertificate`. -/
@[simp, grind =]
theorem isAperyCertificate_iff {A B : ℕ → ℤ} :
    IsAperyCertificate A B ↔ IsAperyCertificateFor (Real.exp 1 + Real.pi) A B :=
  Iff.rfl

/-- If there exists an Apéry-type certificate sequence for $\alpha \in \mathbb{R}$, then $\alpha$
is irrational. -/
theorem irrational_of_isAperyCertificateFor {α : ℝ} {A B : ℕ → ℤ}
    (h : IsAperyCertificateFor α A B) : Irrational α := by
  rintro ⟨r, rfl⟩
  obtain ⟨hne, htend⟩ := h
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hinv_pos : 0 < ((r.den : ℝ))⁻¹ := inv_pos.mpr hden_pos
  have hev : ∀ᶠ n in Filter.atTop, |aperyLinearForm (r : ℝ) (A n) (B n)| < ((r.den : ℝ))⁻¹ :=
    (tendsto_order.mp htend).2 ((r.den : ℝ))⁻¹ hinv_pos
  obtain ⟨n, hn⟩ := hev.exists
  let z : ℤ := A n * r.num + (r.den : ℤ) * B n
  have hz_cast : (z : ℝ) = (r.den : ℝ) * aperyLinearForm (r : ℝ) (A n) (B n) := by
    have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den r).symm
    simp only [z, aperyLinearForm, hr, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp [hden_pos.ne']
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hmul0 : (r.den : ℝ) * aperyLinearForm (r : ℝ) (A n) (B n) = 0 := by
      rw [← hz_cast, hz0, Int.cast_zero]
    have hlin0 : aperyLinearForm (r : ℝ) (A n) (B n) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hden_pos.ne'
    have hpos := hne n
    rw [hlin0, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have hz_abs_ge : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz_ne
  rw [hz_cast, abs_mul, abs_of_pos hden_pos] at hz_abs_ge
  have hle : ((r.den : ℝ))⁻¹ ≤ |aperyLinearForm (r : ℝ) (A n) (B n)| := by
    rw [inv_le_iff_one_le_mul₀' hden_pos]
    exact hz_abs_ge
  linarith

/-- If there exists an Apéry-type certificate sequence for $e + \pi$, then $e + \pi$ is
irrational. -/
theorem irrational_exp_add_pi_of_isAperyCertificate {A B : ℕ → ℤ}
    (h : IsAperyCertificate A B) : Irrational (Real.exp 1 + Real.pi) :=
  irrational_of_isAperyCertificateFor h

/-- Non-vacuity witness: the factorial-remainder sequence
$A_n = n!$, $B_n = -\lfloor n! e \rfloor$ forms an Apéry-type certificate sequence for $e$. -/
theorem isAperyCertificateFor_exp_one :
    IsAperyCertificateFor (Real.exp 1)
      (fun n ↦ (n.factorial : ℤ))
      (fun n ↦ -⌊(n.factorial : ℝ) * Real.exp 1⌋) := by
  have hform : ∀ n : ℕ,
      aperyLinearForm (Real.exp 1) (n.factorial : ℤ) (-⌊(n.factorial : ℝ) * Real.exp 1⌋) =
        Int.fract ((n.factorial : ℝ) * Real.exp 1) := by
    intro n
    simp [aperyLinearForm, Int.fract, sub_eq_add_neg]
  have hpos : ∀ n : ℕ, 0 < Int.fract ((n.factorial : ℝ) * Real.exp 1) := by
    intro n
    rw [Int.fract_pos]
    intro hm
    have hrat : Irrational (Real.exp 1) := Real.irrational_exp_one
    apply hrat
    refine ⟨(⌊(n.factorial : ℝ) * Real.exp 1⌋ : ℚ) / (n.factorial : ℚ), ?_⟩
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ← hm, mul_div_cancel_left₀ _ hfac_ne]
  have hle : ∀ n : ℕ, Int.fract ((n.factorial : ℝ) * Real.exp 1) ≤ 2 / (n + 1 : ℝ) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have h1 := (Int.fract_lt_one (Real.exp 1)).le
      norm_num at h1 ⊢
      linarith
    · have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (n + 1)
      have hb := Real.exp_bound (show |(1 : ℝ)| ≤ 1 by norm_num) (n := n + 1) (by omega)
      rw [abs_le, abs_one, one_pow, one_mul, Nat.succ_eq_add_one] at hb
      set S : ℤ := ∑ i ∈ Finset.range (n + 1), (n.factorial / i.factorial : ℕ)
      have hS_cast : (S : ℝ) = (n.factorial : ℝ) *
          ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i / (i.factorial : ℝ) := by
        simp only [S, Int.cast_sum, Int.cast_natCast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hdvd : i.factorial ∣ n.factorial :=
          Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp hi)
        rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), one_pow,
          mul_one_div]
      have hfloor_ge : S ≤ ⌊(n.factorial : ℝ) * Real.exp 1⌋ := by
        rw [Int.le_floor, hS_cast]
        exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      have hdiff_le : (n.factorial : ℝ) * Real.exp 1 - (S : ℝ) ≤ 2 / (n + 1 : ℝ) := by
        rw [hS_cast, ← mul_sub]
        have hrem : Real.exp 1 - ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i / (i.factorial : ℝ) ≤
            ((n + 1 + 1 : ℕ) : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ)) := hb.2
        have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
        have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        calc (n.factorial : ℝ) *
              (Real.exp 1 - ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i / (i.factorial : ℝ))
          _ ≤ (n.factorial : ℝ) *
                (((n + 1 + 1 : ℕ) : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg _)
          _ = (n + 2 : ℝ) / ((n + 1 : ℝ) ^ 2) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
              push_cast
              field_simp [hfac_ne, hn1_ne]
              ring
          _ ≤ 2 / (n + 1 : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity), sq]
              have hlin : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
                have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                linarith [show 2 * ((n : ℝ) + 1) = 2 * (n : ℝ) + 2 by ring]
              calc ((n : ℝ) + 2) * ((n : ℝ) + 1)
                _ ≤ (2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_right hlin (by positivity)
                _ = 2 * (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by ring
      have hcast_le : (S : ℝ) ≤ (⌊(n.factorial : ℝ) * Real.exp 1⌋ : ℝ) := Int.cast_le.mpr hfloor_ge
      simp only [Int.fract]
      linarith
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [hform, abs_of_pos (hpos n)]
    exact hpos n
  · have htend0 : Filter.Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    refine squeeze_zero (fun n ↦ abs_nonneg _) (fun n ↦ ?_) htend0
    rw [hform, abs_of_pos (hpos n)]
    exact hle n

end AperyCertificate

section ArithmeticObstruction

/-- Clearing positive denominators $D \in \mathbb{Z}_{>0}$ on a rational linear form
$\Lambda = \alpha \tau + \beta$ ($\alpha, \beta \in \mathbb{Q}$) with $A = D \alpha \in \mathbb{Z}$
and $B = D \beta \in \mathbb{Z}$ satisfies $D \Lambda = A \tau + B$. -/
theorem denominatorClearedForm_eq (τ : ℝ) {α β : ℚ} {D A B : ℤ}
    (hA : (A : ℚ) = (D : ℚ) * α) (hB : (B : ℚ) = (D : ℚ) * β) :
    aperyLinearForm τ A B = (D : ℝ) * ((α : ℝ) * τ + (β : ℝ)) := by
  have hAR : (A : ℝ) = (D : ℝ) * (α : ℝ) := by exact_mod_cast hA
  have hBR : (B : ℝ) = (D : ℝ) * (β : ℝ) := by exact_mod_cast hB
  simp only [aperyLinearForm, hAR, hBR]
  ring

/-- Denominator-clearing filter: given rational linear forms
$\Lambda_n = \alpha_n(e + \pi) + \beta_n$ ($\alpha_n, \beta_n \in \mathbb{Q}$) and positive
integers $D_n > 0$ such that $A_n = D_n \alpha_n \in \mathbb{Z}$ and
$B_n = D_n \beta_n \in \mathbb{Z}$, the integer linear forms $(A_n, B_n)$ form an Apéry-type
certificate sequence for $e + \pi$ if and only if $\Lambda_n \ne 0$ for all $n$ and
$D_n |\Lambda_n| \to 0$. -/
theorem isAperyCertificateFor_of_denominatorClearing {τ : ℝ} {α β : ℕ → ℚ} {D A B : ℕ → ℤ}
    (hD : ∀ n, 0 < D n) (hA : ∀ n, (A n : ℚ) = (D n : ℚ) * α n)
    (hB : ∀ n, (B n : ℚ) = (D n : ℚ) * β n) :
    IsAperyCertificateFor τ A B ↔
      (∀ n, (α n : ℝ) * τ + (β n : ℝ) ≠ 0) ∧
        Filter.Tendsto (fun n ↦ (D n : ℝ) * |(α n : ℝ) * τ + (β n : ℝ)|)
          Filter.atTop (nhds 0) := by
  have habs : ∀ n, |aperyLinearForm τ (A n) (B n)| =
      (D n : ℝ) * |(α n : ℝ) * τ + (β n : ℝ)| := by
    intro n
    rw [denominatorClearedForm_eq τ (hA n) (hB n), abs_mul,
      abs_of_pos (Int.cast_pos.mpr (hD n))]
  simp only [IsAperyCertificateFor, habs]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun n ↦ ?_
  have hD_pos : (0 : ℝ) < (D n : ℝ) := Int.cast_pos.mpr (hD n)
  rw [mul_pos_iff_of_pos_left hD_pos, abs_pos]

/-- Eventual denominator-clearing criterion: if $\Lambda_n = \alpha_n(e + \pi) + \beta_n$ is
eventually nonzero and $D_n |\Lambda_n| \to 0$, then a shifted sequence of cleared integer forms
is an Apéry-type certificate sequence and $e + \pi$ is irrational. -/
theorem isAperyCertificate_of_eventually_cleared {α β : ℕ → ℚ} {D A B : ℕ → ℤ}
    (hD : ∀ n, 0 < D n) (hA : ∀ n, (A n : ℚ) = (D n : ℚ) * α n)
    (hB : ∀ n, (B n : ℚ) = (D n : ℚ) * β n)
    (hne : ∀ᶠ n in Filter.atTop, (α n : ℝ) * (Real.exp 1 + Real.pi) + (β n : ℝ) ≠ 0)
    (htend : Filter.Tendsto
      (fun n ↦ (D n : ℝ) * |(α n : ℝ) * (Real.exp 1 + Real.pi) + (β n : ℝ)|)
      Filter.atTop (nhds 0)) :
    (∃ N₀ : ℕ, IsAperyCertificate (fun n ↦ A (n + N₀)) (fun n ↦ B (n + N₀))) ∧
      Irrational (Real.exp 1 + Real.pi) := by
  rw [Filter.eventually_atTop] at hne
  obtain ⟨N₀, hN₀⟩ := hne
  refine ⟨⟨N₀, ?_⟩, ?_⟩
  · rw [isAperyCertificate_iff,
      isAperyCertificateFor_of_denominatorClearing
        (fun n ↦ hD (n + N₀)) (fun n ↦ hA (n + N₀)) (fun n ↦ hB (n + N₀))]
    refine ⟨fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n), ?_⟩
    exact htend.comp (Filter.tendsto_add_atTop_nat N₀)
  · exact irrational_exp_add_pi_of_isAperyCertificate
      ((isAperyCertificate_iff).mpr
        ((isAperyCertificateFor_of_denominatorClearing
          (fun n ↦ hD (n + N₀)) (fun n ↦ hA (n + N₀)) (fun n ↦ hB (n + N₀))).mpr
          ⟨fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n),
            htend.comp (Filter.tendsto_add_atTop_nat N₀)⟩))

/-- No-go filter: if no strictly increasing subsequence of denominator-cleared integer forms
$(A_{\varphi(k)}, B_{\varphi(k)})$ has nonzero entries tending to zero, then no subsequence
forms an Apéry-type certificate sequence for $e + \pi$. -/
theorem not_exists_subseq_isAperyCertificate_of_no_small_cleared
    {α β : ℕ → ℚ} {D A B : ℕ → ℤ}
    (hD : ∀ n, 0 < D n) (hA : ∀ n, (A n : ℚ) = (D n : ℚ) * α n)
    (hB : ∀ n, (B n : ℚ) = (D n : ℚ) * β n)
    (hnogo : ∀ φ : ℕ → ℕ, StrictMono φ →
      ¬ ((∀ k, (α (φ k) : ℝ) * (Real.exp 1 + Real.pi) + (β (φ k) : ℝ) ≠ 0) ∧
        Filter.Tendsto
          (fun k ↦ (D (φ k) : ℝ) * |(α (φ k) : ℝ) * (Real.exp 1 + Real.pi) + (β (φ k) : ℝ)|)
          Filter.atTop (nhds 0))) :
    ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsAperyCertificate (fun k ↦ A (φ k)) (fun k ↦ B (φ k)) := by
  rintro ⟨φ, hφ, hcert⟩
  rw [isAperyCertificate_iff,
    isAperyCertificateFor_of_denominatorClearing
      (fun k ↦ hD (φ k)) (fun k ↦ hA (φ k)) (fun k ↦ hB (φ k))] at hcert
  exact hnogo φ hφ hcert

/-- Crossed-approximation linear form identity: combining a rational approximation $p / q$ to $e$
and a rational approximation $4 P / Q$ to $\pi$ produces the integer linear form
$q Q (e + \pi) - (Q p + 4 q P)$. -/
theorem crossedApproxLinearForm_eq (p q P Q : ℤ) :
    (Q : ℝ) * ((q : ℝ) * Real.exp 1 - (p : ℝ)) +
      (q : ℝ) * ((Q : ℝ) * Real.pi - 4 * (P : ℝ)) =
      aperyLinearForm (Real.exp 1 + Real.pi) (q * Q) (-(Q * p + 4 * q * P)) := by
  simp only [aperyLinearForm, Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_ofNat]
  ring

end ArithmeticObstruction

end Papers.arxiv_2606_17303
