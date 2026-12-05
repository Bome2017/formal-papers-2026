module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Abel Castellanos-Joo, Deepak Kapur,
   "Computing Certificates in Archimedean Univariate Saturated Quadratic Modules",
   arXiv:2605.18980 (v1), https://arxiv.org/abs/2605.18980. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18980.Defs
public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.Optimization.SumOfSquares.UnivariateBasicLemma

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
import Mathlib.Tactic.Positivity

/-!
# Constructive Univariate Basic Lemma and Algorithmic Certificates

Formalization of Section 2 constructive Bézout / quadratic-module results and Appendix A
algorithms (`algFindEps`, `algFindK`, `algBasicLemma`, `algSOSBasicLemma`) from
`arXiv:2605.18980v1`:

1. Marshall's Univariate Basic Lemma (`basicLemma_thm`) and its sum-of-squares specialization
   (`sosBasicLemma_thm`).
2. Augustin's quadratic-module interval containment (`augustin_lemma_1_5`) and its explicit
   arithmetic decomposition (`augustin_lemma_1_5_explicit`).
3. Algorithmic implementations over any Archimedean ordered real closed field `K`:
   - `algFindEps` (bisection search for `ε > 0` satisfying positivity and domination bounds),
   - `algFindK` (search for exponent `k : ℕ` via minimal `Nat.find` and geometric decay),
   - `algBasicLemma` (positive Bézout multiplier construction via geometric telescoping),
   - `algSOSBasicLemma` (sum-of-squares Bézout certificate construction via Putinar splitting).

## Main declarations

- `basicLemma_thm`, `sosBasicLemma_thm`
- `augustin_lemma_1_5`, `augustin_lemma_1_5_explicit`
- `algFindEpsTop`, `algFindEps_exists`, `algFindEpsIndex`, `algFindEps`, `algFindEps_pos`,
  `algFindEps_spec`
- `algFindK_exists`, `algFindK`, `algFindK_spec`
- `algBasicLemmaN_exists`, `algBasicLemmaN`, `algBasicLemmaN_spec`,
  `algBasicLemmaDelta_exists`, `algBasicLemmaDelta`, `algBasicLemmaDelta_pos`,
  `algBasicLemmaDelta_spec`, `algBasicLemma`, `algBasicLemma_spec`
- `algSOSBasicLemma`, `algSOSBasicLemma_spec`

## Source correspondence

- `main.tex` (`arXiv:2605.18980v1`):
  - `\label{sec:results-}` (`main.tex:490-494`, Marshall 2005 Lemma 2.1): `basicLemma_thm`
  - `\label{sec:results--1}` (`main.tex:501-507`, Marshall 2005 Corollary 2.3(i)):
    `sosBasicLemma_thm`
  - `\label{sec:cert-elem-ponats}` (`main.tex:519-539`, Augustin 2008 Lemma 1.5):
    `augustin_lemma_1_5`, `augustin_lemma_1_5_explicit`
  - `\label{sec:impl-basic-lemma-findeps}` (`main.tex:2303-2333`, Algorithm 6):
    `algFindEpsTop`, `algFindEps_exists`, `algFindEpsIndex`, `algFindEps`, `algFindEps_pos`,
    `algFindEps_spec`
  - `\label{sec:impl-basic-lemma-findk}` (`main.tex:2337-2386`, Algorithm 7):
    `algFindK_exists`, `algFindK`, `algFindK_spec`
  - `\label{sec:impl-basic-lemma}` (`main.tex:2388-2436`, Algorithm 8):
    `algBasicLemmaN_exists`, `algBasicLemmaN`, `algBasicLemmaN_spec`,
    `algBasicLemmaDelta_exists`, `algBasicLemmaDelta`, `algBasicLemmaDelta_pos`,
    `algBasicLemmaDelta_spec`, `algBasicLemma`, `algBasicLemma_spec`
  - `\label{sec:impl-basic-lemma-sos}` (`main.tex:2438-2466`, Algorithm 9):
    `algSOSBasicLemma`, `algSOSBasicLemma_spec`

## Formalization Notes

Four edge-case guards in Appendix A (`main.tex:2303-2436`) are incorporated cleanly:
1. In `algFindEps` (`main.tex:2318`), `ε_top := ⌈max_{x ∈ S} g(x)⌉` can be `0` when `g ≡ 0` on
   `S`; we enforce `1 ≤ ε_top` (`algFindEpsTop`) so bisection always yields `0 < ε`.
2. In `algFindK` (`main.tex:2365, 2380`), the ceiling-of-log-ratio update can stall on equality
   and requires transcendental `log`; we characterize the minimal exponent `k : ℕ` via `Nat.find`
   and prove termination over any Archimedean ordered real closed field via geometric decay.
3. In `algBasicLemma` (`main.tex:2419`), `N := (1 + 1/100) ⌈max_{L₁} (-s/g)⌉` equals `0` when
   `max_{L₁} (-s/g) = 0`, leaving `s₁(x) = s(x) = 0` at zeros of `s` on `L₁`; `algBasicLemmaN`
   requires `0 < s₁.eval x` everywhere on `S`.
4. In `algBasicLemma` (`main.tex:2428`), `δ := 1 / ⌈max_S (f * g)⌉` divides by `0` if
   `max_S (f * g) = 0` and fails strict `δ f g < 1` if `max_S (f * g)` is a positive integer;
   `algBasicLemmaDelta` chooses `M_fg : ℕ` with `0 < M_fg` and `(f * g).eval x < M_fg` on `S`.

## Axioms

All results in this module rely solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Constructive Basic Lemma, SOS Variant, and Augustin's Interval Lemma -/

section ConstructiveBasicLemma

/-- **Marshall's Univariate Basic Lemma**: over an Archimedean ordered real closed field `K`, if
`G : Finset K[X]` cuts out a bounded set `S = uniBasicClosedSet (G : Set K[X])`, and `f, g` are
coprime polynomials in `posSet S`, then there exist `σ, τ ∈ posPlusSet S` such that
`1 = σ * f + τ * g`. -/
theorem basicLemma_thm {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {f g : K[X]} (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet (G : Set K[X]))) (hcop : IsCoprime f g) :
    ∃ σ τ : K[X], σ ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])) ∧
      τ ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])) ∧ 1 = σ * f + τ * g := by
  rw [mem_posSet_iff] at hf hg
  obtain ⟨σ, τ, hσ, hτ, hbez⟩ := exists_pos_bezout_of_bounded_uniBasicClosedSet hbd hcop hf hg
  exact ⟨σ, τ, mem_posPlusSet_iff.mpr hσ, mem_posPlusSet_iff.mpr hτ, hbez.symm⟩

/-- **Marshall's Sum-of-Squares Univariate Basic Lemma**: over an Archimedean ordered real closed
field `K`, if `uniBasicClosedSet {f * g}` is bounded, `f, g ∈ posSet (uniBasicClosedSet {f * g})`,
and `IsCoprime f g`, then there exist sums of squares `σ, τ : K[X]` such that
`1 = σ * f + τ * g`. -/
theorem sosBasicLemma_thm {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g : K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * g} : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet ({f * g} : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet ({f * g} : Set K[X]))) (hcop : IsCoprime f g) :
    ∃ σ τ : K[X], IsSumSq σ ∧ IsSumSq τ ∧ 1 = σ * f + τ * g := by
  rw [mem_posSet_iff] at hf hg
  obtain ⟨σ, τ, hσ, hτ, hbez⟩ := exists_isSumSq_bezout_of_bounded_mul hcop hbd hf hg
  exact ⟨σ, τ, hσ, hτ, hbez.symm⟩

/-- **Augustin's Quadratic-Module Containment Lemma**: over an ordered real closed field `K`, if
`a ≤ c₁ ≤ c₂ ≤ b`, then `(X - C c₁) * (X - C c₂)` belongs to
`AddSubmonoid.quadraticModuleClosure {(X - C a) * (X - C b)}`, and decomposes as
`σ₀ + C γ * ((X - C a) * (X - C b))` with `0 ≤ γ` and `IsSumSq σ₀`. -/
theorem augustin_lemma_1_5 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {a c₁ c₂ b : K} (ha : a ≤ c₁) (hc : c₁ ≤ c₂) (hb : c₂ ≤ b) :
    (X - C c₁) * (X - C c₂) ∈
      AddSubmonoid.quadraticModuleClosure ({(X - C a) * (X - C b)} : Set K[X]) ∧
    ∃ γ : K, 0 ≤ γ ∧ ∃ σ₀ : K[X], IsSumSq σ₀ ∧
      (X - C c₁) * (X - C c₂) = σ₀ + C γ * ((X - C a) * (X - C b)) :=
  (linear_sub_mul_mem_quadraticModuleClosure ha hc hb).symm

/-- **Augustin's Explicit Arithmetic Decomposition**: over any strictly ordered field `K`, when
`a ≤ c₁ ≤ c₂ ≤ b` and `a < b`, setting `d = (b - a) ^ 2`, `α = (b - c₁) * (b - c₂) / d`,
`β = (c₁ - a) * (c₂ - a) / d`, and `γ = ((c₁ - a) * (b - c₂) + (c₂ - a) * (b - c₁)) / d` gives
`0 ≤ α`, `0 ≤ β`, `0 ≤ γ`, and `(X - C c₁) * (X - C c₂) =`
`C α * (X - C a) ^ 2 + C β * (X - C b) ^ 2 + C γ * ((X - C a) * (X - C b))`. -/
theorem augustin_lemma_1_5_explicit {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a c₁ c₂ b : K} (ha : a ≤ c₁) (hc : c₁ ≤ c₂) (hb : c₂ ≤ b)
    (hab : a < b) :
    let d := (b - a) ^ 2
    let α := (b - c₁) * (b - c₂) / d
    let β := (c₁ - a) * (c₂ - a) / d
    let γ := ((c₁ - a) * (b - c₂) + (c₂ - a) * (b - c₁)) / d
    0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      (X - C c₁) * (X - C c₂) =
        C α * (X - C a) ^ 2 + C β * (X - C b) ^ 2 + C γ * ((X - C a) * (X - C b)) := by
  have hd : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne')
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr (hc.trans hb)) (sub_nonneg.mpr hb)) hd.le,
    div_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (ha.trans hc))) hd.le,
    div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (mul_nonneg (sub_nonneg.mpr (ha.trans hc)) (sub_nonneg.mpr (hc.trans hb)))) hd.le, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hd.ne')
  conv_rhs =>
    rw [mul_add, mul_add, ← mul_assoc (C ((b - a) ^ 2)), ← mul_assoc (C ((b - a) ^ 2)),
      ← mul_assoc (C ((b - a) ^ 2)), ← C_mul, ← C_mul, ← C_mul,
      mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
  simp only [C_pow, C_add, C_mul, C_sub]
  ring

end ConstructiveBasicLemma

/-! ### Private Bound, Extremum, and Geometric-Decay Helpers -/

section AlgorithmicHelpers

private lemma exists_eval_abs_le_on_bounded {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p : K[X]) {S : Set K} (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B) :
    ∃ M : K, 0 ≤ M ∧ ∀ x ∈ S, |p.eval x| ≤ M := by
  obtain ⟨B, hB⟩ := hbd
  let R : K := max 1 |B|
  have hR1 : 1 ≤ R := le_max_left 1 |B|
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  let M : K := ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * R ^ p.natDegree
  refine ⟨M, Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _), ?_⟩
  intro x hx
  have hxR : |x| ≤ R := (hB x hx).trans ((le_abs_self B).trans (le_max_right 1 |B|))
  rw [p.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_pow]
  have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : |x| ^ i ≤ R ^ p.natDegree :=
    (pow_le_pow_left₀ (abs_nonneg x) hxR i).trans (pow_le_pow_right₀ hR1 hi_le)
  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

private lemma exists_isMin_on_bounded_uniBasicClosedSet {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hne : (uniBasicClosedSet (G : Set K[X])).Nonempty) (p : K[X]) :
    ∃ x₀ ∈ uniBasicClosedSet (G : Set K[X]),
      ∀ x ∈ uniBasicClosedSet (G : Set K[X]), p.eval x₀ ≤ p.eval x := by
  classical
  obtain ⟨k, a, b, ho, heq⟩ :=
    exists_orderedIntervalFamily_pos_of_nonempty G.finite_toSet hbd hne
  have hi_min : ∀ i : Fin (k + 1), ∃ x ∈ Set.Icc (a i) (b i),
      IsMinOn (fun t ↦ p.eval t) (Set.Icc (a i) (b i)) x :=
    fun i ↦ p.exists_isMinOn_Icc ((isOrderedIntervalFamily_iff.mp ho).1 i)
  let xmin : Fin (k + 1) → K := fun i ↦ (hi_min i).choose
  obtain ⟨i₀, _, hi₀⟩ :=
    (Finset.univ : Finset (Fin (k + 1))).exists_min_image (fun i ↦ p.eval (xmin i))
      Finset.univ_nonempty
  refine ⟨xmin i₀, ?_, fun x hx ↦ ?_⟩
  · rw [heq, mem_unionIcc_iff]
    exact ⟨i₀, (hi_min i₀).choose_spec.1⟩
  · rw [heq, mem_unionIcc_iff] at hx
    obtain ⟨i, hxi⟩ := hx
    exact (hi₀ i (Finset.mem_univ i)).trans ((hi_min i).choose_spec.2 hxi)

private lemma exists_isMax_on_bounded_uniBasicClosedSet {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hne : (uniBasicClosedSet (G : Set K[X])).Nonempty) (p : K[X]) :
    ∃ x₀ ∈ uniBasicClosedSet (G : Set K[X]),
      ∀ x ∈ uniBasicClosedSet (G : Set K[X]), p.eval x ≤ p.eval x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_isMin_on_bounded_uniBasicClosedSet hbd hne (-p)
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  have h := hmin x hx
  simp only [eval_neg, neg_le_neg_iff] at h
  exact h

private lemma exists_nat_mul_pow_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (M : K) {ρ m : K} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hm : 0 < m) :
    ∃ k : ℕ, M * ρ ^ k < m := by
  let r : K := (1 - ρ) / ρ
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hρ₁) hρ₀
  have h1r : 1 + r = ρ⁻¹ := by
    dsimp [r]
    field_simp [hρ₀.ne']
    ring
  have hbern : ∀ k : ℕ, 1 + (k : K) * r ≤ (1 + r) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_nn : 0 ≤ (k : K) * r ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg r)
      calc 1 + ((k + 1 : ℕ) : K) * r
          = 1 + (k : K) * r + r := by push_cast; ring
        _ ≤ (1 + (k : K) * r) * (1 + r) := by nlinarith
        _ ≤ (1 + r) ^ k * (1 + r) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + r) ^ (k + 1) := (pow_succ _ k).symm
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (r * m))
  have hrm : 0 < r * m := mul_pos hr_pos hm
  have hMk : M < (k : K) * (r * m) := (div_lt_iff₀ hrm).mp hk
  have hρk : 0 < ρ ^ k := pow_pos hρ₀ k
  have hpow_lt : M < (ρ ^ k)⁻¹ * m := by
    calc M < (k : K) * r * m := by linarith
      _ < (1 + (k : K) * r) * m := by nlinarith
      _ ≤ (1 + r) ^ k * m := mul_le_mul_of_nonneg_right (hbern k) hm.le
      _ = (ρ ^ k)⁻¹ * m := by rw [h1r, inv_pow]
  refine ⟨k, ?_⟩
  calc M * ρ ^ k < ((ρ ^ k)⁻¹ * m) * ρ ^ k := mul_lt_mul_of_pos_right hpow_lt hρk
    _ = m := by field_simp [hρk.ne']

private lemma exists_nat_pos_ge_eval_on_bounded {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] (g : K[X]) {S : Set K}
    (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ x ∈ S, g.eval x ≤ (m : K) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_eval_abs_le_on_bounded g hbd
  obtain ⟨m, hm⟩ := exists_nat_gt M
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_le_zero hm0
    rw [hm_zero, Nat.cast_zero] at hm
    linarith
  exact ⟨m, hm_pos, fun x hx ↦ ((le_abs_self _).trans (hM x hx)).trans hm.le⟩

private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (u : R) (k : ℕ) :
    (1 - u) * ∑ i ∈ Finset.range k, u ^ i = 1 - u ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

end AlgorithmicHelpers

/-! ### Algorithm 6: Bisection Search for `ε` (`algFindEps`) -/

section AlgFindEps

/-- Minimal positive natural number upper bound `1 ≤ ε_top` exceeding `g` everywhere on `S`.
Replacing `⌈max_{x ∈ S} g(x)⌉` with `max 1 ⌈max_{x ∈ S} g(x)⌉` avoids `ε_top = 0` when
`g ≡ 0` on `S`. -/
noncomputable def algFindEpsTop {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (g : K[X]) (S : Set K) (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B) : ℕ := by
  classical
  exact Nat.find (exists_nat_pos_ge_eval_on_bounded g hbd)

/-- `algFindEpsTop` is always at least `1`. -/
theorem one_le_algFindEpsTop {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (g : K[X]) (S : Set K) (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B) :
    1 ≤ algFindEpsTop g S hbd := by
  classical
  exact (Nat.find_spec (exists_nat_pos_ge_eval_on_bounded g hbd)).1

/-- Every evaluation of `g` on `S` is bounded above by `algFindEpsTop g S hbd`. -/
theorem le_algFindEpsTop {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (g : K[X]) {S : Set K} (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B)
    {x : K} (hx : x ∈ S) :
    g.eval x ≤ (algFindEpsTop g S hbd : K) := by
  classical
  exact (Nat.find_spec (exists_nat_pos_ge_eval_on_bounded g hbd)).2 x hx

/-- Existence of a bisection step `n : ℕ` where `ε := algFindEpsTop / 2 ^ (n + 1)` satisfies
positivity of `f`, `ε * δ * f < 1`, and `0 < ε * t₁ + s₁ * f` on `{x ∈ S | g.eval x ≤ ε}`. -/
theorem algFindEps_exists {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {f g s₁ t₁ : K[X]} {S : Set K} {δ : K}
    (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B)
    (hf : f ∈ posSet S) (hg : g ∈ posSet S) (hbez : 1 = s₁ * f + t₁ * g) :
    ∃ n : ℕ,
      let ε : K := (algFindEpsTop g S hbd : K) / 2 ^ (n + 1)
      (∀ x ∈ S, g.eval x ≤ ε → 0 < f.eval x) ∧
      (∀ x ∈ S, g.eval x ≤ ε → ε * δ * f.eval x < 1) ∧
      (∀ x ∈ S, g.eval x ≤ ε → 0 < ε * t₁.eval x + s₁.eval x * f.eval x) := by
  obtain ⟨M_f, hMf_nn, hMf⟩ := exists_eval_abs_le_on_bounded f hbd
  obtain ⟨M_t, hMt_nn, hMt⟩ := exists_eval_abs_le_on_bounded t₁ hbd
  let E : ℕ := algFindEpsTop g S hbd
  have hE_pos : (0 : K) < E := by exact_mod_cast one_le_algFindEpsTop g S hbd
  let C : K := 2 * M_t + |δ| * M_f + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ |δ| * M_f := mul_nonneg (abs_nonneg δ) hMf_nn
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((E : K) * C)
  have hn_lt_pow : (n : K) < (2 : K) ^ (n + 1) := by
    have hnat : n < 2 ^ (n + 1) :=
      (Nat.lt_pow_self (by norm_num : 1 < 2)).trans
        (Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self n))
    exact_mod_cast hnat
  let ε : K := (E : K) / (2 : K) ^ (n + 1)
  have h2_pos : (0 : K) < (2 : K) ^ (n + 1) := by positivity
  have hε_pos : 0 < ε := div_pos hE_pos h2_pos
  have hεC_lt : ε * C < 1 := by
    have hEC : (E : K) * C < (2 : K) ^ (n + 1) := hn.trans hn_lt_pow
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_one h2_pos]
    exact hEC
  have hεMt_lt : ε * M_t < 1 / 2 := by
    have h1 : ε * (2 * M_t) ≤ ε * C := mul_le_mul_of_nonneg_left
      (by dsimp [C]; linarith [mul_nonneg (abs_nonneg δ) hMf_nn]) hε_pos.le
    linarith
  have hεdMf_lt : ε * |δ| * M_f < 1 := by
    have h1 : ε * (|δ| * M_f) ≤ ε * C := mul_le_mul_of_nonneg_left
      (by dsimp [C]; linarith) hε_pos.le
    linarith
  refine ⟨n, ?_, ?_, ?_⟩
  · intro x hx hxg
    have hgx_nn : 0 ≤ g.eval x := (mem_posSet_iff.mp hg) x hx
    have hfx_nn : 0 ≤ f.eval x := (mem_posSet_iff.mp hf) x hx
    have htg_abs : |t₁.eval x * g.eval x| < 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hgx_nn]
      exact (mul_le_mul (hMt x hx) hxg hgx_nn hMt_nn).trans_lt (by linarith)
    have h1 : 1 = s₁.eval x * f.eval x + t₁.eval x * g.eval x := by
      have h := congrArg (Polynomial.eval x) hbez
      simpa [eval_add, eval_mul] using h
    have hsf : 1 / 2 < s₁.eval x * f.eval x := by linarith [(abs_lt.mp htg_abs).2]
    rcases hfx_nn.eq_or_lt with hf0 | hf_pos
    · rw [← hf0, mul_zero] at hsf; linarith
    · exact hf_pos
  · intro x hx _
    have hfx_nn : 0 ≤ f.eval x := (mem_posSet_iff.mp hf) x hx
    have h1 : δ * f.eval x ≤ |δ| * M_f := by
      calc δ * f.eval x ≤ |δ| * f.eval x := mul_le_mul_of_nonneg_right (le_abs_self δ) hfx_nn
        _ ≤ |δ| * M_f := mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (hMf x hx)) (abs_nonneg δ)
    calc ε * δ * f.eval x = ε * (δ * f.eval x) := mul_assoc _ _ _
      _ ≤ ε * (|δ| * M_f) := mul_le_mul_of_nonneg_left h1 hε_pos.le
      _ < 1 := by linarith
  · intro x hx hxg
    have hgx_nn : 0 ≤ g.eval x := (mem_posSet_iff.mp hg) x hx
    have htg_abs : |t₁.eval x * g.eval x| < 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hgx_nn]
      exact (mul_le_mul (hMt x hx) hxg hgx_nn hMt_nn).trans_lt (by linarith)
    have h1 : 1 = s₁.eval x * f.eval x + t₁.eval x * g.eval x := by
      have h := congrArg (Polynomial.eval x) hbez
      simpa [eval_add, eval_mul] using h
    have hsf : 1 / 2 < s₁.eval x * f.eval x := by linarith [(abs_lt.mp htg_abs).2]
    have het : -(1 / 2 : K) < ε * t₁.eval x := by
      have hle : |ε * t₁.eval x| ≤ ε * M_t := by
        rw [abs_mul, abs_of_pos hε_pos]
        exact mul_le_mul_of_nonneg_left (hMt x hx) hε_pos.le
      linarith [(abs_le.mp hle).1]
    linarith

/-- Minimal bisection index `n : ℕ` returned by the search for `ε`. -/
noncomputable def algFindEpsIndex {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (f g s₁ t₁ : K[X]) (S : Set K) (δ : K)
    (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B)
    (hf : f ∈ posSet S) (hg : g ∈ posSet S) (hbez : 1 = s₁ * f + t₁ * g) : ℕ := by
  classical
  exact Nat.find (algFindEps_exists (δ := δ) hbd hf hg hbez)

/-- Bisection search producing a positive threshold `ε = algFindEpsTop / 2 ^ (n + 1)` satisfying
the positivity and domination conditions on `{x ∈ S | g.eval x ≤ ε}`. -/
noncomputable def algFindEps {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (f g s₁ t₁ : K[X]) (S : Set K) (δ : K)
    (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B)
    (hf : f ∈ posSet S) (hg : g ∈ posSet S) (hbez : 1 = s₁ * f + t₁ * g) : K :=
  (algFindEpsTop g S hbd : K) / 2 ^ (algFindEpsIndex f g s₁ t₁ S δ hbd hf hg hbez + 1)

/-- Definitional formula for `algFindEps`. -/
theorem algFindEps_def {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (f g s₁ t₁ : K[X]) (S : Set K) (δ : K)
    (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B)
    (hf : f ∈ posSet S) (hg : g ∈ posSet S) (hbez : 1 = s₁ * f + t₁ * g) :
    algFindEps f g s₁ t₁ S δ hbd hf hg hbez =
      (algFindEpsTop g S hbd : K) / 2 ^ (algFindEpsIndex f g s₁ t₁ S δ hbd hf hg hbez + 1) := by
  rfl

/-- `algFindEps` is strictly positive. -/
theorem algFindEps_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {f g s₁ t₁ : K[X]} {S : Set K} {δ : K}
    (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B)
    (hf : f ∈ posSet S) (hg : g ∈ posSet S) (hbez : 1 = s₁ * f + t₁ * g) :
    0 < algFindEps f g s₁ t₁ S δ hbd hf hg hbez := by
  rw [algFindEps_def]
  have hE : (0 : K) < algFindEpsTop g S hbd := by
    exact_mod_cast one_le_algFindEpsTop g S hbd
  exact div_pos hE (by positivity)

/-- Specification of `algFindEps`: `0 < ε`, and on `{x ∈ S | g.eval x ≤ ε}` we have
`0 < f.eval x`, `ε * δ * f.eval x < 1`, and `0 < ε * t₁.eval x + s₁.eval x * f.eval x`. -/
theorem algFindEps_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {f g s₁ t₁ : K[X]} {S : Set K} {δ : K}
    (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B)
    (hf : f ∈ posSet S) (hg : g ∈ posSet S) (hbez : 1 = s₁ * f + t₁ * g) :
    let ε := algFindEps f g s₁ t₁ S δ hbd hf hg hbez
    0 < ε ∧
      (∀ x ∈ S, g.eval x ≤ ε → 0 < f.eval x) ∧
      (∀ x ∈ S, g.eval x ≤ ε → ε * δ * f.eval x < 1) ∧
      (∀ x ∈ S, g.eval x ≤ ε → 0 < ε * t₁.eval x + s₁.eval x * f.eval x) := by
  classical
  have hsp := Nat.find_spec (algFindEps_exists (δ := δ) hbd hf hg hbez)
  refine ⟨algFindEps_pos hbd hf hg hbez, ?_⟩
  simpa only [algFindEps_def, algFindEpsIndex] using hsp

end AlgFindEps

/-! ### Algorithm 7: Minimal Exponent `k : ℕ` (`algFindK`) -/

section AlgFindK

private lemma algFindK_exists_of_eps {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g s₁ t₁ : K[X]} {G : Finset K[X]} {δ ε : K}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hs₁ : s₁ ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])))
    (hδ_pos : 0 < δ)
    (hδ : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), δ * f.eval x * g.eval x < 1)
    (hε_pos : 0 < ε)
    (hcond₁ : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), g.eval x ≤ ε → 0 < f.eval x)
    (hcond₂ : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), g.eval x ≤ ε → ε * δ * f.eval x < 1)
    (hcond₃ : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), g.eval x ≤ ε →
      0 < ε * t₁.eval x + s₁.eval x * f.eval x) :
    ∃ k : ℕ,
      (∀ x ∈ uniBasicClosedSet (G : Set K[X]), g.eval x ≤ ε →
        (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x < (C ε * t₁ + s₁ * f).eval x) ∧
      (∀ x ∈ uniBasicClosedSet (G : Set K[X]), ε ≤ g.eval x →
        (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x < 1) := by
  let S := uniBasicClosedSet (G : Set K[X])
  let G₂ : Finset K[X] := insert (C ε - g) G
  have hL₂_mem : ∀ x, x ∈ uniBasicClosedSet (G₂ : Set K[X]) ↔ x ∈ S ∧ g.eval x ≤ ε := by
    intro x
    simp only [G₂, Finset.coe_insert, uniBasicClosedSet_insert, mem_inter_iff, mem_ofPred_eq,
      eval_sub, eval_C, sub_nonneg, S]
    exact and_comm
  have hbd₂ : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G₂ : Set K[X]), |x| ≤ B := by
    obtain ⟨B, hB⟩ := hbd
    exact ⟨B, fun x hx ↦ hB x ((hL₂_mem x).mp hx).1⟩
  have hk₁ : ∃ k₁ : ℕ, ∀ k ≥ k₁, ∀ x ∈ S, g.eval x ≤ ε →
      (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x < (C ε * t₁ + s₁ * f).eval x := by
    by_cases hne₂ : (uniBasicClosedSet (G₂ : Set K[X])).Nonempty
    · obtain ⟨x_f, hx_f, hmin_f⟩ := exists_isMin_on_bounded_uniBasicClosedSet hbd₂ hne₂ f
      obtain ⟨x₂, hx₂, hmin₂⟩ :=
        exists_isMin_on_bounded_uniBasicClosedSet hbd₂ hne₂ (C ε * t₁ + s₁ * f)
      obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_eval_abs_le_on_bounded (s₁ * f) hbd₂
      obtain ⟨hf_mem, hfg_le⟩ := (hL₂_mem x_f).mp hx_f
      obtain ⟨h2_mem, h2g_le⟩ := (hL₂_mem x₂).mp hx₂
      have hm_f : 0 < f.eval x_f := hcond₁ x_f hf_mem hfg_le
      have hed_f : ε * δ * f.eval x_f < 1 := hcond₂ x_f hf_mem hfg_le
      have hm₂ : 0 < (C ε * t₁ + s₁ * f).eval x₂ := by
        simpa [eval_add, eval_mul, eval_C] using hcond₃ x₂ h2_mem h2g_le
      let ρ₂ : K := 1 - ε * δ * f.eval x_f
      have hρ₂_pos : 0 < ρ₂ := sub_pos.mpr hed_f
      have hρ₂_lt : ρ₂ < 1 := sub_lt_self 1 (mul_pos (mul_pos hε_pos hδ_pos) hm_f)
      obtain ⟨k₁, hk₁⟩ := exists_nat_mul_pow_lt M₂ hρ₂_pos hρ₂_lt hm₂
      refine ⟨k₁, fun k hk x hx hxg ↦ ?_⟩
      have hx_L₂ : x ∈ uniBasicClosedSet (G₂ : Set K[X]) := (hL₂_mem x).mpr ⟨hx, hxg⟩
      have hux_pos : 0 < 1 - ε * δ * f.eval x := sub_pos.mpr (hcond₂ x hx hxg)
      have hux_le : 1 - ε * δ * f.eval x ≤ ρ₂ := by
        have hle := hmin_f x hx_L₂
        have hed_nn : 0 ≤ ε * δ := mul_nonneg hε_pos.le hδ_pos.le
        dsimp [ρ₂]
        linarith [mul_le_mul_of_nonneg_left hle hed_nn]
      have hpow_le : (1 - ε * δ * f.eval x) ^ k ≤ ρ₂ ^ k₁ :=
        (pow_le_pow_left₀ hux_pos.le hux_le k).trans (pow_le_pow_of_le_one
          hρ₂_pos.le hρ₂_lt.le hk)
      have hsf_nn : 0 ≤ (s₁ * f).eval x := by
        rw [eval_mul]
        exact mul_nonneg ((mem_posPlusSet_iff.mp hs₁) x hx).le ((mem_posSet_iff.mp hf) x hx)
      have hsf_le : (s₁ * f).eval x ≤ M₂ := (le_abs_self _).trans (hM₂ x hx_L₂)
      have hm₂_le : (C ε * t₁ + s₁ * f).eval x₂ ≤ (C ε * t₁ + s₁ * f).eval x := hmin₂ x hx_L₂
      simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_C]
      calc s₁.eval x * f.eval x * (1 - ε * δ * f.eval x) ^ k
          = (s₁ * f).eval x * (1 - ε * δ * f.eval x) ^ k := by rw [eval_mul]
        _ ≤ M₂ * ρ₂ ^ k₁ := mul_le_mul hsf_le hpow_le (pow_nonneg hux_pos.le _) hM₂_nn
        _ < (C ε * t₁ + s₁ * f).eval x₂ := hk₁
        _ ≤ (C ε * t₁ + s₁ * f).eval x := hm₂_le
    · refine ⟨0, fun k _ x hx hxg ↦ False.elim (hne₂ ⟨x, (hL₂_mem x).mpr ⟨hx, hxg⟩⟩)⟩
  have hk₂ : ∃ k₂ : ℕ, ∀ k ≥ k₂, ∀ x ∈ S, ε ≤ g.eval x →
      (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x < 1 := by
    obtain ⟨M_s0, hMs0_nn, hMs0⟩ := exists_eval_abs_le_on_bounded s₁ hbd
    obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_eval_abs_le_on_bounded (s₁ * f) hbd
    let M_s : K := max M_s0 1
    have hMs_pos : 0 < M_s := lt_of_lt_of_le zero_lt_one (le_max_right M_s0 1)
    let ρ₃ : K := max (1 / 2 : K) (1 - ε * δ / (2 * M_s))
    have hρ₃_pos : 0 < ρ₃ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hρ₃_lt : ρ₃ < 1 := max_lt (by norm_num) (sub_lt_self 1 (div_pos
      (mul_pos hε_pos hδ_pos) (by linarith)))
    obtain ⟨k₂, hk₂⟩ := exists_nat_mul_pow_lt M₃ hρ₃_pos hρ₃_lt (zero_lt_one' K)
    refine ⟨k₂, fun k hk x hx hge ↦ ?_⟩
    have hfx_nn : 0 ≤ f.eval x := (mem_posSet_iff.mp hf) x hx
    have hs₁_pos : 0 < s₁.eval x := (mem_posPlusSet_iff.mp hs₁) x hx
    have hed_nn : 0 ≤ ε * δ * f.eval x := mul_nonneg (mul_nonneg hε_pos.le hδ_pos.le) hfx_nn
    have hed_lt : ε * δ * f.eval x < 1 := by
      have h1 : ε * (δ * f.eval x) ≤ g.eval x * (δ * f.eval x) :=
        mul_le_mul_of_nonneg_right hge (mul_nonneg hδ_pos.le hfx_nn)
      have h2 := hδ x hx
      linarith
    have hux_pos : 0 < 1 - ε * δ * f.eval x := sub_pos.mpr hed_lt
    have hux_le1 : 1 - ε * δ * f.eval x ≤ 1 := sub_le_self 1 hed_nn
    have hsf_nn : 0 ≤ (s₁ * f).eval x := by rw [eval_mul]; exact mul_nonneg hs₁_pos.le hfx_nn
    simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_C]
    by_cases hhalf : (s₁ * f).eval x ≤ 1 / 2
    · have hpow1 : (1 - ε * δ * f.eval x) ^ k ≤ 1 := pow_le_one₀ hux_pos.le hux_le1
      have hle : (s₁ * f).eval x * (1 - ε * δ * f.eval x) ^ k ≤ (1 / 2 : K) * 1 :=
        mul_le_mul hhalf hpow1 (pow_nonneg hux_pos.le _) (by norm_num)
      rw [eval_mul] at hle
      linarith
    · push Not at hhalf
      have hs₁_le : s₁.eval x ≤ M_s := ((le_abs_self _).trans (hMs0 x hx)).trans (le_max_left _ _)
      have hfx_gt : 1 / (2 * M_s) < f.eval x := by
        have h1 : 1 / 2 < M_s * f.eval x := by
          rw [eval_mul] at hhalf
          exact hhalf.trans_le (mul_le_mul_of_nonneg_right hs₁_le hfx_nn)
        rw [div_lt_iff₀ (by linarith)]
        linarith
      have hux_le_ρ₃ : 1 - ε * δ * f.eval x ≤ ρ₃ := by
        have h1 : ε * δ / (2 * M_s) < ε * δ * f.eval x := by
          calc ε * δ / (2 * M_s) = (ε * δ) * (1 / (2 * M_s)) := by ring
            _ < (ε * δ) * f.eval x := mul_lt_mul_of_pos_left hfx_gt (mul_pos hε_pos hδ_pos)
        exact le_trans (by linarith) (le_max_right (1 / 2 : K) (1 - ε * δ / (2 * M_s)))
      have hpow_le : (1 - ε * δ * f.eval x) ^ k ≤ ρ₃ ^ k₂ :=
        (pow_le_pow_left₀ hux_pos.le hux_le_ρ₃ k).trans
          (pow_le_pow_of_le_one hρ₃_pos.le hρ₃_lt.le hk)
      have hsf_le : (s₁ * f).eval x ≤ M₃ := (le_abs_self _).trans (hM₃ x hx)
      calc s₁.eval x * f.eval x * (1 - ε * δ * f.eval x) ^ k
          = (s₁ * f).eval x * (1 - ε * δ * f.eval x) ^ k := by rw [eval_mul]
        _ ≤ M₃ * ρ₃ ^ k₂ := mul_le_mul hsf_le hpow_le (pow_nonneg hux_pos.le _) hM₃_nn
        _ < 1 := hk₂
  obtain ⟨k₁, hk₁'⟩ := hk₁
  obtain ⟨k₂, hk₂'⟩ := hk₂
  exact ⟨max k₁ k₂, fun x hx hxg ↦ hk₁' (max k₁ k₂) (le_max_left k₁ k₂) x hx hxg,
    fun x hx hge ↦ hk₂' (max k₁ k₂) (le_max_right k₁ k₂) x hx hge⟩

/-- Existence of a natural number exponent `k : ℕ` satisfying both decay inequalities on
`{x ∈ S | g.eval x ≤ ε}` and `{x ∈ S | ε ≤ g.eval x}` for `ε = algFindEps ...`. -/
theorem algFindK_exists {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g s₁ t₁ : K[X]} {G : Finset K[X]} {δ : K}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hbez : 1 = s₁ * f + t₁ * g)
    (hs₁ : s₁ ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])))
    (hδ_pos : 0 < δ)
    (hδ : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), δ * f.eval x * g.eval x < 1) :
    let S := uniBasicClosedSet (G : Set K[X])
    let ε := algFindEps f g s₁ t₁ S δ hbd hf hg hbez
    ∃ k : ℕ,
      (∀ x ∈ S, g.eval x ≤ ε →
        (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x < (C ε * t₁ + s₁ * f).eval x) ∧
      (∀ x ∈ S, ε ≤ g.eval x →
        (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x < 1) := by
  obtain ⟨hε_pos, hc₁, hc₂, hc₃⟩ := algFindEps_spec hbd hf hg hbez
  exact algFindK_exists_of_eps hbd hf hs₁ hδ_pos hδ hε_pos hc₁ hc₂ hc₃

/-- Minimal exponent `k : ℕ` satisfying the strict decay bounds on both `L₂` and `L₃`.
Using `Nat.find` over `[Archimedean K]` replaces the transcendental `log`-ratio ceiling and avoids
stalling on equality. -/
noncomputable def algFindK {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g s₁ t₁ : K[X]} {G : Finset K[X]} {δ : K}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hbez : 1 = s₁ * f + t₁ * g)
    (hs₁ : s₁ ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])))
    (hδ_pos : 0 < δ)
    (hδ : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), δ * f.eval x * g.eval x < 1) : ℕ := by
  classical
  exact Nat.find (algFindK_exists hbd hf hg hbez hs₁ hδ_pos hδ)

/-- Specification of `algFindK`: on `{x ∈ S | g.eval x ≤ ε}` the shrunk product falls strictly
below `(C ε * t₁ + s₁ * f).eval x`, and on `{x ∈ S | ε ≤ g.eval x}` it falls strictly
below `1`. -/
theorem algFindK_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g s₁ t₁ : K[X]} {G : Finset K[X]} {δ : K}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hbez : 1 = s₁ * f + t₁ * g)
    (hs₁ : s₁ ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])))
    (hδ_pos : 0 < δ)
    (hδ : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), δ * f.eval x * g.eval x < 1) :
    let S := uniBasicClosedSet (G : Set K[X])
    let ε := algFindEps f g s₁ t₁ S δ hbd hf hg hbez
    let k := algFindK hbd hf hg hbez hs₁ hδ_pos hδ
    (∀ x ∈ S, g.eval x ≤ ε →
      (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x < (C ε * t₁ + s₁ * f).eval x) ∧
    (∀ x ∈ S, ε ≤ g.eval x →
      (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x < 1) := by
  classical
  exact Nat.find_spec (algFindK_exists hbd hf hg hbez hs₁ hδ_pos hδ)

end AlgFindK

/-! ### Algorithm 8: Algorithmic Basic Lemma (`algBasicLemma`) -/

section AlgBasicLemma

/-- Existence of `N : ℕ` shifting `s` to `s + C (N : K) * g ∈ posPlusSet S`. -/
theorem algBasicLemmaN_exists {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g s t : K[X]} {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hbez : 1 = s * f + t * g) :
    ∃ N : ℕ, (s + C (N : K) * g) ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])) := by
  let S := uniBasicClosedSet (G : Set K[X])
  let L₁ : Finset K[X] := insert (-s) G
  have hL₁_mem : ∀ x, x ∈ uniBasicClosedSet (L₁ : Set K[X]) ↔ x ∈ S ∧ s.eval x ≤ 0 := by
    intro x
    simp only [L₁, Finset.coe_insert, uniBasicClosedSet_insert, mem_inter_iff, mem_ofPred_eq,
      eval_neg, neg_nonneg, S]
    exact and_comm
  by_cases hne₁ : (uniBasicClosedSet (L₁ : Set K[X])).Nonempty
  · have hbd₁ : ∃ B : K, ∀ x ∈ uniBasicClosedSet (L₁ : Set K[X]), |x| ≤ B := by
      obtain ⟨B, hB⟩ := hbd
      exact ⟨B, fun x hx ↦ hB x ((hL₁_mem x).mp hx).1⟩
    obtain ⟨x_g, hx_g, hmin_g⟩ := exists_isMin_on_bounded_uniBasicClosedSet hbd₁ hne₁ g
    obtain ⟨x_s, hx_s, hmax_s⟩ := exists_isMax_on_bounded_uniBasicClosedSet hbd₁ hne₁ (-s)
    obtain ⟨hxg_S, hxg_s⟩ := (hL₁_mem x_g).mp hx_g
    have hxg_pos : 0 < g.eval x_g := by
      have hg_nn : 0 ≤ g.eval x_g := (mem_posSet_iff.mp hg) x_g hxg_S
      have hf_nn : 0 ≤ f.eval x_g := (mem_posSet_iff.mp hf) x_g hxg_S
      have h1 : 1 = s.eval x_g * f.eval x_g + t.eval x_g * g.eval x_g := by
        have h := congrArg (Polynomial.eval x_g) hbez
        simpa [eval_add, eval_mul] using h
      have hsf_le : s.eval x_g * f.eval x_g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hxg_s hf_nn
      rcases hg_nn.eq_or_lt with hg0 | hg_lt
      · rw [← hg0, mul_zero, add_zero] at h1
        linarith
      · exact hg_lt
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((-s).eval x_s / g.eval x_g) 0)
    have hN_gt : (-s).eval x_s / g.eval x_g < (N : K) := (le_max_left _ _).trans_lt hN
    have hN_pos : (0 : K) < N := (le_max_right _ _).trans_lt hN
    refine ⟨N, mem_posPlusSet_iff.mpr fun x hx ↦ ?_⟩
    rw [eval_add, eval_mul, eval_C]
    rcases lt_or_ge 0 (s.eval x) with hs_pos | hs_le
    · have hNg_nn : 0 ≤ (N : K) * g.eval x := mul_nonneg hN_pos.le ((mem_posSet_iff.mp hg) x hx)
      linarith
    · have hx₁ : x ∈ uniBasicClosedSet (L₁ : Set K[X]) := (hL₁_mem x).mpr ⟨hx, hs_le⟩
      have h1 : -s.eval x ≤ (-s).eval x_s := by simpa [eval_neg] using hmax_s x hx₁
      have h2 : g.eval x_g ≤ g.eval x := hmin_g x hx₁
      have h3 : (-s).eval x_s < (N : K) * g.eval x_g := (div_lt_iff₀ hxg_pos).mp hN_gt
      have h4 : (N : K) * g.eval x_g ≤ (N : K) * g.eval x :=
        mul_le_mul_of_nonneg_left h2 hN_pos.le
      linarith
  · refine ⟨0, mem_posPlusSet_iff.mpr fun x hx ↦ ?_⟩
    simp only [Nat.cast_zero, C_0, zero_mul, add_zero]
    by_contra! hle
    exact hne₁ ⟨x, (hL₁_mem x).mpr ⟨hx, hle⟩⟩

/-- Choice of `N : ℕ` making `s₁ = s + C (N : K) * g` strictly positive on `S`.
Unlike `⌈max_{L₁} (-s / g)⌉`, this guarantees `0 < s₁.eval x` even when `max_{L₁} (-s / g) = 0`.
-/
noncomputable def algBasicLemmaN {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g s t : K[X]} {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hbez : 1 = s * f + t * g) : ℕ := by
  classical
  exact Nat.find (algBasicLemmaN_exists hbd hf hg hbez)

/-- Specification of `algBasicLemmaN`: `s + C (N : K) * g` belongs to `posPlusSet S`. -/
theorem algBasicLemmaN_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g s t : K[X]} {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hbez : 1 = s * f + t * g) :
    (s + C (algBasicLemmaN hbd hf hg hbez : K) * g) ∈
      posPlusSet (uniBasicClosedSet (G : Set K[X])) := by
  classical
  exact Nat.find_spec (algBasicLemmaN_exists hbd hf hg hbez)

/-- Existence of a positive natural number `M` with `(1 / M) * f.eval x * g.eval x < 1` on `S`.
-/
theorem algBasicLemmaDelta_exists {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] (f g : K[X]) (S : Set K)
    (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ S, (1 / (M : K)) * f.eval x * g.eval x < 1 := by
  obtain ⟨B_fg, hB_fg_nn, hB_fg⟩ := exists_eval_abs_le_on_bounded (f * g) hbd
  obtain ⟨M, hM⟩ := exists_nat_gt B_fg
  have hM_pos : 0 < M := by
    by_contra! hm0
    have h0 : M = 0 := Nat.eq_zero_of_le_zero hm0
    rw [h0, Nat.cast_zero] at hM
    linarith
  have hMK : (0 : K) < M := by exact_mod_cast hM_pos
  refine ⟨M, hM_pos, fun x hx ↦ ?_⟩
  have hle : f.eval x * g.eval x ≤ B_fg := by
    simpa [eval_mul] using (le_abs_self ((f * g).eval x)).trans (hB_fg x hx)
  rw [mul_assoc, one_div_mul_eq_div, div_lt_one hMK]
  exact hle.trans_lt hM

/-- Choice of `δ = 1 / M` with `0 < δ` and `δ * f.eval x * g.eval x < 1` everywhere on `S`.
Using a strict upper bound `M > max_S (f * g)` with `M ≥ 1` avoids division by zero and guarantees
strict inequality even when `max_S (f * g)` is an integer. -/
noncomputable def algBasicLemmaDelta {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] (f g : K[X]) (S : Set K)
    (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B) : K := by
  classical
  exact 1 / (Nat.find (algBasicLemmaDelta_exists f g S hbd) : K)

/-- `algBasicLemmaDelta` is strictly positive. -/
theorem algBasicLemmaDelta_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (f g : K[X]) (S : Set K) (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B) :
    0 < algBasicLemmaDelta f g S hbd := by
  classical
  dsimp [algBasicLemmaDelta]
  have hpos : 0 < Nat.find (algBasicLemmaDelta_exists f g S hbd) :=
    (Nat.find_spec (algBasicLemmaDelta_exists f g S hbd)).1
  exact one_div_pos.mpr (by exact_mod_cast hpos)

/-- Specification of `algBasicLemmaDelta`: `δ * f.eval x * g.eval x < 1` for every `x ∈ S`. -/
theorem algBasicLemmaDelta_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (f g : K[X]) {S : Set K} (hbd : ∃ B : K, ∀ x ∈ S, |x| ≤ B)
    {x : K} (hx : x ∈ S) :
    algBasicLemmaDelta f g S hbd * f.eval x * g.eval x < 1 := by
  classical
  exact (Nat.find_spec (algBasicLemmaDelta_exists f g S hbd)).2 x hx

/-- Algorithmic implementation of Marshall's Univariate Basic Lemma over an Archimedean ordered
real closed field `K`: given coprime `f, g ∈ posSet (uniBasicClosedSet G)` with bounded
`uniBasicClosedSet G`, returns `(σ, τ)` strictly positive on `uniBasicClosedSet G` satisfying
`1 = σ * f + τ * g`. -/
noncomputable def algBasicLemma {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] (f g : K[X]) (G : Finset K[X])
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hcop : IsCoprime f g) : K[X] × K[X] := by
  classical
  let s := hcop.choose
  let t := hcop.choose_spec.choose
  by_cases hne : (uniBasicClosedSet (G : Set K[X])).Nonempty
  · let hst : 1 = s * f + t * g := hcop.choose_spec.choose_spec.symm
    let N := algBasicLemmaN hbd hf hg hst
    let s₁ := s + C (N : K) * g
    let t₁ := t - C (N : K) * f
    let hst₁ : 1 = s₁ * f + t₁ * g := by linear_combination hst
    let hs₁ : s₁ ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])) :=
      algBasicLemmaN_spec hbd hf hg hst
    let δ := algBasicLemmaDelta f g (uniBasicClosedSet (G : Set K[X])) hbd
    let k := algFindK hbd hf hg hst₁ hs₁ (algBasicLemmaDelta_pos f g _ hbd)
      fun x hx ↦ algBasicLemmaDelta_spec f g hbd hx
    let r := s₁ * C δ * f * ∑ i ∈ Finset.range k, (1 - C δ * f * g) ^ i
    exact (s₁ - r * g, t₁ + r * f)
  · exact (s, t)

/-- Correctness of `algBasicLemma`: the returned pair `(σ, τ)` satisfies `σ ∈ posPlusSet S`,
`τ ∈ posPlusSet S`, and `1 = σ * f + τ * g`. -/
theorem algBasicLemma_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g : K[X]} {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet (G : Set K[X])))
    (hcop : IsCoprime f g) :
    let res := algBasicLemma f g G hbd hf hg hcop
    res.1 ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])) ∧
      res.2 ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])) ∧
      1 = res.1 * f + res.2 * g := by
  classical
  dsimp only [algBasicLemma]
  set s := hcop.choose
  set t := hcop.choose_spec.choose
  have hst : 1 = s * f + t * g := hcop.choose_spec.choose_spec.symm
  split_ifs with hne
  · set S := uniBasicClosedSet (G : Set K[X])
    set N := algBasicLemmaN hbd hf hg hst
    set s₁ := s + C (N : K) * g
    set t₁ := t - C (N : K) * f
    have hst₁ : 1 = s₁ * f + t₁ * g := by dsimp [s₁, t₁]; linear_combination hst
    have hs₁ : s₁ ∈ posPlusSet S := algBasicLemmaN_spec hbd hf hg hst
    set δ := algBasicLemmaDelta f g S hbd
    have hδ_pos : 0 < δ := algBasicLemmaDelta_pos f g S hbd
    have hδ : ∀ x ∈ S, δ * f.eval x * g.eval x < 1 :=
      fun x hx ↦ algBasicLemmaDelta_spec f g hbd hx
    set k := algFindK hbd hf hg hst₁ hs₁ hδ_pos hδ
    set ε := algFindEps f g s₁ t₁ S δ hbd hf hg hst₁
    have hε_spec := algFindEps_spec (δ := δ) hbd hf hg hst₁
    have hk_spec := algFindK_spec hbd hf hg hst₁ hs₁ hδ_pos hδ
    set r := s₁ * C δ * f * ∑ i ∈ Finset.range k, (1 - C δ * f * g) ^ i
    set σ := s₁ - r * g
    set τ := t₁ + r * f
    have hbez : 1 = σ * f + τ * g := by dsimp [σ, τ]; linear_combination hst₁
    have htele : r * g = s₁ * (1 - (1 - C δ * f * g) ^ k) := by
      have hgeom := one_sub_mul_geom_sum (1 - C δ * f * g) k
      have h1u : 1 - (1 - C δ * f * g) = C δ * f * g := by ring
      rw [h1u] at hgeom
      dsimp only [r]
      calc s₁ * C δ * f * (∑ i ∈ Finset.range k, (1 - C δ * f * g) ^ i) * g
          = s₁ * ((C δ * f * g) * ∑ i ∈ Finset.range k, (1 - C δ * f * g) ^ i) := by ring
        _ = s₁ * (1 - (1 - C δ * f * g) ^ k) := by rw [hgeom]
    have hσ_eq : σ = s₁ * (1 - C δ * f * g) ^ k := by
      dsimp only [σ]
      rw [htele]
      ring
    refine ⟨mem_posPlusSet_iff.mpr fun x hx ↦ ?_, mem_posPlusSet_iff.mpr fun x hx ↦ ?_, hbez⟩
    · rw [hσ_eq, eval_mul, eval_pow, eval_sub, eval_one, eval_mul, eval_mul, eval_C]
      exact mul_pos ((mem_posPlusSet_iff.mp hs₁) x hx) (pow_pos (sub_pos.mpr (hδ x hx)) k)
    · have hs₁_pos : 0 < s₁.eval x := (mem_posPlusSet_iff.mp hs₁) x hx
      have hfx_nn : 0 ≤ f.eval x := (mem_posSet_iff.mp hf) x hx
      have hgx_nn : 0 ≤ g.eval x := (mem_posSet_iff.mp hg) x hx
      rcases le_or_gt (g.eval x) ε with hle | hgt
      · have hε_pos : 0 < ε := hε_spec.1
        have h1_v : 0 < 1 - ε * δ * f.eval x := sub_pos.mpr (hε_spec.2.2.1 x hx hle)
        have hvu : 1 - ε * δ * f.eval x ≤ 1 - δ * f.eval x * g.eval x := by
          have h1 : δ * f.eval x * g.eval x ≤ δ * f.eval x * ε :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg hδ_pos.le hfx_nn)
          linarith
        have hsum_le : ∑ i ∈ Finset.range k, (1 - ε * δ * f.eval x) ^ i ≤
            ∑ i ∈ Finset.range k, (1 - δ * f.eval x * g.eval x) ^ i :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ h1_v.le hvu i
        have hcoef_nn : 0 ≤ s₁.eval x * δ * f.eval x ^ 2 :=
          mul_nonneg (mul_nonneg hs₁_pos.le hδ_pos.le) (sq_nonneg _)
        have hτ_ge : t₁.eval x + s₁.eval x * δ * f.eval x ^ 2 *
              ∑ i ∈ Finset.range k, (1 - ε * δ * f.eval x) ^ i ≤ τ.eval x := by
          have hτ_eval : τ.eval x = t₁.eval x + s₁.eval x * δ * f.eval x ^ 2 *
              ∑ i ∈ Finset.range k, (1 - δ * f.eval x * g.eval x) ^ i := by
            dsimp only [τ, r]
            rw [eval_add, eval_mul, eval_mul, eval_mul, eval_mul, eval_C, ← coe_evalRingHom,
              map_sum]
            simp only [coe_evalRingHom, eval_pow, eval_sub, eval_one, eval_mul, eval_C]
            ring
          rw [hτ_eval]
          linarith [mul_le_mul_of_nonneg_left hsum_le hcoef_nn]
        have hgeom_v := one_sub_mul_geom_sum (1 - ε * δ * f.eval x) k
        have hετ_ge : (C ε * t₁ + s₁ * f).eval x -
            (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x ≤ ε * τ.eval x := by
          have hετ_lt := mul_le_mul_of_nonneg_left hτ_ge hε_pos.le
          have hmul_eq : ε * (t₁.eval x + s₁.eval x * δ * f.eval x ^ 2 *
                ∑ i ∈ Finset.range k, (1 - ε * δ * f.eval x) ^ i) =
              ε * t₁.eval x + s₁.eval x * f.eval x *
                ((1 - (1 - ε * δ * f.eval x)) *
                  ∑ i ∈ Finset.range k, (1 - ε * δ * f.eval x) ^ i) := by ring
          rw [hmul_eq, hgeom_v] at hετ_lt
          have hrhs : (C ε * t₁ + s₁ * f).eval x -
              (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x =
              ε * t₁.eval x + s₁.eval x * f.eval x *
                (1 - (1 - ε * δ * f.eval x) ^ k) := by
            simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_C]
            ring
          linarith
        have hstrict := hk_spec.1 x hx hle
        exact pos_of_mul_pos_right (lt_of_lt_of_le (sub_pos.mpr hstrict) hετ_ge) hε_pos.le
      · have hgx_pos : 0 < g.eval x := hε_spec.1.trans hgt
        have hu_pos : 0 < 1 - δ * f.eval x * g.eval x := sub_pos.mpr (hδ x hx)
        have huv : 1 - δ * f.eval x * g.eval x ≤ 1 - ε * δ * f.eval x := by
          have h1 : ε * (δ * f.eval x) ≤ g.eval x * (δ * f.eval x) :=
            mul_le_mul_of_nonneg_right hgt.le (mul_nonneg hδ_pos.le hfx_nn)
          linarith
        have hpow_le : (1 - δ * f.eval x * g.eval x) ^ k ≤ (1 - ε * δ * f.eval x) ^ k :=
          pow_le_pow_left₀ hu_pos.le huv k
        have hsf_nn : 0 ≤ s₁.eval x * f.eval x := mul_nonneg hs₁_pos.le hfx_nn
        have hσf_lt : σ.eval x * f.eval x < 1 := by
          have hσf_eq : σ.eval x * f.eval x =
              s₁.eval x * f.eval x * (1 - δ * f.eval x * g.eval x) ^ k := by
            rw [hσ_eq]
            simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_C]
            ring
          have hL3 : (s₁ * f * (1 - C (ε * δ) * f) ^ k).eval x < 1 := hk_spec.2 x hx hgt.le
          simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_C] at hL3
          calc σ.eval x * f.eval x
              = s₁.eval x * f.eval x * (1 - δ * f.eval x * g.eval x) ^ k := hσf_eq
            _ ≤ s₁.eval x * f.eval x * (1 - ε * δ * f.eval x) ^ k :=
                mul_le_mul_of_nonneg_left hpow_le hsf_nn
            _ < 1 := hL3
        have hbez_x : 1 = σ.eval x * f.eval x + τ.eval x * g.eval x := by
          have h := congrArg (Polynomial.eval x) hbez
          simpa [eval_add, eval_mul] using h
        exact pos_of_mul_pos_left (by linarith) hgx_pos.le
  · refine ⟨mem_posPlusSet_iff.mpr fun x hx ↦ False.elim (hne ⟨x, hx⟩),
      mem_posPlusSet_iff.mpr fun x hx ↦ False.elim (hne ⟨x, hx⟩), hst⟩

end AlgBasicLemma

/-! ### Algorithm 9: Sum-of-Squares Variant (`algSOSBasicLemma`) -/

section AlgSOSBasicLemma

private lemma exists_isSumSq_add_mul_of_mem_quadraticModuleClosure_singleton {K : Type*}
    [CommRing K] {p h : K[X]}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure ({h} : Set K[X])) :
    ∃ p₀ p₁ : K[X], IsSumSq p₀ ∧ IsSumSq p₁ ∧ p = p₀ + p₁ * h := by
  rw [← Finset.coe_singleton h, mem_quadraticModuleClosure_finset_iff] at hp
  obtain ⟨p₀, σ, h0, hσ, rfl⟩ := hp
  exact ⟨p₀, σ h, h0, hσ h (Finset.mem_singleton_self h), by simp⟩

private noncomputable def algPutinarMulDecomp {K : Type*} [CommRing K] (p h : K[X])
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure ({h} : Set K[X])) : K[X] × K[X] := by
  classical
  exact if hss : IsSumSq p then (p, 0) else
    let hex := exists_isSumSq_add_mul_of_mem_quadraticModuleClosure_singleton hp
    (hex.choose, hex.choose_spec.choose)

private lemma algPutinarMulDecomp_spec {K : Type*} [CommRing K] {p h : K[X]}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure ({h} : Set K[X])) :
    let d := algPutinarMulDecomp p h hp
    IsSumSq d.1 ∧ IsSumSq d.2 ∧ p = d.1 + d.2 * h := by
  classical
  dsimp only [algPutinarMulDecomp]
  split_ifs with hss
  · exact ⟨hss, .zero, by simp⟩
  · exact (exists_isSumSq_add_mul_of_mem_quadraticModuleClosure_singleton
      hp).choose_spec.choose_spec

/-- Algorithmic implementation of the sum-of-squares Bézout theorem over an Archimedean ordered
real closed field `K`: given coprime `f, g` nonnegative on a bounded `uniBasicClosedSet {f * g}`,
returns sums of squares `(σ, τ)` such that `1 = σ * f + τ * g`. -/
noncomputable def algSOSBasicLemma {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] (f g : K[X])
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * g} : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet ({f * g} : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet ({f * g} : Set K[X])))
    (hcop : IsCoprime f g) : K[X] × K[X] :=
  let hbd' : ∃ B : K, ∀ x ∈ uniBasicClosedSet (({f * g} : Finset K[X]) : Set K[X]), |x| ≤ B :=
    Finset.coe_singleton (f * g) ▸ hbd
  let hf' : f ∈ posSet (uniBasicClosedSet (({f * g} : Finset K[X]) : Set K[X])) :=
    Finset.coe_singleton (f * g) ▸ hf
  let hg' : g ∈ posSet (uniBasicClosedSet (({f * g} : Finset K[X]) : Set K[X])) :=
    Finset.coe_singleton (f * g) ▸ hg
  let res₁ := algBasicLemma f g {f * g} hbd' hf' hg' hcop
  let hspec₁ := algBasicLemma_spec hbd' hf' hg' hcop
  let hqmσ : res₁.1 ∈ AddSubmonoid.quadraticModuleClosure ({f * g} : Set K[X]) := by
    rw [← Finset.coe_singleton (f * g)]
    exact mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd'
      (mem_posPlusSet_iff.mp hspec₁.1)
  let hqmτ : res₁.2 ∈ AddSubmonoid.quadraticModuleClosure ({f * g} : Set K[X]) := by
    rw [← Finset.coe_singleton (f * g)]
    exact mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd'
      (mem_posPlusSet_iff.mp hspec₁.2.1)
  let dσ := algPutinarMulDecomp res₁.1 (f * g) hqmσ
  let dτ := algPutinarMulDecomp res₁.2 (f * g) hqmτ
  (dσ.1 + dτ.2 * g ^ 2, dτ.1 + dσ.2 * f ^ 2)

/-- Correctness of `algSOSBasicLemma`: the returned polynomials `(σ, τ)` are both sums of
squares and satisfy `1 = σ * f + τ * g`. -/
theorem algSOSBasicLemma_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g : K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * g} : Set K[X]), |x| ≤ B)
    (hf : f ∈ posSet (uniBasicClosedSet ({f * g} : Set K[X])))
    (hg : g ∈ posSet (uniBasicClosedSet ({f * g} : Set K[X])))
    (hcop : IsCoprime f g) :
    let res := algSOSBasicLemma f g hbd hf hg hcop
    IsSumSq res.1 ∧ IsSumSq res.2 ∧ 1 = res.1 * f + res.2 * g := by
  dsimp only [algSOSBasicLemma]
  set hbd' : ∃ B : K, ∀ x ∈ uniBasicClosedSet (({f * g} : Finset K[X]) : Set K[X]), |x| ≤ B :=
    Finset.coe_singleton (f * g) ▸ hbd
  set hf' : f ∈ posSet (uniBasicClosedSet (({f * g} : Finset K[X]) : Set K[X])) :=
    Finset.coe_singleton (f * g) ▸ hf
  set hg' : g ∈ posSet (uniBasicClosedSet (({f * g} : Finset K[X]) : Set K[X])) :=
    Finset.coe_singleton (f * g) ▸ hg
  set res₁ := algBasicLemma f g {f * g} hbd' hf' hg' hcop
  have hspec₁ := algBasicLemma_spec hbd' hf' hg' hcop
  have hqmσ : res₁.1 ∈ AddSubmonoid.quadraticModuleClosure ({f * g} : Set K[X]) := by
    rw [← Finset.coe_singleton (f * g)]
    exact mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd'
      (mem_posPlusSet_iff.mp hspec₁.1)
  have hqmτ : res₁.2 ∈ AddSubmonoid.quadraticModuleClosure ({f * g} : Set K[X]) := by
    rw [← Finset.coe_singleton (f * g)]
    exact mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd'
      (mem_posPlusSet_iff.mp hspec₁.2.1)
  have hdσ := algPutinarMulDecomp_spec hqmσ
  have hdτ := algPutinarMulDecomp_spec hqmτ
  refine ⟨hdσ.1.add (hdτ.2.1.mul (IsSquare.sq g).isSumSq),
    hdτ.1.add (hdσ.2.1.mul (IsSquare.sq f).isSumSq), ?_⟩
  linear_combination hspec₁.2.2 + f * hdσ.2.2 + g * hdτ.2.2

end AlgSOSBasicLemma

end Papers.arxiv_2605_18980
