module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Seewoo Lee, Ken Ono, "Formalized
   $q$-series: The Rogers-Ramanujan Identities and Beyond", arXiv:2607.01544,
   https://arxiv.org/abs/2607.01544. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import Papers.arxiv_2607_01544.StrongNonarchimedean
public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Huber.PowerBounded

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Non-Archimedean and Strongly Non-Archimedean Rings

Formalizes the counterexamples of Sections 7.2.3 and 8 of Kenny Lau, Seewoo Lee, and Ken Ono,
*Formalized $q$-series: The Rogers--Ramanujan Identities and Beyond* (`arXiv:2607.01544`).

## Main declarations

- `strongNonarchimedeanRing_nat_padic_two`, `isPowerBounded_nat_padic_two_iff`,
  `not_isOpen_powerBoundedSubring_nat_padic_two`, `nilpotentStableSet`,
  `nilpotentStableSet_nat_padic_two_eq`, `not_isOpen_nilpotentStableSet_nat_padic_two`,
  `not_isHuberRing_nat_padic_two`: counterexample `ℕ → ℚ_[2]`, which is strongly non-archimedean
  yet not Huber, with non-open power-bounded subring and nilpotent-stable set $R_0$.
- `frechetWeight`, `frechet`, `FrechetSpace`, `frechetBall`, `frechetBasis`: the complete
  Hausdorff non-archimedean Fréchet ring $A_p$.
- `frechetA`, `isTopologicallyNilpotent_p`, `not_tendsto_a_pow_mul_p_pow_choose_two_zero`,
  `not_strongNonarchimedean`: $A_p$ is complete and non-archimedean but not strongly
  non-archimedean (`thm:not-strong`).
- `not_tendsto_qPochhammer`, `not_multipliable_qPochhammer_conditional`,
  `not_multipliable_qPochhammer`: $(a_p; p)_m$ does not converge in $A_p$, so $(a_p; p)_\infty$
  exists neither conditionally nor unconditionally (`thm:no-poch-inf`).

## Source correspondence

All references are to `main.tex` (`arXiv:2607.01544`):

- §3.3 (L740–742) & §8.1 (`\label{sec:strong-not-open}`, L2049–2054):
  `strongNonarchimedeanRing_nat_padic_two`, `isPowerBounded_nat_padic_two_iff`,
  `not_isOpen_powerBoundedSubring_nat_padic_two`, `not_isHuberRing_nat_padic_two`.
- §7.2.3 (L1991–1998): `nilpotentStableSet`, `nilpotentStableSet_nat_padic_two_eq`,
  `not_isOpen_nilpotentStableSet_nat_padic_two`.
- §8.2 (L2055–2143): carrier $A_p$, non-archimedean ring Lemma, and completeness (L2057–2083:
  `frechetWeight`, `frechet`, `FrechetSpace`, `frechetBall`, `frechetBasis`,
  `instUniformSpaceFrechetSpace`, `instIsUniformAddGroupFrechetSpace`,
  `instIsTopologicalRingFrechetSpace`, `instNonarchimedeanRingFrechetSpace`,
  `instT2SpaceFrechetSpace`, `instCompleteSpaceFrechetSpace`); elements $a_p, p$ (L2085–2092:
  `frechetA`, `isTopologicallyNilpotent_p`); `thm:not-strong` (L2094–2118:
  `not_tendsto_a_pow_mul_p_pow_choose_two_zero`, `not_strongNonarchimedean`); `thm:no-poch-inf`
  (L2121–2143: `not_tendsto_qPochhammer`, `not_multipliable_qPochhammer_conditional`,
  `not_multipliable_qPochhammer`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise Uniformity

namespace Papers.arxiv_2607_01544

/-! ### Part A: Finding an Open Subring — `(ℚ_[2])^ℕ` (§7.2.3, §8.1) -/

section PadicProductCounterexample

/-- Helper: the `2`-adic norm of `(2 : ℚ_[2])` is `2⁻¹`. -/
private lemma norm_two_padic_two : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using Padic.norm_p (p := 2)

/-- Helper: the `2`-adic norm of `(2 : ℚ_[2]) ^ m` is `(2⁻¹) ^ m`. -/
private lemma norm_two_pow_padic_two (m : ℕ) : ‖(2 : ℚ_[2]) ^ m‖ = ((2 : ℝ)⁻¹) ^ m := by
  rw [norm_pow, norm_two_padic_two]

/-- The countable product `ℕ → ℚ_[2]` is a strongly non-archimedean ring. -/
theorem strongNonarchimedeanRing_nat_padic_two : StrongNonarchimedeanRing (ℕ → ℚ_[2]) :=
  inferInstance

/-- An element `f : ℕ → ℚ_[2]` is power-bounded if and only if `‖f n‖ ≤ 1` for every `n : ℕ`
(i.e. `f` lies in `(ℤ_[2])^ℕ`). -/
theorem isPowerBounded_nat_padic_two_iff (f : ℕ → ℚ_[2]) :
    TauCeti.Huber.IsPowerBounded f ↔ ∀ n : ℕ, ‖f n‖ ≤ 1 := by
  constructor
  · intro hf n
    by_contra hgt
    push Not at hgt
    have hU : {g : ℕ → ℚ_[2] | ‖g n‖ < 1} ∈ 𝓝 (0 : ℕ → ℚ_[2]) := by
      have hpre := ((continuous_apply n).continuousAt (x := (0 : ℕ → ℚ_[2]))).preimage_mem_nhds
        (Metric.ball_mem_nhds (0 : ℚ_[2]) zero_lt_one)
      have heq : (fun g : ℕ → ℚ_[2] ↦ g n) ⁻¹' Metric.ball (0 : ℚ_[2]) 1 =
          {g : ℕ → ℚ_[2] | ‖g n‖ < 1} := by ext g; simp
      exact heq ▸ hpre
    obtain ⟨V, hV, hVU⟩ :=
      TauCeti.Huber.isBounded_iff.mp (TauCeti.Huber.isPowerBounded_iff.mp hf) _ hU
    rw [nhds_pi] at hV
    obtain ⟨I, _, W, hW, hWV⟩ := Filter.mem_pi.mp hV
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp (hW n)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ((2 : ℝ)⁻¹) ^ m < ε := exists_pow_lt_of_lt_one hε (by norm_num)
    let v : ℕ → ℚ_[2] := fun i ↦ if i = n then (2 : ℚ_[2]) ^ m else 0
    have hv : v ∈ V := hWV fun i _ ↦ by
      by_cases hi : i = n
      · subst hi
        refine hεW ?_
        rw [Pi.zero_apply, mem_ball_zero_iff]
        simpa only [v, ↓reduceIte, norm_two_pow_padic_two] using hm
      · simp only [v, ite_eq_right hi]
        exact mem_of_mem_nhds (hW i)
    have hvn_pos : 0 < ‖v n‖ := by simp only [v, ↓reduceIte, norm_two_pow_padic_two]; positivity
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖v n‖⁻¹ < ‖f n‖ ^ k :=
      ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually
        (Filter.eventually_gt_atTop ‖v n‖⁻¹)).exists
    have hlt : ‖v n‖ * ‖f n‖ ^ k < 1 := by
      simpa only [Set.mem_ofPred_eq, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow] using
        hVU (Set.mul_mem_mul hv ⟨k, rfl⟩)
    have hgt1 : 1 < ‖v n‖ * ‖f n‖ ^ k := by
      simpa only [mul_inv_cancel₀ hvn_pos.ne'] using mul_lt_mul_of_pos_left hk hvn_pos
    linarith
  · intro hf
    rw [TauCeti.Huber.isPowerBounded_iff, TauCeti.Huber.isBounded_iff]
    intro U hU
    rw [nhds_pi] at hU
    obtain ⟨I, hI, W, hW, hWU⟩ := Filter.mem_pi.mp hU
    choose ε hε hεW using fun i ↦ Metric.mem_nhds_iff.mp (hW i)
    refine ⟨Set.pi I fun i ↦ Metric.ball (0 : ℚ_[2]) (ε i), ?_, ?_⟩
    · rw [nhds_pi]
      exact Filter.mem_pi.mpr ⟨I, hI, fun i ↦ Metric.ball 0 (ε i),
        fun i ↦ Metric.ball_mem_nhds 0 (hε i), Set.Subset.rfl⟩
    · rintro _ ⟨v, hv, _, ⟨k, rfl⟩, rfl⟩
      refine hWU fun i hi ↦ hεW i ?_
      have hvi : ‖v i‖ < ε i := mem_ball_zero_iff.mp (hv i hi)
      rw [Pi.zero_apply, mem_ball_zero_iff]
      change ‖v i * f i ^ k‖ < ε i
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hf i))).trans_lt
        hvi

/-- The power-bounded subring `(ℤ_[2])^ℕ` of `ℕ → ℚ_[2]` is not open. -/
theorem not_isOpen_powerBoundedSubring_nat_padic_two :
    ¬ IsOpen (TauCeti.Huber.powerBoundedSubring (ℕ → ℚ_[2]) : Set (ℕ → ℚ_[2])) := by
  intro hopen
  have hmem := hopen.mem_nhds (zero_mem (TauCeti.Huber.powerBoundedSubring (ℕ → ℚ_[2])))
  rw [nhds_pi] at hmem
  obtain ⟨I, hI, W, hW, hWU⟩ := Filter.mem_pi.mp hmem
  obtain ⟨m, -, hmI⟩ := (Set.infinite_univ.sdiff hI).nonempty
  let g : ℕ → ℚ_[2] := fun i ↦ if i = m then (2 : ℚ_[2])⁻¹ else 0
  have hg : g ∈ (TauCeti.Huber.powerBoundedSubring (ℕ → ℚ_[2]) : Set (ℕ → ℚ_[2])) :=
    hWU fun i hi ↦ by
      have him : i ≠ m := fun h ↦ hmI (h ▸ hi)
      simp only [g, ite_eq_right him]
      exact mem_of_mem_nhds (hW i)
  have hle : ‖g m‖ ≤ 1 :=
    (isPowerBounded_nat_padic_two_iff g).mp (TauCeti.Huber.mem_powerBoundedSubring.mp hg) m
  have hgm : ‖g m‖ = 2 := by simp [g, norm_inv, norm_two_padic_two]
  linarith

/-- The set $R_0$ of nilpotent-stable elements of a topological monoid with zero: elements whose
left multiplication preserves topological nilpotence (Section 7.2.3). -/
def nilpotentStableSet (R : Type*) [MonoidWithZero R] [TopologicalSpace R] : Set R :=
  {t : R | ∀ x : R, IsTopologicallyNilpotent x → IsTopologicallyNilpotent (t * x)}

/-- Membership characterization for `nilpotentStableSet`. -/
@[simp]
theorem mem_nilpotentStableSet {R : Type*} [MonoidWithZero R] [TopologicalSpace R] {t : R} :
    t ∈ nilpotentStableSet R ↔
      ∀ x : R, IsTopologicallyNilpotent x → IsTopologicallyNilpotent (t * x) :=
  Iff.rfl

/-- In `ℕ → ℚ_[2]`, the nilpotent-stable set $R_0$ coincides with the power-bounded subring. -/
theorem nilpotentStableSet_nat_padic_two_eq :
    nilpotentStableSet (ℕ → ℚ_[2]) =
      (TauCeti.Huber.powerBoundedSubring (ℕ → ℚ_[2]) : Set (ℕ → ℚ_[2])) := by
  ext t
  rw [mem_nilpotentStableSet, SetLike.mem_coe, TauCeti.Huber.mem_powerBoundedSubring]
  constructor
  · intro ht
    rw [isPowerBounded_nat_padic_two_iff]
    intro n
    by_contra hgt
    push Not at hgt
    have hne : t n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hgt; linarith
    obtain ⟨k, hk⟩ := Padic.padicNormE.image hne
    have hnorm_eq : ‖t n‖ = (2 : ℝ) ^ (-k) := by push_cast at hk; exact hk
    have hpos_exp : (0 : ℤ) < -k := by
      by_contra hle
      push Not at hle
      linarith [zpow_le_one_of_nonpos₀ (a := (2 : ℝ)) (by norm_num) hle]
    have hge2 : (2 : ℝ) ≤ ‖t n‖ :=
      hnorm_eq ▸ (zpow_one (2 : ℝ)).symm.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    let x : ℕ → ℚ_[2] := fun i ↦ if i = n then (2 : ℚ_[2]) else 0
    have hx : IsTopologicallyNilpotent x := by
      rw [IsTopologicallyNilpotent, tendsto_pi_nhds]
      intro i
      by_cases hi : i = n
      · subst hi
        rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
        have heq : (fun j : ℕ ↦ ‖(x ^ j) i‖) = fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j := by
          ext j; simp only [Pi.pow_apply, x, ↓reduceIte, norm_two_pow_padic_two]
        rw [heq]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with j hj
        simp only [Pi.zero_apply, Pi.pow_apply, x, ite_eq_right hi, zero_pow (by omega : j ≠ 0)]
    have hnorm0 : Filter.Tendsto (fun j : ℕ ↦ ‖((t * x) ^ j) n‖) Filter.atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp ((tendsto_pi_nhds.mp (ht x hx)) n)
    obtain ⟨j, hj⟩ := (hnorm0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists
    have hj_lt : ‖((t * x) ^ j) n‖ < 1 :=
      (le_abs_self _).trans_lt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hj)
    have h1le : 1 ≤ ‖t n * (2 : ℚ_[2])‖ := by rw [norm_mul, norm_two_padic_two]; linarith
    have hj_ge : 1 ≤ ‖((t * x) ^ j) n‖ := by
      simp only [Pi.pow_apply, Pi.mul_apply, x, ↓reduceIte, norm_pow]; exact one_le_pow₀ h1le
    linarith
  · intro ht x hx
    exact ht.isTopologicallyNilpotent_mul hx

/-- The nilpotent-stable set $R_0$ of `ℕ → ℚ_[2]` is not open (Section 7.2.3). -/
theorem not_isOpen_nilpotentStableSet_nat_padic_two :
    ¬ IsOpen (nilpotentStableSet (ℕ → ℚ_[2])) := by
  rw [nilpotentStableSet_nat_padic_two_eq]
  exact not_isOpen_powerBoundedSubring_nat_padic_two

/-- The strongly non-archimedean ring `ℕ → ℚ_[2]` is not a Huber ring (Section 3.3, Section 8.1). -/
theorem not_isHuberRing_nat_padic_two : ¬ TauCeti.Huber.IsHuberRing (ℕ → ℚ_[2]) := fun h ↦
  not_isOpen_powerBoundedSubring_nat_padic_two
    (@TauCeti.Huber.isOpen_powerBoundedSubring (ℕ → ℚ_[2]) _ _ _ h)

end PadicProductCounterexample

/-! ### Part B: Complete Non-Archimedean Ring That Is Not Strongly Non-Archimedean (§8.2) -/

section FrechetWeights

/-- The Fréchet weight $p^{-n^3 / N}$ for `p : ℕ`, `N : ℕ+`, and coordinate `n : ℕ`. -/
noncomputable def frechetWeight (p : ℕ) (N : ℕ+) (n : ℕ) : ℝ :=
  (p : ℝ) ^ (-(n ^ 3 : ℝ) / (N : ℝ))

variable (p : ℕ) [Fact p.Prime]

/-- Helper: for a prime `p`, `(1 : ℝ) < p`. -/
private lemma one_lt_prime_cast : (1 : ℝ) < (p : ℝ) :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

/-- Helper: for a prime `p`, `(0 : ℝ) < p`. -/
private lemma prime_cast_pos : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans (one_lt_prime_cast p)

/-- The Fréchet weight `frechetWeight p N n` is strictly positive for prime `p`. -/
theorem frechetWeight_pos (N : ℕ+) (n : ℕ) : 0 < frechetWeight p N n :=
  Real.rpow_pos_of_pos (prime_cast_pos p) _

/-- The Fréchet weight `frechetWeight p N n` is at most `1` for prime `p`. -/
theorem frechetWeight_le_one (N : ℕ+) (n : ℕ) : frechetWeight p N n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_lt_prime_cast p).le
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_pos.mpr N.pos).le)

/-- `frechetWeight p N n` is monotone in `N : ℕ+`. -/
theorem frechetWeight_mono {N₁ N₂ : ℕ+} (h : N₁ ≤ N₂) (n : ℕ) :
    frechetWeight p N₁ n ≤ frechetWeight p N₂ n := by
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_prime_cast p).le ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr N₁.pos) (Nat.cast_le.mpr h)

/-- Multiplicative splitting `p^(-n^3 / N) = p^(-n^3 / (2N)) * p^(-n^3 / (2N))` (Section 8.2). -/
theorem frechetWeight_eq_mul_two_mul (N : ℕ+) (n : ℕ) :
    frechetWeight p N n = frechetWeight p (2 * N) n * frechetWeight p (2 * N) n := by
  unfold frechetWeight
  rw [← Real.rpow_add (prime_cast_pos p)]
  congr 1
  have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr N.pos).ne'
  push_cast; field_simp [hN]; ring

/-- The weighted coordinate seminorm $p^{-n^3 / N} \|x_n\|_p$ on `ℕ → ℚ_[p]`. -/
noncomputable def frechet (N : ℕ+) (x : ℕ → ℚ_[p]) (n : ℕ) : ℝ :=
  frechetWeight p N n * ‖x n‖

/-- `frechet p N x n` is nonnegative. -/
theorem frechet_nonneg (N : ℕ+) (x : ℕ → ℚ_[p]) (n : ℕ) : 0 ≤ frechet p N x n :=
  mul_nonneg (frechetWeight_pos p N n).le (norm_nonneg _)

/-- `frechet p N 0 n = 0`. -/
@[simp] theorem frechet_zero (N : ℕ+) (n : ℕ) : frechet p N 0 n = 0 := by simp [frechet]

/-- `frechet p N (-x) n = frechet p N x n`. -/
@[simp] theorem frechet_neg (N : ℕ+) (x : ℕ → ℚ_[p]) (n : ℕ) :
    frechet p N (-x) n = frechet p N x n := by simp [frechet]

/-- Ultrametric inequality for `frechet p N`. -/
theorem frechet_add_le (N : ℕ+) (x y : ℕ → ℚ_[p]) (n : ℕ) :
    frechet p N (x + y) n ≤ max (frechet p N x n) (frechet p N y n) := by
  unfold frechet
  rw [← mul_max_of_nonneg _ _ (frechetWeight_pos p N n).le]
  exact mul_le_mul_of_nonneg_left (Padic.nonarchimedean (x n) (y n)) (frechetWeight_pos p N n).le

/-- Multiplicative identity `frechet p N (x * y) n = frechet p (2*N) x n * frechet p (2*N) y n`. -/
theorem frechet_mul (N : ℕ+) (x y : ℕ → ℚ_[p]) (n : ℕ) :
    frechet p N (x * y) n = frechet p (2 * N) x n * frechet p (2 * N) y n := by
  unfold frechet; rw [Pi.mul_apply, norm_mul, frechetWeight_eq_mul_two_mul p N n]; ring

/-- `frechet p N x n` is monotone in `N : ℕ+`. -/
theorem frechet_mono {N₁ N₂ : ℕ+} (h : N₁ ≤ N₂) (x : ℕ → ℚ_[p]) (n : ℕ) :
    frechet p N₁ x n ≤ frechet p N₂ x n :=
  mul_le_mul_of_nonneg_right (frechetWeight_mono p h n) (norm_nonneg _)

end FrechetWeights

section FrechetSpaceRing

/-- The non-archimedean Fréchet ring $A_p$ of Section 8.2 of `arXiv:2607.01544`, consisting of
sequences `x : ℕ → ℚ_[p]` such that `n ↦ p ^ (-n^3 / N) * ‖x n‖` is bounded for every `N : ℕ+`. -/
@[ext]
structure FrechetSpace (p : ℕ) [Fact p.Prime] where
  /-- The underlying sequence in `ℕ → ℚ_[p]`. -/
  val : ℕ → ℚ_[p]
  /-- Boundedness of the weighted norms for every `N : ℕ+`. -/
  bounded : ∀ N : ℕ+, ∃ M : ℝ, ∀ n : ℕ, frechet p N val n ≤ M

namespace FrechetSpace

variable {p : ℕ} [Fact p.Prime]

/-- Zero element of `FrechetSpace p`. -/
noncomputable instance instZero : Zero (FrechetSpace p) :=
  ⟨⟨0, fun N ↦ ⟨0, fun n ↦ by simp [frechet_zero]⟩⟩⟩

/-- Pointwise addition on `FrechetSpace p`. -/
noncomputable instance instAdd : Add (FrechetSpace p) :=
  ⟨fun x y ↦ ⟨x.val + y.val, fun N ↦ by
    obtain ⟨Mx, hMx⟩ := x.bounded N
    obtain ⟨My, hMy⟩ := y.bounded N
    exact ⟨max Mx My, fun n ↦
      (frechet_add_le p N x.val y.val n).trans (max_le_max (hMx n) (hMy n))⟩⟩⟩

/-- Pointwise negation on `FrechetSpace p`. -/
noncomputable instance instNeg : Neg (FrechetSpace p) :=
  ⟨fun x ↦ ⟨-x.val, fun N ↦ by
    obtain ⟨Mx, hMx⟩ := x.bounded N
    exact ⟨Mx, fun n ↦ by simpa [frechet_neg] using hMx n⟩⟩⟩

/-- Commutative ring structure on `FrechetSpace p` via pointwise operations in `ℕ → ℚ_[p]`. -/
noncomputable instance instCommRing : CommRing (FrechetSpace p) where
  one := ⟨1, fun N ↦ ⟨1, fun n ↦ by simpa [frechet] using frechetWeight_le_one p N n⟩⟩
  sub x y := ⟨x.val - y.val, fun N ↦ by
    obtain ⟨Mx, hMx⟩ := x.bounded N
    obtain ⟨My, hMy⟩ := y.bounded N
    refine ⟨max Mx My, fun n ↦ ?_⟩
    rw [sub_eq_add_neg]
    exact (frechet_add_le p N x.val (-y.val) n).trans
      (max_le_max (hMx n) (by simpa [frechet_neg] using hMy n))⟩
  mul x y := ⟨x.val * y.val, fun N ↦ by
    obtain ⟨Mx, hMx⟩ := x.bounded (2 * N)
    obtain ⟨My, hMy⟩ := y.bounded (2 * N)
    have hMx0 : 0 ≤ Mx := (frechet_nonneg p (2 * N) x.val 0).trans (hMx 0)
    exact ⟨Mx * My, fun n ↦ frechet_mul p N x.val y.val n ▸
      mul_le_mul (hMx n) (hMy n) (frechet_nonneg p (2 * N) y.val n) hMx0⟩⟩
  add_assoc a b c := by ext n; exact add_assoc (a.val n) (b.val n) (c.val n)
  zero_add a := by ext n; exact zero_add (a.val n)
  add_zero a := by ext n; exact add_zero (a.val n)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext n; exact sub_eq_add_neg (a.val n) (b.val n)
  neg_add_cancel a := by ext n; exact neg_add_cancel (a.val n)
  add_comm a b := by ext n; exact add_comm (a.val n) (b.val n)
  mul_assoc a b c := by ext n; exact mul_assoc (a.val n) (b.val n) (c.val n)
  one_mul a := by ext n; exact one_mul (a.val n)
  mul_one a := by ext n; exact mul_one (a.val n)
  left_distrib a b c := by ext n; exact left_distrib (a.val n) (b.val n) (c.val n)
  right_distrib a b c := by ext n; exact right_distrib (a.val n) (b.val n) (c.val n)
  zero_mul a := by ext n; exact zero_mul (a.val n)
  mul_zero a := by ext n; exact mul_zero (a.val n)
  mul_comm a b := by ext n; exact mul_comm (a.val n) (b.val n)

section RingHoms
variable (p)

/-- The canonical inclusion ring homomorphism `FrechetSpace p →+* (ℕ → ℚ_[p])`. -/
noncomputable def valRingHom : FrechetSpace p →+* (ℕ → ℚ_[p]) where
  toFun := FrechetSpace.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation at coordinate `n : ℕ` as a ring homomorphism `FrechetSpace p →+* ℚ_[p]`. -/
noncomputable def evalRingHom (n : ℕ) : FrechetSpace p →+* ℚ_[p] :=
  (Pi.evalRingHom (fun _ : ℕ ↦ ℚ_[p]) n).comp (valRingHom p)

end RingHoms

/-- Zero evaluates to `0` at every coordinate. -/
@[simp] theorem val_zero (n : ℕ) : (0 : FrechetSpace p).val n = 0 := rfl
/-- One evaluates to `1` at every coordinate. -/
@[simp] theorem val_one (n : ℕ) : (1 : FrechetSpace p).val n = 1 := rfl
/-- Addition acts coordinatewise. -/
@[simp] theorem val_add (x y : FrechetSpace p) (n : ℕ) : (x + y).val n = x.val n + y.val n := rfl
/-- Negation acts coordinatewise. -/
@[simp] theorem val_neg (x : FrechetSpace p) (n : ℕ) : (-x).val n = -x.val n := rfl
/-- Subtraction acts coordinatewise. -/
@[simp] theorem val_sub (x y : FrechetSpace p) (n : ℕ) : (x - y).val n = x.val n - y.val n := rfl
/-- Multiplication acts coordinatewise. -/
@[simp] theorem val_mul (x y : FrechetSpace p) (n : ℕ) : (x * y).val n = x.val n * y.val n := rfl
/-- Powers act coordinatewise. -/
@[simp] theorem val_pow (x : FrechetSpace p) (k n : ℕ) : (x ^ k).val n = x.val n ^ k :=
  map_pow (evalRingHom p n) x k
/-- Natural-number casts act coordinatewise. -/
@[simp] theorem val_natCast (m n : ℕ) : ((m : FrechetSpace p)).val n = (m : ℚ_[p]) :=
  map_natCast (evalRingHom p n) m

end FrechetSpace

end FrechetSpaceRing

section FrechetTopology

/-- The basic additive subgroup `{x : FrechetSpace p | ∀ n, frechet p N x.val n ≤ ε.1}`
generating the non-archimedean Fréchet topology on `FrechetSpace p`. -/
noncomputable def frechetBall (p : ℕ) [Fact p.Prime] (N : ℕ+) (ε : {r : ℝ // 0 < r}) :
    AddSubgroup (FrechetSpace p) where
  carrier := {x : FrechetSpace p | ∀ n : ℕ, frechet p N x.val n ≤ ε.1}
  add_mem' hx hy n := (frechet_add_le p N _ _ n).trans (max_le (hx n) (hy n))
  zero_mem' n := by change frechet p N 0 n ≤ ε.1; rw [frechet_zero]; exact ε.2.le
  neg_mem' hx n := by change frechet p N (-_ : ℕ → ℚ_[p]) n ≤ ε.1; rw [frechet_neg]; exact hx n

/-- Membership characterization for `frechetBall`. -/
@[simp]
theorem mem_frechetBall {p : ℕ} [Fact p.Prime] {N : ℕ+} {ε : {r : ℝ // 0 < r}}
    {x : FrechetSpace p} :
    x ∈ frechetBall p N ε ↔ ∀ n : ℕ, frechet p N x.val n ≤ ε.1 :=
  Iff.rfl

/-- Lemma (Section 8.2, lines 2069–2083): the balls `frechetBall p N ε` form a
`RingSubgroupsBasis` on `FrechetSpace p`. -/
theorem frechetBasis (p : ℕ) [Fact p.Prime] :
    RingSubgroupsBasis (fun k : ℕ+ × {r : ℝ // 0 < r} ↦ frechetBall p k.1 k.2) := by
  refine RingSubgroupsBasis.of_comm _ ?_ ?_ ?_
  · rintro ⟨N₁, ε₁⟩ ⟨N₂, ε₂⟩
    refine ⟨(max N₁ N₂, ⟨min ε₁.1 ε₂.1, lt_min ε₁.2 ε₂.2⟩), le_inf ?_ ?_⟩
    · exact fun x hx n ↦ (frechet_mono p (le_max_left N₁ N₂) x.val n).trans
        ((hx n).trans (min_le_left ε₁.1 ε₂.1))
    · exact fun x hx n ↦ (frechet_mono p (le_max_right N₁ N₂) x.val n).trans
        ((hx n).trans (min_le_right ε₁.1 ε₂.1))
  · rintro ⟨N, ε⟩
    let δ : {r : ℝ // 0 < r} := ⟨min ε.1 1, lt_min ε.2 zero_lt_one⟩
    refine ⟨(2 * N, δ), ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩ n
    change frechet p N (x.val * y.val) n ≤ ε.1
    rw [frechet_mul p N x.val y.val n]
    have hmul : frechet p (2 * N) x.val n * frechet p (2 * N) y.val n ≤ δ.1 * δ.1 :=
      mul_le_mul (hx n) (hy n) (frechet_nonneg p (2 * N) y.val n) δ.2.le
    exact hmul.trans ((mul_le_of_le_one_right δ.2.le (min_le_right ε.1 1)).trans
      (min_le_left ε.1 1))
  · rintro x ⟨N, ε⟩
    obtain ⟨M, hM⟩ := x.bounded (2 * N)
    have hM0 : 0 ≤ M := (frechet_nonneg p (2 * N) x.val 0).trans (hM 0)
    have hM1 : 0 < M + 1 := by linarith
    refine ⟨(2 * N, ⟨ε.1 / (M + 1), div_pos ε.2 hM1⟩), fun y hy n ↦ ?_⟩
    change frechet p N (x.val * y.val) n ≤ ε.1
    rw [frechet_mul p N x.val y.val n]
    calc
      frechet p (2 * N) x.val n * frechet p (2 * N) y.val n ≤ M * (ε.1 / (M + 1)) :=
        mul_le_mul (hM n) (hy n) (frechet_nonneg p (2 * N) y.val n) hM0
      _ ≤ (M + 1) * (ε.1 / (M + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos ε.2 hM1).le
      _ = ε.1 := mul_div_cancel₀ ε.1 hM1.ne'

/-- The uniform structure on `FrechetSpace p` induced by the additive group topology of
`frechetBasis`. -/
noncomputable instance instUniformSpaceFrechetSpace {p : ℕ} [Fact p.Prime] :
    UniformSpace (FrechetSpace p) :=
  have : Nonempty (ℕ+ × {r : ℝ // 0 < r}) := ⟨(1, ⟨1, zero_lt_one⟩)⟩
  @IsTopologicalAddGroup.rightUniformSpace (FrechetSpace p) _ (frechetBasis p).topology
    (frechetBasis p).toRingFilterBasis.toAddGroupFilterBasis.isTopologicalAddGroup

/-- `FrechetSpace p` is a uniform additive group. -/
instance instIsUniformAddGroupFrechetSpace {p : ℕ} [Fact p.Prime] :
    IsUniformAddGroup (FrechetSpace p) :=
  have : Nonempty (ℕ+ × {r : ℝ // 0 < r}) := ⟨(1, ⟨1, zero_lt_one⟩)⟩
  @isUniformAddGroup_of_addCommGroup (FrechetSpace p) _ (frechetBasis p).topology
    (frechetBasis p).toRingFilterBasis.toAddGroupFilterBasis.isTopologicalAddGroup

/-- `FrechetSpace p` is a topological ring. -/
instance instIsTopologicalRingFrechetSpace {p : ℕ} [Fact p.Prime] :
    IsTopologicalRing (FrechetSpace p) :=
  have : Nonempty (ℕ+ × {r : ℝ // 0 < r}) := ⟨(1, ⟨1, zero_lt_one⟩)⟩
  (frechetBasis p).toRingFilterBasis.isTopologicalRing

/-- Lemma (Section 8.2, lines 2069–2083): `FrechetSpace p` is a non-archimedean ring. -/
instance instNonarchimedeanRingFrechetSpace {p : ℕ} [Fact p.Prime] :
    NonarchimedeanRing (FrechetSpace p) :=
  have : Nonempty (ℕ+ × {r : ℝ // 0 < r}) := ⟨(1, ⟨1, zero_lt_one⟩)⟩
  (frechetBasis p).nonarchimedean

/-- The balls `frechetBall p N ε` form a neighborhood basis of `0` in `FrechetSpace p`. -/
theorem hasBasis_nhds_zero_frechetSpace (p : ℕ) [Fact p.Prime] :
    (𝓝 (0 : FrechetSpace p)).HasBasis (fun _ : ℕ+ × {r : ℝ // 0 < r} ↦ True)
      (fun k ↦ (frechetBall p k.1 k.2 : Set (FrechetSpace p))) :=
  have : Nonempty (ℕ+ × {r : ℝ // 0 < r}) := ⟨(1, ⟨1, zero_lt_one⟩)⟩
  (frechetBasis p).hasBasis_nhds_zero

/-- The translated balls `{y | y - x ∈ frechetBall p N ε}` form a neighborhood basis of `x` in
`FrechetSpace p`. -/
theorem hasBasis_nhds_frechetSpace (p : ℕ) [Fact p.Prime] (x : FrechetSpace p) :
    (𝓝 x).HasBasis (fun _ : ℕ+ × {r : ℝ // 0 < r} ↦ True)
      (fun k ↦ {y : FrechetSpace p | y - x ∈ frechetBall p k.1 k.2}) :=
  have : Nonempty (ℕ+ × {r : ℝ // 0 < r}) := ⟨(1, ⟨1, zero_lt_one⟩)⟩
  (frechetBasis p).hasBasis_nhds x

/-- `FrechetSpace p` is Hausdorff (`T2Space`). -/
instance instT2SpaceFrechetSpace {p : ℕ} [Fact p.Prime] : T2Space (FrechetSpace p) := by
  have : Nonempty (ℕ+ × {r : ℝ // 0 < r}) := ⟨(1, ⟨1, zero_lt_one⟩)⟩
  refine ((frechetBasis p).toRingFilterBasis.toAddGroupFilterBasis.t2Space_iff_sInter_subset
    rfl).mpr fun x hx ↦ ?_
  rw [Set.mem_singleton_iff]
  ext n
  have hnonpos : frechet p 1 x.val n ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
    simpa only [zero_add] using hx (frechetBall p 1 ⟨ε, hε⟩) ⟨(1, ⟨ε, hε⟩), rfl⟩ n
  have hzero : frechetWeight p 1 n * ‖x.val n‖ = 0 :=
    le_antisymm hnonpos (frechet_nonneg p 1 x.val n)
  exact norm_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (frechetWeight_pos p 1 n).ne')

/-- `FrechetSpace p` is complete (Section 8.2, line 2057). -/
instance instCompleteSpaceFrechetSpace {p : ℕ} [Fact p.Prime] :
    CompleteSpace (FrechetSpace p) := by
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  have : ℱ.NeBot := hℱ.1
  have hbasis_unif :
      (𝓤 (FrechetSpace p)).HasBasis (fun _ : ℕ+ × {r : ℝ // 0 < r} ↦ True)
        (fun k ↦ {q : FrechetSpace p × FrechetSpace p | q.2 - q.1 ∈ frechetBall p k.1 k.2}) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact (hasBasis_nhds_zero_frechetSpace p).comap
      (fun q : FrechetSpace p × FrechetSpace p ↦ q.2 - q.1)
  have hcauchy_ball : ∀ (N : ℕ+) (ε : {r : ℝ // 0 < r}),
      ∃ S ∈ ℱ, ∀ x ∈ S, ∀ y ∈ S, ∀ n : ℕ, frechet p N (y - x).val n ≤ ε.1 := fun N ε ↦ by
    obtain ⟨S₁, hS₁, S₂, hS₂, hsub⟩ :=
      Filter.mem_prod_iff.mp (hℱ.2 (hbasis_unif.mem_of_mem (i := (N, ε)) trivial))
    exact ⟨S₁ ∩ S₂, Filter.inter_mem hS₁ hS₂, fun x hx y hy n ↦
      hsub (Set.mk_mem_prod hx.1 hy.2) n⟩
  have hcoord_cauchy : ∀ n : ℕ, Cauchy (Filter.map (fun x : FrechetSpace p ↦ x.val n) ℱ) := by
    intro n
    refine ⟨hℱ.1.map _, ?_⟩
    rw [Filter.prod_map_map_eq]
    intro U hU
    obtain ⟨δ, hδ, hδU⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
    let ε : {r : ℝ // 0 < r} :=
      ⟨frechetWeight p 1 n * (δ / 2), mul_pos (frechetWeight_pos p 1 n) (half_pos hδ)⟩
    obtain ⟨S, hS, hSbound⟩ := hcauchy_ball 1 ε
    refine Filter.mem_map.mpr (Filter.mem_of_superset (Filter.prod_mem_prod hS hS) ?_)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine hδU ?_
    change dist (x.val n) (y.val n) < δ
    rw [dist_comm, dist_eq_norm]
    have hle : ‖y.val n - x.val n‖ ≤ δ / 2 :=
      le_of_mul_le_mul_left (hSbound x hx y hy n) (frechetWeight_pos p 1 n)
    linarith
  choose L hL using fun n ↦ CompleteSpace.complete (hcoord_cauchy n)
  have hlim_bound : ∀ (N : ℕ+) (ε : {r : ℝ // 0 < r}) {S : Set (FrechetSpace p)},
      S ∈ ℱ → (∀ x ∈ S, ∀ y ∈ S, ∀ n : ℕ, frechet p N (y - x).val n ≤ ε.1) →
        ∀ x ∈ S, ∀ n : ℕ, frechetWeight p N n * ‖L n - x.val n‖ ≤ ε.1 :=
    fun N ε S hS hSbound x hx n ↦ le_of_tendsto
      (((continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto (L n)).comp (hL n))
      (Filter.mem_of_superset hS fun y hy ↦ hSbound x hx y hy n)
  have hL_bounded : ∀ N : ℕ+, ∃ M : ℝ, ∀ n : ℕ, frechet p N L n ≤ M := fun N ↦ by
    obtain ⟨S, hS, hSbound⟩ := hcauchy_ball N ⟨1, zero_lt_one⟩
    obtain ⟨x₀, hx₀⟩ := Filter.nonempty_of_mem hS
    obtain ⟨M₀, hM₀⟩ := x₀.bounded N
    refine ⟨max 1 M₀, fun n ↦ ?_⟩
    calc
      frechet p N L n = frechetWeight p N n * ‖(L n - x₀.val n) + x₀.val n‖ := by
        rw [frechet, sub_add_cancel]
      _ ≤ frechetWeight p N n * max ‖L n - x₀.val n‖ ‖x₀.val n‖ :=
        mul_le_mul_of_nonneg_left (Padic.nonarchimedean _ _) (frechetWeight_pos p N n).le
      _ = max (frechetWeight p N n * ‖L n - x₀.val n‖) (frechet p N x₀.val n) :=
        mul_max_of_nonneg _ _ (frechetWeight_pos p N n).le
      _ ≤ max 1 M₀ := max_le_max (hlim_bound N ⟨1, zero_lt_one⟩ hS hSbound x₀ hx₀ n) (hM₀ n)
  let xL : FrechetSpace p := ⟨L, hL_bounded⟩
  refine ⟨xL, ?_⟩
  rw [(hasBasis_nhds_frechetSpace p xL).ge_iff]
  rintro ⟨N, ε⟩ -
  obtain ⟨S, hS, hSbound⟩ := hcauchy_ball N ε
  refine Filter.mem_of_superset hS fun x hx n ↦ ?_
  change frechetWeight p N n * ‖x.val n - L n‖ ≤ ε.1
  rw [norm_sub_rev]
  exact hlim_bound N ε hS hSbound x hx n

end FrechetTopology

section NotStrongCounterexample

/-- Helper: twice the sum `∑ i ∈ Finset.range m, (m - i)` equals `m * (m + 1)`. -/
private lemma two_mul_sum_range_sub (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (m - i) = m * (m + 1) := by
  have h1 : ∑ i ∈ Finset.range m, (m - i) = ∑ i ∈ Finset.range m, (i + 1) := by
    rw [← Finset.sum_range_reflect (fun i ↦ i + 1) m]
    exact Finset.sum_congr rfl fun i hi ↦ by have := Finset.mem_range.mp hi; omega
  rw [h1]; clear h1
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

variable (p : ℕ) [Fact p.Prime]

/-- The distinguished sequence $a_p = (p^{-n^2})_n \in A_p$ of Section 8.2 (line 2085). -/
noncomputable def frechetA : FrechetSpace p where
  val n := (p : ℚ_[p]) ^ (-(n ^ 2 : ℤ))
  bounded N := by
    let g : ℕ → ℝ := fun n ↦ frechet p N (fun k ↦ (p : ℚ_[p]) ^ (-(k ^ 2 : ℤ))) n
    refine ⟨max 1 (∑ k ∈ Finset.range (N : ℕ), g k), fun n ↦ ?_⟩
    by_cases hn : (N : ℕ) ≤ n
    · refine le_trans ?_ (le_max_left 1 _)
      have hnorm : ‖(p : ℚ_[p]) ^ (-(n ^ 2 : ℤ))‖ = (p : ℝ) ^ (n ^ 2 : ℝ) := by
        rw [Padic.norm_p_zpow, neg_neg, ← Real.rpow_intCast]; norm_cast
      have hval : g n = (p : ℝ) ^ ((n ^ 2 : ℝ) - (n ^ 3 : ℝ) / (N : ℝ)) := by
        simp only [g, frechet, frechetWeight, hnorm]
        rw [← Real.rpow_add (prime_cast_pos p)]; congr 1; ring
      change g n ≤ 1
      rw [hval]
      refine Real.rpow_le_one_of_one_le_of_nonpos (one_lt_prime_cast p).le ?_
      rw [sub_nonpos, le_div_iff₀ (Nat.cast_pos.mpr N.pos)]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity)).trans_eq (by ring)
    · push Not at hn
      exact (Finset.single_le_sum (fun k _ ↦ frechet_nonneg p N _ k)
        (Finset.mem_range.mpr hn)).trans (le_max_right 1 _)

/-- Coordinate evaluation of `frechetA p`. -/
@[simp] theorem frechetA_val (n : ℕ) : (frechetA p).val n = (p : ℚ_[p]) ^ (-(n ^ 2 : ℤ)) := rfl

/-- Section 8.2 (lines 2090–2092): the constant sequence `(p : FrechetSpace p)` is topologically
nilpotent in `FrechetSpace p`. -/
theorem isTopologicallyNilpotent_p : IsTopologicallyNilpotent (p : FrechetSpace p) := by
  rw [IsTopologicallyNilpotent, (hasBasis_nhds_zero_frechetSpace p).tendsto_right_iff]
  rintro ⟨N, ε⟩ -
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (prime_cast_pos p).le)
      (inv_lt_one_of_one_lt₀ (one_lt_prime_cast p))
  filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 ε.2)] with k hk n
  have hlt : ((p : ℝ)⁻¹) ^ k < ε.1 :=
    (le_abs_self _).trans_lt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hk)
  have hnorm : ‖((p : FrechetSpace p) ^ k).val n‖ = ((p : ℝ)⁻¹) ^ k := by
    rw [FrechetSpace.val_pow, FrechetSpace.val_natCast, Padic.norm_p_pow, zpow_neg, zpow_natCast,
      inv_pow]
  rw [frechet, hnorm]
  exact (mul_le_of_le_one_left (by positivity) (frechetWeight_le_one p N n)).trans hlt.le

/-- Section 8.2 (lines 2101–2103): the sequence $a_p^m p^{\binom{m}{2}}$ does not tend to $0$
in `FrechetSpace p`. -/
theorem not_tendsto_a_pow_mul_p_pow_choose_two_zero :
    ¬ Filter.Tendsto
        (fun m : ℕ ↦ frechetA p ^ m * (p : FrechetSpace p) ^ (m.choose 2))
        Filter.atTop (𝓝 0) := by
  intro htend
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp <|
    (hasBasis_nhds_zero_frechetSpace p).tendsto_right_iff.mp htend
      (1, ⟨1 / 2, by norm_num⟩) trivial
  let k : ℕ := max K 3
  let m : ℕ := 3 * k
  let n : ℕ := 2 * k
  have hk3 : 3 ≤ k := le_max_right K 3
  have hsmall : frechet p 1 (frechetA p ^ m * (p : FrechetSpace p) ^ (m.choose 2)).val n ≤
      1 / 2 := hK m ((le_max_left K 3).trans (by omega)) n
  have hchoose : m.choose 2 ≤ m * m := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
  have hnorm_a : ‖(frechetA p ^ m).val n‖ = (p : ℝ) ^ ((m * n ^ 2 : ℕ) : ℝ) := by
    rw [FrechetSpace.val_pow, frechetA_val, norm_pow, Padic.norm_p_zpow, neg_neg,
      ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (prime_cast_pos p).le]
    congr 1; push_cast; ring
  have hnorm_p : ‖((p : FrechetSpace p) ^ (m.choose 2)).val n‖ =
      (p : ℝ) ^ (-(m.choose 2 : ℝ)) := by
    rw [FrechetSpace.val_pow, FrechetSpace.val_natCast, Padic.norm_p_pow, ← Real.rpow_intCast]
    congr 1; push_cast; rfl
  have hfrechet_eq :
      frechet p 1 (frechetA p ^ m * (p : FrechetSpace p) ^ (m.choose 2)).val n =
        (p : ℝ) ^ (-(n ^ 3 : ℝ) + ((m * n ^ 2 : ℕ) : ℝ) - (m.choose 2 : ℝ)) := by
    rw [frechet, FrechetSpace.val_mul, norm_mul, hnorm_a, hnorm_p, frechetWeight]
    simp only [PNat.val_ofNat, Nat.cast_one, div_one]
    rw [← Real.rpow_add (prime_cast_pos p), ← Real.rpow_add (prime_cast_pos p)]
    congr 1; ring
  have hexp_nonneg : 0 ≤ -(n ^ 3 : ℝ) + ((m * n ^ 2 : ℕ) : ℝ) - (m.choose 2 : ℝ) := by
    have hch_r : (m.choose 2 : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast hchoose
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hm_r : (m : ℝ) = 3 * (k : ℝ) := by push_cast [m]; ring
    have hn_r : (n : ℝ) = 2 * (k : ℝ) := by push_cast [n]; ring
    have hmn_r : ((m * n ^ 2 : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) ^ 2 := by push_cast; rfl
    rw [hmn_r]
    have hpoly : 0 ≤ (k : ℝ) ^ 2 * (4 * (k : ℝ) - 9) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have hge1 : 1 ≤ frechet p 1 (frechetA p ^ m * (p : FrechetSpace p) ^ (m.choose 2)).val n :=
    hfrechet_eq ▸ Real.one_le_rpow (one_lt_prime_cast p).le hexp_nonneg
  linarith

/-- Theorem `thm:not-strong` (Section 8.2, lines 2106–2118): the complete non-archimedean ring
`FrechetSpace p` is not strongly non-archimedean. -/
theorem not_strongNonarchimedean : ¬ StrongNonarchimedeanRing (FrechetSpace p) := fun h ↦
  not_tendsto_a_pow_mul_p_pow_choose_two_zero p
    (@tendsto_pow_mul_pow_choose_two_zero (FrechetSpace p) _ _ h (frechetA p)
      (p : FrechetSpace p) (isTopologicallyNilpotent_p p))

/-- Theorem `thm:no-poch-inf` (Section 8.2, lines 2121–2143): the finite $q$-Pochhammer partial
products $(a_p; p)_m$ do not converge to any limit in `FrechetSpace p`. -/
theorem not_tendsto_qPochhammer (L : FrechetSpace p) :
    ¬ Filter.Tendsto (fun m : ℕ ↦ QAnalogue.qPochhammer (frechetA p) (p : FrechetSpace p) m)
        Filter.atTop (𝓝 L) := by
  intro hL
  have hdiff :
      Filter.Tendsto (fun m : ℕ ↦ QAnalogue.qPochhammer (frechetA p) (p : FrechetSpace p) m *
        (frechetA p * (p : FrechetSpace p) ^ m)) Filter.atTop (𝓝 0) := by
    have hsub := hL.sub (hL.comp (Filter.tendsto_add_atTop_nat 1))
    rw [sub_self] at hsub
    exact hsub.congr fun m ↦ by
      dsimp only [Function.comp_apply]; rw [QAnalogue.qPochhammer_succ_right]; ring
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp <|
    (hasBasis_nhds_zero_frechetSpace p).tendsto_right_iff.mp hdiff
      (1, ⟨1 / 2, by norm_num⟩) trivial
  let k : ℕ := max K 2
  have hk2 : 2 ≤ k := le_max_right K 2
  have hKk : K ≤ k := le_max_left K 2
  have hsmall : frechet p 1 (QAnalogue.qPochhammer (frechetA p) (p : FrechetSpace p) (k ^ 2) *
      (frechetA p * (p : FrechetSpace p) ^ (k ^ 2))).val k ≤ 1 / 2 :=
    hK (k ^ 2) (by nlinarith) k
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hterm_val : ∀ i : ℕ, (frechetA p * (p : FrechetSpace p) ^ i).val k =
      (p : ℚ_[p]) ^ (-(k ^ 2 : ℤ) + (i : ℤ)) := fun i ↦ by
    rw [FrechetSpace.val_mul, frechetA_val, FrechetSpace.val_pow, FrechetSpace.val_natCast,
      ← zpow_natCast (p : ℚ_[p]) i, ← zpow_add₀ hp_ne]
  have hfactor_norm : ∀ i ∈ Finset.range (k ^ 2),
      ‖(1 : ℚ_[p]) - (frechetA p * (p : FrechetSpace p) ^ i).val k‖ = (p : ℝ) ^ (k ^ 2 - i) := by
    intro i hi
    have hik : i < k ^ 2 := Finset.mem_range.mp hi
    have hnorm_i : ‖(frechetA p * (p : FrechetSpace p) ^ i).val k‖ = (p : ℝ) ^ (k ^ 2 - i) := by
      rw [hterm_val i, Padic.norm_p_zpow]
      have hexp : -(-(k ^ 2 : ℤ) + (i : ℤ)) = ((k ^ 2 - i : ℕ) : ℤ) := by
        rw [Nat.cast_sub hik.le, Nat.cast_pow]; ring
      rw [hexp, zpow_natCast]
    have hgt1 : (1 : ℝ) < (p : ℝ) ^ (k ^ 2 - i) := one_lt_pow₀ (one_lt_prime_cast p) (by omega)
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne]
    · rw [norm_one, norm_neg, hnorm_i, max_eq_right hgt1.le]
    · rw [norm_one, norm_neg, hnorm_i]; exact hgt1.ne
  have hlast_norm : ‖(frechetA p * (p : FrechetSpace p) ^ (k ^ 2)).val k‖ = 1 := by
    rw [hterm_val (k ^ 2)]; push_cast; rw [neg_add_cancel, zpow_zero, norm_one]
  have hpoch_val : (QAnalogue.qPochhammer (frechetA p) (p : FrechetSpace p) (k ^ 2)).val k =
      ∏ i ∈ Finset.range (k ^ 2),
        ((1 : ℚ_[p]) - (frechetA p * (p : FrechetSpace p) ^ i).val k) := by
    change FrechetSpace.evalRingHom p k
      (QAnalogue.qPochhammer (frechetA p) (p : FrechetSpace p) (k ^ 2)) = _
    rw [QAnalogue.map_qPochhammer, QAnalogue.qPochhammer_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_natCast, FrechetSpace.val_mul, FrechetSpace.val_pow, FrechetSpace.val_natCast]; rfl
  let S : ℕ := ∑ i ∈ Finset.range (k ^ 2), (k ^ 2 - i)
  have hnorm_prod : ‖(QAnalogue.qPochhammer (frechetA p) (p : FrechetSpace p) (k ^ 2) *
      (frechetA p * (p : FrechetSpace p) ^ (k ^ 2))).val k‖ = (p : ℝ) ^ S := by
    rw [FrechetSpace.val_mul, norm_mul, hlast_norm, mul_one, hpoch_val, norm_prod,
      Finset.prod_congr rfl hfactor_norm, Finset.prod_pow_eq_pow_sum]
  have hS_ge : k ^ 3 ≤ S := by
    have h2S : 2 * S = k ^ 2 * (k ^ 2 + 1) := two_mul_sum_range_sub (k ^ 2)
    have h2k3 : 2 * k ^ 3 ≤ k ^ 2 * (k ^ 2 + 1) := by nlinarith
    omega
  have hge1 : 1 ≤ frechet p 1 (QAnalogue.qPochhammer (frechetA p) (p : FrechetSpace p) (k ^ 2) *
      (frechetA p * (p : FrechetSpace p) ^ (k ^ 2))).val k := by
    rw [frechet, frechetWeight, hnorm_prod]
    simp only [PNat.val_ofNat, Nat.cast_one, div_one]
    rw [← Real.rpow_natCast (p : ℝ) S, ← Real.rpow_add (prime_cast_pos p)]
    refine Real.one_le_rpow (one_lt_prime_cast p).le ?_
    have hS_r : (k : ℝ) ^ 3 ≤ (S : ℝ) := by exact_mod_cast hS_ge
    linarith
  linarith

/-- Corollary of `thm:no-poch-inf`: the infinite $q$-Pochhammer product
$\prod_{i=0}^\infty (1 - a_p p^i)$ is not conditionally multipliable in `FrechetSpace p`. -/
theorem not_multipliable_qPochhammer_conditional :
    ¬ Multipliable (fun i : ℕ ↦ (1 : FrechetSpace p) - frechetA p * (p : FrechetSpace p) ^ i)
        (SummationFilter.conditional ℕ) := fun ⟨L, hL⟩ ↦
  not_tendsto_qPochhammer p L (hasProd_conditional_nat_iff.mp hL)

/-- Corollary of `thm:no-poch-inf`: the infinite $q$-Pochhammer product
$\prod_{i=0}^\infty (1 - a_p p^i)$ is not unconditionally multipliable in `FrechetSpace p`. -/
theorem not_multipliable_qPochhammer :
    ¬ Multipliable
        (fun i : ℕ ↦ (1 : FrechetSpace p) - frechetA p * (p : FrechetSpace p) ^ i) :=
  fun ⟨L, hL⟩ ↦ not_tendsto_qPochhammer p L hL.tendsto_prod_nat

end NotStrongCounterexample

end Papers.arxiv_2607_01544
