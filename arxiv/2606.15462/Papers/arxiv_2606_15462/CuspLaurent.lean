module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15462.Defs
public import Papers.arxiv_2606_15462.FrickeIdentities

import PaperLib.NumberTheory.ModularForms.EtaPartition
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Convergent Laurent `q`-Expansions on the Upper Half-Plane

This module proves periodicity, boundedness at `∞`, and convergent Laurent `q`-expansion
properties for `t(τ)`, `Θ(τ)`, `D t(τ)`, `1 / t(τ)`, `1 / Θ(τ)`, and `C(τ)`.

## Main definitions

* `Papers.«arxiv-2606.15462».HasLaurentExpansion`: convergence of a formal Laurent series to a
  function on `ℍ` for sufficiently large `Im(τ)`.

## Main results

* `Papers.«arxiv-2606.15462».coeff_ofPowerSeries_natCast`,
  `Papers.«arxiv-2606.15462».coeff_mul_single`: coefficient extraction helpers for embedded
  power series and shifted Laurent series.
* `Papers.«arxiv-2606.15462».hasLaurentExpansion_unique`: uniqueness of convergent Laurent
  expansions on `ℍ`.
* `Papers.«arxiv-2606.15462».isBoundedAtImInfty_of_hasLaurentExpansion`: boundedness at `∞` of
  functions whose convergent Laurent expansion has no negative-degree terms.
* `Papers.«arxiv-2606.15462».hasLaurentExpansion_formC`: convergent Laurent expansion `cLaurent ℂ`
  for `formC`.

## Source correspondence

* Section 4 (`a395287_full_p4r_tower_arxiv_v1_3.tex`,
  `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane HahnSeries PowerSeries
open scoped Manifold MatrixGroups ModularForm LaurentSeries

namespace Papers.arxiv_2606_15462

/-! ### 1. Periodicity, Boundedness at `∞`, and `q`-Expansions of `t`, `Θ`, and `D t` -/

private theorem sum_divisors_three (g : ℕ → ℤ) :
    ∑ d ∈ (3 : ℕ).divisors, g d = g 1 + g 3 := by
  rw [show (3 : ℕ).divisors = {1, 3} from by decide, Finset.sum_pair (by decide)]

private theorem hauptmodulT_eq_etaQuotient :
    hauptmodulT = ModularForm.etaQuotient expT 3 := by
  ext τ; rw [hauptmodulT_eq, ModularForm.etaQuotient_def,
    show (3 : ℕ).divisors = {1, 3} from by decide, Finset.prod_pair (by decide)]
  simp [expT_def, div_eq_mul_inv, mul_comm, zpow_neg]

private theorem weightThreeTheta_eq_etaQuotient :
    weightThreeTheta = ModularForm.etaQuotient expTheta 3 := by
  ext τ; rw [weightThreeTheta_eq, ModularForm.etaQuotient_def,
    show (3 : ℕ).divisors = {1, 3} from by decide, Finset.prod_pair (by decide)]
  simp [expTheta_def, div_eq_mul_inv, zpow_neg]

/-- A function invariant under `T = [[1, 1], [0, 1]]` in weight `k` is `1`-periodic. -/
theorem periodic_one_of_slash_T {k : ℤ} {f : ℍ → ℂ}
    (hT : detSlash k (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) f = f) :
    Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z; simp only [Function.comp_apply]
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    have hof1 : UpperHalfPlane.ofComplex (z + 1) = (1 : ℝ) +ᵥ UpperHalfPlane.ofComplex z := by
      ext; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz1, UpperHalfPlane.coe_vadd,
        UpperHalfPlane.ofComplex_apply_of_im_pos hz]; simp [add_comm]
    have h1 := congrFun hT (UpperHalfPlane.ofComplex z); rw [detSlash_mapGL] at h1
    have h2 := TauCeti.ModularForm.slash_T_zpow_apply k 1 f (UpperHalfPlane.ofComplex z)
    simp only [zpow_one, Int.cast_one] at h2; rw [hof1, ← h2, h1]
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz1),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz)]

/-- `T = [[1, 1], [0, 1]]` belongs to `Γ₀(3)`. -/
theorem gamma0_three_T_mem : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 3 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [ModularGroup.T]

/-- `t ∘ ofComplex` is `1`-periodic. -/
theorem hauptmodulT_periodic : Function.Periodic (hauptmodulT ∘ UpperHalfPlane.ofComplex) 1 :=
  periodic_one_of_slash_T (k := 0) (hauptmodulT_slash_gamma0 gamma0_three_T_mem)

/-- `Θ ∘ ofComplex` is `1`-periodic. -/
theorem weightThreeTheta_periodic :
    Function.Periodic (weightThreeTheta ∘ UpperHalfPlane.ofComplex) 1 := by
  refine periodic_one_of_slash_T (k := 3) ?_
  have h1 : (ModularGroup.T 1 1 : ZMod 3) = 1 := by simp [ModularGroup.T]
  rw [weightThreeTheta_slash_gamma0 gamma0_three_T_mem, h1, map_one, one_smul]

private theorem isBoundedAtImInfty_etaQuotient_of_nonneg {r : ℕ → ℤ} {N : ℕ} {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k) (hord : 0 ≤ ModularForm.ligozatCuspOrder r N 0) :
    UpperHalfPlane.IsBoundedAtImInfty (ModularForm.etaQuotient r N) := by
  obtain ⟨C, _, htend⟩ := ModularForm.tendsto_norm_etaQuotient_slash_SL hsum (1 : SL(2, ℤ))
  have h10 : ((1 : SL(2, ℤ)) 1 0).natAbs = 0 := by simp
  have hslash1 : (ModularForm.etaQuotient r N ∣[k] (1 : SL(2, ℤ))) =
      ModularForm.etaQuotient r N := by ext τ; simp
  rw [h10, hslash1] at htend
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp
    ((tendsto_order.mp htend).2 (C + 1) (lt_add_one C))
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨max (C + 1) 0, max A 0, fun τ hτ ↦ ?_⟩
  have h0τ : 0 ≤ τ.im := le_trans (le_max_right A 0) hτ
  have hexp_le :
      Real.exp (-2 * Real.pi * (ModularForm.ligozatCuspOrder r N 0 : ℝ) * τ.im) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hprod : 0 ≤ (ModularForm.ligozatCuspOrder r N 0 : ℝ) * τ.im :=
      mul_nonneg (by exact_mod_cast hord) h0τ
    nlinarith [Real.pi_pos]
  have hmul := le_of_lt ((div_lt_iff₀ (Real.exp_pos _)).mp (hA τ (le_trans (le_max_left A 0) hτ)))
  calc ‖ModularForm.etaQuotient r N τ‖
      ≤ (C + 1) * Real.exp (-2 * Real.pi * (ModularForm.ligozatCuspOrder r N 0 : ℝ) * τ.im) :=
        hmul
    _ ≤ (C + 1) * 1 := mul_le_mul_of_nonneg_left hexp_le (by linarith)
    _ ≤ max (C + 1) 0 := by rw [mul_one]; exact le_max_left _ _

/-- `t` is bounded as `Im(τ) → ∞`. -/
theorem hauptmodulT_isBoundedAtImInfty : UpperHalfPlane.IsBoundedAtImInfty hauptmodulT := by
  rw [hauptmodulT_eq_etaQuotient]
  refine isBoundedAtImInfty_etaQuotient_of_nonneg (k := 0)
    (by simp [sum_divisors_three, expT_def]) ?_
  rw [ModularForm.ligozatCuspOrder_def, show (3 : ℕ).divisors = {1, 3} from by decide,
    Finset.sum_pair (by decide)]; simp [expT_def]; norm_num

/-- `Θ` is bounded as `Im(τ) → ∞`. -/
theorem weightThreeTheta_isBoundedAtImInfty :
    UpperHalfPlane.IsBoundedAtImInfty weightThreeTheta := by
  rw [weightThreeTheta_eq_etaQuotient]
  refine isBoundedAtImInfty_etaQuotient_of_nonneg (k := 3)
    (by simp [sum_divisors_three, expTheta_def]) ?_
  rw [ModularForm.ligozatCuspOrder_def, show (3 : ℕ).divisors = {1, 3} from by decide,
    Finset.sum_pair (by decide)]; simp [expTheta_def]; norm_num

/-- Power series `q`-expansion of `t(τ)` at `∞`. -/
theorem hauptmodulT_qExpansion :
    UpperHalfPlane.qExpansion 1 hauptmodulT = tSeries.map (Int.castRingHom ℂ) := by
  rw [hauptmodulT_eq_etaQuotient, tSeries_def]
  exact ModularForm.etaQuotient_qExpansion_eq (v := 1) (by simp [sum_divisors_three, expT_def])

/-- Power series `q`-expansion of `Θ(τ)` at `∞`. -/
theorem weightThreeTheta_qExpansion :
    UpperHalfPlane.qExpansion 1 weightThreeTheta = thetaSeriesQ.map (Int.castRingHom ℂ) := by
  rw [weightThreeTheta_eq_etaQuotient, thetaSeriesQ_def]
  exact ModularForm.etaQuotient_qExpansion_eq (v := 0)
    (by simp [sum_divisors_three, expTheta_def])

private theorem qExpansion_normalizedDeriv_hauptmodulT :
    UpperHalfPlane.qExpansion 1 (Derivative.normalizedDerivOfComplex hauptmodulT) =
      PowerSeries.X * PowerSeries.derivative (tSeries.map (Int.castRingHom ℂ)) := by
  rw [ModularForm.qExpansion_normalizedDerivOfComplex hauptmodulT_periodic
    hauptmodulT_mdifferentiable hauptmodulT_isBoundedAtImInfty, hauptmodulT_qExpansion]

/-! ### 2. Convergent Laurent `q`-Expansion Algebra on `ℍ` -/

/-- Coefficient of `(P : R⸨X⸩)` at a nonnegative index `m : ℕ`. -/
theorem coeff_ofPowerSeries_natCast (R : Type*) [Semiring R] (P : PowerSeries R) (m : ℕ) :
    ((P : PowerSeries R) : R⸨X⸩).coeff (m : ℤ) = P.coeff m := by
  rw [HahnSeries.ofPowerSeries_apply]; exact HahnSeries.embDomain_coeff (a := m)

/-- Coefficient of `(P : R⸨X⸩)` vanishes at negative indices. -/
theorem coeff_ofPowerSeries_of_lt_zero (R : Type*) [Semiring R] (P : PowerSeries R) {n : ℤ}
    (hn : n < 0) :
    ((P : PowerSeries R) : R⸨X⸩).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨m, hm⟩; change ((m : ℕ) : ℤ) = n at hm; omega

/-- Coefficient formula for left multiplication by `HahnSeries.single a r`. -/
theorem coeff_single_mul {R : Type*} [Semiring R] (a : ℤ) (r : R) (f : R⸨X⸩) (b : ℤ) :
    (HahnSeries.single a r * f).coeff b = r * f.coeff (b - a) := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single (a, b - a)]
  · simp
  · intro x _ hne
    by_cases hxa : x.1 = a
    · simp only [Finset.mem_antidiagonal] at *; exact absurd (Prod.ext hxa (by omega)) hne
    · simp [HahnSeries.coeff_single_of_ne hxa]
  · intro hnot
    by_cases hr : r = 0
    · simp [hr]
    · by_cases hf : f.coeff (b - a) = 0
      · simp [hf]
      · exact absurd (Finset.mem_antidiagonal.mpr ⟨by simp [hr], by simpa using hf, by omega⟩) hnot

/-- Coefficient formula for right multiplication by `HahnSeries.single a r`. -/
theorem coeff_mul_single {R : Type*} [CommSemiring R] (f : R⸨X⸩) (a : ℤ) (r : R) (b : ℤ) :
    (f * HahnSeries.single a r).coeff b = f.coeff (b - a) * r := by
  rw [mul_comm, coeff_single_mul, mul_comm]

/-- Convergence of the formal Laurent series `L` to `f(τ)` for sufficiently large `Im(τ)`. -/
def HasLaurentExpansion (L : ℂ⸨X⸩) (f : ℍ → ℂ) : Prop :=
  ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im →
    HasSum (fun n : ℤ ↦ L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) (f τ)

/-- Unfolded definition of `HasLaurentExpansion`. -/
theorem hasLaurentExpansion_def (L : ℂ⸨X⸩) (f : ℍ → ℂ) :
    HasLaurentExpansion L f ↔
      ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im →
        HasSum (fun n : ℤ ↦ L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) (f τ) := by
  rw [HasLaurentExpansion]

/-- A power series converging to `f(τ)` for `Im(τ) > Y` gives a convergent Laurent expansion. -/
theorem hasLaurentExpansion_of_powerSeries (P : PowerSeries ℂ) (f : ℍ → ℂ) (Y : ℝ)
    (hP : ∀ τ : ℍ, Y < τ.im →
      HasSum (fun m : ℕ ↦ P.coeff m * Complex.exp (2 * Real.pi * Complex.I * τ) ^ m) (f τ)) :
    HasLaurentExpansion ((P : PowerSeries ℂ) : ℂ⸨X⸩) f := by
  refine ⟨Y, fun τ hτ ↦ ?_⟩
  let e : ℕ ≃ Set.range (fun m : ℕ ↦ (m : ℤ)) :=
    Equiv.ofInjective (fun m : ℕ ↦ (m : ℤ)) Nat.cast_injective
  have h1 : HasSum
      (fun n : Set.range (fun m : ℕ ↦ (m : ℤ)) ↦
        ((P : PowerSeries ℂ) : ℂ⸨X⸩).coeff n.1 *
          Complex.exp (2 * Real.pi * Complex.I * τ) ^ n.1) (f τ) := by
    rw [← e.hasSum_iff]; convert hP τ hτ using 1; ext m; simp [e]
  refine (hasSum_subtype_iff_of_support_subset ?_).mp h1
  intro n hn; simp only [Function.mem_support, ne_eq] at hn; by_contra hnot
  rw [Set.mem_range] at hnot
  have hlt : n < 0 := by
    by_contra hge; push Not at hge; exact hnot ⟨n.toNat, Int.toNat_of_nonneg hge⟩
  simp [coeff_ofPowerSeries_of_lt_zero ℂ P hlt] at hn

/-- Any `1`-periodic holomorphic function bounded at `∞` has Laurent expansion `qExpansion 1 f`. -/
theorem hasLaurentExpansion_of_qExpansion {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1)
    (hfhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    HasLaurentExpansion ((UpperHalfPlane.qExpansion 1 f : PowerSeries ℂ) : ℂ⸨X⸩) f := by
  refine hasLaurentExpansion_of_powerSeries _ f 0 fun τ _ ↦ ?_
  have hq : Function.Periodic.qParam 1 τ = Complex.exp (2 * Real.pi * Complex.I * τ) := by
    simp [Function.Periodic.qParam]
  simpa [smul_eq_mul, hq] using UpperHalfPlane.hasSum_qExpansion zero_lt_one hfper hfhol hfbdd τ

private theorem norm_qParam_eq (τ : ℍ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ = Real.exp (-2 * Real.pi * τ.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.I_re, Complex.I_im]

private theorem real_exp_mul_intCast (x : ℝ) (n : ℤ) :
    Real.exp (x * (n : ℝ)) = (Real.exp x) ^ n := by
  apply Complex.ofReal_inj.mp; push_cast; rw [mul_comm (x : ℂ) (n : ℂ), Complex.exp_int_mul]

private theorem summable_norm_laurent_of_hasLaurentExpansion {L : ℂ⸨X⸩} {f : ℍ → ℂ}
    (hL : HasLaurentExpansion L f) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im →
      Summable (fun n : ℤ ↦ ‖L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n‖) := by
  obtain ⟨Y₀, hY₀⟩ := hL
  set y₀ : ℝ := max Y₀ 0 + 1
  let τ₀ : ℍ := ⟨Complex.I * y₀, by simpa using (by linarith [le_max_right Y₀ 0] : 0 < y₀)⟩
  have hτ₀_im : τ₀.im = y₀ := by simp [τ₀]
  have htend := tendsto_zero_iff_norm_tendsto_zero.mp
    (hY₀ τ₀ (by rw [hτ₀_im]; linarith [le_max_left Y₀ 0])).summable.tendsto_cofinite_zero
  set S : Finset ℤ :=
    (Filter.eventually_cofinite.mp ((tendsto_order.mp htend).2 1 zero_lt_one)).toFinset
  set M : ℝ := 1 + ∑ n ∈ S, ‖L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ₀) ^ n‖
  have hM_bound : ∀ n : ℤ,
      ‖L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ₀) ^ n‖ ≤ M := fun n ↦ by
    by_cases hn : n ∈ S
    · linarith [Finset.single_le_sum (fun (k : ℤ) _ ↦ norm_nonneg
        (L.coeff k * Complex.exp (2 * Real.pi * Complex.I * τ₀) ^ k)) hn]
    · have hlt : ‖L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ₀) ^ n‖ < 1 := by
        simpa [S] using hn
      have : 0 ≤ ∑ k ∈ S, ‖L.coeff k * Complex.exp (2 * Real.pi * Complex.I * τ₀) ^ k‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  refine ⟨max Y₀ (τ₀.im + 1), fun τ hτ ↦ ?_⟩
  have hτ_gt : τ₀.im + 1 < τ.im := lt_of_le_of_lt (le_max_right _ _) hτ
  set r : ℝ := Real.exp (-2 * Real.pi * (τ.im - τ₀.im))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := by rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hterm_eq : ∀ n : ℤ,
      ‖L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n‖ =
        ‖L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ₀) ^ n‖ * r ^ n := fun n ↦ by
    rw [norm_mul, norm_zpow, norm_mul, norm_zpow, norm_qParam_eq, norm_qParam_eq,
      mul_assoc (‖L.coeff n‖)]
    congr 1; dsimp only [r]
    rw [← real_exp_mul_intCast (-2 * Real.pi * τ.im) n,
      ← real_exp_mul_intCast (-2 * Real.pi * τ₀.im) n,
      ← real_exp_mul_intCast (-2 * Real.pi * (τ.im - τ₀.im)) n, ← Real.exp_add]
    congr 1; ring
  have hgeom : Summable (fun n : ℤ ↦ if 0 ≤ n then M * r ^ n.toNat else 0) := by
    refine (Function.Injective.summable_iff Nat.cast_injective fun n hn ↦ ?_).mp
      (by convert (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left M using 1; ext m; simp)
    by_cases h0 : 0 ≤ n
    · exact absurd ⟨n.toNat, by simp [Int.toNat_of_nonneg h0]⟩ hn
    · simp [h0]
  have hfin : Summable (fun n : ℤ ↦ if L.order ≤ n ∧ n < 0 then M * r ^ n else 0) :=
    summable_of_ne_finset_zero (s := Finset.Ico L.order 0) fun n hn ↦ by
      simp only [Finset.mem_Ico] at hn; simp [hn]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hgeom.add hfin)
  rw [hterm_eq]
  by_cases h0 : 0 ≤ n
  · lift n to ℕ using h0
    have hle1 := mul_le_mul_of_nonneg_right (hM_bound n) (zpow_nonneg hr_pos.le (n : ℤ))
    have h1 : (if 0 ≤ (n : ℤ) then M * r ^ (n : ℤ).toNat else 0) = M * r ^ (n : ℤ) := by
      simp [zpow_natCast]
    have h2 : 0 ≤ (if L.order ≤ (n : ℤ) ∧ (n : ℤ) < 0 then M * r ^ (n : ℤ) else 0) := by
      split_ifs <;> positivity
    linarith
  · push Not at h0
    by_cases hord : L.order ≤ n
    · have hle1 := mul_le_mul_of_nonneg_right (hM_bound n) (zpow_nonneg hr_pos.le n)
      have h1 : (if 0 ≤ n then M * r ^ n.toNat else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h0)
      have h2 : (if L.order ≤ n ∧ n < 0 then M * r ^ n else 0) = M * r ^ n :=
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hord, h0⟩ h
      linarith
    · push Not at hord
      rw [HahnSeries.coeff_eq_zero_of_lt_order hord, zero_mul, norm_zero, zero_mul]
      exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)

/-- Additivity of `HasLaurentExpansion`. -/
theorem hasLaurentExpansion_add {L₁ L₂ : ℂ⸨X⸩} {f₁ f₂ : ℍ → ℂ}
    (h₁ : HasLaurentExpansion L₁ f₁) (h₂ : HasLaurentExpansion L₂ f₂) :
    HasLaurentExpansion (L₁ + L₂) (fun τ ↦ f₁ τ + f₂ τ) := by
  obtain ⟨Y₁, hY₁⟩ := h₁; obtain ⟨Y₂, hY₂⟩ := h₂
  refine ⟨max Y₁ Y₂, fun τ hτ ↦ ?_⟩
  simpa [HahnSeries.coeff_add, add_mul] using
    (hY₁ τ (lt_of_le_of_lt (le_max_left _ _) hτ)).add
      (hY₂ τ (lt_of_le_of_lt (le_max_right _ _) hτ))

/-- Subtraction of `HasLaurentExpansion`. -/
theorem hasLaurentExpansion_sub {L₁ L₂ : ℂ⸨X⸩} {f₁ f₂ : ℍ → ℂ}
    (h₁ : HasLaurentExpansion L₁ f₁) (h₂ : HasLaurentExpansion L₂ f₂) :
    HasLaurentExpansion (L₁ - L₂) (fun τ ↦ f₁ τ - f₂ τ) := by
  obtain ⟨Y₁, hY₁⟩ := h₁; obtain ⟨Y₂, hY₂⟩ := h₂
  refine ⟨max Y₁ Y₂, fun τ hτ ↦ ?_⟩
  simpa [HahnSeries.coeff_sub, sub_mul] using
    (hY₁ τ (lt_of_le_of_lt (le_max_left _ _) hτ)).sub
      (hY₂ τ (lt_of_le_of_lt (le_max_right _ _) hτ))

/-- Scalar multiplication of `HasLaurentExpansion`. -/
theorem hasLaurentExpansion_smul (c : ℂ) {L : ℂ⸨X⸩} {f : ℍ → ℂ}
    (hL : HasLaurentExpansion L f) :
    HasLaurentExpansion (c • L) (fun τ ↦ c * f τ) := by
  obtain ⟨Y, hY⟩ := hL
  refine ⟨Y, fun τ hτ ↦ ?_⟩
  simpa [HahnSeries.coeff_smul, mul_assoc] using (hY τ hτ).mul_left c

private theorem coeff_mul_eq_sum_Icc (L₁ L₂ : ℂ⸨X⸩) (n : ℤ) :
    (L₁ * L₂).coeff n =
      ∑ a ∈ Finset.Icc L₁.order (n - L₂.order), L₁.coeff a * L₂.coeff (n - a) := by
  rw [HahnSeries.coeff_mul]
  have hsub1 : Finset.antidiagonal L₁.isPWO_support' L₂.isPWO_support' n ⊆
      (Finset.Icc L₁.order (n - L₂.order)).image (fun a ↦ (a, n - a)) := by
    intro x hx; rw [Finset.mem_antidiagonal] at hx; rw [Finset.mem_image]
    refine ⟨x.1, Finset.mem_Icc.mpr ⟨HahnSeries.order_le_of_coeff_ne_zero hx.1, ?_⟩, ?_⟩
    · have := HahnSeries.order_le_of_coeff_ne_zero hx.2.1; omega
    · exact Prod.ext rfl (by omega)
  rw [← Finset.sum_image (f := fun x : ℤ × ℤ ↦ L₁.coeff x.1 * L₂.coeff x.2)
    (g := fun a ↦ (a, n - a)) fun a _ b _ h ↦ (Prod.mk.inj h).1]
  refine Finset.sum_subset hsub1 fun x hx hnot ↦ ?_
  rw [Finset.mem_image] at hx; rcases hx with ⟨a, _, rfl⟩
  rw [Finset.mem_antidiagonal] at hnot
  by_cases h1 : L₁.coeff a = 0
  · simp [h1]
  · have h2 : L₂.coeff (n - a) = 0 := by
      by_contra h2; exact hnot ⟨h1, h2, add_sub_cancel a n⟩
    simp [h2]

/-- Multiplicativity of `HasLaurentExpansion`. -/
theorem hasLaurentExpansion_mul {L₁ L₂ : ℂ⸨X⸩} {f₁ f₂ : ℍ → ℂ}
    (h₁ : HasLaurentExpansion L₁ f₁) (h₂ : HasLaurentExpansion L₂ f₂) :
    HasLaurentExpansion (L₁ * L₂) (fun τ ↦ f₁ τ * f₂ τ) := by
  obtain ⟨Y₁, hY₁⟩ := h₁; obtain ⟨Y₂, hY₂⟩ := h₂
  obtain ⟨Y₁', hY₁'⟩ := summable_norm_laurent_of_hasLaurentExpansion ⟨Y₁, hY₁⟩
  obtain ⟨Y₂', hY₂'⟩ := summable_norm_laurent_of_hasLaurentExpansion ⟨Y₂, hY₂⟩
  refine ⟨max (max Y₁ Y₂) (max Y₁' Y₂'), fun τ hτ ↦ ?_⟩
  have h1 : Y₁ < τ.im := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hτ
  have h2 : Y₂ < τ.im := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hτ
  have h1' : Y₁' < τ.im := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hτ
  have h2' : Y₂' < τ.im := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hτ
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hsum_prod : HasSum (fun x : ℤ × ℤ ↦
      (L₁.coeff x.1 * q ^ x.1) * (L₂.coeff x.2 * q ^ x.2)) (f₁ τ * f₂ τ) := by
    have htsum := tsum_mul_tsum_of_summable_norm (hY₁' τ h1') (hY₂' τ h2')
    rw [(hY₁ τ h1).tsum_eq, (hY₂ τ h2).tsum_eq] at htsum
    rw [htsum]; exact (summable_mul_of_summable_norm (hY₁' τ h1') (hY₂' τ h2')).hasSum
  let e : (Σ n : ℤ, ℤ) ≃ ℤ × ℤ :=
    { toFun := fun p ↦ ⟨p.2, p.1 - p.2⟩, invFun := fun p ↦ ⟨p.1 + p.2, p.1⟩
      left_inv := fun ⟨n, a⟩ ↦ by ext <;> simp, right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp }
  refine (e.hasSum_iff.mpr hsum_prod).sigma fun n ↦ ?_
  have hcoeff : (L₁ * L₂).coeff n * q ^ n =
      ∑ a ∈ Finset.Icc L₁.order (n - L₂.order),
        (L₁.coeff a * q ^ a) * (L₂.coeff (n - a) * q ^ (n - a)) := by
    rw [coeff_mul_eq_sum_Icc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc L₁.coeff a * L₂.coeff (n - a) * q ^ n
        = L₁.coeff a * L₂.coeff (n - a) * (q ^ a * q ^ (n - a)) := by
            rw [← zpow_add₀ hq_ne]; congr 2; omega
      _ = (L₁.coeff a * q ^ a) * (L₂.coeff (n - a) * q ^ (n - a)) := by ring
  rw [hcoeff]
  refine hasSum_sum_of_ne_finset_zero fun a ha ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ha
  simp only [Function.comp_apply, Equiv.coe_fn_mk, e]
  rcases ha with hlt1 | hlt2
  · rw [HahnSeries.coeff_eq_zero_of_lt_order hlt1, zero_mul, zero_mul]
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (show n - a < L₂.order by omega), zero_mul, mul_zero]

private theorem hasLaurentExpansion_single_mul {L : ℂ⸨X⸩} {f : ℍ → ℂ}
    (m : ℤ) (hL : HasLaurentExpansion L f) :
    HasLaurentExpansion (HahnSeries.single m 1 * L)
      (fun τ ↦ Complex.exp (2 * Real.pi * Complex.I * τ) ^ m * f τ) := by
  obtain ⟨Y, hY⟩ := hL
  refine ⟨Y, fun τ hτ ↦ ?_⟩
  have hsum := (hY τ hτ).mul_left (Complex.exp (2 * Real.pi * Complex.I * τ) ^ m)
  let e : ℤ ≃ ℤ := Equiv.addLeft m
  rw [← e.hasSum_iff]; convert hsum using 1; ext k
  simp [e, coeff_single_mul, zpow_add₀ (Complex.exp_ne_zero _)]; ring

/-- Natural powers of `HasLaurentExpansion`. -/
theorem hasLaurentExpansion_pow {L : ℂ⸨X⸩} {f : ℍ → ℂ}
    (hL : HasLaurentExpansion L f) (j : ℕ) :
    HasLaurentExpansion (L ^ j) (fun τ ↦ f τ ^ j) := by
  induction j with
  | zero =>
    refine ⟨0, fun τ _ ↦ ?_⟩; rw [pow_zero]; simp only [pow_zero]
    convert hasSum_single (0 : ℤ) (f := fun n : ℤ ↦
      (1 : ℂ⸨X⸩).coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n)
      fun n hn ↦ by simp [HahnSeries.coeff_one, hn]
    simp
  | succ j ih =>
    rw [pow_succ]; simpa [pow_succ] using hasLaurentExpansion_mul ih hL

/-- A function with a convergent Laurent expansion having no negative-degree terms is bounded at
`∞`. -/
theorem isBoundedAtImInfty_of_hasLaurentExpansion {L : ℂ⸨X⸩} {f : ℍ → ℂ}
    (hL : HasLaurentExpansion L f) (hnonneg : ∀ n : ℤ, n < 0 → L.coeff n = 0) :
    UpperHalfPlane.IsBoundedAtImInfty f := by
  obtain ⟨Y, hY⟩ := summable_norm_laurent_of_hasLaurentExpansion hL
  obtain ⟨Y', hY'⟩ := hL
  set y₀ : ℝ := max (max Y Y') 0 + 1
  let τ₀ : ℍ :=
    ⟨Complex.I * y₀, by simpa using (by linarith [le_max_right (max Y Y') 0] : 0 < y₀)⟩
  have hτ₀_im : τ₀.im = y₀ := by simp [τ₀]
  have hsum₀ := hY τ₀ (by rw [hτ₀_im]; linarith [le_max_left Y Y', le_max_left (max Y Y') 0])
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨∑' n : ℤ, ‖L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ₀) ^ n‖,
    y₀, fun τ hτ ↦ ?_⟩
  have hY'τ : Y' < τ.im :=
    lt_of_lt_of_le (by linarith [le_max_right Y Y', le_max_left (max Y Y') 0]) hτ
  have hYτ : Y < τ.im :=
    lt_of_lt_of_le (by linarith [le_max_left Y Y', le_max_left (max Y Y') 0]) hτ
  have hnorm_le :
      ‖f τ‖ ≤ ∑' n : ℤ, ‖L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n‖ := by
    rw [← (hY' τ hY'τ).tsum_eq]; exact norm_tsum_le_tsum_norm (hY τ hYτ)
  refine le_trans hnorm_le (Summable.tsum_le_tsum (fun n ↦ ?_) (hY τ hYτ) hsum₀)
  by_cases hn : n < 0
  · simp [hnonneg n hn]
  · push Not at hn; lift n to ℕ using hn
    rw [norm_mul, norm_zpow, norm_mul, norm_zpow, norm_qParam_eq, norm_qParam_eq, zpow_natCast,
      zpow_natCast, hτ₀_im]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) ?_ n) (norm_nonneg _)
    rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]

/-- Uniqueness of convergent Laurent expansions on `ℍ`. -/
theorem hasLaurentExpansion_unique {L₁ L₂ : ℂ⸨X⸩} {f : ℍ → ℂ}
    (h₁ : HasLaurentExpansion L₁ f) (h₂ : HasLaurentExpansion L₂ f) :
    L₁ = L₂ := by
  suffices hzero : ∀ L : ℂ⸨X⸩, HasLaurentExpansion L (fun _ ↦ 0) → L = 0 from
    sub_eq_zero.mp (hzero (L₁ - L₂) (by simpa using hasLaurentExpansion_sub h₁ h₂))
  intro L hL; by_contra hL0
  let m : ℤ := L.order
  have hshifted : HasLaurentExpansion (HahnSeries.single (-m) 1 * L) (fun _ ↦ 0) := by
    simpa using hasLaurentExpansion_single_mul (-m) hL
  set M := HahnSeries.single (-m) 1 * L
  have hM0 : M.coeff 0 ≠ 0 := by
    simpa [M, coeff_single_mul, m] using HahnSeries.coeff_order_eq_zero.not.mpr hL0
  have hM_lt : ∀ n : ℤ, n < 0 → M.coeff n = 0 := fun n hn ↦ by
    simp [M, coeff_single_mul, HahnSeries.coeff_eq_zero_of_lt_order (show n + m < m by omega)]
  obtain ⟨Y, hY⟩ := summable_norm_laurent_of_hasLaurentExpansion hshifted
  obtain ⟨Y', hY'⟩ := hshifted
  set y₀ : ℝ := max (max Y Y') 0 + 1
  have hy₀_pos : 0 < y₀ := by linarith [le_max_right (max Y Y') 0]
  let τ₀ : ℍ := ⟨Complex.I * y₀, by simpa using hy₀_pos⟩
  have hτ₀_im : τ₀.im = y₀ := by simp [τ₀]
  set C₀ : ℝ := ∑' n : {k : ℤ // 1 ≤ k},
      ‖M.coeff n.1 * Complex.exp (2 * Real.pi * Complex.I * τ₀) ^ n.1‖
  have hsum_ge1 : Summable (fun n : {k : ℤ // 1 ≤ k} ↦
      ‖M.coeff n.1 * Complex.exp (2 * Real.pi * Complex.I * τ₀) ^ n.1‖) :=
    (hY τ₀ (by rw [hτ₀_im]; linarith [le_max_left Y Y', le_max_left (max Y Y') 0])).subtype _
  set y : ℝ :=
    max (y₀ + 1) (y₀ + (|Real.log (‖M.coeff 0‖ / (2 * (C₀ + 1)))| + 1) / (2 * Real.pi))
  have hy_gt : y₀ < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let τ : ℍ := ⟨Complex.I * y, by simpa using lt_trans hy₀_pos hy_gt⟩
  have hτ_im : τ.im = y := by simp [τ]
  have hY'τ : Y' < τ.im := by
    rw [hτ_im]; linarith [le_max_right Y Y', le_max_left (max Y Y') 0, hy_gt]
  have hYτ : Y < τ.im := by
    rw [hτ_im]; linarith [le_max_left Y Y', le_max_left (max Y Y') 0, hy_gt]
  have hsumτ := hY' τ hY'τ
  have hMsum_eq : M.coeff 0 +
      ∑' n : {k : ℤ // 1 ≤ k}, M.coeff n.1 * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n.1 =
      0 := by
    let g : ℤ → ℂ := fun n ↦ M.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n
    have hite := hasSum_ite_sub_hasSum hsumτ.summable.hasSum 0
    have hsupp : Function.support (fun n : ℤ ↦ if n = 0 then 0 else g n) ⊆ {k : ℤ | 1 ≤ k} := by
      intro n hn; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hn ⊢
      by_contra hlt; rw [not_le] at hlt
      by_cases hn0 : n = 0
      · simp [hn0] at hn
      · exact hn (by simp [g, hM_lt n (by omega)])
    have hsub1 : HasSum (fun n : {k : ℤ // 1 ≤ k} ↦ g n.1) (∑' n : ℤ, g n - g 0) := by
      refine ((hasSum_subtype_iff_of_support_subset hsupp).mpr hite).congr_fun fun n ↦ ?_
      have hn1 : (1 : ℤ) ≤ n.1 := n.2; simp [show n.1 ≠ 0 by omega]
    rw [hsub1.tsum_eq, hsumτ.tsum_eq, show g 0 = M.coeff 0 by simp [g], zero_sub, add_neg_eq_zero]
  have hbound : ‖∑' n : {k : ℤ // 1 ≤ k},
      M.coeff n.1 * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n.1‖ ≤
      Real.exp (-2 * Real.pi * (y - y₀)) * C₀ := by
    have hsumτ_ge1 : Summable (fun n : {k : ℤ // 1 ≤ k} ↦
        ‖M.coeff n.1 * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n.1‖) :=
      (hY τ hYτ).subtype _
    refine le_trans (norm_tsum_le_tsum_norm hsumτ_ge1) ?_; rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsumτ_ge1 (hsum_ge1.mul_left _)
    rw [norm_mul, norm_zpow, norm_mul, norm_zpow, norm_qParam_eq, norm_qParam_eq, hτ_im, hτ₀_im]
    have hexp_le : Real.exp (-2 * Real.pi * y) ^ n.1 ≤
        Real.exp (-2 * Real.pi * (y - y₀)) * Real.exp (-2 * Real.pi * y₀) ^ n.1 := by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n.1 = (k : ℤ) := ⟨n.1.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast show 1 ≤ k by have := n.2; omega
      rw [hk, ← real_exp_mul_intCast (-2 * Real.pi * y) k,
        ← real_exp_mul_intCast (-2 * Real.pi * y₀) k, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      have : 0 ≤ 2 * Real.pi * (y - y₀) * ((k : ℝ) - 1) := by
        have := sub_pos.mpr hy_gt; have := sub_nonneg.mpr hk1; positivity
      nlinarith
    calc ‖M.coeff n.1‖ * Real.exp (-2 * Real.pi * y) ^ n.1
        ≤ ‖M.coeff n.1‖ * (Real.exp (-2 * Real.pi * (y - y₀)) *
            Real.exp (-2 * Real.pi * y₀) ^ n.1) :=
          mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = Real.exp (-2 * Real.pi * (y - y₀)) *
            (‖M.coeff n.1‖ * Real.exp (-2 * Real.pi * y₀) ^ n.1) := by ring
  have hnorm0_pos : 0 < ‖M.coeff 0‖ := norm_pos_iff.mpr hM0
  have hC₀_nn : 0 ≤ C₀ := tsum_nonneg fun _ ↦ norm_nonneg _
  have hexp_lt : Real.exp (-2 * Real.pi * (y - y₀)) * (C₀ + 1) < ‖M.coeff 0‖ := by
    have hr_pos : 0 < ‖M.coeff 0‖ / (2 * (C₀ + 1)) := by positivity
    have hlog : -2 * Real.pi * (y - y₀) < Real.log (‖M.coeff 0‖ / (2 * (C₀ + 1))) := by
      have hdiv : (|Real.log (‖M.coeff 0‖ / (2 * (C₀ + 1)))| + 1) / (2 * Real.pi) ≤ y - y₀ := by
        linarith [le_max_right (y₀ + 1)
          (y₀ + (|Real.log (‖M.coeff 0‖ / (2 * (C₀ + 1)))| + 1) / (2 * Real.pi))]
      have hmul : |Real.log (‖M.coeff 0‖ / (2 * (C₀ + 1)))| + 1 ≤ (y - y₀) * (2 * Real.pi) :=
        (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hdiv
      linarith [neg_abs_le (Real.log (‖M.coeff 0‖ / (2 * (C₀ + 1))))]
    calc Real.exp (-2 * Real.pi * (y - y₀)) * (C₀ + 1)
        < (‖M.coeff 0‖ / (2 * (C₀ + 1))) * (C₀ + 1) :=
          mul_lt_mul_of_pos_right ((Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log hr_pos))
            (by positivity)
      _ = ‖M.coeff 0‖ / 2 := by field_simp
      _ < ‖M.coeff 0‖ := half_lt_self hnorm0_pos
  have hC0_lt : Real.exp (-2 * Real.pi * (y - y₀)) * C₀ < ‖M.coeff 0‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)) hexp_lt
  have hsum_neg : ‖M.coeff 0‖ = ‖∑' n : {k : ℤ // 1 ≤ k},
      M.coeff n.1 * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n.1‖ := by
    rw [eq_neg_of_add_eq_zero_left hMsum_eq, norm_neg]
  linarith

private theorem tLaurent_mul_hLaurent (R : Type*) [CommRing R] :
    tLaurent R * hLaurent R = HahnSeries.single (1 : ℤ) (1 : R) := by
  rw [tLaurent_def, hLaurent_def, ← map_mul (HahnSeries.ofPowerSeries ℤ R),
    ← map_mul (PowerSeries.map (Int.castRingHom R)), tSeries_mul_hSeries_eq_X,
    PowerSeries.map_X, HahnSeries.ofPowerSeries_X]

/-- Explicit inverse `(tLaurent R)⁻¹ = q⁻¹ hLaurent R`. -/
theorem inv_tLaurent_eq (R : Type*) [Field R] :
    (tLaurent R)⁻¹ = HahnSeries.single (-1 : ℤ) 1 * hLaurent R := by
  refine inv_eq_of_mul_eq_one_right ?_
  calc tLaurent R * (HahnSeries.single (-1 : ℤ) 1 * hLaurent R)
      = HahnSeries.single (-1 : ℤ) 1 * (tLaurent R * hLaurent R) := by ring
    _ = HahnSeries.single (-1 : ℤ) 1 * HahnSeries.single (1 : ℤ) (1 : R) := by
          rw [tLaurent_mul_hLaurent]
    _ = HahnSeries.single (0 : ℤ) (1 : R) := by rw [HahnSeries.single_mul_single]; simp
    _ = 1 := rfl

/-- Convergent Laurent expansion of `t(τ)` at `∞`. -/
theorem hasLaurentExpansion_hauptmodulT :
    HasLaurentExpansion (tLaurent ℂ) hauptmodulT := by
  have h1 := hasLaurentExpansion_of_qExpansion hauptmodulT_periodic
    hauptmodulT_mdifferentiable hauptmodulT_isBoundedAtImInfty
  rwa [hauptmodulT_qExpansion, ← tLaurent_def] at h1

/-- Convergent Laurent expansion of `Θ(τ)` at `∞`. -/
theorem hasLaurentExpansion_weightThreeTheta :
    HasLaurentExpansion (thetaLaurent ℂ) weightThreeTheta := by
  have h1 := hasLaurentExpansion_of_qExpansion weightThreeTheta_periodic
    weightThreeTheta_mdifferentiable weightThreeTheta_isBoundedAtImInfty
  rwa [weightThreeTheta_qExpansion, ← thetaLaurent_def] at h1

/-- Convergent Laurent expansion of `D t(τ)` at `∞`. -/
theorem hasLaurentExpansion_normalizedDeriv_hauptmodulT :
    HasLaurentExpansion (laurentD ℂ (tLaurent ℂ))
      (Derivative.normalizedDerivOfComplex hauptmodulT) := by
  have hper : Function.Periodic
      (Derivative.normalizedDerivOfComplex hauptmodulT ∘ UpperHalfPlane.ofComplex) 1 :=
    periodic_one_of_slash_T (k := 2) (normalizedDeriv_hauptmodulT_slash_gamma0 gamma0_three_T_mem)
  have h1 := hasLaurentExpansion_of_qExpansion hper
    (Derivative.normalizedDerivOfComplex_mdifferentiable hauptmodulT_mdifferentiable)
    (Derivative.isBoundedAtImInfty_normalizedDerivOfComplex
      hauptmodulT_mdifferentiable hauptmodulT_isBoundedAtImInfty)
  have hser : ((UpperHalfPlane.qExpansion 1
      (Derivative.normalizedDerivOfComplex hauptmodulT) : PowerSeries ℂ) : ℂ⸨X⸩) =
      laurentD ℂ (tLaurent ℂ) := by
    rw [qExpansion_normalizedDeriv_hauptmodulT]
    ext n; rw [coeff_laurentD, tLaurent_def]
    by_cases h0 : 0 ≤ n
    · lift n to ℕ using h0
      cases n with
      | zero => rw [coeff_ofPowerSeries_natCast, PowerSeries.coeff_zero_X_mul]; simp
      | succ m =>
        have hc := coeff_ofPowerSeries_natCast ℂ
          (PowerSeries.X * PowerSeries.derivative (tSeries.map (Int.castRingHom ℂ))) (m + 1)
        rw [hc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          coeff_ofPowerSeries_natCast]
        simp [zsmul_eq_mul, mul_comm]
    · push Not at h0
      rw [coeff_ofPowerSeries_of_lt_zero _ _ h0, coeff_ofPowerSeries_of_lt_zero _ _ h0, smul_zero]
  rwa [hser] at h1

private theorem hasLaurentExpansion_analytic_inv {P : PowerSeries ℂ} {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1)
    (hfhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f)
    (hfq : UpperHalfPlane.qExpansion 1 f = P)
    (hP0 : P.coeff 0 ≠ 0) :
    ∃ Q : PowerSeries ℂ, P * Q = 1 ∧
      HasLaurentExpansion ((Q : PowerSeries ℂ) : ℂ⸨X⸩) (fun τ ↦ (f τ)⁻¹) := by
  let F : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 f
  have hFan : AnalyticAt ℂ F 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one hfper hfhol hfbdd
  have hF_ball : HasFPowerSeriesOnBall F (.ofScalars ℂ fun m ↦ P.coeff m) 0 1 := by
    simpa [hfq] using UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction zero_lt_one hFan
      (fun τ ↦ by
        simpa [hfq] using UpperHalfPlane.hasSum_qExpansion zero_lt_one hfper hfhol hfbdd τ)
  have hF0 : F 0 = P.coeff 0 := by
    simpa [FormalMultilinearSeries.ofScalars] using (hF_ball.coeff_zero (fun _ ↦ (0 : ℂ))).symm
  obtain ⟨p₂, r, hp₂⟩ := hFan.inv (by rw [hF0]; exact hP0)
  have hev_one : (fun w ↦ F w * (F w)⁻¹) =ᶠ[nhds (0 : ℂ)] (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [hFan.continuousAt.eventually_ne (by rw [hF0]; exact hP0)] with w hw
    exact mul_inv_cancel₀ hw
  have h1_mul := (hasFPowerSeriesAt_const (𝕜 := ℂ) (e := (0 : ℂ)) (c := (1 : ℂ))).congr
    hev_one.symm
  refine ⟨PowerSeries.mk fun m ↦ p₂.coeff m, ?_, ?_⟩
  · ext m
    have hm := hF_ball.hasFPowerSeriesAt.coeff_mul hp₂.hasFPowerSeriesAt h1_mul m
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    simp only [FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk] at hm ⊢
    cases m with
    | zero =>
      simp only [↓reduceIte]; rw [← hm]
      simp [FormalMultilinearSeries.coeff, constFormalMultilinearSeries_apply_zero]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; rw [← hm]
      simp [FormalMultilinearSeries.coeff, constFormalMultilinearSeries_apply_succ]
  · obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ (ENNReal.ofReal r₀ : ENNReal) < r := by
      cases r with
      | top => exact ⟨1 / 2, by norm_num, ENNReal.coe_lt_top⟩
      | coe r' =>
        have hr' : 0 < r' := ENNReal.coe_pos.mp hp₂.r_pos
        have hr'pos : (0 : ℝ) < (r' : ℝ) := NNReal.coe_pos.mpr hr'
        refine ⟨(r' : ℝ) / 2, half_pos hr'pos, ?_⟩
        exact (ENNReal.ofReal_lt_coe_iff (half_pos hr'pos).le).mpr (half_lt_self hr'pos)
    refine hasLaurentExpansion_of_powerSeries _ _
      (max 1 (|Real.log (min 1 r₀)| / (2 * Real.pi) + 1)) fun τ hτ ↦ ?_
    have hmin_pos : 0 < min 1 r₀ := lt_min zero_lt_one hr₀_pos
    have hlog_neg : Real.log (min 1 r₀) ≤ 0 := Real.log_nonpos hmin_pos.le (min_le_left _ _)
    have h1 : |Real.log (min 1 r₀)| / (2 * Real.pi) + 1 < τ.im :=
      lt_of_le_of_lt (le_max_right _ _) hτ
    have hq_norm : ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < min 1 r₀ := by
      rw [norm_qParam_eq, ← Real.exp_log hmin_pos, Real.exp_lt_exp]
      have hmul : |Real.log (min 1 r₀)| < τ.im * (2 * Real.pi) :=
        (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp (by linarith)
      rw [abs_of_nonpos hlog_neg] at hmul; linarith
    have hw_ball : Complex.exp (2 * Real.pi * Complex.I * τ) ∈ Metric.eball 0 r := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr
        (lt_of_lt_of_le hq_norm (min_le_right _ _))) hr₀_lt.le
    have hFτ : f τ = F (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
      rw [show Complex.exp (2 * Real.pi * Complex.I * τ) = Function.Periodic.qParam 1 τ by
        simp [Function.Periodic.qParam]]
      exact (UpperHalfPlane.eq_cuspFunction τ one_ne_zero hfper).symm
    rw [hFτ]
    simpa [PowerSeries.coeff_mk, FormalMultilinearSeries.coeff_eq_zero, smul_eq_mul,
      mul_comm (p₂.coeff _)] using hp₂.hasSum hw_ball

/-- Convergent Laurent expansion of `1 / Θ(τ)` at `∞`. -/
theorem hasLaurentExpansion_inv_weightThreeTheta :
    HasLaurentExpansion ((thetaLaurent ℂ)⁻¹) (fun τ ↦ (weightThreeTheta τ)⁻¹) := by
  obtain ⟨Q, hQmul, hQexp⟩ := hasLaurentExpansion_analytic_inv weightThreeTheta_periodic
    weightThreeTheta_mdifferentiable weightThreeTheta_isBoundedAtImInfty
    weightThreeTheta_qExpansion (by simp)
  have hinv_eq : (thetaLaurent ℂ)⁻¹ = ((Q : PowerSeries ℂ) : ℂ⸨X⸩) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [thetaLaurent_def, ← map_mul (HahnSeries.ofPowerSeries ℤ ℂ), hQmul, map_one]
  rwa [hinv_eq]

/-- Convergent Laurent expansion of `1 / t(τ)` at `∞`. -/
theorem hasLaurentExpansion_inv_hauptmodulT :
    HasLaurentExpansion ((tLaurent ℂ)⁻¹) (fun τ ↦ (hauptmodulT τ)⁻¹) := by
  let g : ℍ → ℂ := fun τ ↦ Complex.exp (-2 * Real.pi * Complex.I * τ) * hauptmodulT τ
  let P_g : PowerSeries ℂ := PowerSeries.mk fun m ↦ (tSeries.coeff (m + 1) : ℂ)
  have hPg_laurent :
      ((P_g : PowerSeries ℂ) : ℂ⸨X⸩) = HahnSeries.single (-1 : ℤ) 1 * tLaurent ℂ := by
    ext n; rw [coeff_single_mul, one_mul, tLaurent_def]
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      rw [coeff_ofPowerSeries_natCast, show (n : ℤ) - -1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        coeff_ofPowerSeries_natCast]; simp [P_g]
    · push Not at hn; rw [coeff_ofPowerSeries_of_lt_zero _ _ hn]
      by_cases hn1 : n = -1
      · subst hn1; norm_num
        change 0 = ((tSeries.map (Int.castRingHom ℂ) : PowerSeries ℂ) : ℂ⸨X⸩).coeff ((0 : ℕ) : ℤ)
        rw [coeff_ofPowerSeries_natCast]; simp
      · rw [coeff_ofPowerSeries_of_lt_zero _ _ (by omega)]
  have hg_laurent : HasLaurentExpansion ((P_g : PowerSeries ℂ) : ℂ⸨X⸩) g := by
    rw [hPg_laurent]
    have h1 := hasLaurentExpansion_single_mul (-1 : ℤ) hasLaurentExpansion_hauptmodulT
    refine ⟨h1.choose, fun τ hτ ↦ ?_⟩
    have hexp : Complex.exp (2 * Real.pi * Complex.I * τ) ^ (-1 : ℤ) =
        Complex.exp (-2 * Real.pi * Complex.I * τ) := by
      rw [zpow_neg_one, ← Complex.exp_neg]; congr 1; ring
    simpa [g, hexp] using h1.choose_spec τ hτ
  have hg_per : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) 1 := by
    intro z; simp only [Function.comp_apply, g]
    have hperT := hauptmodulT_periodic z; simp only [Function.comp_apply] at hperT
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      have hT : hauptmodulT ⟨z + 1, hz1⟩ = hauptmodulT ⟨z, hz⟩ := by
        simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz1,
          UpperHalfPlane.ofComplex_apply_of_im_pos hz] using hperT
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz1,
        UpperHalfPlane.ofComplex_apply_of_im_pos hz, mul_add, Complex.exp_add, mul_one,
        show -2 * (Real.pi : ℂ) * Complex.I = (-1 : ℤ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, hT]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz1),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz)]
  have hg_hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      ((fun z : ℂ ↦ Complex.exp (-2 * Real.pi * Complex.I * z)) ∘ UpperHalfPlane.coe *
        hauptmodulT)
    exact ((Differentiable.cexp ((differentiable_const _).mul
      differentiable_id)).mdifferentiable.comp UpperHalfPlane.mdifferentiable_coe).mul
      hauptmodulT_mdifferentiable
  have hg_bdd : UpperHalfPlane.IsBoundedAtImInfty g :=
    isBoundedAtImInfty_of_hasLaurentExpansion hg_laurent
      fun n hn ↦ coeff_ofPowerSeries_of_lt_zero ℂ P_g hn
  have hg_q : UpperHalfPlane.qExpansion 1 g = P_g :=
    HahnSeries.ofPowerSeries_injective
      (hasLaurentExpansion_unique (hasLaurentExpansion_of_qExpansion hg_per hg_hol hg_bdd)
        hg_laurent)
  obtain ⟨Q, hQmul, hQexp⟩ :=
    hasLaurentExpansion_analytic_inv hg_per hg_hol hg_bdd hg_q (by simp [P_g])
  have hX_Pg : PowerSeries.X * P_g = tSeries.map (Int.castRingHom ℂ) := by
    ext m; cases m <;> simp [P_g, PowerSeries.coeff_succ_X_mul]
  have hQ_eq : Q = hSeries.map (Int.castRingHom ℂ) := by
    have h_lhs : (tSeries.map (Int.castRingHom ℂ)) * Q = PowerSeries.X := by
      rw [← hX_Pg, mul_assoc, hQmul, mul_one]
    have h_rhs : (tSeries.map (Int.castRingHom ℂ)) * (hSeries.map (Int.castRingHom ℂ)) =
        PowerSeries.X := by
      rw [← map_mul (PowerSeries.map (Int.castRingHom ℂ)), tSeries_mul_hSeries_eq_X,
        PowerSeries.map_X]
    have hmul := congrArg (Q * ·) h_rhs
    rw [← mul_assoc, mul_comm Q _, h_lhs] at hmul
    ext m; have hm := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [PowerSeries.coeff_succ_X_mul, mul_comm, PowerSeries.coeff_succ_X_mul] at hm; exact hm.symm
  have h_inv_g : HasLaurentExpansion (hLaurent ℂ) (fun τ ↦ (g τ)⁻¹) := by
    rwa [hQ_eq, ← hLaurent_def] at hQexp
  have h_shift := hasLaurentExpansion_single_mul (-1 : ℤ) h_inv_g
  rw [← inv_tLaurent_eq] at h_shift
  refine ⟨h_shift.choose, fun τ hτ ↦ ?_⟩
  have hterm : Complex.exp (2 * Real.pi * Complex.I * τ) ^ (-1 : ℤ) * (g τ)⁻¹ =
      (hauptmodulT τ)⁻¹ := by
    rw [show Complex.exp (2 * Real.pi * Complex.I * τ) ^ (-1 : ℤ) =
        Complex.exp (-2 * Real.pi * Complex.I * τ) by rw [zpow_neg_one, ← Complex.exp_neg]; ring_nf]
    simp only [g, mul_inv]; rw [← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
  convert h_shift.choose_spec τ hτ using 1; exact hterm.symm

/-- Convergent Laurent expansion of `C(τ)` at `∞`. -/
theorem hasLaurentExpansion_formC : HasLaurentExpansion (cLaurent ℂ) formC := by
  have h1 : formC = fun τ ↦ weightThreeTheta τ *
      (Derivative.normalizedDerivOfComplex hauptmodulT τ * (hauptmodulT τ)⁻¹) := by
    ext τ; rw [formC_def, div_eq_mul_inv]
  rw [h1, cLaurent_def, div_eq_mul_inv]
  exact hasLaurentExpansion_mul hasLaurentExpansion_weightThreeTheta
    (hasLaurentExpansion_mul hasLaurentExpansion_normalizedDeriv_hauptmodulT
      hasLaurentExpansion_inv_hauptmodulT)

end Papers.arxiv_2606_15462
