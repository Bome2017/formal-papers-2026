module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Kumar Singh, Abhishek Dhar, Sanjay
   Moudgalya, "Absence of hidden analytic conserved quantities in harmonically confined rods",
   arXiv:2607.18872 (v2), https://arxiv.org/abs/2607.18872v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18872.AnalyticCounterexample
public import Papers.arxiv_2607_18872.Defs
public import Papers.arxiv_2607_18872.FreeMotion
public import Papers.arxiv_2607_18872.HardRods
public import Papers.arxiv_2607_18872.PointParticles
public import Papers.arxiv_2607_18872.SMED
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Globally Real-Analytic Conserved Quantities for Hard Rods (`arXiv:2607.18872v2`)

Formalizes the globally real-analytic (`AnalyticOnNhd ℝ ... Set.univ`) counterparts of Section 6
(`\label{lem:collisions}`, and Eq. (12) in `main2_copy_.tex:458-461`,
`496-502`, `1046-1188`) of Singh, Dhar, and Moudgalya (`arXiv:2607.18872v2`):
1. Taylor polynomials `taylorPolyAtZero` and formal Taylor power series `taylorPowerSeries` at the
   origin `0`, symmetry intertwining (`taylorPolyAtZero_comp_clm`), uniqueness
   (`eq_of_analyticOnNhd_taylorPolyAtZero_eq`), and
   `taylorPolyAtZero_localAnalyticCounterexample_two`.
2. Globally real-analytic Lemma 6.1 (`lemma_nonzero_contactDist_mom_swap_analytic` and
   `lemma_nonzero_length_mom_swap_analytic`) via polar rotation in relative coordinates,
   irrational angle density, and analytic continuation.
3. Globally real-analytic Theorem 6.2 (`theorem_hard_rods_analytic`) and Eq. (12) iff
   characterization (`hard_rods_analytic_conserved_iff`). Complex entire counterparts and the
   non-polynomial witnesses `expTotalEnergyFn 3`, `expTotalEnergyFnC 3` reside in
   `Papers.arxiv_2607_18872.EntireHardRods`.
-/

namespace Papers.arxiv_2607_18872

open scoped BigOperators Topology

public section

/-! ## 1. Taylor polynomials and formal power series at the origin -/

/-- Degree-`k` Taylor polynomial of `Q : PhaseSpace N → ℂ` at the origin `0`, realized as a
homogeneous polynomial of degree `k` in `PhasePoly N`. -/
noncomputable def taylorPolyAtZero {N : ℕ} (Q : PhaseSpace N → ℂ) (k : ℕ) : PhasePoly N :=
  ((k.factorial : ℝ)⁻¹ : ℂ) •
    ∑ f : Fin k → PhaseVar N,
      MvPolynomial.C (iteratedFDeriv ℝ k Q 0 fun i => Pi.single (f i) 1) *
        ∏ i : Fin k, MvPolynomial.X (f i)

theorem taylorPolyAtZero_def {N : ℕ} (Q : PhaseSpace N → ℂ) (k : ℕ) :
    taylorPolyAtZero Q k =
      ((k.factorial : ℝ)⁻¹ : ℂ) •
        ∑ f : Fin k → PhaseVar N,
          MvPolynomial.C (iteratedFDeriv ℝ k Q 0 fun i => Pi.single (f i) 1) *
            ∏ i : Fin k, MvPolynomial.X (f i) := by rfl

/-- The degree-`k` Taylor polynomial at `0` is homogeneous of degree `k`. -/
theorem taylorPolyAtZero_isHomogeneous {N : ℕ} (Q : PhaseSpace N → ℂ) (k : ℕ) :
    (taylorPolyAtZero Q k).IsHomogeneous k := by
  rw [taylorPolyAtZero_def, MvPolynomial.smul_eq_C_mul]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ k fun f _ => ?_
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin k => MvPolynomial.X (f i)) (fun _ => 1)
    fun i _ => MvPolynomial.isHomogeneous_X ℂ (f i)

/-- Formal Taylor power series of `Q : PhaseSpace N → ℂ` at the origin `0`. -/
noncomputable def taylorPowerSeries {N : ℕ} (Q : PhaseSpace N → ℂ) : PhasePowerSeries N :=
  fun d => (taylorPolyAtZero Q d.degree).coeff d

theorem taylorPowerSeries_def {N : ℕ} (Q : PhaseSpace N → ℂ) :
    taylorPowerSeries Q = fun d => (taylorPolyAtZero Q d.degree).coeff d := by rfl

@[simp]
theorem homogeneousComponentPolynomial_taylorPowerSeries {N : ℕ} (Q : PhaseSpace N → ℂ)
    (k : ℕ) :
    MvPowerSeries.homogeneousComponentPolynomial k (taylorPowerSeries Q) =
      taylorPolyAtZero Q k := by
  apply MvPolynomial.coe_inj.mp
  rw [MvPowerSeries.coe_homogeneousComponentPolynomial]
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent, MvPolynomial.coeff_coe]
  by_cases hd : d.degree = k
  · subst hd; rw [ite_eq_left_iff.mpr fun h => absurd rfl h]; rfl
  · rw [ite_eq_right_iff.mpr fun h => absurd h hd]
    exact ((taylorPolyAtZero_isHomogeneous Q k).coeff_eq_zero hd).symm

private lemma phaseSpace_eq_sum_single {N : ℕ} (u : PhaseSpace N) :
    u = ∑ j : PhaseVar N, u j • Pi.single j (1 : ℝ) := by
  ext x; simp [Finset.sum_apply, Pi.single_apply]

/-- Evaluation of `taylorPolyAtZero Q k` at `toComplexPhase u` equals the `k`-th term of any
power series expansion of `Q` at `0`. -/
theorem eval_toComplexPhase_taylorPolyAtZero {N : ℕ} {Q : PhaseSpace N → ℂ}
    {p : FormalMultilinearSeries ℝ (PhaseSpace N) ℂ} (hp : HasFPowerSeriesAt Q p 0)
    (u : PhaseSpace N) (k : ℕ) :
    MvPolynomial.eval (toComplexPhase u) (taylorPolyAtZero Q k) = p k (fun _ => u) := by
  rw [taylorPolyAtZero_def, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum]
  have hsum :
      (∑ f : Fin k → PhaseVar N,
        MvPolynomial.eval (toComplexPhase u)
          (MvPolynomial.C (iteratedFDeriv ℝ k Q 0 fun i => Pi.single (f i) 1) *
            ∏ i : Fin k, MvPolynomial.X (f i))) =
        iteratedFDeriv ℝ k Q 0 (fun _ => u) := by
    conv_rhs =>
      rw [show (fun _ : Fin k => u) = fun _ : Fin k => ∑ j : PhaseVar N, u j • Pi.single j (1 : ℝ)
        from funext fun _ => phaseSpace_eq_sum_single u]
      rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    simp_rw [MvPolynomial.eval_X, toComplexPhase_apply]
    rw [ContinuousMultilinearMap.map_smul_univ]
    change (iteratedFDeriv ℝ k Q 0 fun i => Pi.single (f i) 1) * ∏ i : Fin k, (u (f i) : ℂ) =
      (∏ i : Fin k, u (f i)) • (iteratedFDeriv ℝ k Q 0 fun i => Pi.single (f i) 1)
    rw [Complex.real_smul, Complex.ofReal_prod, mul_comm]
  rw [hsum]
  rcases hp with ⟨r, hr⟩
  have hiter : iteratedFDeriv ℝ k Q 0 (fun _ => u) =
      (k.factorial : ℂ) * p k (fun _ => u) := by
    rw [hr.iteratedFDeriv_eq_sum_of_completeSpace (fun _ => u), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hcancel : ((k.factorial : ℝ)⁻¹ : ℂ) * (k.factorial : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [hiter, ← mul_assoc, hcancel, one_mul]

/-- A complex polynomial in `PhasePoly N` vanishing on all real phase-space points is `0`. -/
theorem mvPolynomial_eq_zero_of_eval_toComplexPhase_eq_zero {N : ℕ} {P : PhasePoly N}
    (h : ∀ v : PhaseSpace N, MvPolynomial.eval (toComplexPhase v) P = 0) : P = 0 := by
  let s : PhaseVar N → Set ℂ := fun _ => Set.range Complex.ofReal
  have hs : ∀ i, (s i).Infinite := fun _ => Set.infinite_range_of_injective Complex.ofReal_injective
  refine MvPolynomial.funext_set s hs fun x hx => ?_
  choose v hv' using fun j : PhaseVar N => hx j (Set.mem_univ j)
  rw [show x = toComplexPhase v from
      funext fun j => (hv' j).symm.trans (toComplexPhase_apply v j).symm,
    h v, map_zero]

/-- Intertwining of `taylorPolyAtZero` under a continuous linear map `L` and an algebra
homomorphism `A` satisfying `eval (toComplexPhase u) (A P) = eval (toComplexPhase (L u)) P`. -/
theorem taylorPolyAtZero_comp_clm {N : ℕ} (L : PhaseSpace N →L[ℝ] PhaseSpace N)
    (A : PhasePoly N →ₐ[ℂ] PhasePoly N)
    (hLA : ∀ (u : PhaseSpace N) (P : PhasePoly N),
      MvPolynomial.eval (toComplexPhase u) (A P) = MvPolynomial.eval (toComplexPhase (L u)) P)
    {Q : PhaseSpace N → ℂ} (hQ : AnalyticAt ℝ Q 0) (k : ℕ) :
    taylorPolyAtZero (fun v => Q (L v)) k = A (taylorPolyAtZero Q k) := by
  rcases hQ with ⟨p, hp⟩
  have hpL : HasFPowerSeriesAt (fun v => Q (L v)) (p.compContinuousLinearMap L) 0 :=
    (by simpa only [map_zero] using hp : HasFPowerSeriesAt Q p (L 0)).compContinuousLinearMap
  apply sub_eq_zero.mp
  refine mvPolynomial_eq_zero_of_eval_toComplexPhase_eq_zero fun u => ?_
  rw [map_sub, eval_toComplexPhase_taylorPolyAtZero hpL u k, hLA u,
    eval_toComplexPhase_taylorPolyAtZero hp (L u) k,
    FormalMultilinearSeries.compContinuousLinearMap_apply]
  exact sub_self (p k fun _ => L u)

/-- Two globally real-analytic functions on `PhaseSpace N` with identical Taylor polynomials at `0`
are equal everywhere. -/
theorem eq_of_analyticOnNhd_taylorPolyAtZero_eq {N : ℕ} {Q₁ Q₂ : PhaseSpace N → ℂ}
    (hQ₁ : AnalyticOnNhd ℝ Q₁ Set.univ) (hQ₂ : AnalyticOnNhd ℝ Q₂ Set.univ)
    (h : ∀ k : ℕ, taylorPolyAtZero Q₁ k = taylorPolyAtZero Q₂ k) : Q₁ = Q₂ := by
  rcases hQ₁ 0 (Set.mem_univ 0) with ⟨p₁, r₁, hp₁⟩
  rcases hQ₂ 0 (Set.mem_univ 0) with ⟨p₂, r₂, hp₂⟩
  have hterm : ∀ (u : PhaseSpace N) (k : ℕ), p₁ k (fun _ => u) = p₂ k (fun _ => u) := fun u k => by
    rw [← eval_toComplexPhase_taylorPolyAtZero hp₁.hasFPowerSeriesAt u k, h k,
      eval_toComplexPhase_taylorPolyAtZero hp₂.hasFPowerSeriesAt u k]
  have heq : Q₁ =ᶠ[𝓝 (0 : PhaseSpace N)] Q₂ := by
    filter_upwards [Metric.eball_mem_nhds (0 : PhaseSpace N) (lt_min hp₁.r_pos hp₂.r_pos)]
      with u hu
    have hs1 : HasSum (fun k : ℕ => p₁ k fun _ => u) (Q₁ u) := by
      simpa only [zero_add] using hp₁.hasSum (Metric.eball_subset_eball (min_le_left _ _) hu)
    have hs2 : HasSum (fun k : ℕ => p₂ k fun _ => u) (Q₂ u) := by
      simpa only [zero_add] using hp₂.hasSum (Metric.eball_subset_eball (min_le_right _ _) hu)
    exact hs1.unique (by simpa only [hterm u] using hs2)
  exact hQ₁.eq_of_eventuallyEq hQ₂ heq

/-- The degree-`2` Taylor polynomial of `localAnalyticCounterexample` at `0` equals
`xVar 0 ^ 2 + pVar 0 ^ 2`, which does not lie in `energySubalgebra 3`. -/
theorem taylorPolyAtZero_localAnalyticCounterexample_two :
    taylorPolyAtZero localAnalyticCounterexample 2 = xVar 0 ^ 2 + pVar 0 ^ 2 ∧
      taylorPolyAtZero localAnalyticCounterexample 2 ∉ energySubalgebra 3 := by
  let L0 : PhaseSpace 3 →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (Sum.inl (0 : Fin 3)))
  let L1 : PhaseSpace 3 →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (Sum.inr (0 : Fin 3)))
  let B : PhaseSpace 3 [×2]→L[ℝ] ℂ :=
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 2 ℂ).compContinuousLinearMap (fun _ => L0) +
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 2 ℂ).compContinuousLinearMap (fun _ => L1)
  let p : FormalMultilinearSeries ℝ (PhaseSpace 3) ℂ := fun n => if h : n = 2 then h ▸ B else 0
  let Q0 : PhaseSpace 3 → ℂ := fun v => ((v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 : ℝ) : ℂ)
  have hBall : HasFPowerSeriesOnBall Q0 p 0 ⊤ := by
    refine ⟨?_, WithTop.top_pos, fun {y} _ => ?_⟩
    · rw [p.radius_eq_top_of_forall_image_add_eq_zero 3 fun n => by simp [p]]
    · have hsum : HasSum (fun n => p n fun _ => y) (p 2 fun _ => y) :=
        hasSum_single 2 fun n hn => by simp [p, hn]
      rwa [show (p 2 fun _ => y) = Q0 (0 + y) by simp [p, B, L0, L1, Q0, sq]] at hsum
  have hcontE : Continuous (energyFn (N := 3)) := by
    rw [show energyFn (N := 3) =
        fun v => ∑ i : Fin 3, (v (Sum.inl i) ^ 2 + v (Sum.inr i) ^ 2) from
      funext fun v => energyFn_def v]
    simp only [Fin.sum_univ_three]
    exact ((((continuous_apply (Sum.inl 0)).pow 2).add
        ((continuous_apply (Sum.inr 0)).pow 2)).add
      (((continuous_apply (Sum.inl 1)).pow 2).add
        ((continuous_apply (Sum.inr 1)).pow 2))).add
      (((continuous_apply (Sum.inl 2)).pow 2).add ((continuous_apply (Sum.inr 2)).pow 2))
  have heq : Q0 =ᶠ[𝓝 (0 : PhaseSpace 3)] localAnalyticCounterexample := by
    have hE0 : energyFn (0 : PhaseSpace 3) < 1 := by simp [energyFn_def]
    filter_upwards [(hcontE.isOpen_preimage _ isOpen_Iio).mem_nhds hE0] with v hv
    have hv' : energyFn v < 1 := hv
    have hloc := localAnalyticCounterexample_def v
    rw [hloc, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hpLoc : HasFPowerSeriesAt localAnalyticCounterexample p 0 :=
    hBall.hasFPowerSeriesAt.congr heq
  have hpoly : taylorPolyAtZero localAnalyticCounterexample 2 = xVar 0 ^ 2 + pVar 0 ^ 2 := by
    apply sub_eq_zero.mp
    refine mvPolynomial_eq_zero_of_eval_toComplexPhase_eq_zero fun u => ?_
    rw [map_sub, eval_toComplexPhase_taylorPolyAtZero hpLoc u 2, map_add, map_pow, map_pow,
      eval_toComplexPhase_xVar, eval_toComplexPhase_pVar]
    simp [p, B, L0, L1, sq]
  refine ⟨hpoly, fun hmem => ?_⟩
  rw [hpoly] at hmem
  have hswap := (isMomPermInvariant_iff _).mp
    (smed_conserved_of_mem_energySubalgebra hmem).2.1 (Equiv.swap (0 : Fin 3) 1)
  have hev := congrArg (MvPolynomial.eval fun x : PhaseVar 3 =>
    if x = Sum.inr (0 : Fin 3) then (1 : ℂ) else 0) hswap
  rw [map_add, map_pow, map_pow, map_add, map_pow, map_pow, momPermAction_xVar,
    momPermAction_pVar] at hev
  simp [Equiv.swap_apply_left, xVar_def, pVar_def] at hev

/-! ## 2. Globally real-analytic Lemma 6.1 -/

private noncomputable def pairDx {N : ℕ} (k j : Fin N) (v : PhaseSpace N) : ℝ :=
  v (Sum.inl j) - v (Sum.inl k)

private noncomputable def pairDp {N : ℕ} (k j : Fin N) (v : PhaseSpace N) : ℝ :=
  v (Sum.inr j) - v (Sum.inr k)

private noncomputable def pairRad {N : ℕ} (k j : Fin N) (v : PhaseSpace N) : ℝ :=
  √(pairDx k j v ^ 2 + pairDp k j v ^ 2)

private lemma continuous_pairDx {N : ℕ} (k j : Fin N) : Continuous (pairDx k j) :=
  (continuous_apply (Sum.inl j)).sub (continuous_apply (Sum.inl k))

private lemma continuous_pairDp {N : ℕ} (k j : Fin N) : Continuous (pairDp k j) :=
  (continuous_apply (Sum.inr j)).sub (continuous_apply (Sum.inr k))

private lemma continuous_pairRad {N : ℕ} (k j : Fin N) : Continuous (pairRad k j) :=
  (((continuous_pairDx k j).pow 2).add ((continuous_pairDp k j).pow 2)).sqrt

private noncomputable def rotPairPt {N : ℕ} (k j : Fin N) (v : PhaseSpace N)
    (r ψ : ℝ) : PhaseSpace N
  | Sum.inl i =>
    if i = k then (v (Sum.inl k) + v (Sum.inl j) - r * Real.cos ψ) / 2
    else if i = j then (v (Sum.inl k) + v (Sum.inl j) + r * Real.cos ψ) / 2
    else v (Sum.inl i)
  | Sum.inr i =>
    if i = k then (v (Sum.inr k) + v (Sum.inr j) - r * Real.sin ψ) / 2
    else if i = j then (v (Sum.inr k) + v (Sum.inr j) + r * Real.sin ψ) / 2
    else v (Sum.inr i)

private lemma continuous_rotPairPt {N : ℕ} (k j : Fin N) (v : PhaseSpace N) (r : ℝ) :
    Continuous (fun ψ => rotPairPt k j v r ψ) := by
  rw [continuous_pi_iff]; intro x; cases x <;> dsimp only [rotPairPt] <;> split_ifs <;> fun_prop

private lemma rotPairPt_self {N : ℕ} {k j : Fin N} (hkj : k ≠ j) (v : PhaseSpace N)
    {r ϕ : ℝ} (hcos : r * Real.cos ϕ = pairDx k j v) (hsin : r * Real.sin ϕ = pairDp k j v) :
    rotPairPt k j v r ϕ = v := by
  ext x
  cases x with
  | inl i =>
    dsimp only [rotPairPt]
    split_ifs with hik hij
    · subst hik; rw [hcos, pairDx]; ring
    · subst hij; rw [hcos, pairDx]; ring
    · rfl
  | inr i =>
    dsimp only [rotPairPt]
    split_ifs with hik hij
    · subst hik; rw [hsin, pairDp]; ring
    · subst hij; rw [hsin, pairDp]; ring
    · rfl

private lemma adjMomSwapVec_rotPairPt {N : ℕ} (n : ℕ) (hn : n + 1 < N) (v : PhaseSpace N)
    (r ψ : ℝ) :
    adjMomSwapVec n hn (rotPairPt ⟨n, by omega⟩ ⟨n + 1, hn⟩ v r ψ) =
      rotPairPt ⟨n, by omega⟩ ⟨n + 1, hn⟩ v r (-ψ) := by
  let k : Fin N := ⟨n, by omega⟩
  let j : Fin N := ⟨n + 1, hn⟩
  have hkj : k ≠ j := fun h => by have hv := congrArg Fin.val h; simp [k, j] at hv
  change adjMomSwapVec n hn (rotPairPt k j v r ψ) = rotPairPt k j v r (-ψ)
  ext x
  cases x with
  | inl i => rw [adjMomSwapVec_eq_momPermVec, momPermVec_inl]; simp [rotPairPt]
  | inr i =>
    rw [adjMomSwapVec_eq_momPermVec, momPermVec_inr]
    change rotPairPt k j v r ψ (Sum.inr (Equiv.swap k j i)) = rotPairPt k j v r (-ψ) (Sum.inr i)
    dsimp only [rotPairPt]
    rw [Real.sin_neg]
    by_cases hik : i = k
    · subst hik; rw [Equiv.swap_apply_left]; simp only [hkj.symm, ↓reduceIte]; ring
    · by_cases hij : i = j
      · subst hij; rw [Equiv.swap_apply_right]; simp only [hkj.symm, ↓reduceIte]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne hik hij]; simp only [hik, hij, ↓reduceIte]

private lemma u1Vec_rotPairPt {N : ℕ} {k j : Fin N} (hkj : k ≠ j) (θ : ℝ) (v : PhaseSpace N)
    (r ψ : ℝ) :
    u1Vec θ (rotPairPt k j v r ψ) = rotPairPt k j (u1Vec θ v) r (ψ - θ) := by
  ext x
  cases x with
  | inl i =>
    by_cases hik : i = k
    · subst hik; simp only [u1Vec_inl, rotPairPt, ↓reduceIte, Real.cos_sub]; ring
    · by_cases hij : i = j
      · subst hij; simp only [u1Vec_inl, rotPairPt, hkj.symm, ↓reduceIte, Real.cos_sub]; ring
      · simp only [u1Vec_inl, rotPairPt, hik, hij, ↓reduceIte]
  | inr i =>
    by_cases hik : i = k
    · subst hik; simp only [u1Vec_inr, rotPairPt, ↓reduceIte, Real.sin_sub]; ring
    · by_cases hij : i = j
      · subst hij; simp only [u1Vec_inr, rotPairPt, hkj.symm, ↓reduceIte, Real.sin_sub]; ring
      · simp only [u1Vec_inr, rotPairPt, hik, hij, ↓reduceIte]

private lemma collisionSubstVec_fixed_of_diff {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ)
    {w : PhaseSpace N} (hw : w (Sum.inl ⟨n + 1, hn⟩) - w (Sum.inl ⟨n, by omega⟩) = b) :
    collisionSubstVec n hn b w = w := by
  ext x
  cases x with
  | inl i =>
    rw [collisionSubstVec_inl]
    split_ifs with hi
    · subst hi; linarith
    · rfl
  | inr i => rw [collisionSubstVec_inr]

private lemma mom_swap_at_irrational_angle {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N)
    {Q : PhaseSpace N → ℂ} (hQ_cont : Continuous Q) (hU1 : IsU1InvariantFn Q)
    (hColl : IsPairCollisionConservedFn a n hn Q) (v : PhaseSpace N)
    (hvU : contactDist a n hn ^ 2 <
      pairDx ⟨n, by omega⟩ ⟨n + 1, hn⟩ v ^ 2 + pairDp ⟨n, by omega⟩ ⟨n + 1, hn⟩ v ^ 2)
    (hirr : Irrational
      (Real.arccos (contactDist a n hn / pairRad ⟨n, by omega⟩ ⟨n + 1, hn⟩ v) / Real.pi)) :
    Q (adjMomSwapVec n hn v) = Q v := by
  let b := contactDist a n hn
  let k : Fin N := ⟨n, by omega⟩
  let j : Fin N := ⟨n + 1, hn⟩
  have hkj : k ≠ j := fun h => by have hv := congrArg Fin.val h; simp [k, j] at hv
  let r := pairRad k j v
  have hr_sq : r ^ 2 = pairDx k j v ^ 2 + pairDp k j v ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg b) hvU)
  have hbr_abs : |b / r| ≤ 1 := by
    have hsq : |b| < |r| := sq_lt_sq.mp (by rw [hr_sq]; exact hvU)
    rw [abs_of_pos hr_pos] at hsq
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    exact hsq.le
  let α := Real.arccos (b / r)
  have hcos_α : Real.cos α = b / r := Real.cos_arccos (abs_le.mp hbr_abs).1 (abs_le.mp hbr_abs).2
  let z : ℂ := (pairDx k j v : ℂ) + (pairDp k j v : ℂ) * Complex.I
  have hnorm_z : ‖z‖ = r := by
    have hsq : ‖z‖ ^ 2 = pairDx k j v ^ 2 + pairDp k j v ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, sq]
    rw [← Real.sqrt_sq (norm_nonneg z), hsq]; rfl
  let ϕ := z.arg
  have hcos_ϕ : r * Real.cos ϕ = pairDx k j v := by
    rw [← hnorm_z, Complex.norm_mul_cos_arg]; simp [z]
  have hsin_ϕ : r * Real.sin ϕ = pairDp k j v := by
    rw [← hnorm_z, Complex.norm_mul_sin_arg]; simp [z]
  let g : ℝ → ℂ := fun ψ => Q (rotPairPt k j v r ψ)
  have hg_shift : ∀ ψ : ℝ, g (ψ - 2 * α) = g ψ := fun ψ => by
    let w := u1Vec (ψ - α) (rotPairPt k j v r ψ)
    have hw_eq : w = rotPairPt k j (u1Vec (ψ - α) v) r α := by
      simp only [w, u1Vec_rotPairPt hkj, sub_sub_cancel]
    have hdiff : w (Sum.inl j) - w (Sum.inl k) = b := by
      rw [hw_eq]; dsimp only [rotPairPt]
      simp only [hkj.symm, ↓reduceIte]
      have hrb : r * Real.cos α = b := by rw [hcos_α, mul_div_cancel₀ _ hr_pos.ne']
      linarith
    have hw_coll := (isPairCollisionConservedFn_iff a n hn Q).mp hColl w
    rw [collisionSubstVec_fixed_of_diff n hn b hdiff] at hw_coll
    have hadj : adjMomSwapVec n hn w = u1Vec (ψ - α) (rotPairPt k j v r (ψ - 2 * α)) := by
      rw [hw_eq, adjMomSwapVec_rotPairPt, u1Vec_rotPairPt hkj, show ψ - 2 * α - (ψ - α) =
        -α by ring]
    rw [hadj] at hw_coll
    have hL := (isU1InvariantFn_iff Q).mp hU1 (ψ - α) (rotPairPt k j v r (ψ - 2 * α))
    have hR := (isU1InvariantFn_iff Q).mp hU1 (ψ - α) (rotPairPt k j v r ψ)
    change g (ψ - 2 * α) = g ψ; dsimp only [g]; rw [← hL, ← hR, hw_coll]
  let S : AddSubgroup ℝ := AddSubgroup.closure {2 * α, 2 * Real.pi}
  have hS : ∀ t ∈ S, ∀ ψ : ℝ, g (ψ + t) = g ψ := fun t ht => by
    refine AddSubgroup.closure_induction ?_ (fun ψ => by simp)
      (fun x y _ _ hx hy ψ => by rw [← add_assoc, hy, hx])
      (fun x _ hx ψ => (hx (ψ + -x)).symm.trans (by simp)) ht
    rintro t (rfl | rfl) ψ
    · simpa [add_sub_cancel_right] using (hg_shift (ψ + 2 * α)).symm
    · simp only [g]; congr 1; ext x; cases x <;> simp [rotPairPt]
  have hS_dense : Dense (S : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, mul_div_mul_left _ _ (by norm_num)]; exact hirr
  let H : Set ℝ := {t : ℝ | g (ϕ + t) = g ϕ}
  have hH_closed : IsClosed H :=
    isClosed_eq ((hQ_cont.comp (continuous_rotPairPt k j v r)).comp
      (continuous_const.add continuous_id)) continuous_const
  have hneg : g (-ϕ) = g ϕ := by
    have hmem : -2 * ϕ ∈ H := hH_closed.closure_eq ▸
      closure_mono (fun t ht => hS t ht ϕ) (hS_dense.closure_eq ▸ Set.mem_univ (-2 * ϕ))
    change g (ϕ + -2 * ϕ) = g ϕ at hmem
    rwa [show ϕ + -2 * ϕ = -ϕ by ring] at hmem
  calc Q (adjMomSwapVec n hn v)
      = Q (adjMomSwapVec n hn (rotPairPt k j v r ϕ)) := by rw [rotPairPt_self hkj v hcos_ϕ hsin_ϕ]
    _ = Q (rotPairPt k j v r (-ϕ)) := by rw [adjMomSwapVec_rotPairPt]
    _ = g (-ϕ) := rfl
    _ = g ϕ := hneg
    _ = Q v := by rw [show g ϕ = Q (rotPairPt k j v r ϕ) from rfl,
        rotPairPt_self hkj v hcos_ϕ hsin_ϕ]

private lemma dense_irrational_angles {N : ℕ} (n : ℕ) (hn : n + 1 < N) {b : ℝ} (hb : b ≠ 0) :
    let k : Fin N := ⟨n, by omega⟩
    let j : Fin N := ⟨n + 1, hn⟩
    let U : Set (PhaseSpace N) := {v | b ^ 2 < pairDx k j v ^ 2 + pairDp k j v ^ 2}
    U ⊆ closure {v ∈ U | Irrational (Real.arccos (b / pairRad k j v) / Real.pi)} := by
  intro k j U v₀ hv₀
  have hv₀' : b ^ 2 < pairDx k j v₀ ^ 2 + pairDp k j v₀ ^ 2 := hv₀
  have hkj : k ≠ j := fun h => by have hv := congrArg Fin.val h; simp [k, j] at hv
  let w₀ : PhaseSpace N :=
    Pi.single (Sum.inl j) (pairDx k j v₀) + Pi.single (Sum.inr j) (pairDp k j v₀)
  let γ : ℝ → PhaseSpace N := fun t => v₀ + t • w₀
  have hdx : ∀ t : ℝ, pairDx k j (γ t) = (1 + t) * pairDx k j v₀ := fun t => by
    simp only [pairDx, γ, Pi.add_apply, Pi.smul_apply, w₀, Pi.single_apply, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte, smul_eq_mul, add_zero, hkj]; ring
  have hdp : ∀ t : ℝ, pairDp k j (γ t) = (1 + t) * pairDp k j v₀ := fun t => by
    simp only [pairDp, γ, Pi.add_apply, Pi.smul_apply, w₀, Pi.single_apply, Sum.inr.injEq,
      reduceCtorEq, ↓reduceIte, smul_eq_mul, zero_add, hkj]; ring
  have hrad : ∀ t : ℝ, 0 ≤ t → pairRad k j (γ t) = (1 + t) * pairRad k j v₀ := fun t ht => by
    simp only [pairRad, hdx, hdp]
    rw [show ((1 + t) * pairDx k j v₀) ^ 2 + ((1 + t) * pairDp k j v₀) ^ 2 =
        (1 + t) ^ 2 * (pairDx k j v₀ ^ 2 + pairDp k j v₀ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hr₀_pos : 0 < pairRad k j v₀ := Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg b) hv₀')
  have hγU : ∀ t : ℝ, 0 ≤ t → γ t ∈ U := fun t ht => by
    change b ^ 2 < pairDx k j (γ t) ^ 2 + pairDp k j (γ t) ^ 2
    rw [hdx t, hdp t, show ((1 + t) * pairDx k j v₀) ^ 2 + ((1 + t) * pairDp k j v₀) ^ 2 =
        (1 + t) ^ 2 * (pairDx k j v₀ ^ 2 + pairDp k j v₀ ^ 2) by ring]
    have h1 : 1 ≤ (1 + t) ^ 2 := by nlinarith
    nlinarith [hv₀', h1]
  have hbr₀ : |b| < pairRad k j v₀ := by
    have hsq : b ^ 2 < pairRad k j v₀ ^ 2 := by
      rwa [pairRad, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    simpa [abs_of_pos hr₀_pos] using sq_lt_sq.mp hsq
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min 1 (ε / (2 * (‖w₀‖ + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  let φ : ℝ → ℝ := fun t => Real.arccos (b / pairRad k j (γ t)) / Real.pi
  have hcont_γ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hcont_φ : ContinuousOn φ (Set.Icc 0 δ) :=
    (ContinuousOn.arccos (continuousOn_const.div
      ((continuous_pairRad k j).comp hcont_γ).continuousOn
      fun t ht => by
        dsimp only [Function.comp_apply]
        rw [hrad t ht.1]; exact mul_ne_zero (by linarith [ht.1]) hr₀_pos.ne')).div_const _
  have hφ_ne : φ 0 ≠ φ δ := by
    have hrad0 : pairRad k j (γ 0) = pairRad k j v₀ := by simpa using hrad 0 le_rfl
    have hradδ : pairRad k j (γ δ) = (1 + δ) * pairRad k j v₀ := hrad δ hδ_pos.le
    have hrδ_gt : pairRad k j v₀ < pairRad k j (γ δ) := by rw [hradδ]; nlinarith
    have hrδ_pos : 0 < pairRad k j (γ δ) := lt_trans hr₀_pos hrδ_gt
    rcases lt_or_gt_of_ne hb with hbneg | hbpos
    · have h1 : -1 ≤ b / pairRad k j (γ 0) := by
        rw [hrad0, le_div_iff₀ hr₀_pos]; linarith [(abs_lt.mp hbr₀).1]
      have h2 : b / pairRad k j (γ δ) ≤ 1 := by rw [div_le_one hrδ_pos]; linarith
      have hlt : b / pairRad k j (γ 0) < b / pairRad k j (γ δ) := by
        rw [hrad0, div_lt_div_iff₀ hr₀_pos hrδ_pos]; exact mul_lt_mul_of_neg_left hrδ_gt hbneg
      exact ne_of_gt (div_lt_div_of_pos_right (Real.strictAntiOn_arccos
        ⟨h1, by rw [hrad0]; linarith [div_neg_of_neg_of_pos hbneg hr₀_pos]⟩
        ⟨by linarith [h1, hlt], h2⟩ hlt) Real.pi_pos)
    · have h1 : -1 ≤ b / pairRad k j (γ δ) := by rw [le_div_iff₀ hrδ_pos]; linarith
      have h2 : b / pairRad k j (γ 0) ≤ 1 := by
        rw [hrad0, div_le_one hr₀_pos]; linarith [(abs_lt.mp hbr₀).2]
      have hlt : b / pairRad k j (γ δ) < b / pairRad k j (γ 0) := by
        rw [hrad0, div_lt_div_iff₀ hrδ_pos hr₀_pos]; exact mul_lt_mul_of_pos_left hrδ_gt hbpos
      exact ne_of_lt (div_lt_div_of_pos_right (Real.strictAntiOn_arccos
        ⟨h1, by linarith [hlt, h2]⟩ ⟨by linarith [h1, hlt], h2⟩ hlt) Real.pi_pos)
  have hmem : ∃ t ∈ Set.Icc 0 δ, Irrational (φ t) := by
    rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
    · obtain ⟨q, hq_irr, hq1, hq2⟩ := exists_irrational_btwn hlt
      obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc hδ_pos.le hcont_φ ⟨hq1.le, hq2.le⟩
      exact ⟨t, ht, hqt ▸ hq_irr⟩
    · obtain ⟨q, hq_irr, hq1, hq2⟩ := exists_irrational_btwn hgt
      obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc' hδ_pos.le hcont_φ ⟨hq1.le, hq2.le⟩
      exact ⟨t, ht, hqt ▸ hq_irr⟩
  obtain ⟨t, ht, ht_irr⟩ := hmem
  refine ⟨γ t, ⟨hγU t ht.1, ht_irr⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, show γ t - v₀ = t • w₀ from add_sub_cancel_left v₀ (t • w₀),
    norm_smul, Real.norm_of_nonneg ht.1]
  have hδ_le : δ ≤ ε / (2 * (‖w₀‖ + 1)) := min_le_right _ _
  calc t * ‖w₀‖ ≤ δ * ‖w₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ ≤ (ε / (2 * (‖w₀‖ + 1))) * ‖w₀‖ := mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg w₀]

/-- Globally real-analytic Lemma 6.1: whenever the contact distance
`b_n = (a_n + a_{n+1}) / 2` is nonzero, any globally real-analytic `U(1)`-invariant function
satisfying the pair `(n, n + 1)` elastic collision condition is invariant under exchanging the
momenta of rods `n` and `n + 1`. -/
theorem lemma_nonzero_contactDist_mom_swap_analytic {N : ℕ} (a : Fin N → ℝ)
    (n : ℕ) (hn : n + 1 < N) (hb : contactDist a n hn ≠ 0)
    {Q : PhaseSpace N → ℂ} (hAnal : AnalyticOnNhd ℝ Q Set.univ)
    (hU1 : IsU1InvariantFn Q) (hColl : IsPairCollisionConservedFn a n hn Q) :
    ∀ v : PhaseSpace N, Q (adjMomSwapVec n hn v) = Q v := by
  let b := contactDist a n hn
  let k : Fin N := ⟨n, by omega⟩
  let j : Fin N := ⟨n + 1, hn⟩
  have hkj : k ≠ j := fun h => by have hv := congrArg Fin.val h; simp [k, j] at hv
  let U : Set (PhaseSpace N) := {v | b ^ 2 < pairDx k j v ^ 2 + pairDp k j v ^ 2}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (((continuous_pairDx k j).pow 2).add ((continuous_pairDp k j).pow 2))
  have hQ_cont : Continuous Q :=
    continuous_iff_continuousAt.mpr fun v => (hAnal v (Set.mem_univ v)).continuousAt
  let Z : Set (PhaseSpace N) := {v : PhaseSpace N | Q (adjMomSwapVec n hn v) = Q v}
  have hZ_closed : IsClosed Z := by
    rw [show Z = {v | Q (adjMomSwapLin N n hn v) = Q v} from by
      ext v; simp [Z, adjMomSwapLin_apply]]
    exact isClosed_eq (hQ_cont.comp (adjMomSwapLin N n hn).continuous) hQ_cont
  have hUZ : U ⊆ Z := (dense_irrational_angles n hn hb).trans
    (hZ_closed.closure_eq ▸ closure_mono fun v hv =>
      mom_swap_at_irrational_angle a n hn hQ_cont hU1 hColl v hv.1 hv.2)
  let v₀ : PhaseSpace N := Pi.single (Sum.inl j) (|b| + 1)
  have hv₀U : v₀ ∈ U := by
    change b ^ 2 < pairDx k j v₀ ^ 2 + pairDp k j v₀ ^ 2
    have hdx0 : pairDx k j v₀ = |b| + 1 := by simp [pairDx, v₀, hkj.symm]
    have hdp0 : pairDp k j v₀ = 0 := by simp [pairDp, v₀]
    rw [hdx0, hdp0]; nlinarith [abs_nonneg b, sq_abs b]
  have heq : (fun v => Q (adjMomSwapVec n hn v)) =ᶠ[𝓝 v₀] Q :=
    Filter.mem_of_superset (hU_open.mem_nhds hv₀U) hUZ
  have hAnal_swap : AnalyticOnNhd ℝ (fun v => Q (adjMomSwapVec n hn v)) Set.univ := by
    rw [show (fun v => Q (adjMomSwapVec n hn v)) = Q ∘ adjMomSwapLin N n hn from
      funext fun v => by simp [adjMomSwapLin_apply]]
    exact hAnal.compContinuousLinearMap
  exact congrFun (hAnal_swap.eq_of_eventuallyEq hAnal heq)

/-- Free-conserved specialization of globally real-analytic Lemma 6.1. -/
theorem lemma_nonzero_contactDist_mom_swap_analytic_of_free {N : ℕ} (a : Fin N → ℝ)
    (n : ℕ) (hn : n + 1 < N) (hb : contactDist a n hn ≠ 0)
    {Q : PhaseSpace N → ℂ} (hAnal : AnalyticOnNhd ℝ Q Set.univ)
    (hFree : IsFreeConservedFn Q) (hColl : IsPairCollisionConservedFn a n hn Q) :
    ∀ v : PhaseSpace N, Q (adjMomSwapVec n hn v) = Q v :=
  lemma_nonzero_contactDist_mom_swap_analytic a n hn hb hAnal
    ((isFreeConservedFn_iff_isU1InvariantFn
      (fun v => (hAnal v (Set.mem_univ v)).differentiableAt)).mp hFree) hColl

/-- Nonnegative-rod-length specialization of globally real-analytic Lemma 6.1. -/
theorem lemma_nonzero_length_mom_swap_analytic {N : ℕ} (a : Fin N → ℝ)
    (n : ℕ) (hn : n + 1 < N) (ha0 : 0 ≤ a ⟨n, by omega⟩) (ha1 : 0 ≤ a ⟨n + 1, hn⟩)
    (hne : a ⟨n, by omega⟩ ≠ 0 ∨ a ⟨n + 1, hn⟩ ≠ 0)
    {Q : PhaseSpace N → ℂ} (hAnal : AnalyticOnNhd ℝ Q Set.univ)
    (hU1 : IsU1InvariantFn Q) (hColl : IsPairCollisionConservedFn a n hn Q) :
    ∀ v : PhaseSpace N, Q (adjMomSwapVec n hn v) = Q v := by
  have hb : contactDist a n hn ≠ 0 := by
    rw [contactDist_def]
    rcases hne with h0 | h1
    · have := lt_of_le_of_ne ha0 h0.symm; linarith
    · have := lt_of_le_of_ne ha1 h1.symm; linarith
  exact lemma_nonzero_contactDist_mom_swap_analytic a n hn hb hAnal hU1 hColl

/-! ## 3. Globally real-analytic and entire Theorem 6.2, iff, and witness -/

private lemma jointPermVec_one {N : ℕ} (v : PhaseSpace N) :
    jointPermVec (1 : Equiv.Perm (Fin N)) v = v := by ext x; cases x <;> simp

private lemma jointPermVec_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    jointPermVec (σ * τ) v = jointPermVec τ (jointPermVec σ v) := by
  ext x; cases x <;> simp [Equiv.Perm.mul_apply]

private lemma momPermVec_one {N : ℕ} (v : PhaseSpace N) :
    momPermVec (1 : Equiv.Perm (Fin N)) v = v := by ext x; cases x <;> simp

private lemma momPermVec_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    momPermVec (σ * τ) v = momPermVec τ (momPermVec σ v) := by
  ext x; cases x <;> simp [Equiv.Perm.mul_apply]

private lemma jointPermVec_eq_pos_comp_mom {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    jointPermVec σ v = posPermVec σ (momPermVec σ v) := by ext x; cases x <;> simp

private lemma isJointPermInvariantFn_of_adj_swaps {N : ℕ} {Q : PhaseSpace N → ℂ}
    (hAdj : ∀ (n : ℕ) (hn : n + 1 < N) (v : PhaseSpace N),
      Q (jointPermVec (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) v) = Q v) :
    IsJointPermInvariantFn Q := by
  have hswap_le : ∀ d : ℕ, ∀ (i j : Fin N), i.val ≤ j.val → j.val - i.val = d →
      ∀ v : PhaseSpace N, Q (jointPermVec (Equiv.swap i j) v) = Q v := fun d => by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hij hd v
      rcases d with _ | _ | k
      · have heq : i = j := Fin.ext (by omega)
        subst heq; rw [Equiv.swap_self]
        change Q (jointPermVec 1 v) = Q v; rw [jointPermVec_one]
      · have hlt : i.val + 1 < N := by have := j.isLt; omega
        rw [show i = ⟨i.val, i.isLt⟩ from rfl,
          show j = ⟨i.val + 1, hlt⟩ from Fin.ext (by dsimp only; omega)]
        exact hAdj i.val hlt v
      · let z : Fin N := ⟨i.val + 1, by omega⟩
        have hiz : i ≠ z := Fin.ne_of_val_ne (by simp [z])
        have hzj : z ≠ j := Fin.ne_of_val_ne (by simp [z]; omega)
        have hij_ne : i ≠ j := Fin.ne_of_val_ne (by omega)
        have hconj : Equiv.swap i j = Equiv.swap i z * Equiv.swap z j * Equiv.swap i z := by
          ext a; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
        rw [hconj, jointPermVec_mul, jointPermVec_mul]
        have h1 : ∀ w, Q (jointPermVec (Equiv.swap i z) w) = Q w := fun w => by
          rw [show i = ⟨i.val, i.isLt⟩ from rfl]; exact hAdj i.val (by omega) w
        have h2 : ∀ w, Q (jointPermVec (Equiv.swap z j) w) = Q w := fun w =>
          ih (k + 1) (by omega) z j (by simp [z]; omega) (by simp [z]; omega) w
        rw [h1, h2, h1]
  have hswap : ∀ (i j : Fin N) (v : PhaseSpace N), Q (jointPermVec (Equiv.swap i j) v) = Q v :=
    fun i j v => by
      by_cases hle : i.val ≤ j.val
      · exact hswap_le (j.val - i.val) i j hle rfl v
      · rw [Equiv.swap_comm]; exact hswap_le (i.val - j.val) j i (by omega) rfl v
  rw [isJointPermInvariantFn_iff]; intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro v; rw [jointPermVec_one]
  | swap_mul f x y _ ih => intro v; rw [jointPermVec_mul, ih, hswap x y]

private lemma exists_perm_conj_swap' {N : ℕ} {u v j k : Fin N} (huv : u ≠ v) (hjk : j ≠ k) :
    ∃ ρ : Equiv.Perm (Fin N), ρ * Equiv.swap u v * ρ⁻¹ = Equiv.swap j k := by
  let ρ₁ : Equiv.Perm (Fin N) := Equiv.swap u j
  have hv'j : ρ₁ v ≠ j := fun h =>
    huv (ρ₁.injective (by simpa [ρ₁, Equiv.swap_apply_left] using h)).symm
  let ρ := Equiv.swap (ρ₁ v) k * ρ₁
  refine ⟨ρ, ?_⟩
  have hρu : ρ u = j := by
    simp [ρ, ρ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hv'j.symm hjk]
  have hρv : ρ v = k := by simp [ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.swap_apply_def]
  have h1 : ρ⁻¹ x = u ↔ x = j := by rw [Equiv.Perm.inv_eq_iff_eq, hρu, eq_comm]
  have h2 : ρ⁻¹ x = v ↔ x = k := by rw [Equiv.Perm.inv_eq_iff_eq, hρv, eq_comm]
  by_cases hxj : x = j
  · subst hxj; rw [ite_eq_left_iff.mpr (fun h => absurd (h1.mpr rfl) h),
      ite_eq_left_iff.mpr (fun h => absurd rfl h), hρv]
  · by_cases hxk : x = k
    · subst hxk; rw [ite_eq_right_iff.mpr (fun h => absurd (h1.mp h) hxj),
        ite_eq_left_iff.mpr (fun h => absurd (h2.mpr rfl) h),
        ite_eq_right_iff.mpr (fun h => absurd h hxj),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), hρu]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (h1.mp h) hxj),
        ite_eq_right_iff.mpr (fun h => absurd (h2.mp h) hxk),
        ite_eq_right_iff.mpr (fun h => absurd h hxj),
        ite_eq_right_iff.mpr (fun h => absurd h hxk)]
      exact congrArg Fin.val (Equiv.apply_symm_apply ρ x)

private lemma analytic_eq_of_taylor_action {N : ℕ} {Q : PhaseSpace N → ℂ}
    (hAnal : AnalyticOnNhd ℝ Q Set.univ) (L : PhaseSpace N →L[ℝ] PhaseSpace N)
    (A : PhasePoly N →ₐ[ℂ] PhasePoly N)
    (hLA : ∀ (u : PhaseSpace N) (P : PhasePoly N),
      MvPolynomial.eval (toComplexPhase u) (A P) = MvPolynomial.eval (toComplexPhase (L u)) P)
    (hPoly : ∀ k : ℕ, A (taylorPolyAtZero Q k) = taylorPolyAtZero Q k) :
    ∀ v : PhaseSpace N, Q (L v) = Q v :=
  congrFun (eq_of_analyticOnNhd_taylorPolyAtZero_eq hAnal.compContinuousLinearMap hAnal fun k => by
    rw [taylorPolyAtZero_comp_clm L A hLA (hAnal 0 (Set.mem_univ 0)) k, hPoly k])

private lemma taylorPolyAtZero_isU1Invariant {N : ℕ} {Q : PhaseSpace N → ℂ}
    (hAnal : AnalyticAt ℝ Q 0) (hU1 : IsU1InvariantFn Q) (k : ℕ) :
    IsU1Invariant (taylorPolyAtZero Q k) := by
  rw [isU1Invariant_iff]; intro θ
  have hcomp := taylorPolyAtZero_comp_clm (u1Lin N θ) (u1Action θ)
    (fun u P => by rw [u1Lin_apply, eval_toComplexPhase_u1Action]) hAnal k
  rw [show (fun v : PhaseSpace N => Q (u1Lin N θ v)) = Q from funext fun v => by
    rw [u1Lin_apply]; exact (isU1InvariantFn_iff Q).mp hU1 θ v] at hcomp
  exact hcomp.symm

private lemma taylorPolyAtZero_isMomPermInvariant {N : ℕ} {Q : PhaseSpace N → ℂ}
    (hAnal : AnalyticAt ℝ Q 0) (hMom : IsMomPermInvariantFn Q) (k : ℕ) :
    IsMomPermInvariant (taylorPolyAtZero Q k) := by
  rw [isMomPermInvariant_iff]; intro σ
  have hcomp := taylorPolyAtZero_comp_clm (momPermLin N σ) (momPermAction σ)
    (fun u P => by rw [momPermLin_apply, eval_toComplexPhase_momPermAction]) hAnal k
  rw [show (fun v : PhaseSpace N => Q (momPermLin N σ v)) = Q from funext fun v => by
    rw [momPermLin_apply]; exact (isMomPermInvariantFn_iff Q).mp hMom σ v] at hcomp
  exact hcomp.symm

theorem u1_and_momPerm_of_taylor_mem_energySubalgebra {N : ℕ} {Q : PhaseSpace N → ℂ}
    (hAnal : AnalyticOnNhd ℝ Q Set.univ)
    (hMem : ∀ k : ℕ, taylorPolyAtZero Q k ∈ energySubalgebra N) :
    IsU1InvariantFn Q ∧ IsMomPermInvariantFn Q := by
  refine ⟨(isU1InvariantFn_iff Q).mpr fun θ v => ?_, (isMomPermInvariantFn_iff Q).mpr fun σ v => ?_⟩
  · simpa [u1Lin_apply] using analytic_eq_of_taylor_action hAnal (u1Lin N θ) (u1Action θ)
      (fun u P => by rw [u1Lin_apply, eval_toComplexPhase_u1Action])
      (fun k => (isU1Invariant_iff _).mp ((isU1Invariant_iff_mem_freeConservedSubalgebra _).mpr
        ((isFreeConserved_iff_mem_freeConservedSubalgebra _).mp
          (smed_conserved_of_mem_energySubalgebra (hMem k)).1)) θ) v
  · simpa [momPermLin_apply] using analytic_eq_of_taylor_action hAnal (momPermLin N σ)
      (momPermAction σ) (fun u P => by rw [momPermLin_apply, eval_toComplexPhase_momPermAction])
      (fun k => (isMomPermInvariant_iff _).mp
        (smed_conserved_of_mem_energySubalgebra (hMem k)).2.1 σ) v

/-- Globally real-analytic Theorem 6.2: when all rods have nonnegative
lengths with at least one nonzero length, any globally real-analytic free- and collision-conserved
function `Q : PhaseSpace N → ℂ` is invariant under all momentum and position permutations, every
degree-`k` Taylor polynomial at `0` lies in `\mathbb{C}[E, E_{\mathrm{cm}}]` and vanishes for odd
`k`, and its formal Taylor power series is free- and momentum-permutation-conserved. -/
theorem theorem_hard_rods_analytic {N : ℕ} (a : Fin N → ℝ)
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_nonzero : ∃ i, a i ≠ 0)
    {Q : PhaseSpace N → ℂ} (hAnal : AnalyticOnNhd ℝ Q Set.univ)
    (hFree : IsFreeConservedFn Q) (hColl : IsCollisionConservedFn a Q) :
    IsMomPermInvariantFn Q ∧ IsPosPermInvariantFn Q ∧
      (∀ k : ℕ, taylorPolyAtZero Q k ∈ energySubalgebra N) ∧
      (∀ k : ℕ, Odd k → taylorPolyAtZero Q k = 0) ∧
      (IsFreeConservedPS (taylorPowerSeries Q) ∧
        IsMomPermInvariantPS (taylorPowerSeries Q)) := by
  have hDiff : Differentiable ℝ Q := fun v => (hAnal v (Set.mem_univ v)).differentiableAt
  have hU1 : IsU1InvariantFn Q := (isFreeConservedFn_iff_isU1InvariantFn hDiff).mp hFree
  have hAnal0 : AnalyticAt ℝ Q 0 := hAnal 0 (Set.mem_univ 0)
  have hPolyFree : ∀ k : ℕ, taylorPolyAtZero Q k ∈ freeConservedSubalgebra N := fun k =>
    (isU1Invariant_iff_mem_freeConservedSubalgebra _).mp
      (taylorPolyAtZero_isU1Invariant hAnal0 hU1 k)
  have hPSFree : IsFreeConservedPS (taylorPowerSeries Q) := by
    rw [isFreeConservedPS_iff_forall_mem_freeConservedSubalgebra]
    intro k; rw [homogeneousComponentPolynomial_taylorPowerSeries]; exact hPolyFree k
  have hMom : IsMomPermInvariantFn Q := by
    by_cases hN2 : N < 2
    · rw [isMomPermInvariantFn_iff]; intro σ v
      have hσ1 : σ = 1 := by ext i; simp only [Equiv.Perm.one_apply]; omega
      rw [hσ1, momPermVec_one]
    · have hNge2 : 2 ≤ N := Nat.le_of_not_lt hN2
      have hColl' := (isCollisionConservedFn_iff a Q).mp hColl
      have hJoint : IsJointPermInvariantFn Q := by
        refine isJointPermInvariantFn_of_adj_swaps fun n hn => ?_
        let σ₀ : Equiv.Perm (Fin N) := Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩
        by_cases hzero : a ⟨n, by omega⟩ = 0 ∧ a ⟨n + 1, hn⟩ = 0
        · have hdist : contactDist a n hn = 0 := by
            rw [contactDist_def, hzero.1, hzero.2, add_zero, zero_div]
          have hPolyAdj : ∀ k : ℕ, jointPermAction σ₀ (taylorPolyAtZero Q k) =
              taylorPolyAtZero Q k := fun k => by
            refine lemma_zero_length_adjacent_swap a n hn hzero.1 hzero.2 _ (hPolyFree k) ?_
            rw [isPairCollisionConserved_iff, hdist]
            have hQ_eq : (fun v : PhaseSpace N =>
                Q ((collisionSubstZeroLin N n hn).comp (adjMomSwapLin N n hn) v)) =
                fun v => Q (collisionSubstZeroLin N n hn v) := funext fun v => by
              have hcomm : collisionSubstVec n hn 0 (adjMomSwapVec n hn v) =
                  adjMomSwapVec n hn (collisionSubstVec n hn 0 v) := by
                ext x; cases x <;> simp only [collisionSubstVec_inl, collisionSubstVec_inr,
                  adjMomSwapVec_eq_momPermVec, momPermVec_inl, momPermVec_inr]
              simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, adjMomSwapLin_apply,
                collisionSubstZeroLin_apply, hcomm]
              have hcv := (isPairCollisionConservedFn_iff a n hn Q).mp (hColl' n hn) v
              rwa [hdist, eq_comm] at hcv
            have h1 := taylorPolyAtZero_comp_clm (collisionSubstZeroLin N n hn)
              (collisionSubst n hn 0)
              (fun u P => by rw [collisionSubstZeroLin_apply, eval_toComplexPhase_collisionSubst])
              hAnal0 k
            have h2 := taylorPolyAtZero_comp_clm
              ((collisionSubstZeroLin N n hn).comp (adjMomSwapLin N n hn))
              ((adjMomSwap n hn).comp (collisionSubst n hn 0))
              (fun u P => by simp only [AlgHom.comp_apply, ContinuousLinearMap.coe_comp,
                Function.comp_apply, adjMomSwapLin_apply, collisionSubstZeroLin_apply,
                eval_toComplexPhase_adjMomSwap, eval_toComplexPhase_collisionSubst]) hAnal0 k
            rw [hQ_eq] at h2; exact h1.symm.trans h2
          intro v
          simpa [jointPermLin_apply] using analytic_eq_of_taylor_action hAnal (jointPermLin N σ₀)
            (jointPermAction σ₀) (fun u P => by rw [jointPermLin_apply,
              eval_toComplexPhase_jointPermAction])
            hPolyAdj v
        · have hne : a ⟨n, by omega⟩ ≠ 0 ∨ a ⟨n + 1, hn⟩ ≠ 0 := by
            by_contra h; push Not at h; exact hzero h
          have hmom : ∀ v : PhaseSpace N, Q (momPermVec σ₀ v) = Q v := fun v => by
            rw [← adjMomSwapVec_eq_momPermVec]
            exact lemma_nonzero_length_mom_swap_analytic a n hn (ha_nonneg _) (ha_nonneg _) hne
              hAnal hU1 (hColl' n hn) v
          have hpos : ∀ v : PhaseSpace N, Q (posPermVec σ₀ v) = Q v := fun v => by
            rw [← (isU1InvariantFn_iff Q).mp hU1 (Real.pi / 2) (posPermVec σ₀ v),
              u1Vec_pi_div_two_comp_posPermVec, hmom,
                (isU1InvariantFn_iff Q).mp hU1 (Real.pi / 2) v]
          intro v; rw [jointPermVec_eq_pos_comp_mom, hpos, hmom]
      obtain ⟨i₀, hi₀⟩ := ha_nonzero
      have hpair : ∃ n₀ : ℕ, ∃ hn₀ : n₀ + 1 < N,
          a ⟨n₀, by omega⟩ ≠ 0 ∨ a ⟨n₀ + 1, hn₀⟩ ≠ 0 := by
        by_cases hlt : i₀.val + 1 < N
        · exact ⟨i₀.val, hlt, Or.inl (by simpa using hi₀)⟩
        · have hn0 : N - 2 + 1 < N := by omega
          exact ⟨N - 2, hn0, Or.inr (by
            rw [show (⟨N - 2 + 1, hn0⟩ : Fin N) =
              i₀ from Fin.ext (by dsimp only; omega)]; exact hi₀)⟩
      obtain ⟨n₀, hn₀, hne₀⟩ := hpair
      let u₀ : Fin N := ⟨n₀, by omega⟩
      let v₀ : Fin N := ⟨n₀ + 1, hn₀⟩
      have huv₀ : u₀ ≠ v₀ := fun h => by have hv := congrArg Fin.val h; simp [u₀, v₀] at hv
      have hmom₀ : ∀ v : PhaseSpace N, Q (momPermVec (Equiv.swap u₀ v₀) v) = Q v := fun v => by
        rw [← adjMomSwapVec_eq_momPermVec]
        exact lemma_nonzero_length_mom_swap_analytic a n₀ hn₀ (ha_nonneg _) (ha_nonneg _) hne₀
          hAnal hU1 (hColl' n₀ hn₀) v
      have hswap : ∀ (j k : Fin N) (v : PhaseSpace N),
          Q (momPermVec (Equiv.swap j k) v) = Q v := fun j k v => by
        by_cases hjk : j = k
        · subst hjk; rw [Equiv.swap_self]
          change Q (momPermVec 1 v) = Q v; rw [momPermVec_one]
        · obtain ⟨ρ, hρ⟩ := exists_perm_conj_swap' huv₀ hjk
          rw [← hρ, ← jointPermVec_conj_momPermVec,
            (isJointPermInvariantFn_iff Q).mp hJoint ρ⁻¹, hmom₀,
            (isJointPermInvariantFn_iff Q).mp hJoint ρ]
      rw [isMomPermInvariantFn_iff]; intro σ
      induction σ using Equiv.Perm.swap_induction_on with
      | one => intro v; rw [momPermVec_one]
      | swap_mul f x y _ ih => intro v; rw [momPermVec_mul, ih, hswap x y]
  have hPos : IsPosPermInvariantFn Q := isPosPermInvariantFn_of_u1_momPerm hU1 hMom
  have hPSMom : IsMomPermInvariantPS (taylorPowerSeries Q) := by
    rw [isMomPermInvariantPS_iff]; intro σ; ext d
    have hcomp := congrArg (MvPowerSeries.coeff d)
      (momPermActionPS_homogeneousComponent σ d.degree (taylorPowerSeries Q))
    rw [← MvPowerSeries.coe_homogeneousComponentPolynomial, momPermActionPS_coe,
      homogeneousComponentPolynomial_taylorPowerSeries,
      (isMomPermInvariant_iff _).mp (taylorPolyAtZero_isMomPermInvariant hAnal0 hMom d.degree) σ,
      ← homogeneousComponentPolynomial_taylorPowerSeries Q d.degree,
      MvPowerSeries.coe_homogeneousComponentPolynomial, MvPowerSeries.coeff_homogeneousComponent,
      MvPowerSeries.coeff_homogeneousComponent] at hcomp
    simpa using hcomp.symm
  have hSmed := theorem_smed_ps hPSFree hPSMom
  refine ⟨hMom, hPos,
    fun k => by simpa only [homogeneousComponentPolynomial_taylorPowerSeries] using hSmed.1 k,
    fun k hk => MvPolynomial.coe_inj.mp (by
      rw [← homogeneousComponentPolynomial_taylorPowerSeries,
        MvPowerSeries.coe_homogeneousComponentPolynomial, hSmed.2 k hk, MvPolynomial.coe_zero]),
    hPSFree, hPSMom⟩

/-- Eq. (12) equivalence characterizing globally real-analytic conserved quantities of hard rods
(`a_i ≥ 0`, `∃ i, a_i ≠ 0`) by membership of every Taylor polynomial at `0` in
`\mathbb{C}[E, E_{\mathrm{cm}}]`. -/
theorem hard_rods_analytic_conserved_iff {N : ℕ} (a : Fin N → ℝ)
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_nonzero : ∃ i, a i ≠ 0)
    {Q : PhaseSpace N → ℂ} (hAnal : AnalyticOnNhd ℝ Q Set.univ) :
    (IsFreeConservedFn Q ∧ IsCollisionConservedFn a Q) ↔
      ∀ k : ℕ, taylorPolyAtZero Q k ∈ energySubalgebra N := by
  constructor
  · rintro ⟨hFree, hColl⟩
    exact (theorem_hard_rods_analytic a ha_nonneg ha_nonzero hAnal hFree hColl).2.2.1
  · intro hMem
    obtain ⟨hU1, hMom⟩ := u1_and_momPerm_of_taylor_mem_energySubalgebra hAnal hMem
    refine ⟨(isFreeConservedFn_iff_isU1InvariantFn
      (fun v => (hAnal v (Set.mem_univ v)).differentiableAt)).mpr hU1,
      (isCollisionConservedFn_iff a Q).mpr fun n hn =>
        (isPairCollisionConservedFn_iff a n hn Q).mpr fun v => ?_⟩
    rw [adjMomSwapVec_eq_momPermVec]
    exact ((isMomPermInvariantFn_iff Q).mp hMom _ _).symm

end

end Papers.arxiv_2607_18872
