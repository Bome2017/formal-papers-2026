module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144,
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.PlanGeometry
import TauCeti.Data.Matrix.Scaling.Basic

/-!
# Low-Temperature Limiting Geometry and OT-DRO Risk Stability

Proves the basic entropy sandwich, bounded symmetric self-potential
representation (`lem:self-potential-app`), and uniform
low-temperature convergence of $D_\gamma^{\mathrm{TC}}(q \Vert p)$ and robust DRO risks to
unregularized discrete optimal transport (`thm:limits`) for `arXiv:2610.30144` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2610_30144.discreteOTCost_sub_le_eotValue_and_le_discreteOTCost_sub`: basic
  entropy sandwich between $T_\gamma(q, p)$ and $W_C(q, p)$.
* `Papers.arxiv_2610_30144.exists_bounded_selfPotential`: symmetric Sinkhorn scaling and
  logarithmic bounds for the self-potential $u_{\gamma, p}$ (`lem:self-potential-app`).
* `Papers.arxiv_2610_30144.lowTempEps` and
  `Papers.arxiv_2610_30144.abs_tcDivergence_sub_discreteOTCost_le`: uniform low-temperature
  OT approximation (`thm:limits`).
* `Papers.arxiv_2610_30144.otDroRisk` and
  `Papers.arxiv_2610_30144.abs_droPrimalRisk_sub_otDroRisk_le`: low-temperature robust risk
  approximation.

## Source correspondence

* `main.tex`.
* `appendix.tex`.

## Formalization Notes

None.
-/

public section

open Finset Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_30144

section BasicEntropySandwich

variable {m : ℕ}

private lemma transportPolytope_entry_le_one {q p : Fin m → ℝ} (hq : q ∈ simplex m)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ Matrix.transportPolytope q p) (j i : Fin m) :
    P j i ≤ 1 := by
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
  obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  have h1 : P j i ≤ ∑ i', P j i' := Finset.single_le_sum (fun i' _ ↦ hP0 j i') (Finset.mem_univ i)
  have h2 : q j ≤ ∑ j', q j' :=
    Finset.single_le_sum (fun j' _ ↦ (mem_simplex_iff.1 hq).1 j') (Finset.mem_univ j)
  linarith [hPr j, (mem_simplex_iff.1 hq).2]

private lemma sum_mul_log_bounds {q p : Fin m → ℝ} (hq : q ∈ simplex m)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ Matrix.transportPolytope q p) :
    -(2 * Real.log m) ≤ ∑ j, ∑ i, P j i * Real.log (P j i) ∧
      ∑ j, ∑ i, P j i * Real.log (P j i) ≤ 0 := by
  have : NeZero m := neZero_of_mem_simplex hq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
  obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  have hsumP : ∑ j, ∑ i, P j i = 1 := by simp_rw [hPr]; exact (mem_simplex_iff.1 hq).2
  refine ⟨?_, ?_⟩
  · set y : ℝ := ((m : ℝ) ^ 2)⁻¹
    have hy : 0 < y := inv_pos.mpr (sq_pos_of_pos hm_pos)
    have hcell (j i : Fin m) : Real.log y * P j i - y ≤ P j i * Real.log (P j i) - P j i := by
      have htan := mul_log_sub_tangent_le (hP0 j i) hy
      linarith [show y * Real.log y - y + Real.log y * (P j i - y) =
        Real.log y * P j i - y by ring]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell j i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumP, mul_one] at hsum
    have hlogy : Real.log y = -(2 * Real.log m) := by
      simp only [y, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
    have hmy : (m : ℝ) * ((m : ℝ) * y) = 1 := by simp only [y]; field_simp [hm_pos.ne']
    rw [hlogy, hmy] at hsum; linarith
  · refine Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun i _ ↦ ?_
    rcases (hP0 j i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_nonpos_of_nonneg_of_nonpos hpos.le
        (Real.log_nonpos hpos.le (transportPolytope_entry_le_one hq hP j i))

private lemma bddBelow_cost_transportPolytope {q : Fin m → ℝ}
    (hq : q ∈ simplex m) (p : Fin m → ℝ) (C : Matrix (Fin m) (Fin m) ℝ) :
    BddBelow ((fun P : Matrix (Fin m) (Fin m) ℝ ↦ ∑ j, ∑ i, C j i * P j i) ''
      Matrix.transportPolytope q p) := by
  refine ⟨-(∑ j, ∑ i, |C j i|), ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨hP0, _⟩ := Matrix.mem_transportPolytope.1 hP
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ by
      have habs : |C j i * P j i| ≤ |C j i| := by
        rw [abs_mul, abs_of_nonneg (hP0 j i)]
        exact mul_le_of_le_one_right (abs_nonneg _) (transportPolytope_entry_le_one hq hP j i)
      exact (abs_le.mp habs).1
  simpa only [Finset.sum_neg_distrib] using hsum

/-- Basic entropy sandwich: for $q, p \in \Delta_m$ and $\gamma > 0$,
$W_C(q, p) - \gamma(1 + 2\log m) \le T_\gamma(q, p) \le W_C(q, p) - \gamma$. -/
theorem discreteOTCost_sub_le_eotValue_and_le_discreteOTCost_sub
    {q p : Fin m → ℝ} (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    discreteOTCost C q p - γ * (1 + 2 * Real.log m) ≤ eotValue C γ q p ∧
      eotValue C γ q p ≤ discreteOTCost C q p - γ := by
  have hne := transportPolytope_nonempty hq hp
  have hbdd_W := bddBelow_cost_transportPolytope hq p C
  have hobj_bounds {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ Matrix.transportPolytope q p) :
      (∑ j, ∑ i, C j i * P j i) - γ * (1 + 2 * Real.log m) ≤ eotObjective C γ P ∧
        eotObjective C γ P ≤ (∑ j, ∑ i, C j i * P j i) - γ := by
    obtain ⟨_, hPm⟩ := Matrix.mem_transportPolytope.1 hP
    obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
    have hsumP : ∑ j, ∑ i, P j i = 1 := by simp_rw [hPr]; exact (mem_simplex_iff.1 hq).2
    obtain ⟨hlow, hhigh⟩ := sum_mul_log_bounds hq hP
    have heq : eotObjective C γ P =
        (∑ j, ∑ i, C j i * P j i) + γ * (∑ j, ∑ i, P j i * Real.log (P j i)) - γ := by
      simp only [eotObjective_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsumP]; ring
    rw [heq]; exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨?_, ?_⟩
  · rw [eotValue_def]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hW_le : discreteOTCost C q p ≤ ∑ j, ∑ i, C j i * P j i := by
      rw [discreteOTCost_def]; exact csInf_le hbdd_W ⟨P, hP, rfl⟩
    linarith [(hobj_bounds hP).1]
  · have hle_W : eotValue C γ q p + γ ≤ discreteOTCost C q p := by
      rw [discreteOTCost_def]; refine le_csInf (hne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      have heot_le : eotValue C γ q p ≤ eotObjective C γ P := by
        rw [eotValue_eq_eotObjective_optimalPlan hq hp C γ]
        exact optimalPlan_isMinOn hq hp C γ hP
      linarith [(hobj_bounds hP).2]
    linarith

/-- Self-transport cost $W_C(p, p) = 0$ when $C \ge 0$ and $C_{ii} = 0$. -/
theorem discreteOTCost_self_eq_zero {C : Matrix (Fin m) (Fin m) ℝ}
    (hCdiag : ∀ i, C i i = 0) (hCnonneg : ∀ j i, 0 ≤ C j i)
    {p : Fin m → ℝ} (hp : p ∈ simplex m) :
    discreteOTCost C p p = 0 := by
  obtain ⟨hp0, _⟩ := mem_simplex_iff.1 hp
  have hne := transportPolytope_nonempty hp hp
  have hge : 0 ≤ discreteOTCost C p p := by
    rw [discreteOTCost_def]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hP0, _⟩ := Matrix.mem_transportPolytope.1 hP
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hCnonneg j i) (hP0 j i)
  have hle : discreteOTCost C p p ≤ 0 := by
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i ↦ if j = i then p j else 0
    have hD_mem : D ∈ Matrix.transportPolytope p p := by
      refine Matrix.mem_transportPolytope.2 ⟨fun j i ↦ ?_,
        (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ by simp [D], fun i ↦ by simp [D]⟩⟩
      dsimp only [D, Matrix.of_apply]; split_ifs
      · exact hp0 j
      · exact le_rfl
    have hD_cost : (∑ j, ∑ i, C j i * D j i) = 0 := by simp [D, hCdiag]
    rw [discreteOTCost_def, ← hD_cost]
    exact csInf_le (bddBelow_cost_transportPolytope hp p C) ⟨D, hD_mem, rfl⟩
  exact le_antisymm hle hge

end BasicEntropySandwich

section BoundedSelfPotential

variable {m : ℕ}

/-- Bounded symmetric self-potential (`lem:self-potential-app`): under symmetric, nonnegative,
zero-diagonal cost $C$
and $p \in \Delta_m(p_{\min})$ with $p_{\min} > 0$, there exists a symmetric positive Sinkhorn
scaling $a \in \mathbb{R}_{++}^m$ with $\Pi_{\gamma, ji}^{p, p} = a_j e^{-C_{ji}/\gamma} a_i$
and $p_j / \sqrt{m} \le a_j \le \sqrt{p_j}$, whose logarithmic potential
$u_{\mathrm{self}, j} = \gamma \log a_j$ is a valid semi-dual potential for $p$ satisfying
$\gamma(\log p_j - \tfrac{1}{2}\log m) \le u_{\mathrm{self}, j} \le \tfrac{1}{2}\gamma\log p_j$
and $|u_{\mathrm{self}, j}| \le \gamma \log(\sqrt{m}/p_{\min})$. -/
theorem exists_bounded_selfPotential {C : Matrix (Fin m) (Fin m) ℝ}
    (hCsymm : Cᵀ = C) (hCdiag : ∀ i, C i i = 0) (hCnonneg : ∀ j i, 0 ≤ C j i)
    {p : Fin m → ℝ} {p_min : ℝ} (hp : p ∈ interiorSimplexEps m p_min) (hp_min : 0 < p_min)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ a : Fin m → ℝ,
      (∀ j, 0 < a j) ∧
      (∀ j i, optimalPlan C γ p p j i = a j * Real.exp (-C j i / γ) * a i) ∧
      (∀ j, p j / Real.sqrt m ≤ a j ∧ a j ≤ Real.sqrt (p j)) ∧
      (let u_self : Fin m → ℝ := fun j ↦ γ * Real.log (a j)
       (∀ q ∈ simplex m,
         tcDivergence C γ u_self q p = tcDivergence C γ (semiDualPotential C γ p p) q p) ∧
       (∀ j, γ * (Real.log (p j) - 2⁻¹ * Real.log m) ≤ u_self j ∧
         u_self j ≤ 2⁻¹ * γ * Real.log (p j)) ∧
       (∀ j, |u_self j| ≤ γ * Real.log (Real.sqrt m / p_min))) := by
  have hp_int : p ∈ interiorSimplex m := interiorSimplexEps_subset_interiorSimplex hp_min hp
  have hp_simp : p ∈ simplex m := interiorSimplex_subset_simplex m hp_int
  have : NeZero m := neZero_of_mem_simplex hp_simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp_int
  obtain ⟨hp_ge_min, _⟩ := mem_interiorSimplexEps_iff.1 hp
  let K : Matrix (Fin m) (Fin m) ℝ := gibbsKernel C γ
  obtain ⟨u, v, hu, hv, hrow, hcol⟩ :=
    Matrix.exists_sinkhorn_scaling (K := K) (gibbsKernel_pos C γ) hp0 hp0 rfl
  let P_uv : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i ↦ u j * K j i * v i
  have h_uv : Matrix.IsDiagonalScaling P_uv K u v :=
    (Matrix.isDiagonalScaling_def _ _ _ _).2 fun _ _ ↦ rfl
  have h_uv_marg : Matrix.HasMarginals P_uv p p := h_uv.hasMarginals p p hrow hcol
  set P := optimalPlan C γ p p
  set u₀ := semiDualPotential C γ p p
  have hP_marg : Matrix.HasMarginals P p p :=
    (Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hp_simp hp_simp C γ)).2
  let u' : Fin m → ℝ := fun j ↦ Real.exp (u₀ j / γ)
  let v' : Fin m → ℝ := fun i ↦ p i / ∑ k, Real.exp ((u₀ k - C k i) / γ)
  have hu' : ∀ j, 0 < u' j := fun j ↦ Real.exp_pos _
  have hv' : ∀ i, 0 < v' i := fun i ↦
    div_pos (hp0 i) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  have h_uv' : Matrix.IsDiagonalScaling P K u' v' := by
    rw [Matrix.isDiagonalScaling_def]; intro j i
    dsimp only [P, u₀]
    rw [optimalPlan_eq_mul_condSoftmax hp_int hp_int C hγ j i, condSoftmax_def]
    simp only [u', v', K, gibbsKernel_apply]
    have hsub : (u₀ j - C j i) / γ = u₀ j / γ + -C j i / γ := by ring
    rw [hsub, Real.exp_add]; ring
  have hP_eq : P_uv = P :=
    Matrix.IsDiagonalScaling.eq_of_hasMarginals h_uv h_uv' (gibbsKernel_pos C γ)
      hu hv hu' hv' h_uv_marg hP_marg
  have hPsymm : Pᵀ = P := optimalPlan_self_transpose hp_int hCsymm hγ
  let a : Fin m → ℝ := fun j ↦ Real.sqrt (u j * v j)
  have ha_pos : ∀ j, 0 < a j := fun j ↦ Real.sqrt_pos.mpr (mul_pos (hu j) (hv j))
  have ha_plan : ∀ j i, P j i = a j * Real.exp (-C j i / γ) * a i := by
    intro j i
    have h1 : P j i = u j * K j i * v i := by rw [← hP_eq]; rfl
    have hCji : C i j = C j i := by simpa using congrFun (congrFun hCsymm j) i
    have h2 : P j i = v j * K j i * u i := by
      have hji : P j i = P i j := (congrFun (congrFun hPsymm j) i).symm
      rw [hji, ← hP_eq]; simp only [P_uv, Matrix.of_apply, K, gibbsKernel_apply, hCji]; ring
    have hPpos : 0 < P j i := optimalPlan_pos hp_int hp_int C hγ j i
    have hrhs_pos : 0 < a j * Real.exp (-C j i / γ) * a i :=
      mul_pos (mul_pos (ha_pos j) (Real.exp_pos _)) (ha_pos i)
    have hsq : (P j i) ^ 2 = (a j * Real.exp (-C j i / γ) * a i) ^ 2 := by
      calc (P j i) ^ 2 = P j i * P j i := sq _
        _ = (u j * K j i * v i) * (v j * K j i * u i) := by rw [← h1, ← h2]
        _ = (u j * v j) * (K j i) ^ 2 * (u i * v i) := by ring
        _ = (a j ^ 2) * (Real.exp (-C j i / γ)) ^ 2 * (a i ^ 2) := by
            simp only [a, K, gibbsKernel_apply,
              Real.sq_sqrt (mul_pos (hu j) (hv j)).le,
              Real.sq_sqrt (mul_pos (hu i) (hv i)).le]
        _ = (a j * Real.exp (-C j i / γ) * a i) ^ 2 := by ring
    nlinarith [hPpos, hrhs_pos]
  have ha_bounds : ∀ j, p j / Real.sqrt m ≤ a j ∧ a j ≤ Real.sqrt (p j) := by
    obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hP_marg
    have ha_le_sqrt (j : Fin m) : a j ≤ Real.sqrt (p j) := by
      have hdiag_le : P j j ≤ p j := by
        rw [← hPr j]
        exact Finset.single_le_sum (fun i _ ↦ (optimalPlan_pos hp_int hp_int C hγ j i).le)
          (Finset.mem_univ j)
      have hPjj : P j j = a j ^ 2 := by rw [ha_plan j j, hCdiag j]; simp [sq]
      rw [hPjj] at hdiag_le; exact Real.le_sqrt_of_sq_le hdiag_le
    have hsum_sqrt : ∑ i, Real.sqrt (p i) ≤ Real.sqrt m := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (p i))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hsum_sq : ∑ i, Real.sqrt (p i) ^ 2 = 1 := by
        simp_rw [fun i ↦ Real.sq_sqrt (hp0 i).le]; exact hp1
      rw [hsum_sq, mul_one] at hcs
      exact Real.le_sqrt_of_sq_le hcs
    refine fun j ↦ ⟨?_, ha_le_sqrt j⟩
    have hpj_le : p j ≤ a j * Real.sqrt m := by
      have hrow_le : ∑ i, P j i ≤ a j * ∑ i, a i := by
        calc ∑ i, P j i = ∑ i, a j * Real.exp (-C j i / γ) * a i :=
              Finset.sum_congr rfl fun i _ ↦ ha_plan j i
          _ ≤ ∑ i, a j * 1 * a i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hexp : Real.exp (-C j i / γ) ≤ 1 :=
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (hCnonneg j i)) hγ.le)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp (ha_pos j).le) (ha_pos i).le
          _ = a j * ∑ i, a i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hsum_a_le : ∑ i, a i ≤ Real.sqrt m :=
        (Finset.sum_le_sum fun i _ ↦ ha_le_sqrt i).trans hsum_sqrt
      calc p j = ∑ i, P j i := (hPr j).symm
        _ ≤ a j * ∑ i, a i := hrow_le
        _ ≤ a j * Real.sqrt m := mul_le_mul_of_nonneg_left hsum_a_le (ha_pos j).le
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)).2 hpj_le
  refine ⟨a, ha_pos, ha_plan, ha_bounds, ?_⟩
  dsimp only
  set u_self : Fin m → ℝ := fun j ↦ γ * Real.log (a j)
  have hu_valid : ∀ q ∈ simplex m,
      tcDivergence C γ u_self q p = tcDivergence C γ (semiDualPotential C γ p p) q p := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin m))
    have hconst : ∀ j, u_self j = u₀ j + (u_self i₀ - u₀ i₀) := by
      have hrel (j : Fin m) : u_self j + u_self i₀ - C j i₀ =
          γ * Real.log (p i₀) + u₀ j - C j i₀ -
            γ * Real.log (∑ k, Real.exp ((u₀ k - C k i₀) / γ)) := by
        have h1 : P j i₀ = a j * Real.exp (-C j i₀ / γ) * a i₀ := ha_plan j i₀
        have h2 : P j i₀ = p i₀ * condSoftmax C γ u₀ j i₀ :=
          optimalPlan_eq_mul_condSoftmax hp_int hp_int C hγ j i₀
        rw [h1] at h2
        have hlog := congrArg Real.log h2
        simp only [condSoftmax_def] at hlog
        have hden : 0 < ∑ k, Real.exp ((u₀ k - C k i₀) / γ) :=
          Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
        rw [Real.log_mul (mul_pos (ha_pos j) (Real.exp_pos _)).ne' (ha_pos i₀).ne',
          Real.log_mul (ha_pos j).ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul (hp0 i₀).ne' (div_pos (Real.exp_pos _) hden).ne',
          Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp] at hlog
        have hmul := congrArg (γ * ·) hlog
        field_simp [hγ.ne'] at hmul; simp only [u_self]; linarith
      intro j
      have hCji : C i₀ j = C j i₀ := by simpa using congrFun (congrFun hCsymm j) i₀
      linarith [hrel j, hrel i₀]
    intro q hq
    have hfun : u_self = fun j ↦ u₀ j + (u_self i₀ - u₀ i₀) := funext hconst
    rw [hfun]; exact tcDivergence_add_const C γ u₀ (u_self i₀ - u₀ i₀) hq hp_simp
  have hu_bounds : ∀ j, γ * (Real.log (p j) - 2⁻¹ * Real.log m) ≤ u_self j ∧
      u_self j ≤ 2⁻¹ * γ * Real.log (p j) := by
    intro j
    obtain ⟨hlow, hhigh⟩ := ha_bounds j
    refine ⟨?_, ?_⟩
    · have hlog := Real.log_le_log (div_pos (hp0 j) (Real.sqrt_pos.mpr hm_pos)) hlow
      rw [Real.log_div (hp0 j).ne' (Real.sqrt_pos.mpr hm_pos).ne',
        Real.log_sqrt hm_pos.le] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hγ.le
      linarith
    · have hlog := Real.log_le_log (ha_pos j) hhigh
      rw [Real.log_sqrt (hp0 j).le] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hγ.le
      linarith
  have hu_abs : ∀ j, |u_self j| ≤ γ * Real.log (Real.sqrt m / p_min) := by
    intro j
    have hpj_le1 : p j ≤ 1 := by
      have h := Finset.single_le_sum (fun i _ ↦ (hp0 i).le) (Finset.mem_univ j); linarith [hp1]
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos m)
    have hsqrt_ge1 : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm_ge1
    have hpmin_le1 : p_min ≤ 1 := (hp_ge_min j).trans hpj_le1
    have hratio_ge1 : 1 ≤ Real.sqrt m / p_min := (le_div_iff₀ hp_min).2 (by linarith)
    obtain ⟨hlow, hhigh⟩ := hu_bounds j
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hlog_p : Real.log p_min ≤ Real.log (p j) := Real.log_le_log hp_min (hp_ge_min j)
      have hlog_ratio : Real.log (Real.sqrt m / p_min) = 2⁻¹ * Real.log m - Real.log p_min := by
        rw [Real.log_div (Real.sqrt_pos.mpr hm_pos).ne' hp_min.ne', Real.log_sqrt hm_pos.le]; ring
      rw [hlog_ratio]; nlinarith
    · have hlog_nonpos : Real.log (p j) ≤ 0 := Real.log_nonpos (hp0 j).le hpj_le1
      have hlog_nonneg : 0 ≤ Real.log (Real.sqrt m / p_min) := Real.log_nonneg hratio_ge1
      nlinarith
  exact ⟨hu_valid, hu_bounds, hu_abs⟩

end BoundedSelfPotential

section LowTemperatureLimits

variable {m : ℕ}

/-- Low-temperature uniform approximation error
$\varepsilon_\gamma = 2\gamma[1 + 2\log m + \log(\sqrt{m}/p_{\min})]$ from `thm:limits`. -/
noncomputable def lowTempEps (m : ℕ) (γ p_min : ℝ) : ℝ :=
  2 * γ * (1 + 2 * Real.log m + Real.log (Real.sqrt m / p_min))

lemma lowTempEps_def (m : ℕ) (γ p_min : ℝ) :
    lowTempEps m γ p_min = 2 * γ * (1 + 2 * Real.log m + Real.log (Real.sqrt m / p_min)) :=
  (rfl)

lemma lowTempEps_pos [NeZero m] {γ p_min : ℝ} (hγ : 0 < γ) (hp_min : 0 < p_min)
    (hp_min_le : p_min ≤ 1) : 0 < lowTempEps m γ p_min := by
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos m)
  have hsqrt_ge1 : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm_ge1
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm_ge1
  have hlogr : 0 ≤ Real.log (Real.sqrt m / p_min) :=
    Real.log_nonneg ((le_div_iff₀ hp_min).2 (by linarith))
  rw [lowTempEps_def]; nlinarith

/-- Uniform low-temperature OT bound (`thm:limits`): for every
$q \in \Delta_m$, $|D_\gamma^{\mathrm{TC}}(q \Vert p) - W_C(q, p)| \le \varepsilon_\gamma$. -/
theorem abs_tcDivergence_sub_discreteOTCost_le {C : Matrix (Fin m) (Fin m) ℝ}
    (hCsymm : Cᵀ = C) (hCdiag : ∀ i, C i i = 0) (hCnonneg : ∀ j i, 0 ≤ C j i)
    {p : Fin m → ℝ} {p_min : ℝ} (hp : p ∈ interiorSimplexEps m p_min) (hp_min : 0 < p_min)
    {γ : ℝ} (hγ : 0 < γ) {q : Fin m → ℝ} (hq : q ∈ simplex m) :
    |tcDivergence C γ (semiDualPotential C γ p p) q p - discreteOTCost C q p| ≤
      lowTempEps m γ p_min := by
  have hp_int : p ∈ interiorSimplex m := interiorSimplexEps_subset_interiorSimplex hp_min hp
  have hp_simp : p ∈ simplex m := interiorSimplex_subset_simplex m hp_int
  have : NeZero m := neZero_of_mem_simplex hp_simp
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos m)
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm_ge1
  obtain ⟨a, _, _, _, hu_valid, _, hu_abs⟩ :=
    exists_bounded_selfPotential hCsymm hCdiag hCnonneg hp hp_min hγ
  dsimp only at hu_valid hu_abs
  set u_self : Fin m → ℝ := fun j ↦ γ * Real.log (a j)
  rw [← hu_valid q hq, tcDivergence_def]
  obtain ⟨hq_low, hq_high⟩ :=
    discreteOTCost_sub_le_eotValue_and_le_discreteOTCost_sub hq hp_simp C hγ
  obtain ⟨hp_low, hp_high⟩ :=
    discreteOTCost_sub_le_eotValue_and_le_discreteOTCost_sub hp_simp hp_simp C hγ
  have hWpp : discreteOTCost C p p = 0 := discreteOTCost_self_eq_zero hCdiag hCnonneg hp_simp
  rw [hWpp] at hp_low hp_high
  have habs_q : |eotValue C γ q p - discreteOTCost C q p| ≤ γ * (1 + 2 * Real.log m) :=
    abs_le.2 ⟨by linarith, by nlinarith⟩
  have habs_p : |eotValue C γ p p| ≤ γ * (1 + 2 * Real.log m) :=
    abs_le.2 ⟨by linarith, by nlinarith⟩
  have habs_dot : |vecDot u_self (q - p)| ≤ 2 * γ * Real.log (Real.sqrt m / p_min) := by
    have hnonneg_bound : 0 ≤ γ * Real.log (Real.sqrt m / p_min) :=
      (abs_nonneg _).trans (hu_abs (Classical.arbitrary (Fin m)))
    rw [vecDot_def]
    calc |∑ j, u_self j * (q j - p j)|
      _ ≤ ∑ j, |u_self j * (q j - p j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |u_self j| * |q j - p j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j, (γ * Real.log (Real.sqrt m / p_min)) * |q j - p j| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hu_abs j) (abs_nonneg _)
      _ = (γ * Real.log (Real.sqrt m / p_min)) * l1Norm (q - p) := by
          rw [← Finset.mul_sum, l1Norm_def]; rfl
      _ ≤ (γ * Real.log (Real.sqrt m / p_min)) * 2 :=
          mul_le_mul_of_nonneg_left (l1Norm_sub_le_two hq hp_simp) hnonneg_bound
      _ = 2 * γ * Real.log (Real.sqrt m / p_min) := by ring
  have hsplit :
      eotValue C γ q p - eotValue C γ p p - vecDot u_self (q - p) - discreteOTCost C q p =
      (eotValue C γ q p - discreteOTCost C q p) + (-eotValue C γ p p) +
        (-vecDot u_self (q - p)) := by ring
  rw [hsplit, lowTempEps_def]
  calc |(eotValue C γ q p - discreteOTCost C q p) +
          (-eotValue C γ p p) + (-vecDot u_self (q - p))|
    _ ≤ |(eotValue C γ q p - discreteOTCost C q p) + (-eotValue C γ p p)| +
          |-vecDot u_self (q - p)| := abs_add_le _ _
    _ ≤ |eotValue C γ q p - discreteOTCost C q p| + |-eotValue C γ p p| +
          |-vecDot u_self (q - p)| := by
          linarith [abs_add_le (eotValue C γ q p - discreteOTCost C q p) (-eotValue C γ p p)]
    _ = |eotValue C γ q p - discreteOTCost C q p| + |eotValue C γ p p| +
          |vecDot u_self (q - p)| := by rw [abs_neg, abs_neg]
    _ ≤ γ * (1 + 2 * Real.log m) + γ * (1 + 2 * Real.log m) +
          2 * γ * Real.log (Real.sqrt m / p_min) := by linarith
    _ = 2 * γ * (1 + 2 * Real.log m + Real.log (Real.sqrt m / p_min)) := by ring

/-- Supremum form of the low-temperature uniform OT bound
(`thm:limits`). -/
theorem sSup_abs_tcDivergence_sub_discreteOTCost_le {C : Matrix (Fin m) (Fin m) ℝ}
    (hCsymm : Cᵀ = C) (hCdiag : ∀ i, C i i = 0) (hCnonneg : ∀ j i, 0 ≤ C j i)
    {p : Fin m → ℝ} {p_min : ℝ} (hp : p ∈ interiorSimplexEps m p_min) (hp_min : 0 < p_min)
    {γ : ℝ} (hγ : 0 < γ) :
    sSup ((fun q ↦ |tcDivergence C γ (semiDualPotential C γ p p) q p - discreteOTCost C q p|) ''
      simplex m) ≤ lowTempEps m γ p_min := by
  have hp_simp : p ∈ simplex m :=
    interiorSimplex_subset_simplex m (interiorSimplexEps_subset_interiorSimplex hp_min hp)
  refine csSup_le ⟨_, ⟨p, hp_simp, rfl⟩⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact abs_tcDivergence_sub_discreteOTCost_le hCsymm hCdiag hCnonneg hp hp_min hγ hq

/-- Unregularized discrete optimal transport DRO risk
$V_W(\rho; L) = \sup_{q \in \Delta_m : W_C(q, p) \le \rho} q^{\mathsf T} L$. -/
noncomputable def otDroRisk (C : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (ρ : ℝ) (L : Fin m → ℝ) : ℝ :=
  sSup ((fun q ↦ vecDot q L) '' {q ∈ simplex m | discreteOTCost C q p ≤ ρ})

lemma otDroRisk_def (C : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) :
    otDroRisk C p ρ L =
      sSup ((fun q ↦ vecDot q L) '' {q ∈ simplex m | discreteOTCost C q p ≤ ρ}) :=
  (rfl)

private lemma simplex_convex_comb {q₁ q₂ : Fin m → ℝ}
    (hq₁ : q₁ ∈ simplex m) (hq₂ : q₂ ∈ simplex m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a • q₁ + b • q₂ ∈ simplex m := by
  obtain ⟨hq₁0, hq₁1⟩ := mem_simplex_iff.1 hq₁; obtain ⟨hq₂0, hq₂1⟩ := mem_simplex_iff.1 hq₂
  refine mem_simplex_iff.2 ⟨fun j ↦ add_nonneg (mul_nonneg ha (hq₁0 j))
    (mul_nonneg hb (hq₂0 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hq₁1, hq₂1]; linarith

private lemma discreteOTCost_convex_comb_le (C : Matrix (Fin m) (Fin m) ℝ)
    {p q₁ q₂ : Fin m → ℝ} (hp : p ∈ simplex m) (hq₁ : q₁ ∈ simplex m) (hq₂ : q₂ ∈ simplex m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    discreteOTCost C (a • q₁ + b • q₂) p ≤
      a * discreteOTCost C q₁ p + b * discreteOTCost C q₂ p := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  have hne₁ := transportPolytope_nonempty hq₁ hp
  have hne₂ := transportPolytope_nonempty hq₂ hp
  have hpair {P₁ P₂ : Matrix (Fin m) (Fin m) ℝ}
      (hP₁ : P₁ ∈ Matrix.transportPolytope q₁ p) (hP₂ : P₂ ∈ Matrix.transportPolytope q₂ p) :
      discreteOTCost C (a • q₁ + b • q₂) p ≤
        a * (∑ j, ∑ i, C j i * P₁ j i) + b * (∑ j, ∑ i, C j i * P₂ j i) := by
    obtain ⟨hP₁0, hP₁m⟩ := Matrix.mem_transportPolytope.1 hP₁
    obtain ⟨hP₂0, hP₂m⟩ := Matrix.mem_transportPolytope.1 hP₂
    obtain ⟨hP₁r, hP₁c⟩ := (Matrix.hasMarginals_def _ _ _).1 hP₁m
    obtain ⟨hP₂r, hP₂c⟩ := (Matrix.hasMarginals_def _ _ _).1 hP₂m
    set P : Matrix (Fin m) (Fin m) ℝ := a • P₁ + b • P₂
    have hP_mem : P ∈ Matrix.transportPolytope (a • q₁ + b • q₂) p := by
      refine Matrix.mem_transportPolytope.2 ⟨fun j i ↦ ?_,
        (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
      · exact add_nonneg (mul_nonneg ha (hP₁0 j i)) (mul_nonneg hb (hP₂0 j i))
      · simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hP₁r j, hP₂r j, Pi.add_apply, Pi.smul_apply]
      · simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hP₁c i, hP₂c i]
        calc a * p i + b * p i = (a + b) * p i := by ring
          _ = p i := by rw [hab, one_mul]
    have hcost_eq : (∑ j, ∑ i, C j i * P j i) =
        a * (∑ j, ∑ i, C j i * P₁ j i) + b * (∑ j, ∑ i, C j i * P₂ j i) := by
      simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)
        (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [← hcost_eq, discreteOTCost_def]
    exact csInf_le (bddBelow_cost_transportPolytope
      (simplex_convex_comb hq₁ hq₂ ha hb hab) p C) ⟨P, hP_mem, rfl⟩
  have hstep1 {P₂ : Matrix (Fin m) (Fin m) ℝ} (hP₂ : P₂ ∈ Matrix.transportPolytope q₂ p) :
      discreteOTCost C (a • q₁ + b • q₂) p ≤
        a * discreteOTCost C q₁ p + b * (∑ j, ∑ i, C j i * P₂ j i) := by
    have hle : (discreteOTCost C (a • q₁ + b • q₂) p - b * (∑ j, ∑ i, C j i * P₂ j i)) / a ≤
        discreteOTCost C q₁ p := by
      nth_rw 2 [discreteOTCost_def]
      refine le_csInf (hne₁.image (fun P : Matrix (Fin m) (Fin m) ℝ ↦ ∑ j, ∑ i, C j i * P j i)) ?_
      rintro _ ⟨P₁, hP₁, rfl⟩; dsimp only; rw [div_le_iff₀ ha_pos]; linarith [hpair hP₁ hP₂]
    rw [div_le_iff₀ ha_pos] at hle; linarith
  have hstep2 : (discreteOTCost C (a • q₁ + b • q₂) p - a * discreteOTCost C q₁ p) / b ≤
      discreteOTCost C q₂ p := by
    nth_rw 3 [discreteOTCost_def]
    refine le_csInf (hne₂.image (fun P : Matrix (Fin m) (Fin m) ℝ ↦ ∑ j, ∑ i, C j i * P j i)) ?_
    rintro _ ⟨P₂, hP₂, rfl⟩; dsimp only; rw [div_le_iff₀ hb_pos]; linarith [hstep1 hP₂]
  rw [div_le_iff₀ hb_pos] at hstep2; linarith

/-- Boundedness above of the linear functional $q \mapsto q^{\mathsf T} L$ on any subset of the
probability simplex $\Delta_m$ when $\|L\|_\infty \le B$. -/
lemma bddAbove_vecDot_on_simplex {L : Fin m → ℝ} {B : ℝ}
    (hL : ∀ j, |L j| ≤ B) (S : Set (Fin m → ℝ)) (hS : S ⊆ simplex m) :
    BddAbove ((fun q ↦ vecDot q L) '' S) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨q, hq, rfl⟩; dsimp only
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 (hS hq)
  rw [vecDot_def]
  calc ∑ j, q j * L j ≤ ∑ j, q j * |L j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (hq0 j)
    _ ≤ ∑ j, q j * B := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hL j) (hq0 j)
    _ = B := by rw [← Finset.sum_mul, hq1, one_mul]

private lemma otDroRisk_add_le (C : Matrix (Fin m) (Fin m) ℝ)
    {p : Fin m → ℝ} (hp : p ∈ simplex m) (hWpp : discreteOTCost C p p = 0)
    {L : Fin m → ℝ} {B : ℝ} (hB : 0 ≤ B) (hL : ∀ j, |L j| ≤ B)
    {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    otDroRisk C p (r + s) L ≤ otDroRisk C p r L + 2 * B * s / (r + s) := by
  have hrs : 0 < r + s := by linarith
  have hp_mem_rs : p ∈ {q ∈ simplex m | discreteOTCost C q p ≤ r + s} := ⟨hp, by linarith⟩
  rw [otDroRisk_def]; refine csSup_le ⟨_, ⟨p, hp_mem_rs, rfl⟩⟩ ?_
  rintro _ ⟨q, ⟨hq, hWq⟩, rfl⟩
  set t : ℝ := r / (r + s)
  have ht_pos : 0 < t := div_pos hr hrs
  have ht_le1 : t ≤ 1 := (div_le_one hrs).2 (by linarith)
  have h1mt : 1 - t = s / (r + s) := by dsimp only [t]; field_simp [hrs.ne']; ring
  have h1mt_nonneg : 0 ≤ 1 - t := by linarith
  set q' : Fin m → ℝ := t • q + (1 - t) • p
  have hq'_simp : q' ∈ simplex m := simplex_convex_comb hq hp ht_pos.le h1mt_nonneg (by ring)
  have hWq' : discreteOTCost C q' p ≤ r := by
    have hconv := discreteOTCost_convex_comb_le C hp hq hp ht_pos.le h1mt_nonneg (by ring)
    rw [hWpp, mul_zero, add_zero] at hconv
    have hmul : t * discreteOTCost C q p ≤ t * (r + s) := mul_le_mul_of_nonneg_left hWq ht_pos.le
    have htr : t * (r + s) = r := div_mul_cancel₀ r hrs.ne'; linarith
  have hq'_le : vecDot q' L ≤ otDroRisk C p r L :=
    le_csSup (bddAbove_vecDot_on_simplex hL _ (by rintro _ ⟨hx, _⟩; exact hx))
      ⟨q', ⟨hq'_simp, hWq'⟩, rfl⟩
  have hdiff : vecDot q L - vecDot q' L ≤ 2 * B * s / (r + s) := by
    have hsub : vecDot q L - vecDot q' L = vecDot (q - q') L := by
      simp only [vecDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hvec : q - q' = (1 - t) • (q - p) := by
      ext j; simp only [q', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdot : vecDot q L - vecDot q' L = (1 - t) * vecDot (q - p) L := by
      rw [hsub, hvec]; simp only [vecDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hbound : |vecDot (q - p) L| ≤ 2 * B := by
      rw [vecDot_def]
      calc |∑ j, (q - p) j * L j| ≤ ∑ j, |(q - p) j * L j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |(q - p) j| * |L j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j, |(q - p) j| * B :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hL j) (abs_nonneg _)
        _ = B * l1Norm (q - p) := by simp only [l1Norm_def, ← Finset.sum_mul]; ring
        _ ≤ B * 2 := mul_le_mul_of_nonneg_left (l1Norm_sub_le_two hq hp) hB
        _ = 2 * B := by ring
    have hle_abs : vecDot (q - p) L ≤ 2 * B := (le_abs_self _).trans hbound
    rw [hdot, h1mt]
    have hmul := mul_le_mul_of_nonneg_left hle_abs (div_nonneg hs hrs.le)
    linarith [show (s / (r + s)) * (2 * B) = 2 * B * s / (r + s) by ring]
  linarith

/-- Low-temperature robust risk bound: if $\|L\|_\infty \le B$ and
$\varepsilon_\gamma < \rho$, then
$|\Phi_{\rho, \gamma}^{\mathrm{TC}}(L) - V_W(\rho; L)| \le 2 B \varepsilon_\gamma / \rho$. -/
theorem abs_droPrimalRisk_sub_otDroRisk_le {C : Matrix (Fin m) (Fin m) ℝ}
    (hCsymm : Cᵀ = C) (hCdiag : ∀ i, C i i = 0) (hCnonneg : ∀ j i, 0 ≤ C j i)
    {p : Fin m → ℝ} {p_min : ℝ} (hp : p ∈ interiorSimplexEps m p_min) (hp_min : 0 < p_min)
    {γ ρ B : ℝ} (hγ : 0 < γ) (hB : 0 ≤ B) {L : Fin m → ℝ} (hL : ∀ j, |L j| ≤ B)
    (hρ : lowTempEps m γ p_min < ρ) :
    |droPrimalRisk C γ (semiDualPotential C γ p p) p ρ L - otDroRisk C p ρ L| ≤
      2 * B * lowTempEps m γ p_min / ρ := by
  have hp_int : p ∈ interiorSimplex m := interiorSimplexEps_subset_interiorSimplex hp_min hp
  have hp_simp : p ∈ simplex m := interiorSimplex_subset_simplex m hp_int
  have : NeZero m := neZero_of_mem_simplex hp_simp
  obtain ⟨hp_ge_min, _⟩ := mem_interiorSimplexEps_iff.1 hp
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin m))
  have hp_min_le1 : p_min ≤ 1 := by
    have h := Finset.single_le_sum (fun i _ ↦ hp_min.le.trans (hp_ge_min i)) (Finset.mem_univ i₀)
    linarith [hp_ge_min i₀]
  set s := lowTempEps m γ p_min
  have hs : 0 < s := lowTempEps_pos hγ hp_min hp_min_le1
  have hρ_pos : 0 < ρ := by linarith
  have hWpp : discreteOTCost C p p = 0 := discreteOTCost_self_eq_zero hCdiag hCnonneg hp_simp
  have hsub_low : {q ∈ simplex m | discreteOTCost C q p ≤ ρ - s} ⊆
      tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ := by
    rintro q ⟨hq, hWq⟩; refine mem_tcAmbiguitySet_iff.2 ⟨hq, ?_⟩
    have hdiff := (abs_le.mp
      (abs_tcDivergence_sub_discreteOTCost_le hCsymm hCdiag hCnonneg hp hp_min hγ hq)).2
    linarith
  have hsub_high : tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ ⊆
      {q ∈ simplex m | discreteOTCost C q p ≤ ρ + s} := by
    intro q hq_mem; obtain ⟨hq, hDq⟩ := mem_tcAmbiguitySet_iff.1 hq_mem; refine ⟨hq, ?_⟩
    have hdiff := (abs_le.mp
      (abs_tcDivergence_sub_discreteOTCost_le hCsymm hCdiag hCnonneg hp hp_min hγ hq)).1
    linarith
  have hp_low : p ∈ {q ∈ simplex m | discreteOTCost C q p ≤ ρ - s} := ⟨hp_simp, by linarith⟩
  have hp_tc : p ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ := hsub_low hp_low
  have hrisk_ge : otDroRisk C p (ρ - s) L ≤
      droPrimalRisk C γ (semiDualPotential C γ p p) p ρ L := by
    rw [otDroRisk_def, droPrimalRisk_def]
    exact csSup_le_csSup
      (bddAbove_vecDot_on_simplex hL _ fun x hx ↦ (mem_tcAmbiguitySet_iff.1 hx).1)
      ⟨_, ⟨p, hp_low, rfl⟩⟩ (Set.image_mono hsub_low)
  have hrisk_le : droPrimalRisk C γ (semiDualPotential C γ p p) p ρ L ≤
      otDroRisk C p (ρ + s) L := by
    rw [otDroRisk_def, droPrimalRisk_def]
    exact csSup_le_csSup (bddAbove_vecDot_on_simplex hL _ (by rintro _ ⟨hx, _⟩; exact hx))
      ⟨_, ⟨p, hp_tc, rfl⟩⟩ (Set.image_mono hsub_high)
  have hup := otDroRisk_add_le C hp_simp hWpp hB hL hρ_pos hs.le
  have hdown := otDroRisk_add_le C hp_simp hWpp hB hL (by linarith : 0 < ρ - s) hs.le
  rw [sub_add_cancel] at hdown
  have hup' : 2 * B * s / (ρ + s) ≤ 2 * B * s / ρ :=
    div_le_div_of_nonneg_left (by positivity) hρ_pos (by linarith)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end LowTemperatureLimits

end Papers.arxiv_2610_30144

end
