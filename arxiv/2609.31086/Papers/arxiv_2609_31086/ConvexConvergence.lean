module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuasiFejer
public import Papers.arxiv_2609_31086.Framework

import PaperLib.Dynamics.Flow.PoincareSection
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Global Asymptotic Convergence of SPPID in Convex Settings

Section 3.3 (Assumption 3.1 and Theorem 3.2) of Veronica Centorrino, Rawan Hoteit,
Efe C. Balta, and John Lygeros, *SPPID: Saddle-Point PID for Constrained Optimization*
(`arXiv:2609.31086v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `affineEqMap`, `Assumption1`, `exists_isKKT_of_isMinOn_of_assumption1`,
  `isMinOn_iff_exists_isKKT_of_assumption1`, `kktStateSet`, `sppidLyapunov`, `sppidDissipation`,
  `hasDerivWithinAt_sppidLyapunov_le`, `antitoneOn_sppidLyapunov_along_trajectory`.
- `omegaLimitSet_sppid_subset_kktStateSet`, `gas_eq_ineq_item1`,
  `gas_eq_ineq_item1_of_exists_isMinOn`, `gas_eq_ineq_item2`,
  `exists_assumption1_empty_kkt_divergent_counterexample`, `gas_eq_ineq_witness_fin2`.

## Source correspondence

- `sections/eq_ineq_constraints.tex`: §3.3 (Assumption 3.1, Theorem 3.2, and quadratic Lyapunov
  dissipation).

## Formalization Notes

- `sections/eq_ineq_constraints.tex`, line 177 and Theorem 3.2: `Assumption1` yields
  KKT necessity at any feasible minimizer (`exists_isKKT_of_isMinOn_of_assumption1`), but does not
  force `kktStateSet` to be nonempty when `f` has no finite feasible minimizer
  (`exists_assumption1_empty_kkt_divergent_counterexample`). Passing `(kktStateSet ...).Nonempty`
  (or existence of a feasible minimizer) gives `gas_eq_ineq_item1` and `gas_eq_ineq_item2`.
-/

public section
namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped ContDiff MatrixOrder NNReal RealInnerProductSpace
noncomputable section

/-! ### 1. Affine Equality Constraints and Convex Slater Assumption -/
section AffineAndAssumption1
variable {n p m : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
/-- Affine equality constraint map `h(x) = A x - b` for `A ∈ ℝ^{p × n}` and `b ∈ ℝ^p`. -/
def affineEqMap (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) := A.toEuclideanLin x - b
theorem affineEqMap_def : affineEqMap A b = fun x ↦ A.toEuclideanLin x - b := by rfl
@[simp, grind =] theorem affineEqMap_apply (x : EuclideanSpace ℝ (Fin n)) :
    affineEqMap A b x = A.toEuclideanLin x - b := by rfl
theorem contDiff_affineEqMap {k : ℕ∞ω} : ContDiff ℝ k (affineEqMap A b) :=
  A.toEuclideanLin.toContinuousLinearMap.contDiff.sub contDiff_const
theorem differentiable_affineEqMap : Differentiable ℝ (affineEqMap A b) :=
  (contDiff_affineEqMap (k := 1) A b).differentiable one_ne_zero
@[simp, grind =] theorem jacobianMatrix_affineEqMap (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (affineEqMap A b) x = A := jacobianMatrix_linear A b x
@[simp, grind =] theorem sppidMetricMatrix_affineEqMap (kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sppidMetricMatrix (affineEqMap A b) kDeq x = 1 + kDeq • (Aᵀ * A) :=
  sppidMetricMatrix_linear A b (fun _ ↦ rfl) kDeq x
end AffineAndAssumption1

section Assumption1Defs
variable {n p m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
/-- Standing convex-program hypothesis (Assumption 3.1): `f` and each `g_j` are convex and `C¹`,
and Slater's condition holds (`∃ x̄, A x̄ = b ∧ ∀ j, g_j(x̄) < 0`). -/
def Assumption1 (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) : Prop :=
  ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧ (∀ j, ConvexOn ℝ Set.univ (fun x ↦ g x j)) ∧
    ContDiff ℝ 1 g ∧ ∃ xBar, A.toEuclideanLin xBar = b ∧ ∀ j, g xBar j < 0
theorem assumption1_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    Assumption1 f g A b = (ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧
      (∀ j, ConvexOn ℝ Set.univ (fun x ↦ g x j)) ∧ ContDiff ℝ 1 g ∧
      ∃ xBar, A.toEuclideanLin xBar = b ∧ ∀ j, g xBar j < 0) := by rfl
@[simp, grind =] theorem assumption1_iff : Assumption1 f g A b ↔ ConvexOn ℝ Set.univ f ∧
    ContDiff ℝ 1 f ∧ (∀ j, ConvexOn ℝ Set.univ (fun x ↦ g x j)) ∧ ContDiff ℝ 1 g ∧
    ∃ xBar, A.toEuclideanLin xBar = b ∧ ∀ j, g xBar j < 0 := by rfl
private lemma diff_f (h : Assumption1 f g A b) : Differentiable ℝ f :=
  h.2.1.differentiable one_ne_zero
private lemma diff_g (h : Assumption1 f g A b) : Differentiable ℝ g :=
  h.2.2.2.1.differentiable one_ne_zero
private lemma diff_gc (h : Assumption1 f g A b) (j : Fin m) : Differentiable ℝ (fun x ↦ g x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp (diff_g h)
end Assumption1Defs

/-! ### 2. Convex Slater KKT Necessity and Sufficiency -/
section SlaterKKTNecessity
variable {n p m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
private lemma eventually_lt_neg {φ : ℝ → ℝ} {c : ℝ} (hd : HasDerivAt φ c 0) (hc : c < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < φ 0 := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
  filter_upwards [hsl.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht0] at ht; linarith [mul_neg_of_neg_of_pos hc ht0]

/-- **Convex Slater KKT necessity**: under `Assumption1 f g A b`, any feasible minimizer `x⋆` of `f`
on `feasibleSet (affineEqMap A b) g` admits KKT multipliers (`eq_ineq_constraints.tex:177`). -/
theorem exists_isKKT_of_isMinOn_of_assumption1 (hass : Assumption1 f g A b)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_feas : xStar ∈ feasibleSet (affineEqMap A b) g)
    (hmin : IsMinOn f (feasibleSet (affineEqMap A b) g) xStar) :
    ∃ νStar ξStar, IsKKT f (affineEqMap A b) g xStar νStar ξStar := by
  classical
  obtain ⟨xBar, hxBar_eq, hxBar_lt⟩ := hass.2.2.2.2
  let h := affineEqMap A b; let P := toNLP f h g; let dBar := xBar - xStar
  obtain ⟨hxStar_eq0, hxStar_le⟩ := (mem_feasibleSet_iff h g xStar).mp hxStar_feas
  have hxStar_eq : A.toEuclideanLin xStar = b := sub_eq_zero.mp hxStar_eq0
  let L : (Fin p ⊕ Fin p) ⊕ Fin m → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := Sum.elim
    (Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) xStar) (fun i ↦ -fderiv ℝ (P.eqCon i) xStar))
    (fun j ↦ if P.ineqCon j xStar = 0 then fderiv ℝ (P.ineqCon j) xStar else 0)
  obtain ⟨c, hc_nn, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg L
    (fderiv ℝ P.obj xStar) fun d hd ↦ by
      by_contra hneg; push Not at hneg; change fderiv ℝ f xStar d < 0 at hneg
      have hd_eq : A.toEuclideanLin d = 0 := by
        ext i; have h1 := hd (Sum.inl (Sum.inl i)); have h2 := hd (Sum.inl (Sum.inr i))
        have hEq : fderiv ℝ (P.eqCon i) xStar = (EuclideanSpace.proj (𝕜 := ℝ) i).comp
            A.toEuclideanLin.toContinuousLinearMap :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp xStar
            (A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.sub_const b)).fderiv
        simp only [L, Sum.elim_inl, Sum.elim_inr, neg_apply, hEq, ContinuousLinearMap.comp_apply,
          LinearMap.coe_toContinuousLinearMap', EuclideanSpace.proj, PiLp.proj_apply,
          PiLp.zero_apply] at h1 h2 ⊢; linarith
      let M_abs := |fderiv ℝ f xStar dBar| + 1; let ε := (-fderiv ℝ f xStar d) / (2 * M_abs)
      let v := d + ε • dBar; have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
      have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xStar
      have hbd : ε * fderiv ℝ f xStar dBar ≤ -fderiv ℝ f xStar d / 2 :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (lt_add_one _).le) hε.le).trans_eq
          (by dsimp [ε, M_abs]; field_simp [(by positivity : (0 : ℝ) < M_abs).ne'])
      have hf_lt := eventually_lt_neg ((by simpa using (diff_f hass xStar).hasFDerivAt :
          HasFDerivAt f (fderiv ℝ f xStar) (xStar + (0 : ℝ) • v)).comp_hasDerivAt 0 hline)
        (by simp only [v, map_add, map_smul, smul_eq_mul]; linarith)
      have hg_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j : Fin m, g (xStar + t • v) j ≤ 0 :=
        Filter.eventually_all.mpr fun j ↦ by
          by_cases hj : P.ineqCon j xStar = 0
          · have hdj := hd (Sum.inr j)
            simp only [L, Sum.elim_inr, hj, ↓reduceIte, show fderiv ℝ (P.ineqCon j) xStar =
              -fderiv ℝ (fun y ↦ g y j) xStar from fderiv_neg, neg_apply] at hdj
            have hdBar_act : fderiv ℝ (fun y ↦ g y j) xStar dBar < 0 := by
              have hc := (hass.2.2.1 j).add_inner_le_of_hasFDerivAt
                ((diff_gc hass j xStar).hasGradientAt.hasFDerivAt) xBar
              rw [neg_eq_zero.mp hj, zero_add, ← InnerProductSpace.toDual_apply_apply,
                ← (diff_gc hass j xStar).hasGradientAt.hasFDerivAt.fderiv] at hc
              exact hc.trans_lt (hxBar_lt j)
            filter_upwards [eventually_lt_neg ((by simpa using (diff_gc hass j xStar).hasFDerivAt :
              HasFDerivAt (fun y ↦ g y j) _ (xStar + (0 : ℝ) • v)).comp_hasDerivAt 0 hline)
              (by simp only [v, map_add, map_smul, smul_eq_mul]; nlinarith)] with t ht using by
                simpa [Function.comp_apply, neg_eq_zero.mp hj] using ht.le
          · filter_upwards [nhdsWithin_le_nhds ((((diff_gc hass j xStar).continuousAt.tendsto.comp
              (by simpa using hline.continuousAt.tendsto)).eventually (gt_mem_nhds
              (lt_of_le_of_ne (hxStar_le j) (by simpa [P] using hj)))))] with t ht using ht.le
      obtain ⟨t, ht_lt, ht_g⟩ := (hf_lt.and hg_le).exists
      have hm := hmin ((mem_feasibleSet_iff h g _).mpr ⟨by simp [h, map_add, map_smul, dBar,
        hxStar_eq, hxBar_eq, v, hd_eq], ht_g⟩)
      simp only [Function.comp_apply, zero_smul, add_zero] at ht_lt; exact not_le_of_gt ht_lt hm
  let μ : Fin p → ℝ := fun i ↦ c (Sum.inl (Sum.inl i)) - c (Sum.inl (Sum.inr i))
  let lam : Fin m → ℝ := fun j ↦ if P.ineqCon j xStar = 0 then c (Sum.inr j) else 0
  refine ⟨WithLp.toLp 2 (-μ), WithLp.toLp 2 lam, (isKKT_iff_toNLP f h g xStar _ _).mpr
    ⟨(isFeasible_toNLP_iff f h g xStar).mpr hxStar_feas,
      fun j ↦ by dsimp [lam]; split_ifs; exacts [hc_nn (Sum.inr j), le_rfl], fun j ↦ by
        dsimp [lam]; split_ifs with hj
        exacts [mul_eq_zero.mpr (Or.inr (by simpa [P] using hj)), zero_mul _], ?_⟩⟩
  rw [show (-(WithLp.toLp 2 (-μ)).ofLp) = μ from by ext i; simp, WithLp.ofLp_toLp, sub_sub,
    show ∑ j, lam j • fderiv ℝ (P.ineqCon j) xStar = ∑ j, c (Sum.inr j) • L (Sum.inr j) from
      Finset.sum_congr rfl fun j _ ↦ by dsimp [lam, L]; split_ifs <;> simp,
    show ∑ i, μ i • fderiv ℝ (P.eqCon i) xStar = (∑ i, c (Sum.inl (Sum.inl i)) •
      fderiv ℝ (P.eqCon i) xStar) + (∑ i, c (Sum.inl (Sum.inr i)) • (-fderiv ℝ (P.eqCon i) xStar))
      from (Finset.sum_congr rfl fun i _ ↦ by dsimp [μ]; rw [sub_smul, smul_neg, sub_eq_add_neg])
        |>.trans Finset.sum_add_distrib]
  change fderiv ℝ P.obj xStar - _ = 0; rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hcsum
  rw [sub_eq_zero, ← hcsum]; simp [L]

/-- Under `Assumption1`, `x⋆` minimizes `f` on `feasibleSet` iff it admits KKT multipliers. -/
theorem isMinOn_iff_exists_isKKT_of_assumption1 (hass : Assumption1 f g A b)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (xStar ∈ feasibleSet (affineEqMap A b) g ∧ IsMinOn f (feasibleSet (affineEqMap A b) g) xStar) ↔
      ∃ νStar ξStar, IsKKT f (affineEqMap A b) g xStar νStar ξStar :=
  ⟨fun ⟨hf, hm⟩ ↦ exists_isKKT_of_isMinOn_of_assumption1 hass hf hm, fun ⟨_, _, hkkt⟩ ↦
    kkt_sufficient_of_convex A b (fun _ ↦ rfl) hass.1 hass.2.2.1 (diff_f hass xStar)
      (fun j ↦ diff_gc hass j xStar) hkkt⟩
end SlaterKKTNecessity

/-! ### 3. KKT State Set, Quadratic Lyapunov Function, and Dissipation Bound -/
section KKTSetAndLyapunov
variable {n p m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
/-- Set `𝒦` of KKT equilibrium states `(x⋆, ν⋆, ξ⋆)` in `SPPIDState n p m`. -/
def kktStateSet (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Set (SPPIDState n p m) :=
  {z | IsKKT f h g (sppidPrimal z) (sppidNu z) (sppidXi z)}
theorem kktStateSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    kktStateSet f h g = {z | IsKKT f h g (sppidPrimal z) (sppidNu z) (sppidXi z)} := by rfl
@[simp, grind =] theorem mem_kktStateSet_iff {z : SPPIDState n p m} :
    z ∈ kktStateSet f h g ↔ IsKKT f h g (sppidPrimal z) (sppidNu z) (sppidXi z) := by rfl
theorem sppidPack_mem_kktStateSet_iff (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin p)) (ξ : EuclideanSpace ℝ (Fin m)) :
    sppidPack x ν ξ ∈ kktStateSet f h g ↔ IsKKT f h g x ν ξ := by
  rw [mem_kktStateSet_iff, sppidPrimal_sppidPack, sppidNu_sppidPack, sppidXi_sppidPack]
theorem kktStateSet_nonempty_of_exists_isMinOn (hass : Assumption1 f g A b)
    (hex : ∃ xStar ∈ feasibleSet (affineEqMap A b) g,
      IsMinOn f (feasibleSet (affineEqMap A b) g) xStar) :
    (kktStateSet f (affineEqMap A b) g).Nonempty :=
  let ⟨xStar, hf, hm⟩ := hex; let ⟨ν, ξ, hk⟩ := exists_isKKT_of_isMinOn_of_assumption1 hass hf hm
  ⟨sppidPack xStar ν ξ, (sppidPack_mem_kktStateSet_iff xStar ν ξ).mpr hk⟩

/-- Quadratic SPPID Lyapunov candidate (`sections/eq_ineq_constraints.tex`, line 195). -/
def sppidLyapunov (A : Matrix (Fin p) (Fin n) ℝ) (kDeq kIeq kPin kIin : ℝ)
    (zStar z : SPPIDState n p m) : ℝ :=
  (1 / 2 : ℝ) * ⟪sppidPrimal z - sppidPrimal zStar,
      (1 + kDeq • (Aᵀ * A)).toEuclideanLin (sppidPrimal z - sppidPrimal zStar)⟫ +
    (1 / (2 * kIeq)) * ‖sppidNu z - sppidNu zStar‖ ^ 2 +
    (1 / (2 * (kIin * kPin))) * ‖sppidXi z - sppidXi zStar‖ ^ 2
theorem sppidLyapunov_def (A : Matrix (Fin p) (Fin n) ℝ) (kDeq kIeq kPin kIin : ℝ)
    (zStar z : SPPIDState n p m) : sppidLyapunov A kDeq kIeq kPin kIin zStar z =
      (1 / 2 : ℝ) * ⟪sppidPrimal z - sppidPrimal zStar,
          (1 + kDeq • (Aᵀ * A)).toEuclideanLin (sppidPrimal z - sppidPrimal zStar)⟫ +
        (1 / (2 * kIeq)) * ‖sppidNu z - sppidNu zStar‖ ^ 2 +
        (1 / (2 * (kIin * kPin))) * ‖sppidXi z - sppidXi zStar‖ ^ 2 := by rfl
@[simp, grind =] theorem sppidLyapunov_self (A : Matrix (Fin p) (Fin n) ℝ)
    (kDeq kIeq kPin kIin : ℝ) (zStar : SPPIDState n p m) :
    sppidLyapunov A kDeq kIeq kPin kIin zStar zStar = 0 := by simp [sppidLyapunov_def]
private lemma norm_sq_sub_sppidState (z zStar : SPPIDState n p m) : ‖z - zStar‖ ^ 2 =
    ‖sppidPrimal z - sppidPrimal zStar‖ ^ 2 + ‖sppidNu z - sppidNu zStar‖ ^ 2 +
      ‖sppidXi z - sppidXi zStar‖ ^ 2 := by
  rw [show z - zStar = sppidPack (sppidPrimal z - sppidPrimal zStar) (sppidNu z - sppidNu zStar)
    (sppidXi z - sppidXi zStar) from by ext (i | (i | j)) <;> rfl, norm_sq_sppidPack]
private lemma norm_sq_le_inner_metric (A : Matrix (Fin p) (Fin n) ℝ) {kDeq : ℝ}
    (hkDeq : 0 ≤ kDeq) (dx : EuclideanSpace ℝ (Fin n)) :
    ‖dx‖ ^ 2 ≤ ⟪dx, (1 + kDeq • (Aᵀ * A)).toEuclideanLin dx⟫ := by
  have h1 := one_le_sppidMetricMatrix (affineEqMap A 0) hkDeq 0
  have hs := sppidMetricMatrix_isHermitian (affineEqMap A 0) kDeq 0
  rw [sppidMetricMatrix_affineEqMap] at h1 hs
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq] using
    (Matrix.le_iff_forall_inner_toEuclideanLin_le Matrix.isHermitian_one hs).mp h1 dx
theorem le_sppidLyapunov_of_pos (A : Matrix (Fin p) (Fin n) ℝ) {kDeq kIeq kPin kIin : ℝ}
    (hkDeq : 0 ≤ kDeq) (zStar z : SPPIDState n p m) :
    (1 / 2 : ℝ) * min 1 (min kIeq⁻¹ (kIin * kPin)⁻¹) *
      ‖z - zStar‖ ^ 2 ≤ sppidLyapunov A kDeq kIeq kPin kIin zStar z := by
  let dx := sppidPrimal z - sppidPrimal zStar; let m2 := min kIeq⁻¹ (kIin * kPin)⁻¹
  have hx := norm_sq_le_inner_metric A hkDeq dx
  rw [sppidLyapunov_def, norm_sq_sub_sppidState, show (1 : ℝ) / (2 * kIeq) = (1 / 2) * kIeq⁻¹ by
    ring, show (1 : ℝ) / (2 * (kIin * kPin)) = (1 / 2) * (kIin * kPin)⁻¹ by ring]
  nlinarith [min_le_left 1 m2, (min_le_right 1 m2).trans (min_le_left kIeq⁻¹ _),
    (min_le_right 1 m2).trans (min_le_right kIeq⁻¹ _), sq_nonneg ‖dx‖,
    sq_nonneg ‖sppidNu z - sppidNu zStar‖, sq_nonneg ‖sppidXi z - sppidXi zStar‖]
theorem sppidLyapunov_le (A : Matrix (Fin p) (Fin n) ℝ) (kDeq kIeq kPin kIin : ℝ)
    (zStar z : SPPIDState n p m) : sppidLyapunov A kDeq kIeq kPin kIin zStar z ≤
      (1 / 2 : ℝ) * max ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + kDeq • (Aᵀ * A))‖
        (max kIeq⁻¹ (kIin * kPin)⁻¹) * ‖z - zStar‖ ^ 2 := by
  let M_clm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + kDeq • (Aᵀ * A))
  let dx := sppidPrimal z - sppidPrimal zStar; let m2 := max kIeq⁻¹ (kIin * kPin)⁻¹
  have hx : ⟪dx, (1 + kDeq • (Aᵀ * A)).toEuclideanLin dx⟫ ≤ ‖M_clm‖ * ‖dx‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left (M_clm.le_opNorm dx)
      (norm_nonneg dx)).trans_eq (by ring)
  rw [sppidLyapunov_def, norm_sq_sub_sppidState, show (1 : ℝ) / (2 * kIeq) = (1 / 2) * kIeq⁻¹ by
    ring, show (1 : ℝ) / (2 * (kIin * kPin)) = (1 / 2) * (kIin * kPin)⁻¹ by ring]
  nlinarith [le_max_left ‖M_clm‖ m2, (le_max_left kIeq⁻¹ _).trans (le_max_right ‖M_clm‖ m2),
    (le_max_right kIeq⁻¹ _).trans (le_max_right ‖M_clm‖ m2), sq_nonneg ‖dx‖,
    sq_nonneg ‖sppidNu z - sppidNu zStar‖, sq_nonneg ‖sppidXi z - sppidXi zStar‖]
theorem sppidLyapunov_nonneg (A : Matrix (Fin p) (Fin n) ℝ) {kDeq kIeq kPin kIin : ℝ}
    (hkDeq : 0 ≤ kDeq) (hkIeq : 0 < kIeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (zStar z : SPPIDState n p m) : 0 ≤ sppidLyapunov A kDeq kIeq kPin kIin zStar z :=
  (mul_nonneg (by positivity) (sq_nonneg _)).trans
    (le_sppidLyapunov_of_pos A hkDeq zStar z)
theorem sppidLyapunov_eq_zero_iff (A : Matrix (Fin p) (Fin n) ℝ) {kDeq kIeq kPin kIin : ℝ}
    (hkDeq : 0 ≤ kDeq) (hkIeq : 0 < kIeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (zStar z : SPPIDState n p m) : sppidLyapunov A kDeq kIeq kPin kIin zStar z = 0 ↔ z = zStar :=
  ⟨fun h0 ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right ((le_sppidLyapunov_of_pos A hkDeq
      zStar z).trans_eq h0) (by positivity)) (sq_nonneg _)))),
   fun heq ↦ heq ▸ sppidLyapunov_self A kDeq kIeq kPin kIin zStar⟩
theorem continuous_sppidLyapunov (A : Matrix (Fin p) (Fin n) ℝ) (kDeq kIeq kPin kIin : ℝ)
    (zStar : SPPIDState n p m) : Continuous (sppidLyapunov A kDeq kIeq kPin kIin zStar) :=
  let M_clm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + kDeq • (Aᵀ * A))
  (((continuous_const.mul ((sppidPrimal.continuous.sub continuous_const).inner
    (M_clm.continuous.comp (sppidPrimal.continuous.sub continuous_const)))).add
    (continuous_const.mul ((continuous_norm.comp (sppidNu.continuous.sub continuous_const)).pow 2)))
    |>.add (continuous_const.mul
      ((continuous_norm.comp (sppidXi.continuous.sub continuous_const)).pow 2))).congr fun _ ↦ rfl
theorem isCompact_sppidLyapunov_sublevel (A : Matrix (Fin p) (Fin n) ℝ) {kDeq kIeq kPin kIin : ℝ}
    (hkDeq : 0 ≤ kDeq) (hkIeq : 0 < kIeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (zStar : SPPIDState n p m) (R : ℝ) :
    IsCompact {z : SPPIDState n p m | sppidLyapunov A kDeq kIeq kPin kIin zStar z ≤ R} := by
  let c := (1 / 2 : ℝ) * min 1 (min kIeq⁻¹ (kIin * kPin)⁻¹); have hc : 0 < c := by positivity
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_le (continuous_sppidLyapunov A kDeq kIeq kPin kIin zStar) continuous_const,
      (Metric.isBounded_closedBall (x := zStar) (r := Real.sqrt (max R 0 / c))).subset
        fun z hz ↦ Metric.mem_closedBall.mpr (by
          rw [dist_eq_norm]; refine Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).mpr ?_)
          exact (le_sppidLyapunov_of_pos A hkDeq zStar z).trans
            (hz.trans (le_max_left R 0)))⟩

/-- Nonnegative dissipation functional bounding `-V̇` (§3.3). -/
def sppidDissipation (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kPeq kPin : ℝ) (zStar z : SPPIDState n p m) : ℝ :=
  ⟪sppidPrimal z - sppidPrimal zStar, gradient f (sppidPrimal z) - gradient f (sppidPrimal zStar)⟫ +
    kPin⁻¹ * ‖reluVec (sppidXi z + kPin • g (sppidPrimal z)) - sppidXi z‖ ^ 2 +
    kPeq * ‖h (sppidPrimal z)‖ ^ 2
theorem sppidDissipation_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kPeq kPin : ℝ) (zStar z : SPPIDState n p m) : sppidDissipation f h g kPeq kPin zStar z =
      ⟪sppidPrimal z - sppidPrimal zStar,
          gradient f (sppidPrimal z) - gradient f (sppidPrimal zStar)⟫ +
        kPin⁻¹ * ‖reluVec (sppidXi z + kPin • g (sppidPrimal z)) - sppidXi z‖ ^ 2 +
        kPeq * ‖h (sppidPrimal z)‖ ^ 2 := by rfl
private lemma inner_grad_sub_nonneg_of_convexOn (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪x - y, gradient f x - gradient f y⟫ := by
  have hm := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
    (strongConvexOn_zero.mpr hf_conv) (fun w ↦ (hf_diff w).hasGradientAt.hasFDerivAt) x y
  rwa [zero_mul, real_inner_comm] at hm
theorem sppidDissipation_nonneg (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {kPeq kPin : ℝ} (hkPeq : 0 ≤ kPeq) (hkPin : 0 < kPin)
    (zStar z : SPPIDState n p m) : 0 ≤ sppidDissipation f h g kPeq kPin zStar z := by
  linarith [inner_grad_sub_nonneg_of_convexOn hf_conv hf_diff (sppidPrimal z) (sppidPrimal zStar),
    mul_nonneg (inv_nonneg.mpr hkPin.le) (sq_nonneg
      ‖reluVec (sppidXi z + kPin • g (sppidPrimal z)) - sppidXi z‖),
    mul_nonneg hkPeq (sq_nonneg ‖h (sppidPrimal z)‖), sppidDissipation_def f h g kPeq kPin zStar z]
theorem continuous_sppidDissipation (hf : ContDiff ℝ 1 f) (hh : Continuous h) (hg : Continuous g)
    (kPeq kPin : ℝ) (zStar : SPPIDState n p m) :
    Continuous (sppidDissipation f h g kPeq kPin zStar) :=
  let hx : Continuous (sppidPrimal (n := n) (p := p) (m := m)) := sppidPrimal.continuous
  let hgrad := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)).comp hx
  let hrel := (continuous_reluVec.comp (sppidXi.continuous.add ((hg.comp hx).const_smul kPin))).sub
    sppidXi.continuous
  ((((hx.sub continuous_const).inner (hgrad.sub continuous_const)).add
    (continuous_const.mul ((continuous_norm.comp hrel).pow 2))).add
    (continuous_const.mul ((continuous_norm.comp (hh.comp hx)).pow 2))).congr fun _ ↦ rfl
theorem sppidDissipation_eq_zero_iff (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {kPeq kPin : ℝ} (hkPeq : 0 < kPeq) (hkPin : 0 < kPin)
    (zStar z : SPPIDState n p m) : sppidDissipation f h g kPeq kPin zStar z = 0 ↔
      ⟪sppidPrimal z - sppidPrimal zStar,
          gradient f (sppidPrimal z) - gradient f (sppidPrimal zStar)⟫ = 0 ∧
        reluVec (sppidXi z + kPin • g (sppidPrimal z)) = sppidXi z ∧ h (sppidPrimal z) = 0 := by
  have hm := inner_grad_sub_nonneg_of_convexOn hf_conv hf_diff (sppidPrimal z) (sppidPrimal zStar)
  let t2 := kPin⁻¹ * ‖reluVec (sppidXi z + kPin • g (sppidPrimal z)) - sppidXi z‖ ^ 2
  let t3 := kPeq * ‖h (sppidPrimal z)‖ ^ 2
  have ht2 : 0 ≤ t2 := mul_nonneg (inv_nonneg.mpr hkPin.le) (sq_nonneg _)
  have ht3 : 0 ≤ t3 := mul_nonneg hkPeq.le (sq_nonneg _)
  change _ + t2 + t3 = 0 ↔ _
  refine ⟨fun h0 ↦ ⟨by linarith, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith : t2 = 0)).resolve_left (inv_ne_zero hkPin.ne')))),
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linarith : t3 = 0)).resolve_left hkPeq.ne'))⟩,
    fun ⟨h1, hr, hh⟩ ↦ by simp [t2, t3, h1, hr, hh]⟩

private lemma inner_jac_tr_le (hg_conv : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ g x j))
    (hg_diff : ∀ j, Differentiable ℝ (fun x ↦ g x j)) (x y : EuclideanSpace ℝ (Fin n))
    {μ : EuclideanSpace ℝ (Fin m)} (hμ : ∀ j, 0 ≤ μ j) :
    ⟪x - y, (jacobianMatrix g y)ᵀ.toEuclideanLin μ⟫ ≤ ⟪g x - g y, μ⟫ := by
  rw [jacobianMatrix_transpose_toEuclideanLin_eq_sum, inner_sum, PiLp.inner_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [real_inner_smul_right, real_inner_comm]
  have hgj := (hg_conv j).add_inner_le_of_hasFDerivAt (hg_diff j y).hasGradientAt.hasFDerivAt x
  simpa only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm (μ j)] using
    mul_le_mul_of_nonneg_left (by linarith : ⟪gradient (fun w ↦ g w j) y, x - y⟫ ≤ g x j - g y j)
      (hμ j)

private lemma hasDerivWithinAt_sppidLyapunov_raw (A : Matrix (Fin p) (Fin n) ℝ)
    (kDeq kIeq kPin kIin : ℝ) (zStar : SPPIDState n p m) {z : ℝ → SPPIDState n p m}
    {z' : SPPIDState n p m} {s : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun u ↦ sppidLyapunov A kDeq kIeq kPin kIin zStar (z u))
      (⟪sppidPrimal (z t) - sppidPrimal zStar,
          (1 + kDeq • (Aᵀ * A)).toEuclideanLin (sppidPrimal z')⟫ +
        kIeq⁻¹ * ⟪sppidNu (z t) - sppidNu zStar, sppidNu z'⟫ +
        (kIin * kPin)⁻¹ * ⟪sppidXi (z t) - sppidXi zStar, sppidXi z'⟫) s t := by
  obtain ⟨hx, hnu, hxi⟩ := hasDerivWithinAt_sppid_iff.mp hz
  let M := 1 + kDeq • (Aᵀ * A); let M_clm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M
  have hMh : M.IsHermitian := by
    have hm := sppidMetricMatrix_isHermitian (affineEqMap A 0) kDeq 0
    rwa [sppidMetricMatrix_affineEqMap] at hm
  have hdx := hx.sub_const (sppidPrimal zStar)
  have h1 := ((HasDerivWithinAt.inner ℝ hdx
      (M_clm.hasFDerivAt.comp_hasDerivWithinAt t hdx)).const_mul (1 / 2 : ℝ)).congr_deriv (by
    simp only [Function.comp_def, M_clm, Matrix.toEuclideanCLM_apply]
    rw [Matrix.inner_toEuclideanLin_comm hMh (sppidPrimal z') _,
      real_inner_comm (M.toEuclideanLin (sppidPrimal z'))]; ring :
    _ = ⟪sppidPrimal (z t) - sppidPrimal zStar, M.toEuclideanLin (sppidPrimal z')⟫)
  have h2 := (((hnu.sub_const _).inner ℝ (hnu.sub_const _)).const_mul (1 / (2 * kIeq))).congr_deriv
    (show _ = kIeq⁻¹ * ⟪sppidNu (z t) - sppidNu zStar, sppidNu z'⟫ by
      rw [real_inner_comm (sppidNu z')]; ring)
  have h3 := (((hxi.sub_const _).inner ℝ (hxi.sub_const _)).const_mul
    (1 / (2 * (kIin * kPin)))).congr_deriv
    (show _ = (kIin * kPin)⁻¹ * ⟪sppidXi (z t) - sppidXi zStar, sppidXi z'⟫ by
      rw [real_inner_comm (sppidXi z')]; ring)
  rw [show (fun u ↦ sppidLyapunov A kDeq kIeq kPin kIin zStar (z u)) =
      (fun u ↦ (1 / 2 : ℝ) * ⟪sppidPrimal (z u) - sppidPrimal zStar,
          M_clm (sppidPrimal (z u) - sppidPrimal zStar)⟫) +
        (fun u ↦ (1 / (2 * kIeq)) *
          ⟪sppidNu (z u) - sppidNu zStar, sppidNu (z u) - sppidNu zStar⟫) +
        (fun u ↦ (1 / (2 * (kIin * kPin))) *
          ⟪sppidXi (z u) - sppidXi zStar, sppidXi (z u) - sppidXi zStar⟫) by
    ext u; simp [sppidLyapunov_def, M_clm, M]]
  exact (h1.add h2).add h3

/-- **Lyapunov dissipation inequality along convex SPPID trajectories** (§3.3).
-/
theorem hasDerivWithinAt_sppidLyapunov_le (hass : Assumption1 f g A b)
    {kPeq kIeq kDeq kPin kIin : ℝ} (hkDeq : 0 ≤ kDeq) (hkIeq : 0 < kIeq) (hkPin : 0 < kPin)
    (hkIin : 0 < kIin) {zStar : SPPIDState n p m}
    (hzStar : zStar ∈ kktStateSet f (affineEqMap A b) g) {z : ℝ → SPPIDState n p m}
    {s : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z
      (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z t)) s t) :
    ∃ v' : ℝ, HasDerivWithinAt (fun u ↦ sppidLyapunov A kDeq kIeq kPin kIin zStar (z u)) v' s t ∧
      v' ≤ -sppidDissipation f (affineEqMap A b) g kPeq kPin zStar (z t) := by
  let h := affineEqMap A b; let M := 1 + kDeq • (Aᵀ * A); let At := Aᵀ.toEuclideanLin
  let x := sppidPrimal (z t); let ν := sppidNu (z t); let ξ := sppidXi (z t)
  let xS := sppidPrimal zStar; let νS := sppidNu zStar; let ξS := sppidXi zStar
  let r := reluVec (ξ + kPin • g x); let Fz := sppidField f h g kPeq kIeq kDeq kPin kIin (z t)
  let Jx := (jacobianMatrix g x)ᵀ.toEuclideanLin; let JxS := (jacobianMatrix g xS)ᵀ.toEuclideanLin
  obtain ⟨hstat, hxS_eq, hxS_ineq, hξS_nn, hcomp⟩ := (isKKT_iff f h g xS νS ξS).mp hzStar
  refine ⟨_, hasDerivWithinAt_sppidLyapunov_raw A kDeq kIeq kPin kIin zStar hz, ?_⟩
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp
    (by have hu := sppidMetricMatrix_isUnit h hkDeq x; rwa [sppidMetricMatrix_affineEqMap] at hu))
  have hMp : M.toEuclideanLin (sppidPrimal Fz) = -(gradient f x + At (ν + kPeq • h x) + Jx r) := by
    rw [sppidPrimal_sppidField, sppidPrimalField_def, sppidMetricMatrix_affineEqMap,
      jacobianMatrix_affineEqMap, map_neg, ← Matrix.mul_toEuclideanLin_apply, hMM]
    simp only [x, ν, ξ, r, At, Jx, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hnu : kIeq⁻¹ * ⟪ν - νS, sppidNu Fz⟫ = ⟪ν - νS, h x⟫ := by
    rw [sppidNu_sppidField, sppidEqDualField_def, real_inner_smul_right, ← mul_assoc,
      inv_mul_cancel₀ hkIeq.ne', one_mul]
  have hxi : (kIin * kPin)⁻¹ * ⟪ξ - ξS, sppidXi Fz⟫ = -kPin⁻¹ * ⟪ξ - ξS, ξ - r⟫ := by
    rw [sppidXi_sppidField, antiWindupIneqField_def, real_inner_smul_right,
      show r - ξ = -(ξ - r) by abel, inner_neg_right]
    change (kIin * kPin)⁻¹ * (kIin * -⟪ξ - ξS, ξ - r⟫) = _; field_simp [hkIin.ne', hkPin.ne']
  have heq : -⟪x - xS, At (ν - νS + kPeq • h x)⟫ + ⟪ν - νS, h x⟫ = -kPeq * ‖h x‖ ^ 2 := by
    have hh : A.toEuclideanLin (x - xS) = h x := by simp [h, map_sub, sub_eq_zero.mp hxS_eq]
    dsimp [At]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hh,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (h x) (ν - νS)]; ring
  have hsplit : gradient f x + At (ν + kPeq • h x) + Jx r =
      (gradient f x - gradient f xS) - (JxS ξS - Jx r) + At (ν - νS + kPeq • h x) := by
    have h0 : gradient f xS + At νS + JxS ξS = 0 := by rwa [jacobianMatrix_affineEqMap] at hstat
    rw [show ν - νS + kPeq • h x = (ν + kPeq • h x) - νS by abel, map_sub,
      ← sub_zero (gradient f x + At (ν + kPeq • h x) + Jx r), ← h0]; abel
  have hjs := inner_jac_tr_le hass.2.2.1 (diff_gc hass) x xS hξS_nn
  have hjx := inner_jac_tr_le hass.2.2.1 (diff_gc hass) xS x (reluVec_nonneg (ξ + kPin • g x))
  rw [show xS - x = -(x - xS) by abel, inner_neg_left,
    show g xS - g x = -(g x - g xS) by abel, inner_neg_left] at hjx
  have hjb : ⟪x - xS, JxS ξS - Jx r⟫ ≤ ⟪g x - g xS, ξS - r⟫ := by
    dsimp [Jx, JxS]; rw [inner_sub_right, inner_sub_right]; linarith
  have hrel := reluVec_constraint_bound hkPin (ξ₁ := ξ) (g₁ := g x)
    ((reluVec_eq_self_iff_kkt hkPin ξS (g xS)).mpr ⟨hxS_ineq, hξS_nn, hcomp⟩)
  have hcomb := reluVec_lyapunov_combine kPin ξ ξS r
  change ⟪x - xS, M.toEuclideanLin (sppidPrimal Fz)⟫ + kIeq⁻¹ * ⟪ν - νS, sppidNu Fz⟫ +
    (kIin * kPin)⁻¹ * ⟪ξ - ξS, sppidXi Fz⟫ ≤ _
  rw [hMp, hnu, hxi, hsplit, inner_neg_right, inner_add_right, inner_sub_right]
  change _ ≤ -(⟪x - xS, gradient f x - gradient f xS⟫ + kPin⁻¹ * ‖r - ξ‖ ^ 2 + kPeq * ‖h x‖ ^ 2)
  linarith

/-- Along any SPPID trajectory on `[0, ∞)`, `sppidLyapunov` is antitone. -/
theorem antitoneOn_sppidLyapunov_along_trajectory (hass : Assumption1 f g A b)
    {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkPeq : 0 ≤ kPeq) (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    {zStar : SPPIDState n p m} (hzStar : zStar ∈ kktStateSet f (affineEqMap A b) g)
    {z : ℝ → SPPIDState n p m} (hz : ∀ t ≥ 0, HasDerivWithinAt z
      (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z t)) (Set.Ici 0) t) :
    AntitoneOn (fun t ↦ sppidLyapunov A kDeq kIeq kPin kIin zStar (z t)) (Set.Ici 0) := by
  have hstep : ∀ t : ℝ, ∃ v' : ℝ, 0 ≤ t → HasDerivWithinAt
      (fun u ↦ sppidLyapunov A kDeq kIeq kPin kIin zStar (z u)) v' (Set.Ici t) t ∧ v' ≤ 0 :=
    fun t ↦ if ht : 0 ≤ t then
      let ⟨v', hv', hle⟩ := hasDerivWithinAt_sppidLyapunov_le hass hkDeq hkIeq
        hkPin hkIin hzStar ((hz t ht).mono (Set.Ici_subset_Ici.mpr ht))
      ⟨v', fun _ ↦ ⟨hv', hle.trans (neg_nonpos.mpr
        (sppidDissipation_nonneg _ _ hass.1 (diff_f hass) hkPeq hkPin zStar (z t)))⟩⟩
    else ⟨0, fun h ↦ False.elim (ht h)⟩
  choose V' hVd_imp using hstep
  intro s hs t _ hst; simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (fun r hr ↦ (continuous_sppidLyapunov A kDeq kIeq kPin kIin
      zStar).continuousAt.comp_continuousWithinAt
      ((hz r (hs.trans hr)).continuousWithinAt.mono (Set.Ici_subset_Ici.mpr hs)))
    (fun r hr ↦ (hVd_imp r (hs.trans hr)).1)
    (fun r hr ↦ by simpa using (hVd_imp r (hs.trans hr)).2) hst
end KKTSetAndLyapunov

/-! ### 4. LaSalle Invariance and Convergence to the KKT Set -/
section LaSalleAndGAS
variable {n p m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
private lemma const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} (hw : ∀ r ≥ 0, HasDerivAt w 0 r) {t : ℝ} (ht : 0 ≤ t) : w t = w 0 :=
  sub_eq_zero.mp (norm_le_zero_iff.mp (le_trans
    ((convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hw r hr).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le) le_rfl ht) (zero_mul _).le))

private lemma gas_eq_ineq_omega_isKKT (hass : Assumption1 f g A b) {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkPeq : 0 < kPeq) (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    {zStar : SPPIDState n p m} (hzStar : zStar ∈ kktStateSet f (affineEqMap A b) g)
    {z : ℝ → SPPIDState n p m} (hz : ∀ t ≥ 0, HasDerivWithinAt z
      (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z t)) (Set.Ici 0) t) :
    ∃ (zBar : SPPIDState n p m) (τ : ℕ → ℝ), (∀ k, 0 ≤ τ k) ∧
      Tendsto (fun k ↦ z (τ k)) atTop (𝓝 zBar) ∧ zBar ∈ kktStateSet f (affineEqMap A b) g := by
  let F := sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin
  let V := sppidLyapunov A kDeq kIeq kPin kIin zStar
  let W := sppidDissipation f (affineEqMap A b) g kPeq kPin zStar
  have hF_cont := continuous_sppidField hass.2.1 (contDiff_affineEqMap A b) hass.2.2.2.1
    kPeq kIeq hkDeq kPin kIin
  have hanti := antitoneOn_sppidLyapunov_along_trajectory hass hkPeq.le hkIeq hkDeq hkPin hkIin
    hzStar hz
  let K : Set (SPPIDState n p m) := {y | V y ≤ V (z 0)}
  have hzK : ∀ t ≥ 0, z t ∈ K := fun t ht ↦ hanti le_rfl ht ht
  obtain ⟨M_lip, hMK⟩ := ((isCompact_sppidLyapunov_sublevel A hkDeq hkIeq hkPin hkIin zStar
    (V (z 0))).image hF_cont).isBounded.exists_norm_le
  have hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M_lip * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hz (fun r hr ↦ hMK _ ⟨z r, hzK r hr, rfl⟩) hs ht
  obtain ⟨zBar, _, τ, hτ0, _, hτ_top, hz0, hcl, hlim, _, hzT_d⟩ :=
    Dynamics.exists_shiftedLimitCurve_hasDerivAt_of_autonomous
      (isCompact_sppidLyapunov_sublevel A hkDeq hkIeq hkPin hkIin zStar (V (z 0))) hzK
      hF_cont.continuousOn hz
  let zTilde := Dynamics.shiftedLimitCurve z τ (F zBar); let xT := fun t ↦ sppidPrimal (zTilde t)
  have hstep : ∀ t : ℝ, ∃ v' : ℝ, 0 ≤ t →
      HasDerivWithinAt (V ∘ z) v' (Set.Ici 0) t ∧ v' ≤ -W (z t) := fun t ↦ by
    by_cases ht : 0 ≤ t
    · obtain ⟨v', hv', hle⟩ := hasDerivWithinAt_sppidLyapunov_le hass
        (kPeq := kPeq) hkDeq hkIeq hkPin hkIin hzStar (hz t ht)
      exact ⟨v', fun _ ↦ ⟨hv', hle⟩⟩
    · exact ⟨0, fun h0 ↦ False.elim (ht h0)⟩
  choose V' hVd_imp using hstep
  have hW_zero : ∀ t ≥ 0, W (zTilde t) = 0 := fun t ht ↦
    Dynamics.eq_zero_of_hasDerivWithinAt_le_neg hzK (fun r hr ↦ (hcl r hr).2) hτ0 hτ_top hlim hzLip
      ⟨0, by rintro _ ⟨r, _, rfl⟩; exact sppidLyapunov_nonneg A hkDeq hkIeq hkPin hkIin zStar (z r)⟩
      (fun r hr ↦ (hVd_imp r hr).1) (fun r hr ↦ (hVd_imp r hr).2)
      (continuous_sppidDissipation hass.2.1 (contDiff_affineEqMap (k := 1) A b).continuous
        hass.2.2.2.1.continuous kPeq kPin zStar).continuousOn
      (fun y _ ↦ sppidDissipation_nonneg (affineEqMap A b) g hass.1 (diff_f hass)
        hkPeq.le hkPin zStar y) ht
  have hV_const : ∀ t ≥ 0, V (zTilde t) = V (zTilde 0) := fun t ht ↦
    Dynamics.lasalle_constancy_of_antitoneOn hzK (fun r hr ↦ (hcl r hr).2) hτ0 hτ_top hlim
      (continuous_sppidLyapunov A kDeq kIeq kPin kIin zStar).continuousOn hanti ht
  let νBar := sppidNu zBar; let ξBar := sppidXi zBar; let xStar := sppidPrimal zStar
  have hdiss : ∀ t ≥ 0, reluVec (sppidXi (zTilde t) + kPin • g (xT t)) = sppidXi (zTilde t) ∧
      affineEqMap A b (xT t) = 0 := fun t ht ↦ let h0 := (sppidDissipation_eq_zero_iff hass.1
    (diff_f hass) hkPeq hkPin zStar (zTilde t)).mp (hW_zero t ht); ⟨h0.2.1, h0.2.2⟩
  have hnuF : ∀ t ≥ 0, sppidNu (F (zTilde t)) = 0 := fun t ht ↦ by
    rw [sppidNu_sppidField, sppidEqDualField_def, (hdiss t ht).2, smul_zero]
  have hxiF : ∀ t ≥ 0, sppidXi (F (zTilde t)) = 0 := fun t ht ↦ by
    rw [sppidXi_sppidField, antiWindupIneqField_def, (hdiss t ht).1, sub_self, smul_zero]
  have hnu_const : ∀ t ≥ 0, sppidNu (zTilde t) = νBar := fun t ht ↦
    (const_of_hasDerivAt_zero (fun r hr ↦ hnuF r hr ▸ (hasDerivAt_sppid_iff.mp (hzT_d r hr)).2.1)
      ht).trans (congrArg sppidNu hz0)
  have hxi_const : ∀ t ≥ 0, sppidXi (zTilde t) = ξBar := fun t ht ↦
    (const_of_hasDerivAt_zero (fun r hr ↦ hxiF r hr ▸ (hasDerivAt_sppid_iff.mp (hzT_d r hr)).2.2)
      ht).trans (congrArg sppidXi hz0)
  have hkkt_bar : ∀ t ≥ 0, (∀ j, g (xT t) j ≤ 0) ∧ (∀ j, 0 ≤ ξBar j) ∧
      (∀ j, ξBar j * g (xT t) j = 0) := fun t ht ↦
    (reluVec_eq_self_iff_kkt hkPin ξBar (g (xT t))).mp
      (by have hr := (hdiss t ht).1; rwa [hxi_const t ht] at hr)
  have hxStar_opt := (isMinOn_iff_exists_isKKT_of_assumption1 hass xStar).mpr
    ⟨sppidNu zStar, sppidXi zStar, hzStar⟩
  let M := 1 + kDeq • (Aᵀ * A)
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp
    (by have hu := sppidMetricMatrix_isUnit (affineEqMap A b) hkDeq 0
        rwa [sppidMetricMatrix_affineEqMap] at hu))
  let uL := fun x ↦
    gradient f x + Aᵀ.toEuclideanLin νBar + (jacobianMatrix g x)ᵀ.toEuclideanLin ξBar
  have hxT_F : ∀ t ≥ 0, sppidPrimal (F (zTilde t)) = -M⁻¹.toEuclideanLin (uL (xT t)) :=
    fun t ht ↦ by
      have hr := (hdiss t ht).1; rw [hxi_const t ht] at hr
      simp only [F, sppidPrimal_sppidField, sppidPrimalField_def, sppidMetricMatrix_affineEqMap,
        jacobianMatrix_affineEqMap, hnu_const t ht, hxi_const t ht, (hdiss t ht).2, smul_zero,
        add_zero, hr, M, uL, xT]
  have hf_eq_xStar : ∀ t ≥ 0, f (xT t) = f xStar := fun t ht ↦ by
    have hVd1 : HasDerivWithinAt (V ∘ zTilde) (-⟪xT t - xStar, uL (xT t)⟫) (Set.Ici t) t := by
      refine (hasDerivWithinAt_sppidLyapunov_raw A kDeq kIeq kPin kIin zStar (s := Set.Ici t)
        (hzT_d t ht).hasDerivWithinAt).congr_deriv ?_
      change ⟪xT t - xStar, M.toEuclideanLin (sppidPrimal (F (zTilde t)))⟫ +
        kIeq⁻¹ * ⟪_, sppidNu (F (zTilde t))⟫ + (kIin * kPin)⁻¹ * ⟪_, sppidXi (F (zTilde t))⟫ = _
      rw [hxT_F t ht, map_neg, ← Matrix.mul_toEuclideanLin_apply, hMM, hnuF t ht, hxiF t ht]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hinner0 : -⟪xT t - xStar, uL (xT t)⟫ = 0 := (uniqueDiffWithinAt_Ici t).eq_deriv _ hVd1
      ((hasDerivWithinAt_const t (Set.Ici t) (V (zTilde 0))).congr
        (fun s (hs : t ≤ s) ↦ hV_const s (ht.trans hs)) (hV_const t ht))
    have hf_sub := hass.1.add_inner_le_of_hasFDerivAt
      ((diff_f hass (xT t)).hasGradientAt.hasFDerivAt) xStar
    rw [real_inner_comm, show xStar - xT t = -(xT t - xStar) by abel, inner_neg_left] at hf_sub
    have hA_zero : ⟪xT t - xStar, Aᵀ.toEuclideanLin νBar⟫ = 0 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, map_sub,
        sub_eq_zero.mp (hdiss t ht).2, sub_eq_zero.mp hxStar_opt.1.1, sub_self, inner_zero_left]
    have hg_sub := inner_jac_tr_le hass.2.2.1 (diff_gc hass) xStar (xT t) (hkkt_bar t ht).2.1
    have hg_np : ⟪g xStar - g (xT t), ξBar⟫ ≤ 0 := by
      rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun j _ ↦ ?_
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      rw [mul_sub, (hkkt_bar t ht).2.2 j, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ((hkkt_bar t ht).2.1 j) (hxStar_opt.1.2 j)
    rw [show xStar - xT t = -(xT t - xStar) by abel, inner_neg_left] at hg_sub
    dsimp [uL] at hinner0; rw [inner_add_right, inner_add_right] at hinner0
    exact le_antisymm (by linarith) (hxStar_opt.2 ⟨(hdiss t ht).2, (hkkt_bar t ht).1⟩)
  -- `L(xT t, νBar, ξBar) = f xStar` is constant; differentiating at `t = 0` forces `uL xBar = 0`
  let Lbar := fun x ↦ lagrangian f (affineEqMap A b) g x νBar ξBar; let xBar := sppidPrimal zBar
  have hL_const : ∀ t ≥ 0, Lbar (xT t) = f xStar := fun t ht ↦ by
    have hcs : ⟪ξBar, g (xT t)⟫ = 0 := by
      rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm, (hkkt_bar t ht).2.2 j]
    dsimp [Lbar]; rw [lagrangian_def, (hdiss t ht).2, inner_zero_right, hcs, hf_eq_xStar t ht]; ring
  have hx0 : xT 0 = xBar := congrArg sppidPrimal hz0; let w := M⁻¹.toEuclideanLin (uL xBar)
  have hx_d0 : HasDerivWithinAt xT (-w) (Set.Ici 0) 0 := by
    have hd := (hasDerivAt_sppid_iff.mp (hzT_d 0 le_rfl)).1.hasDerivWithinAt (s := Set.Ici 0)
    rwa [show sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin = F from rfl,
      hxT_F 0 le_rfl, hx0] at hd
  have hL_fd : HasFDerivAt Lbar _ xBar :=
    ((((diff_f hass xBar).hasGradientAt.hasFDerivAt.add
      ((innerSL ℝ νBar).hasFDerivAt.comp _ (differentiable_affineEqMap A b _).hasFDerivAt)).add
      ((innerSL ℝ ξBar).hasFDerivAt.comp _ (diff_g hass _).hasFDerivAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (lagrangian_def f (affineEqMap A b) g x νBar ξBar).symm)
  have hL_d1 : HasDerivWithinAt (Lbar ∘ xT) (-⟪uL xBar, w⟫) (Set.Ici 0) 0 := by
    refine ((hx0.symm ▸ hL_fd).comp_hasDerivWithinAt (0 : ℝ) hx_d0).congr_deriv ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, hx0]
    have hh_tr := jacobianMatrix_transpose_mulVec (differentiable_affineEqMap A b xBar) νBar (-w)
    rw [jacobianMatrix_affineEqMap] at hh_tr
    rw [← hh_tr, ← jacobianMatrix_transpose_mulVec (diff_g hass _) ξBar (-w)]
    dsimp [uL]; rw [inner_add_left, inner_add_left, inner_neg_right, inner_neg_right,
      inner_neg_right]; ring
  have huL_quad : ⟪uL xBar, w⟫ = 0 := neg_eq_zero.mp ((uniqueDiffWithinAt_Ici 0).eq_deriv _ hL_d1
    ((hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (f xStar)).congr
      (fun t ht ↦ hL_const t ht) (hL_const 0 le_rfl)))
  have hMw : M.toEuclideanLin w = uL xBar := by
    dsimp [w]; rw [← Matrix.mul_toEuclideanLin_apply, hMM]; simp [Matrix.toEuclideanLin]
  have huL_zero : uL xBar = 0 := by
    rw [← hMw, real_inner_comm] at huL_quad
    rw [← hMw, norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((norm_sq_le_inner_metric A hkDeq w).trans_eq huL_quad) (sq_nonneg _))), map_zero]
  refine ⟨zBar, τ, hτ0, by simpa only [add_zero, zTilde, hz0] using hlim 0 le_rfl, ?_⟩
  rw [mem_kktStateSet_iff, isKKT_iff, jacobianMatrix_affineEqMap]
  refine ⟨huL_zero, by simpa [hx0] using (hdiss 0 le_rfl).2,
    fun j ↦ by simpa [hx0] using (hkkt_bar 0 le_rfl).1 j, (hkkt_bar 0 le_rfl).2.1, fun j ↦ ?_⟩
  change ξBar j * g xBar j = 0; rw [← hx0]; exact (hkkt_bar 0 le_rfl).2.2 j

/-- **Convergence to the KKT set (Theorem 3.2(i))**: under `Assumption1` and
nonemptiness of `kktStateSet`, every SPPID trajectory on `[0, ∞)` converges to a KKT point. -/
theorem gas_eq_ineq_item1 (hass : Assumption1 f g A b) {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkPeq : 0 < kPeq) (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (hne : (kktStateSet f (affineEqMap A b) g).Nonempty) {z : ℝ → SPPIDState n p m}
    (hz : ∀ t ≥ 0, HasDerivWithinAt z
      (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z t)) (Set.Ici 0) t) :
    Tendsto (fun t ↦ Metric.infDist (z t) (kktStateSet f (affineEqMap A b) g)) atTop (𝓝 0) ∧
      ∃ zLim ∈ kktStateSet f (affineEqMap A b) g, Tendsto z atTop (𝓝 zLim) := by
  obtain ⟨zStar, hzStar⟩ := hne
  obtain ⟨zBar, τ, hτ0, hlim0, hzBar_kkt⟩ :=
    gas_eq_ineq_omega_isKKT hass hkPeq hkIeq hkDeq hkPin hkIin hzStar hz
  let Vbar := sppidLyapunov A kDeq kIeq kPin kIin zBar
  have hanti_bar := antitoneOn_sppidLyapunov_along_trajectory hass hkPeq.le hkIeq hkDeq hkPin hkIin
    hzBar_kkt hz
  have hVs0 : Tendsto (fun k ↦ Vbar (z (τ k))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sppidLyapunov_self] using
      (continuous_sppidLyapunov A kDeq kIeq kPin kIin zBar).continuousAt.tendsto.comp hlim0
  have hVt0 : Tendsto (fun t ↦ Vbar (z t)) atTop (𝓝 0) :=
    tendsto_order.mpr ⟨fun _ hb ↦ Eventually.of_forall fun t ↦ hb.trans_le
      (sppidLyapunov_nonneg A hkDeq hkIeq hkPin hkIin zBar (z t)), fun r hr ↦ by
      obtain ⟨N, hN⟩ := (hVs0.eventually (gt_mem_nhds hr)).exists
      exact eventually_atTop.mpr ⟨τ N, fun t ht ↦
        (hanti_bar (hτ0 N) ((hτ0 N).trans ht) ht).trans_lt hN⟩⟩
  let c := (1 / 2 : ℝ) * min 1 (min kIeq⁻¹ (kIin * kPin)⁻¹); have hc : 0 < c := by positivity
  have hnorm0 : Tendsto (fun t ↦ ‖z t - zBar‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).mpr
      (le_sppidLyapunov_of_pos A hkDeq zBar (z t))))
      (by simpa only [Function.comp_def, zero_div, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (hVt0.div_const c))
  exact ⟨squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun _ ↦ Metric.infDist_le_dist_of_mem hzBar_kkt) (by simpa only [dist_eq_norm] using hnorm0),
    zBar, hzBar_kkt, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0⟩

theorem omegaLimitSet_sppid_subset_kktStateSet (hass : Assumption1 f g A b)
    {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkPeq : 0 < kPeq) (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (hne : (kktStateSet f (affineEqMap A b) g).Nonempty) {z : ℝ → SPPIDState n p m}
    (hz : ∀ t ≥ 0, HasDerivWithinAt z
      (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z t)) (Set.Ici 0) t) :
    (ODE.omegaLimitSet z).Nonempty ∧ ODE.omegaLimitSet z ⊆ kktStateSet f (affineEqMap A b) g := by
  obtain ⟨_, zLim, hzLim_kkt, hzt⟩ := gas_eq_ineq_item1 hass hkPeq hkIeq hkDeq hkPin hkIin hne hz
  refine ⟨⟨zLim, (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mpr ⟨fun k : ℕ ↦ (k : ℝ),
    Nat.cast_nonneg, tendsto_natCast_atTop_atTop, hzt.comp tendsto_natCast_atTop_atTop⟩⟩,
    fun w hw ↦ ?_⟩
  obtain ⟨s, _, hs_top, hs_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hw
  exact tendsto_nhds_unique hs_lim (hzt.comp hs_top) ▸ hzLim_kkt

theorem gas_eq_ineq_item1_of_exists_isMinOn (hass : Assumption1 f g A b)
    {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkPeq : 0 < kPeq) (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (hex : ∃ xStar ∈ feasibleSet (affineEqMap A b) g,
      IsMinOn f (feasibleSet (affineEqMap A b) g) xStar) {z : ℝ → SPPIDState n p m}
    (hz : ∀ t ≥ 0, HasDerivWithinAt z
      (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z t)) (Set.Ici 0) t) :
    Tendsto (fun t ↦ Metric.infDist (z t) (kktStateSet f (affineEqMap A b) g)) atTop (𝓝 0) ∧
      ∃ zLim ∈ kktStateSet f (affineEqMap A b) g, Tendsto z atTop (𝓝 zLim) :=
  gas_eq_ineq_item1 hass hkPeq hkIeq hkDeq hkPin hkIin
    (kktStateSet_nonempty_of_exists_isMinOn hass hex) hz

/-- **Global asymptotic stability of the unique KKT point (Theorem 3.2(ii))**. -/
theorem gas_eq_ineq_item2 (hass : Assumption1 f g A b) (hf_sc : StrictConvexOn ℝ Set.univ f)
    (hlicq : ∀ xStar νStar ξStar, IsKKT f (affineEqMap A b) g xStar νStar ξStar →
      HasLICQ (affineEqMap A b) g xStar)
    (hne : (kktStateSet f (affineEqMap A b) g).Nonempty) {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkPeq : 0 < kPeq) (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    ∃ zStar : SPPIDState n p m, (∀ z, z ∈ kktStateSet f (affineEqMap A b) g ↔ z = zStar) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → SPPIDState n p m,
        (∀ t ≥ 0, HasDerivWithinAt z
          (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z t)) (Set.Ici 0) t) →
        ‖z 0 - zStar‖ < δ → ∀ t ≥ 0, ‖z t - zStar‖ < ε) ∧
      (∀ z : ℝ → SPPIDState n p m,
        (∀ t ≥ 0, HasDerivWithinAt z
          (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z t)) (Set.Ici 0) t) →
        Tendsto z atTop (𝓝 zStar)) := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨⟨xStar, νStar, ξStar⟩, hkktStar, huniq_prod⟩ :=
    exists_unique_kkt_of_strictConvex_hasLICQ A b (fun _ ↦ rfl) hf_sc hass.2.2.1
      (fun y ↦ diff_f hass y) (fun j y ↦ diff_gc hass j y)
      ⟨sppidPrimal z₀, sppidNu z₀, sppidXi z₀, hz₀⟩ hlicq
  let zStar := sppidPack xStar νStar ξStar
  have hzStar_mem := (sppidPack_mem_kktStateSet_iff xStar νStar ξStar).mpr hkktStar
  have huniq : ∀ z, z ∈ kktStateSet f (affineEqMap A b) g ↔ z = zStar := fun z ↦
    ⟨fun hz ↦ by
      have hp := huniq_prod (sppidPrimal z, sppidNu z, sppidXi z) hz
      rw [← sppidPack_eta z, show sppidPrimal z = xStar from congrArg Prod.fst hp,
        show sppidNu z = νStar from congrArg (Prod.fst ∘ Prod.snd) hp,
        show sppidXi z = ξStar from congrArg (Prod.snd ∘ Prod.snd) hp],
     fun heq ↦ heq ▸ hzStar_mem⟩
  refine ⟨zStar, huniq, fun ε hε ↦ ?_, fun z hz ↦ ?_⟩
  · let cMin := (1 / 2 : ℝ) * min 1 (min kIeq⁻¹ (kIin * kPin)⁻¹)
    let cMax := max 1 ((1 / 2 : ℝ) * max ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (1 + kDeq • (Aᵀ * A))‖ (max kIeq⁻¹ (kIin * kPin)⁻¹))
    have hcMin : 0 < cMin := by positivity
    have hcMax : 0 < cMax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨Real.sqrt (cMin / cMax) * ε, by positivity, fun z hz hinit t ht ↦ ?_⟩
    have hanti := antitoneOn_sppidLyapunov_along_trajectory hass hkPeq.le hkIeq hkDeq hkPin hkIin
      hzStar_mem hz
    have hhi := (sppidLyapunov_le A kDeq kIeq kPin kIin zStar (z 0)).trans
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) _) (sq_nonneg _))
    have hlt_sq : cMax * ‖z 0 - zStar‖ ^ 2 < cMin * ε ^ 2 := by
      have h1 : ‖z 0 - zStar‖ ^ 2 < (Real.sqrt (cMin / cMax) * ε) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (z 0 - zStar)]) hinit
      have h2 : cMax * (Real.sqrt (cMin / cMax) * ε) ^ 2 = cMin * ε ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_pos hcMin hcMax).le]; field_simp [hcMax.ne']
      nlinarith
    exact (abs_lt_of_sq_lt_sq' (lt_of_mul_lt_mul_left (((le_sppidLyapunov_of_pos A hkDeq
      zStar (z t)).trans (hanti le_rfl ht ht)).trans_lt (hhi.trans_lt hlt_sq))
      hcMin.le) hε.le).2
  · obtain ⟨_, zLim, hzLim, hlim⟩ := gas_eq_ineq_item1 hass hkPeq hkIeq hkDeq hkPin hkIin
      ⟨zStar, hzStar_mem⟩ hz
    rwa [(huniq zLim).mp hzLim] at hlim
end LaSalleAndGAS

/-! ### 5. Source Discrepancy Counterexample and Non-Degenerate Witness -/
section CounterexampleAndWitness
private abbrev p0F2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
private abbrev p1F2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1

private lemma grad_fin2_at (c₀ c₁ : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hfd : HasFDerivAt f (c₀ • p0F2 + c₁ • p1F2) x) :
    gradient f x = WithLp.toLp 2 ![c₀, c₁] :=
  HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv <| by
    ext v; simp [p0F2, p1F2, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two]; ring))
private lemma hasLICQ_fin2_fin1_const {A : Matrix (Fin 1) (Fin 2) ℝ} {b : EuclideanSpace ℝ (Fin 1)}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)} (x : EuclideanSpace ℝ (Fin 2))
    (h1 : ∃ c₀ c₁, gradient (fun y ↦ g y 0) x = WithLp.toLp 2 ![c₀, c₁] ∧
      (0 ∉ activeSet g x ∨ A 0 0 * c₁ - A 0 1 * c₀ ≠ 0))
    (hA0 : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0) : HasLICQ (affineEqMap A b) g x := by
  rw [hasLICQ_iff_forall_sum_eq_zero]; intro lam mu hsupp hsum
  obtain ⟨c₀, c₁, hg, hdet⟩ := h1
  have hgh : gradient (fun y ↦ affineEqMap A b y 0) x = WithLp.toLp 2 ![A 0 0, A 0 1] := by
    ext i; rw [← jacobianMatrix_apply, jacobianMatrix_affineEqMap]; fin_cases i <;> rfl
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hgh, hg] at hsum
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply] at hc0 hc1
  have hmu0 : mu 0 = 0 := hdet.elim (hsupp 0) fun hnz ↦ by_contra fun hm ↦ hnz <|
    (mul_eq_zero.mp (show (A 0 0 * c₁ - A 0 1 * c₀) * mu 0 = 0 by
      linear_combination A 0 0 * hc1 - A 0 1 * hc0)).resolve_right hm
  have hlam0 : lam 0 = 0 := by
    rw [hmu0, zero_mul, add_zero] at hc0 hc1
    rcases hA0 with h | h <;> [(exact (mul_eq_zero.mp hc0).resolve_right h);
      (exact (mul_eq_zero.mp hc1).resolve_right h)]
  exact ⟨funext fun i ↦ by fin_cases i; exact hlam0, funext fun j ↦ by fin_cases j; exact hmu0⟩
/-- **Counterexample for missing KKT nonemptiness under `Assumption1`**: `f(x)=exp(x₀)+(1/2)x₁²`,
`A = [[0, 1]]`, `b = 0`, `g(x) = -1` satisfies `Assumption1`, strict convexity, and `HasLICQ`, yet
`kktStateSet = ∅` and `x(t) = (-log(t + 1), 0)` diverges (`‖z(t)‖ → +∞`). -/
theorem exists_assumption1_empty_kkt_divergent_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x 0) + (1 / 2 : ℝ) * (x 1) ^ 2
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 fun _ ↦ -1
    let z : ℝ → SPPIDState 2 1 1 := fun t ↦ sppidPack (WithLp.toLp 2 ![-Real.log (t + 1), 0]) 0 0
    Assumption1 f g A b ∧ StrictConvexOn ℝ Set.univ f ∧
      (∀ x, HasLICQ (affineEqMap A b) g x) ∧ kktStateSet f (affineEqMap A b) g = ∅ ∧
      (∀ t ≥ 0, HasDerivWithinAt z
        (sppidField f (affineEqMap A b) g 1 1 1 1 1 (z t)) (Set.Ici 0) t) ∧
      Tendsto (fun t ↦ ‖z t‖) atTop atTop := by
  intro f A b g z
  have hsc : StrictConvexOn ℝ Set.univ f := by
    have hexp := StrictMono.strictConvexOn_univ_of_deriv Real.continuous_exp
      (by rw [Real.deriv_exp]; exact Real.exp_strictMono)
    have hsq := StrictMono.strictConvexOn_univ_of_deriv (by fun_prop : Continuous fun s : ℝ ↦
      (1 / 2 : ℝ) * s ^ 2) fun a b hab ↦ by
        have hd : ∀ s : ℝ, deriv (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) s = s := fun s ↦
          (((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
        rwa [hd, hd]
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; by_cases h0 : x 0 = y 0
    · have hlt := hsq.2 (mem_univ (x 1)) (mem_univ (y 1))
        (fun h1 ↦ hxy (by ext i; fin_cases i; exacts [h0, h1])) ha hb hab
      have hle := hexp.convexOn.2 (mem_univ (x 0)) (mem_univ (y 0)) ha.le hb.le hab
      simp only [smul_eq_mul] at hlt hle; linarith
    · have hlt := hexp.2 (mem_univ (x 0)) (mem_univ (y 0)) h0 ha hb hab
      have hle := hsq.convexOn.2 (mem_univ (x 1)) (mem_univ (y 1)) ha.le hb.le hab
      simp only [smul_eq_mul] at hlt hle; linarith
  have hgrad_f : ∀ x, gradient f x = WithLp.toLp 2 ![Real.exp (x 0), x 1] := fun x ↦
    grad_fin2_at (Real.exp (x 0)) (x 1) (((p0F2.hasFDerivAt (x := x)).exp.add
      (((p1F2.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv
      (by ext v; simp [p0F2, p1F2]; ring))
  refine ⟨⟨hsc.convexOn, (Real.contDiff_exp.comp p0F2.contDiff).add
      (contDiff_const.mul (p1F2.contDiff.pow 2)), fun _ ↦ convexOn_const (-1) convex_univ,
      contDiff_const, 0, by simp [b], fun _ ↦ by norm_num [g]⟩, hsc,
    fun x ↦ hasLICQ_fin2_fin1_const x ⟨0, 0, by ext i; fin_cases i <;> simp [g],
      Or.inl (by rw [mem_activeSet_iff]; norm_num [g])⟩ (Or.inr (by norm_num [A])),
    ?_, fun t ht ↦ ?_, tendsto_atTop_mono' atTop ?_
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))⟩
  · ext w; simp only [mem_empty_iff_false, iff_false, mem_kktStateSet_iff, isKKT_iff,
      jacobianMatrix_affineEqMap]; rintro ⟨hstat, _, _, _, _⟩
    have hc0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hstat
    have hg0 : jacobianMatrix g (sppidPrimal w) = 0 := by
      ext j i; rw [jacobianMatrix_eq_fderiv_single]
      change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ)) _ _ = 0; simp
    rw [PiLp.add_apply, PiLp.add_apply, hgrad_f, hg0] at hc0
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at hc0
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]; have ht1 : 0 < t + 1 := by linarith
    have hlog_d := ((((by simpa using (hasDerivAt_id t).add_const 1 :
      HasDerivAt (fun s ↦ s + 1) 1 t).log ht1.ne').neg)).congr_deriv (by ring : _ = -(t + 1)⁻¹)
    have hx_d : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![-Real.log (s + 1), (0 : ℝ)])
        (WithLp.toLp 2 ![-(t + 1)⁻¹, 0]) t := by
      rw [show (fun s : ℝ ↦ WithLp.toLp 2 ![-Real.log (s + 1), (0 : ℝ)]) =
          fun s ↦ (-Real.log (s + 1)) • e₀ by ext s i; fin_cases i <;> simp [e₀]]
      exact (hlog_d.smul_const e₀).congr_deriv (by ext i; fin_cases i <;> simp [e₀])
    have hMinv : (1 + (1 : ℝ) • (Aᵀ * A))⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ)] :=
      Matrix.inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply]; norm_num)
    have hh0 : affineEqMap A b (WithLp.toLp 2 ![-Real.log (t + 1), 0]) = 0 := by
      ext i; fin_cases i; simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hrel0 : reluVec ((0 : EuclideanSpace ℝ (Fin 1)) +
        (1 : ℝ) • g (WithLp.toLp 2 ![-Real.log (t + 1), 0])) = 0 := by ext j; fin_cases j; simp [g]
    refine (hasDerivWithinAt_sppidPack_iff.mpr ⟨hx_d.hasDerivWithinAt,
      hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩).congr_deriv ?_
    dsimp only [z]; rw [sppidField_sppidPack]; congr 1
    · rw [sppidPrimalField_def, sppidMetricMatrix_affineEqMap, jacobianMatrix_affineEqMap, hMinv,
        hh0, smul_zero, add_zero, map_zero, add_zero, hrel0, map_zero, add_zero, hgrad_f]
      ext i; fin_cases i <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, Real.exp_neg, Real.exp_log ht1]
    · rw [sppidEqDualField_def, hh0, smul_zero]
    · rw [antiWindupIneqField_def, hrel0, sub_zero, smul_zero]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, z, sppidPack_apply_inl,
      Matrix.cons_val_zero, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ t + 1))]
      using PiLp.norm_apply_le (z t) (Sum.inl 0)
/-- **Non-degenerate intended-domain witness (`n = 2, p = 1, m = 1`)** jointly satisfying all
hypotheses of `gas_eq_ineq_item2` with `x₀ + x₁ = 1`, `x₀ ≤ 0`, `ν⋆ = -1, ξ⋆ = 3`. -/
theorem gas_eq_ineq_witness_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ((x 0 - 2) ^ 2 + (x 1) ^ 2)
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x 0]
    let zStar : SPPIDState 2 1 1 :=
      sppidPack (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![-1]) (WithLp.toLp 2 ![3])
    Assumption1 f g A b ∧ StrictConvexOn ℝ Set.univ f ∧
      (∀ x ∈ feasibleSet (affineEqMap A b) g, HasLICQ (affineEqMap A b) g x) ∧
      sppidMetricMatrix (affineEqMap A b) 1 0 0 1 ≠ 0 ∧
      (∀ z, z ∈ kktStateSet f (affineEqMap A b) g ↔ z = zStar) ∧
      (∀ z : ℝ → SPPIDState 2 1 1,
        (∀ t ≥ 0, HasDerivWithinAt z
          (sppidField f (affineEqMap A b) g 1 1 1 1 1 (z t)) (Set.Ici 0) t) →
        Tendsto z atTop (𝓝 zStar)) := by
  intro f A b g zStar
  have hf_sc : StrictConvexOn ℝ Set.univ f := (isStronglyConvex_iff_convex_sub.mpr ⟨one_pos, by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun x ↦ -2 * x 0 + 2 by
      funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f]; ring]
    exact (((-2 : ℝ) • p0F2.toLinearMap).convexOn convex_univ).add_const 2⟩ :
    IsStronglyConvex 1 f).strictConvexOn
  have hass : Assumption1 f g A b := ⟨hf_sc.convexOn,
    contDiff_const.mul (((p0F2.contDiff.sub contDiff_const).pow 2).add (p1F2.contDiff.pow 2)),
    fun j ↦ by fin_cases j; exact p0F2.toLinearMap.convexOn convex_univ,
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.mpr fun i ↦ by fin_cases i; exact p0F2.contDiff),
    WithLp.toLp 2 ![-1, 2],
    by ext i; fin_cases i; simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring,
    fun j ↦ by fin_cases j; simp [g]⟩
  have hgrad_g0 : ∀ x, gradient (fun y ↦ g y 0) x = WithLp.toLp 2 ![1, 0] := fun x ↦
    grad_fin2_at 1 0 ((p0F2.hasFDerivAt (x := x)).congr_fderiv (by ext v; simp [p0F2]))
  have hlicq_all : ∀ x, HasLICQ (affineEqMap A b) g x := fun x ↦
    hasLICQ_fin2_fin1_const x ⟨1, 0, hgrad_g0 x, Or.inr (by norm_num [A])⟩
      (Or.inl (by norm_num [A]))
  have hlicq : ∀ x ∈ feasibleSet (affineEqMap A b) g, HasLICQ (affineEqMap A b) g x :=
    fun x _ ↦ hlicq_all x
  have hkkt : zStar ∈ kktStateSet f (affineEqMap A b) g := by
    have hgrad_f : gradient f (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![0 - 2, 1] :=
      grad_fin2_at (0 - 2) 1 (((((p0F2.hasFDerivAt (x := WithLp.toLp 2
        ![0, 1])).sub_const 2).pow 2).add ((p1F2.hasFDerivAt (x := WithLp.toLp 2 ![0, 1])).pow
        2)).const_mul (1 / 2 : ℝ) |>.congr_fderiv (by ext v; simp [p0F2, p1F2]; ring))
    rw [sppidPack_mem_kktStateSet_iff, isKKT_iff, jacobianMatrix_affineEqMap]
    refine ⟨?_, ?_, fun j ↦ by fin_cases j; simp [g], fun j ↦ by fin_cases j; norm_num,
      fun j ↦ by fin_cases j; simp [g]⟩
    · ext i; rw [PiLp.add_apply, PiLp.add_apply, hgrad_f,
        jacobianMatrix_transpose_toEuclideanLin_eq_sum, Fin.sum_univ_one, hgrad_g0]
      fin_cases i <;>
        simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      norm_num
    · ext i; fin_cases i; simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  obtain ⟨zU, huniqU, _, hgasU⟩ :=
    gas_eq_ineq_item2 hass hf_sc (fun x _ _ _ ↦ hlicq_all x) ⟨zStar, hkkt⟩
      one_pos one_pos zero_le_one one_pos one_pos
  obtain rfl : zStar = zU := (huniqU zStar).mp hkkt
  refine ⟨hass, hf_sc, hlicq, ?_, huniqU, hgasU⟩
  rw [sppidMetricMatrix_affineEqMap]; simp [A, Matrix.mul_apply]
end CounterexampleAndWitness

end
end Papers.arxiv_2609_31086
