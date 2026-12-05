module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Shapiro, "Frenet turns",
   arXiv:2606.10606, https://arxiv.org/abs/2606.10606v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2606_10606.CnPerturbations

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three-Dimensional Frenet Turns: Literal `C³` Obstruction and Valid Formulations

Formalization of the three-dimensional obstruction and the two standard valid three-dimensional
theorems corresponding to `k(3) = 2` in Boris Shapiro's *Frenet Turns* (`arXiv:2606.10606`):

1. **Literal `C³` obstruction**: In the literal `C³` curve topology of Definition
   `\ref{eq:Wronskian}` and Theorem `\ref{thm:Cn-main}`, no `m`-times covered circle `c_m`
   (`m ≥ 1`) admits arbitrarily `C²`-small (hence `C³`-small) closed nondegenerate perturbations
   in `ℝ³`, so `AdmitsSmallCnNondegenPerturb 3 m` is false for every `m ≥ 1` and
   `minPerturbTurns 3 = 0 ≠ 2` (recorded in `README.md#formalization-notes`).
2. **`C¹`-small one-turn nondegenerate perturbations**: If `C³` smallness is relaxed to `C¹`
   smallness, then even the once-covered circle `c_1` admits arbitrarily `C¹`-small smooth closed
   nondegenerate perturbations in `ℝ³` via high-frequency small-amplitude helical oscillations.
3. **Locally convex regular homotopy from `c_2`**: Under the classical Fenchel--Milnor condition
   preserving local convexity (`γ' × γ'' ≠ 0`), the twice-covered circle `c_2` is smoothly
   regularly homotopic through closed locally convex space curves to a closed nondegenerate curve.

## Main declarations

* `Papers.arxiv_2606_10606.crossProduct3D`,
  `Papers.arxiv_2606_10606.IsLocallyConvex3D`: Euclidean cross product and three-dimensional
  local convexity (`γ' × γ'' ≠ 0`).
* `Papers.arxiv_2606_10606.no_c2_close_nondegen_three`,
  `Papers.arxiv_2606_10606.not_admitsSmallCnNondegenPerturb_three`,
  `Papers.arxiv_2606_10606.minPerturbTurns_three_eq_zero`,
  `Papers.arxiv_2606_10606.thm_Cn_main_three_counterexample`: proof that no covered circle `c_m`
  (`m ≥ 1`) has `C²`-close closed nondegenerate perturbations in `ℝ³`, so `minPerturbTurns 3 = 0`.
* `Papers.arxiv_2606_10606.oneTurnPerturb3D`,
  `Papers.arxiv_2606_10606.c1_one_turn_perturbation_three`: explicit smooth `2π`-periodic
  nondegenerate perturbations of `c_1` converging to `c_1` in `C¹`.
* `Papers.arxiv_2606_10606.twoTurnHomotopy3D`,
  `Papers.arxiv_2606_10606.regular_homotopy_two_turn_three`: explicit smooth regular homotopy
  through closed locally convex space curves from `c_2` to a closed nondegenerate curve in `ℝ³`.

## Source correspondence

* `NumberOfTurnsFF_Checked.tex`:
  - Section 1 and Section 2 (Fenchel--Milnor discussion, lines 214--220).

## Formalization Notes

See `README.md#formalization-notes`: in `arXiv:2606.10606v1` (Theorem `\ref{thm:Cn-main}`),
the literal `C³`-topology value `k(3) = 2` is unattainable (`minPerturbTurns 3 = 0`); valid
three-dimensional statements hold either in the `C¹` topology (where one turn suffices) or under
locally convex regular homotopy starting from `c_2`.
-/

@[expose] public section

namespace Papers.arxiv_2606_10606

open MeasureTheory Real
open scoped ContDiff

/-! ### 1. Cross Product and Local Convexity in `ℝ³` -/

/-- Standard Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def crossProduct3D (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem crossProduct3D_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3D u v =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := rfl

@[simp, grind =]
theorem crossProduct3D_apply (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    crossProduct3D u v i =
      (![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] : Fin 3 → ℝ) i :=
  rfl

/-- A closed `C³` curve `γ : ℝ → ℝ³` is *locally convex* if its velocity and acceleration are
linearly independent everywhere (`γ'(t) × γ''(t) ≠ 0` for all `t`), so its Frenet curvature is
nowhere vanishing. -/
def IsLocallyConvex3D (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ 3 γ ∧ IsPeriodicCurve 3 γ ∧
    ∀ t : ℝ, crossProduct3D (iteratedDeriv 1 γ t) (iteratedDeriv 2 γ t) ≠ 0

theorem isLocallyConvex3D_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLocallyConvex3D γ ↔
      ContDiff ℝ 3 γ ∧ IsPeriodicCurve 3 γ ∧
        ∀ t : ℝ, crossProduct3D (iteratedDeriv 1 γ t) (iteratedDeriv 2 γ t) ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isLocallyConvex3D_iff (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLocallyConvex3D γ ↔
      ContDiff ℝ 3 γ ∧ IsPeriodicCurve 3 γ ∧
        ∀ t : ℝ, crossProduct3D (iteratedDeriv 1 γ t) (iteratedDeriv 2 γ t) ≠ 0 := Iff.rfl

/-! ### 2. Private Calculus Helpers for Euclidean Space Curves -/

private lemma clm_iteratedDeriv_euc {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ∀ (k : ℕ) {f : ℝ → EuclideanSpace ℝ (Fin n)}, ContDiff ℝ k f →
      iteratedDeriv k (fun t ↦ L (f t)) = fun t ↦ L (iteratedDeriv k f t)
  | 0, f, _ => by simp
  | k + 1, f, hf => by
    have hk : ContDiff ℝ k f := hf.of_le (by norm_num)
    have ih := clm_iteratedDeriv_euc L k hk
    have hlt : ((k : ℕ) : WithTop ℕ∞) < ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self k
    have hdiff : Differentiable ℝ (iteratedDeriv k f) := hf.differentiable_iteratedDeriv k hlt
    funext t
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hd : HasDerivAt (fun x ↦ L (iteratedDeriv k f x))
        (L (deriv (iteratedDeriv k f) t)) t :=
      L.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt
    rw [show iteratedDeriv k (fun x ↦ L (f x)) = fun x ↦ L (iteratedDeriv k f x) from ih]
    exact hd.deriv

private lemma iteratedDeriv_one_eq {f f' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x) :
    iteratedDeriv 1 f = f' :=
  funext fun x ↦ by rw [iteratedDeriv_one]; exact (h1 x).deriv

private lemma iteratedDeriv_two_eq {f f' f'' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x) :
    iteratedDeriv 2 f = f'' :=
  funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one_eq h1]; exact (h2 x).deriv

private lemma iteratedDeriv_three_eq_at {f f' f'' : ℝ → ℝ} {f''' t : ℝ}
    (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x)
    (h3 : HasDerivAt f'' f''' t) :
    iteratedDeriv 3 f t = f''' := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_eq h1 h2]
  exact h3.deriv

private lemma euc3_iteratedDeriv_apply {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {k : ℕ}
    (hγ : ContDiff ℝ k γ) (i : Fin 3) (t : ℝ) :
    iteratedDeriv k γ t i = iteratedDeriv k (fun s ↦ γ s i) t :=
  (congrFun (clm_iteratedDeriv_euc (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i) k hγ) t).symm

private lemma periodic_iteratedDeriv_real {f : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) T := fun t ↦ by
  rw [← congrFun (iteratedDeriv_comp_add_const k f T) t,
    show (fun z ↦ f (z + T)) = f from funext hf]

private lemma continuous_wronskian_three {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 3 γ) : Continuous (wronskian 3 γ) := by
  let proj : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
    Matrix.of fun i j ↦ iteratedDeriv (j.val + 1) γ t i
  have hM : Continuous M := continuous_matrix fun i j ↦
    (proj i).continuous.comp (hγ.continuous_iteratedDeriv (j.val + 1) (by exact_mod_cast j.isLt))
  exact hM.matrix_det

private lemma continuous_ne_zero_const_sign {f : ℝ → ℝ} (hf : Continuous f)
    (hne : ∀ t : ℝ, f t ≠ 0) :
    (∀ t : ℝ, 0 < f t) ∨ (∀ t : ℝ, f t < 0) := by
  rcases lt_trichotomy (f 0) 0 with h0 | h0 | h0
  · refine Or.inr fun t ↦ ?_
    by_contra ht
    push Not at ht
    obtain ⟨c, hc⟩ := intermediate_value_univ 0 t hf ⟨h0.le, ht⟩
    exact hne c hc
  · exact absurd h0 (hne 0)
  · refine Or.inl fun t ↦ ?_
    by_contra ht
    push Not at ht
    obtain ⟨c, hc⟩ := intermediate_value_univ t 0 hf ⟨ht, h0.le⟩
    exact hne c hc

private lemma wronskian_three_eq {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 3 γ)
    (t : ℝ) :
    let g : Fin 3 → ℝ → ℝ := fun i s ↦ γ s i
    let d1 : Fin 3 → ℝ → ℝ := fun i ↦ iteratedDeriv 1 (g i)
    let d2 : Fin 3 → ℝ → ℝ := fun i ↦ iteratedDeriv 2 (g i)
    let d3 : Fin 3 → ℝ → ℝ := fun i ↦ iteratedDeriv 3 (g i)
    wronskian 3 γ t =
      (d1 1 t * d2 2 t - d1 2 t * d2 1 t) * d3 0 t +
      (d1 2 t * d2 0 t - d1 0 t * d2 2 t) * d3 1 t +
      (d1 0 t * d2 1 t - d1 1 t * d2 0 t) * d3 2 t := by
  have e1 := fun i ↦ euc3_iteratedDeriv_apply (hγ.of_le (by norm_num)) i t (k := 1)
  have e2 := fun i ↦ euc3_iteratedDeriv_apply (hγ.of_le (by norm_num)) i t (k := 2)
  have e3 := fun i ↦ euc3_iteratedDeriv_apply hγ i t (k := 3)
  rw [wronskian_apply, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd]
  rw [e1 0, e1 1, e1 2, e2 0, e2 1, e2 2, e3 0, e3 1, e3 2]
  ring

/-! ### 3. Literal `C³` Obstruction for `coveredCircle 3 m` (`m ≥ 1`) -/

private lemma coveredCircle_three_derivs (m : ℕ) (t : ℝ) :
    let c0 : ℝ → ℝ := fun s ↦ Real.sin (m * s)
    let c1 : ℝ → ℝ := fun s ↦ Real.cos (m * s)
    iteratedDeriv 1 c0 t = (m : ℝ) * Real.cos (m * t) ∧
    iteratedDeriv 1 c1 t = -(m : ℝ) * Real.sin (m * t) ∧
    iteratedDeriv 2 c0 t = -((m : ℝ) ^ 2) * Real.sin (m * t) ∧
    iteratedDeriv 2 c1 t = -((m : ℝ) ^ 2) * Real.cos (m * t) := by
  have hs : ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.sin (m * s)) ((m : ℝ) * Real.cos (m * x)) x := fun x ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin ((m : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (m : ℝ))
  have hc : ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.cos (m * s)) (-(m : ℝ) * Real.sin (m * x)) x := fun x ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos ((m : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (m : ℝ))
  have hs2 : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ (m : ℝ) * Real.cos (m * s))
      (-((m : ℝ) ^ 2) * Real.sin (m * x)) x := fun x ↦ by
    convert ((hc x).const_mul (m : ℝ)) using 1
    ring
  have hc2 : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ -(m : ℝ) * Real.sin (m * s))
      (-((m : ℝ) ^ 2) * Real.cos (m * x)) x := fun x ↦ by
    convert ((hs x).const_mul (-(m : ℝ))) using 1
    ring
  refine ⟨congrFun (iteratedDeriv_one_eq hs) t, congrFun (iteratedDeriv_one_eq hc) t, ?_, ?_⟩
  · rw [iteratedDeriv_two_eq hs hs2]
  · rw [iteratedDeriv_two_eq hc hc2]

private lemma prod_sub_bound {a a₀ b b₀ δ A B : ℝ} (hδ : 0 ≤ δ)
    (ha : |a - a₀| < δ) (hb : |b - b₀| < δ) (ha₀ : |a₀| ≤ A) (hb₀ : |b₀| ≤ B) :
    |a * b - a₀ * b₀| ≤ δ ^ 2 + δ * B + A * δ := by
  have hid : a * b - a₀ * b₀ = (a - a₀) * (b - b₀) + (a - a₀) * b₀ + a₀ * (b - b₀) := by ring
  rw [hid]
  have h1 : |(a - a₀) * (b - b₀)| ≤ δ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul ha.le hb.le (abs_nonneg _) hδ
  have h2 : |(a - a₀) * b₀| ≤ δ * B := by
    rw [abs_mul]
    exact mul_le_mul ha.le hb₀ (abs_nonneg _) hδ
  have h3 : |a₀ * (b - b₀)| ≤ A * δ := by
    rw [abs_mul]
    exact mul_le_mul ha₀ hb.le (abs_nonneg _) (le_trans (abs_nonneg _) ha₀)
  have htri1 := abs_add_le ((a - a₀) * (b - b₀) + (a - a₀) * b₀) (a₀ * (b - b₀))
  have htri2 := abs_add_le ((a - a₀) * (b - b₀)) ((a - a₀) * b₀)
  linarith

/-- No `m`-times covered planar circle `coveredCircle 3 m` (`m ≥ 1`) admits a `C²`-within-`1/100`
closed nondegenerate perturbation in `ℝ³`. -/
theorem no_c2_close_nondegen_three (m : ℕ) (hm : 1 ≤ m)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsNondegenerateCurve 3 γ) :
    ¬ (∀ k : ℕ, k ≤ 2 → ∀ t : ℝ,
      ‖iteratedDeriv k γ t - iteratedDeriv k (coveredCircle 3 m) t‖ < 1 / 100) := by
  intro hclose
  obtain ⟨hγc, hγp, hγn⟩ := hγ
  have hcc : ContDiff ℝ 3 (coveredCircle 3 m) := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
    rw [show coveredCircle 3 m = e ∘ fun t (j : Fin 3) ↦
      if j.val = 0 then Real.sin (m * t) else if j.val = 1 then Real.cos (m * t) else 0 from rfl,
      e.comp_contDiff_iff, contDiff_pi]
    intro j
    split_ifs <;> fun_prop
  let g : Fin 3 → ℝ → ℝ := fun i s ↦ γ s i
  have hg_cd : ∀ i : Fin 3, ContDiff ℝ 3 (g i) := fun i ↦
    ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff (n := 3)).comp
      (by simpa only [Nat.cast_ofNat] using hγc)
  have hg_per : ∀ i : Fin 3, Function.Periodic (g i) (2 * Real.pi) := fun i t ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (hγp t)
  let d1 : Fin 3 → ℝ → ℝ := fun i ↦ iteratedDeriv 1 (g i)
  let d2 : Fin 3 → ℝ → ℝ := fun i ↦ iteratedDeriv 2 (g i)
  let d3 : Fin 3 → ℝ → ℝ := fun i ↦ iteratedDeriv 3 (g i)
  have hd1 : ∀ i t, HasDerivAt (g i) (d1 i t) t := fun i t ↦ by
    have hdiff : Differentiable ℝ (g i) := (hg_cd i).differentiable (by decide)
    simpa [d1, iteratedDeriv_one] using (hdiff t).hasDerivAt
  have hd2 : ∀ i t, HasDerivAt (d1 i) (d2 i t) t := fun i t ↦ by
    have hdiff : Differentiable ℝ (d1 i) :=
      (hg_cd i).differentiable_iteratedDeriv 1 (by decide)
    simpa [d1, d2, iteratedDeriv_succ] using (hdiff t).hasDerivAt
  have hd3 : ∀ i t, HasDerivAt (d2 i) (d3 i t) t := fun i t ↦ by
    have hdiff : Differentiable ℝ (d2 i) :=
      (hg_cd i).differentiable_iteratedDeriv 2 (by decide)
    simpa [d2, d3, iteratedDeriv_succ] using (hdiff t).hasDerivAt
  have hc1 : ∀ i, Continuous (d1 i) := fun i ↦
    (hg_cd i).continuous_iteratedDeriv 1 (by norm_num)
  have hc2 : ∀ i, Continuous (d2 i) := fun i ↦
    (hg_cd i).continuous_iteratedDeriv 2 (by norm_num)
  have hc3 : ∀ i, Continuous (d3 i) := fun i ↦
    (hg_cd i).continuous_iteratedDeriv 3 le_rfl
  let v1 : ℝ → ℝ := fun t ↦ d1 1 t * d2 2 t - d1 2 t * d2 1 t
  let v2 : ℝ → ℝ := fun t ↦ d1 2 t * d2 0 t - d1 0 t * d2 2 t
  let v3 : ℝ → ℝ := fun t ↦ d1 0 t * d2 1 t - d1 1 t * d2 0 t
  let area : ℝ → ℝ := fun t ↦ g 0 t * d1 1 t - g 1 t * d1 0 t
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hv3_neg : ∀ t : ℝ, v3 t < 0 := by
    intro t
    obtain ⟨hs1, hc1', hs2, hc2'⟩ := coveredCircle_three_derivs m t
    have h01 : |d1 0 t - (m : ℝ) * Real.cos (m * t)| < 1 / 100 := by
      have h1 := PiLp.norm_apply_le (iteratedDeriv 1 γ t - iteratedDeriv 1 (coveredCircle 3 m) t) 0
      have h2 := hclose 1 (by decide) t
      rw [PiLp.sub_apply, Real.norm_eq_abs, euc3_iteratedDeriv_apply (hγc.of_le (by norm_num)),
        euc3_iteratedDeriv_apply (hcc.of_le (by norm_num))] at h1
      have hcov : (fun s ↦ coveredCircle 3 m s 0) = fun s ↦ Real.sin (m * s) := funext fun _ ↦ rfl
      rw [hcov, hs1] at h1
      exact h1.trans_lt h2
    have h11 : |d1 1 t - (-(m : ℝ) * Real.sin (m * t))| < 1 / 100 := by
      have h1 := PiLp.norm_apply_le (iteratedDeriv 1 γ t - iteratedDeriv 1 (coveredCircle 3 m) t) 1
      have h2 := hclose 1 (by decide) t
      rw [PiLp.sub_apply, Real.norm_eq_abs, euc3_iteratedDeriv_apply (hγc.of_le (by norm_num)),
        euc3_iteratedDeriv_apply (hcc.of_le (by norm_num))] at h1
      have hcov : (fun s ↦ coveredCircle 3 m s 1) = fun s ↦ Real.cos (m * s) := funext fun _ ↦ rfl
      rw [hcov, hc1'] at h1
      exact h1.trans_lt h2
    have h02 : |d2 0 t - (-((m : ℝ) ^ 2) * Real.sin (m * t))| < 1 / 100 := by
      have h1 := PiLp.norm_apply_le (iteratedDeriv 2 γ t - iteratedDeriv 2 (coveredCircle 3 m) t) 0
      have h2 := hclose 2 (by decide) t
      rw [PiLp.sub_apply, Real.norm_eq_abs, euc3_iteratedDeriv_apply (hγc.of_le (by norm_num)),
        euc3_iteratedDeriv_apply (hcc.of_le (by norm_num))] at h1
      have hcov : (fun s ↦ coveredCircle 3 m s 0) = fun s ↦ Real.sin (m * s) := funext fun _ ↦ rfl
      rw [hcov, hs2] at h1
      exact h1.trans_lt h2
    have h12 : |d2 1 t - (-((m : ℝ) ^ 2) * Real.cos (m * t))| < 1 / 100 := by
      have h1 := PiLp.norm_apply_le (iteratedDeriv 2 γ t - iteratedDeriv 2 (coveredCircle 3 m) t) 1
      have h2 := hclose 2 (by decide) t
      rw [PiLp.sub_apply, Real.norm_eq_abs, euc3_iteratedDeriv_apply (hγc.of_le (by norm_num)),
        euc3_iteratedDeriv_apply (hcc.of_le (by norm_num))] at h1
      have hcov : (fun s ↦ coveredCircle 3 m s 1) = fun s ↦ Real.cos (m * s) := funext fun _ ↦ rfl
      rw [hcov, hc2'] at h1
      exact h1.trans_lt h2
    have ha0 : |(m : ℝ) * Real.cos (m * t)| ≤ (m : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hb0 : |-((m : ℝ) ^ 2) * Real.cos (m * t)| ≤ (m : ℝ) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hc0 : |-(m : ℝ) * Real.sin (m * t)| ≤ (m : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hd0 : |-((m : ℝ) ^ 2) * Real.sin (m * t)| ≤ (m : ℝ) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hp1 := prod_sub_bound (by norm_num) h01 h12 ha0 hb0
    have hp2 := prod_sub_bound (by norm_num) h11 h02 hc0 hd0
    have htrig : ((m : ℝ) * Real.cos (m * t)) * (-((m : ℝ) ^ 2) * Real.cos (m * t)) -
        (-(m : ℝ) * Real.sin (m * t)) * (-((m : ℝ) ^ 2) * Real.sin (m * t)) = -((m : ℝ) ^ 3) := by
      linear_combination -((m : ℝ) ^ 3) * Real.sin_sq_add_cos_sq (m * t)
    have hv3_lt : v3 t + (m : ℝ) ^ 3 ≤ 2 * (1 / 100 : ℝ) ^ 2 +
        2 * (1 / 100 : ℝ) * (m : ℝ) ^ 2 + 2 * (m : ℝ) * (1 / 100 : ℝ) := by
      have hsub : v3 t + (m : ℝ) ^ 3 =
          (d1 0 t * d2 1 t -
            ((m : ℝ) * Real.cos (m * t)) * (-((m : ℝ) ^ 2) * Real.cos (m * t))) -
          (d1 1 t * d2 0 t -
            (-(m : ℝ) * Real.sin (m * t)) * (-((m : ℝ) ^ 2) * Real.sin (m * t))) := by
        dsimp only [v3]
        linear_combination htrig
      have h1 := le_abs_self (d1 0 t * d2 1 t -
        ((m : ℝ) * Real.cos (m * t)) * (-((m : ℝ) ^ 2) * Real.cos (m * t)))
      have h2 := neg_le_abs (d1 1 t * d2 0 t -
        (-(m : ℝ) * Real.sin (m * t)) * (-((m : ℝ) ^ 2) * Real.sin (m * t)))
      linarith
    have hm2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
    have hm1 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
    have hm0 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  have harea_neg : ∀ t : ℝ, area t < 0 := by
    intro t
    obtain ⟨hs1, hc1', _, _⟩ := coveredCircle_three_derivs m t
    have h00 : |g 0 t - Real.sin (m * t)| < 1 / 100 := by
      have h1 := PiLp.norm_apply_le (iteratedDeriv 0 γ t - iteratedDeriv 0 (coveredCircle 3 m) t) 0
      have h2 := hclose 0 (by decide) t
      simpa [g, Real.norm_eq_abs] using h1.trans_lt h2
    have h10 : |g 1 t - Real.cos (m * t)| < 1 / 100 := by
      have h1 := PiLp.norm_apply_le (iteratedDeriv 0 γ t - iteratedDeriv 0 (coveredCircle 3 m) t) 1
      have h2 := hclose 0 (by decide) t
      simpa [g, Real.norm_eq_abs] using h1.trans_lt h2
    have h01 : |d1 0 t - (m : ℝ) * Real.cos (m * t)| < 1 / 100 := by
      have h1 := PiLp.norm_apply_le (iteratedDeriv 1 γ t - iteratedDeriv 1 (coveredCircle 3 m) t) 0
      have h2 := hclose 1 (by decide) t
      rw [PiLp.sub_apply, Real.norm_eq_abs, euc3_iteratedDeriv_apply (hγc.of_le (by norm_num)),
        euc3_iteratedDeriv_apply (hcc.of_le (by norm_num))] at h1
      have hcov : (fun s ↦ coveredCircle 3 m s 0) = fun s ↦ Real.sin (m * s) := funext fun _ ↦ rfl
      rw [hcov, hs1] at h1
      exact h1.trans_lt h2
    have h11 : |d1 1 t - (-(m : ℝ) * Real.sin (m * t))| < 1 / 100 := by
      have h1 := PiLp.norm_apply_le (iteratedDeriv 1 γ t - iteratedDeriv 1 (coveredCircle 3 m) t) 1
      have h2 := hclose 1 (by decide) t
      rw [PiLp.sub_apply, Real.norm_eq_abs, euc3_iteratedDeriv_apply (hγc.of_le (by norm_num)),
        euc3_iteratedDeriv_apply (hcc.of_le (by norm_num))] at h1
      have hcov : (fun s ↦ coveredCircle 3 m s 1) = fun s ↦ Real.cos (m * s) := funext fun _ ↦ rfl
      rw [hcov, hc1'] at h1
      exact h1.trans_lt h2
    have hb1 : |-(m : ℝ) * Real.sin (m * t)| ≤ (m : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hb2 : |(m : ℝ) * Real.cos (m * t)| ≤ (m : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hp1 := prod_sub_bound (by norm_num) h00 h11 (Real.abs_sin_le_one _) hb1
    have hp2 := prod_sub_bound (by norm_num) h10 h01 (Real.abs_cos_le_one _) hb2
    have htrig : Real.sin (m * t) * (-(m : ℝ) * Real.sin (m * t)) -
        Real.cos (m * t) * ((m : ℝ) * Real.cos (m * t)) = -(m : ℝ) := by
      linear_combination -(m : ℝ) * Real.sin_sq_add_cos_sq (m * t)
    have harea_lt : area t + (m : ℝ) ≤
        2 * (1 / 100 : ℝ) ^ 2 + 2 * (1 / 100 : ℝ) * (m : ℝ) + 2 * (1 / 100 : ℝ) := by
      have hsub : area t + (m : ℝ) =
          (g 0 t * d1 1 t - Real.sin (m * t) * (-(m : ℝ) * Real.sin (m * t))) -
          (g 1 t * d1 0 t - Real.cos (m * t) * ((m : ℝ) * Real.cos (m * t))) := by
        dsimp only [area]
        linear_combination htrig
      have h1 := le_abs_self (g 0 t * d1 1 t - Real.sin (m * t) * (-(m : ℝ) * Real.sin (m * t)))
      have h2 := neg_le_abs (g 1 t * d1 0 t - Real.cos (m * t) * ((m : ℝ) * Real.cos (m * t)))
      linarith
    nlinarith
  have hv1_d : ∀ t, HasDerivAt v1 (d1 1 t * d3 2 t - d1 2 t * d3 1 t) t := fun t ↦ by
    have h := ((hd2 1 t).mul (hd3 2 t)).sub ((hd2 2 t).mul (hd3 1 t))
    convert h using 1
    ring
  have hv2_d : ∀ t, HasDerivAt v2 (d1 2 t * d3 0 t - d1 0 t * d3 2 t) t := fun t ↦ by
    have h := ((hd2 2 t).mul (hd3 0 t)).sub ((hd2 0 t).mul (hd3 2 t))
    convert h using 1
    ring
  have hv3_d : ∀ t, HasDerivAt v3 (d1 0 t * d3 1 t - d1 1 t * d3 0 t) t := fun t ↦ by
    have h := ((hd2 0 t).mul (hd3 1 t)).sub ((hd2 1 t).mul (hd3 0 t))
    convert h using 1
    ring
  let β1 : ℝ → ℝ := fun t ↦ -v1 t / v3 t
  let β2 : ℝ → ℝ := fun t ↦ -v2 t / v3 t
  let v1' : ℝ → ℝ := fun t ↦ d1 1 t * d3 2 t - d1 2 t * d3 1 t
  let v2' : ℝ → ℝ := fun t ↦ d1 2 t * d3 0 t - d1 0 t * d3 2 t
  let v3' : ℝ → ℝ := fun t ↦ d1 0 t * d3 1 t - d1 1 t * d3 0 t
  let β1' : ℝ → ℝ := fun t ↦ (-v1' t * v3 t - (-v1 t) * v3' t) / v3 t ^ 2
  let β2' : ℝ → ℝ := fun t ↦ (-v2' t * v3 t - (-v2 t) * v3' t) / v3 t ^ 2
  have hβ1_d : ∀ t, HasDerivAt β1 (β1' t) t := fun t ↦
    (hv1_d t).neg.div (hv3_d t) (hv3_neg t).ne
  have hβ2_d : ∀ t, HasDerivAt β2 (β2' t) t := fun t ↦
    (hv2_d t).neg.div (hv3_d t) (hv3_neg t).ne
  have hg2_1 : ∀ t, d1 2 t = β1 t * d1 0 t + β2 t * d1 1 t := fun t ↦ by
    have hv3_ne : v3 t ≠ 0 := (hv3_neg t).ne
    dsimp only [β1, β2]
    field_simp
    dsimp only [v1, v2, v3]
    ring
  have hg2_2 : ∀ t, d2 2 t = β1 t * d2 0 t + β2 t * d2 1 t := fun t ↦ by
    have hv3_ne : v3 t ≠ 0 := (hv3_neg t).ne
    dsimp only [β1, β2]
    field_simp
    dsimp only [v1, v2, v3]
    ring
  have hβ_orth : ∀ t, β1' t * d1 0 t + β2' t * d1 1 t = 0 := fun t ↦ by
    have hsum_d : HasDerivAt (fun s ↦ β1 s * d1 0 s + β2 s * d1 1 s)
        ((β1' t * d1 0 t + β1 t * d2 0 t) + (β2' t * d1 1 t + β2 t * d2 1 t)) t :=
      ((hβ1_d t).mul (hd2 0 t)).add ((hβ2_d t).mul (hd2 1 t))
    have heq_fn : (fun s ↦ β1 s * d1 0 s + β2 s * d1 1 s) = d1 2 :=
      funext fun s ↦ (hg2_1 s).symm
    rw [heq_fn] at hsum_d
    have hd_eq := (hd2 2 t).unique hsum_d
    linarith [hg2_2 t]
  have hβ_wr : ∀ t, d3 2 t - β1 t * d3 0 t - β2 t * d3 1 t =
      β1' t * d2 0 t + β2' t * d2 1 t := fun t ↦ by
    have hzero_d : HasDerivAt (fun s ↦ d2 2 s - β1 s * d2 0 s - β2 s * d2 1 s)
        (d3 2 t - (β1' t * d2 0 t + β1 t * d3 0 t) -
          (β2' t * d2 1 t + β2 t * d3 1 t)) t :=
      ((hd3 2 t).sub ((hβ1_d t).mul (hd3 0 t))).sub ((hβ2_d t).mul (hd3 1 t))
    have heq_fn : (fun s ↦ d2 2 s - β1 s * d2 0 s - β2 s * d2 1 s) = fun _ ↦ 0 :=
      funext fun s ↦ by linarith [hg2_2 s]
    rw [heq_fn] at hzero_d
    have hd_eq := (hasDerivAt_const t (0 : ℝ)).unique hzero_d
    linarith
  let denom : ℝ → ℝ := fun t ↦ d1 0 t ^ 2 + d1 1 t ^ 2
  have hdenom_pos : ∀ t, 0 < denom t := fun t ↦ by
    have hv3_ne := (hv3_neg t).ne
    by_contra hle
    push Not at hle
    have h0 : d1 0 t = 0 := by nlinarith [sq_nonneg (d1 0 t), sq_nonneg (d1 1 t)]
    have h1 : d1 1 t = 0 := by nlinarith [sq_nonneg (d1 0 t), sq_nonneg (d1 1 t)]
    exact hv3_ne (by simp [v3, h0, h1])
  let μ : ℝ → ℝ := fun t ↦ (β2' t * d1 0 t - β1' t * d1 1 t) / denom t
  have hβ1_eq : ∀ t, β1' t = -μ t * d1 1 t := fun t ↦ by
    have hd_ne : d1 0 t ^ 2 + d1 1 t ^ 2 ≠ 0 := (hdenom_pos t).ne'
    have ho := hβ_orth t
    dsimp only [μ, denom]
    field_simp
    linear_combination d1 0 t * ho
  have hβ2_eq : ∀ t, β2' t = μ t * d1 0 t := fun t ↦ by
    have hd_ne : d1 0 t ^ 2 + d1 1 t ^ 2 ≠ 0 := (hdenom_pos t).ne'
    have ho := hβ_orth t
    dsimp only [μ, denom]
    field_simp
    linear_combination d1 1 t * ho
  have hwr_eq : ∀ t, wronskian 3 γ t = μ t * v3 t ^ 2 := fun t ↦ by
    rw [wronskian_three_eq hγc t]
    have hv1_eq : v1 t = -β1 t * v3 t := by
      have hv3_ne := (hv3_neg t).ne
      dsimp only [β1]; field_simp
    have hv2_eq : v2 t = -β2 t * v3 t := by
      have hv3_ne := (hv3_neg t).ne
      dsimp only [β2]; field_simp
    have h1 : (d1 1 t * d2 2 t - d1 2 t * d2 1 t) * d3 0 t +
        (d1 2 t * d2 0 t - d1 0 t * d2 2 t) * d3 1 t +
        (d1 0 t * d2 1 t - d1 1 t * d2 0 t) * d3 2 t =
        v1 t * d3 0 t + v2 t * d3 1 t + v3 t * d3 2 t := rfl
    rw [h1, hv1_eq, hv2_eq]
    have h2 : (-β1 t * v3 t) * d3 0 t + (-β2 t * v3 t) * d3 1 t + v3 t * d3 2 t =
        v3 t * (d3 2 t - β1 t * d3 0 t - β2 t * d3 1 t) := by ring
    rw [h2, hβ_wr t, hβ1_eq t, hβ2_eq t]
    dsimp only [v3]
    ring
  let h : ℝ → ℝ := fun t ↦ g 2 t - β1 t * g 0 t - β2 t * g 1 t
  have hh_per : h (2 * Real.pi) = h 0 := by
    have hp_d1 : ∀ i, Function.Periodic (d1 i) (2 * Real.pi) := fun i ↦
      periodic_iteratedDeriv_real (hg_per i) 1
    have hp_d2 : ∀ i, Function.Periodic (d2 i) (2 * Real.pi) := fun i ↦
      periodic_iteratedDeriv_real (hg_per i) 2
    have hp_v1 : v1 (2 * Real.pi) = v1 0 := by
      dsimp only [v1]
      rw [← zero_add (2 * Real.pi), hp_d1 1 0, hp_d2 2 0, hp_d1 2 0, hp_d2 1 0]
    have hp_v2 : v2 (2 * Real.pi) = v2 0 := by
      dsimp only [v2]
      rw [← zero_add (2 * Real.pi), hp_d1 2 0, hp_d2 0 0, hp_d1 0 0, hp_d2 2 0]
    have hp_v3 : v3 (2 * Real.pi) = v3 0 := by
      dsimp only [v3]
      rw [← zero_add (2 * Real.pi), hp_d1 0 0, hp_d2 1 0, hp_d1 1 0, hp_d2 0 0]
    have hp_β1 : β1 (2 * Real.pi) = β1 0 := by
      dsimp only [β1]
      rw [hp_v1, hp_v3]
    have hp_β2 : β2 (2 * Real.pi) = β2 0 := by
      dsimp only [β2]
      rw [hp_v2, hp_v3]
    have hp_g : ∀ i, g i (2 * Real.pi) = g i 0 := fun i ↦ by
      rw [← zero_add (2 * Real.pi)]
      exact hg_per i 0
    simp only [h, hp_g 0, hp_g 1, hp_g 2, hp_β1, hp_β2]
  have hh_d : ∀ t, HasDerivAt h (μ t * area t) t := fun t ↦ by
    have hd := ((hd1 2 t).sub ((hβ1_d t).mul (hd1 0 t))).sub ((hβ2_d t).mul (hd1 1 t))
    convert hd using 1
    rw [hg2_1 t, hβ1_eq t, hβ2_eq t]
    dsimp only [area]
    ring
  have hμ_cont : Continuous μ := by
    have hv1_c : Continuous v1 := ((hc1 1).mul (hc2 2)).sub ((hc1 2).mul (hc2 1))
    have hv2_c : Continuous v2 := ((hc1 2).mul (hc2 0)).sub ((hc1 0).mul (hc2 2))
    have hv3_c : Continuous v3 := ((hc1 0).mul (hc2 1)).sub ((hc1 1).mul (hc2 0))
    have hv1'_c : Continuous v1' := ((hc1 1).mul (hc3 2)).sub ((hc1 2).mul (hc3 1))
    have hv2'_c : Continuous v2' := ((hc1 2).mul (hc3 0)).sub ((hc1 0).mul (hc3 2))
    have hv3'_c : Continuous v3' := ((hc1 0).mul (hc3 1)).sub ((hc1 1).mul (hc3 0))
    have hβ1'_c : Continuous β1' :=
      ((hv1'_c.neg.mul hv3_c).sub (hv1_c.neg.mul hv3'_c)).div (hv3_c.pow 2)
        fun t ↦ pow_ne_zero 2 (hv3_neg t).ne
    have hβ2'_c : Continuous β2' :=
      ((hv2'_c.neg.mul hv3_c).sub (hv2_c.neg.mul hv3'_c)).div (hv3_c.pow 2)
        fun t ↦ pow_ne_zero 2 (hv3_neg t).ne
    have hden_c : Continuous denom := ((hc1 0).pow 2).add ((hc1 1).pow 2)
    exact ((hβ2'_c.mul (hc1 0)).sub (hβ1'_c.mul (hc1 1))).div hden_c
      fun t ↦ (hdenom_pos t).ne'
  have harea_c : Continuous area :=
    ((hg_cd 0).continuous.mul (hc1 1)).sub ((hg_cd 1).continuous.mul (hc1 0))
  have hint_zero : (∫ t in (0 : ℝ)..2 * Real.pi, μ t * area t) = 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hh_d t) ((hμ_cont.mul harea_c).intervalIntegrable 0 (2 * Real.pi))
    linarith
  rcases continuous_ne_zero_const_sign (continuous_wronskian_three hγc) hγn with hpos | hneg
  · have hint_pos : 0 < ∫ t in (0 : ℝ)..2 * Real.pi, -μ t * area t := by
      refine intervalIntegral.integral_pos Real.two_pi_pos (hμ_cont.neg.mul harea_c).continuousOn
        (fun t _ ↦ ?_) ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le, ?_⟩
      · have hμ_pos : 0 < μ t := by
          have hw := hpos t
          rw [hwr_eq t] at hw
          exact pos_of_mul_pos_left hw (sq_nonneg _)
        have hneg_prod : -μ t * area t = -(μ t * area t) := by ring
        rw [hneg_prod]
        exact neg_nonneg.mpr (mul_neg_of_pos_of_neg hμ_pos (harea_neg t)).le
      · have hμ_pos : 0 < μ 0 := by
          have hw := hpos 0
          rw [hwr_eq 0] at hw
          exact pos_of_mul_pos_left hw (sq_nonneg _)
        have hneg_prod : -μ 0 * area 0 = -(μ 0 * area 0) := by ring
        rw [hneg_prod]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg hμ_pos (harea_neg 0))
    have hneg_int : (∫ t in (0 : ℝ)..2 * Real.pi, -μ t * area t) =
        -∫ t in (0 : ℝ)..2 * Real.pi, μ t * area t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    linarith
  · have hint_pos : 0 < ∫ t in (0 : ℝ)..2 * Real.pi, μ t * area t := by
      refine intervalIntegral.integral_pos Real.two_pi_pos (hμ_cont.mul harea_c).continuousOn
        (fun t _ ↦ ?_) ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le, ?_⟩
      · have hμ_neg : μ t < 0 := by
          have hw := hneg t
          rw [hwr_eq t] at hw
          nlinarith [sq_pos_of_ne_zero (hv3_neg t).ne]
        exact (mul_pos_of_neg_of_neg hμ_neg (harea_neg t)).le
      · have hμ_neg : μ 0 < 0 := by
          have hw := hneg 0
          rw [hwr_eq 0] at hw
          nlinarith [sq_pos_of_ne_zero (hv3_neg 0).ne]
        exact mul_pos_of_neg_of_neg hμ_neg (harea_neg 0)
    linarith

/-- In dimension `n = 3`, no `m`-times covered planar circle `c_m` (`m ≥ 1`) admits arbitrarily
`C³`-small closed nondegenerate perturbations. -/
theorem not_admitsSmallCnNondegenPerturb_three (m : ℕ) (hm : 1 ≤ m) :
    ¬ AdmitsSmallCnNondegenPerturb 3 m := by
  intro hadm
  obtain ⟨γ, hγ, hclose⟩ := hadm (1 / 100) (by norm_num)
  exact no_c2_close_nondegen_three m hm hγ fun k hk t ↦ hclose k (by omega) t

/-- Under the literal `C³` curve definition, `minPerturbTurns 3 = 0` (since the set of positive
integers `m` admitting arbitrarily `C³`-small closed nondegenerate perturbations in `ℝ³` is
empty). -/
theorem minPerturbTurns_three_eq_zero : minPerturbTurns 3 = 0 := by
  rw [minPerturbTurns_def]
  have hempty : {m : ℕ | 1 ≤ m ∧ AdmitsSmallCnNondegenPerturb 3 m} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hm ↦ not_admitsSmallCnNondegenPerturb_three m hm
  rw [hempty, Nat.sInf_empty]

/-- Refutation of the literal `C³` statement `k(3) = 2` from Theorem `\ref{thm:Cn-main}`. -/
theorem thm_Cn_main_three_counterexample :
    ¬ (AdmitsSmallCnNondegenPerturb 3 2 ∧ minPerturbTurns 3 = 2) := fun h ↦ by
  have h0 := minPerturbTurns_three_eq_zero
  omega

/-! ### 4. Valid 3D Theorem I: `C¹`-Small One-Turn Nondegenerate Perturbations -/

/-- Explicit smooth closed helical perturbation of `coveredCircle 3 1` at frequency `k ≥ 1`:
`γ_k(t) = ((1 + (4 / k²) cos(kt)) sin t, (1 + (4 / k²) cos(kt)) cos t, (4 / k²) sin(kt))`. -/
noncomputable def oneTurnPerturb3D (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![(1 + (4 / (k : ℝ) ^ 2) * Real.cos (k * t)) * Real.sin t,
      (1 + (4 / (k : ℝ) ^ 2) * Real.cos (k * t)) * Real.cos t,
      (4 / (k : ℝ) ^ 2) * Real.sin (k * t)]

theorem oneTurnPerturb3D_def (k : ℕ) (t : ℝ) :
    oneTurnPerturb3D k t =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![(1 + (4 / (k : ℝ) ^ 2) * Real.cos (k * t)) * Real.sin t,
          (1 + (4 / (k : ℝ) ^ 2) * Real.cos (k * t)) * Real.cos t,
          (4 / (k : ℝ) ^ 2) * Real.sin (k * t)] := rfl

private lemma contDiff_oneTurnPerturb3D (k : ℕ) : ContDiff ℝ ⊤ (oneTurnPerturb3D k) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  rw [show oneTurnPerturb3D k = e ∘ fun t ↦
    ![(1 + (4 / (k : ℝ) ^ 2) * Real.cos (k * t)) * Real.sin t,
      (1 + (4 / (k : ℝ) ^ 2) * Real.cos (k * t)) * Real.cos t,
      (4 / (k : ℝ) ^ 2) * Real.sin (k * t)] from rfl, e.comp_contDiff_iff, contDiff_pi]
  intro i
  fin_cases i <;> dsimp <;> fun_prop

private lemma periodic_oneTurnPerturb3D (k : ℕ) : IsPeriodicCurve 3 (oneTurnPerturb3D k) := by
  intro t
  ext i
  simp only [oneTurnPerturb3D, WithLp.equiv_symm_apply_ofLp]
  have harg : (k : ℝ) * (t + 2 * Real.pi) = (k : ℝ) * t + k * (2 * Real.pi) := by ring
  fin_cases i <;>
    simp [harg, Real.sin_add_two_pi, Real.cos_add_two_pi,
      Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

private lemma oneTurnPerturb3D_derivs (k : ℕ) (t : ℝ) :
    let ε : ℝ := 4 / (k : ℝ) ^ 2
    let f0 : ℝ → ℝ := fun s ↦ (1 + ε * Real.cos (k * s)) * Real.sin s
    let f1 : ℝ → ℝ := fun s ↦ (1 + ε * Real.cos (k * s)) * Real.cos s
    let f2 : ℝ → ℝ := fun s ↦ ε * Real.sin (k * s)
    let f0' : ℝ → ℝ := fun s ↦
      (1 + ε * Real.cos (k * s)) * Real.cos s - ε * (k : ℝ) * Real.sin (k * s) * Real.sin s
    let f1' : ℝ → ℝ := fun s ↦
      -(1 + ε * Real.cos (k * s)) * Real.sin s - ε * (k : ℝ) * Real.sin (k * s) * Real.cos s
    let f2' : ℝ → ℝ := fun s ↦ ε * (k : ℝ) * Real.cos (k * s)
    let f0'' : ℝ → ℝ := fun s ↦
      -(1 + ε * ((k : ℝ) ^ 2 + 1) * Real.cos (k * s)) * Real.sin s -
        2 * ε * (k : ℝ) * Real.sin (k * s) * Real.cos s
    let f1'' : ℝ → ℝ := fun s ↦
      -(1 + ε * ((k : ℝ) ^ 2 + 1) * Real.cos (k * s)) * Real.cos s +
        2 * ε * (k : ℝ) * Real.sin (k * s) * Real.sin s
    let f2'' : ℝ → ℝ := fun s ↦ -ε * (k : ℝ) ^ 2 * Real.sin (k * s)
    (∀ x, HasDerivAt f0 (f0' x) x) ∧
    (∀ x, HasDerivAt f1 (f1' x) x) ∧
    (∀ x, HasDerivAt f2 (f2' x) x) ∧
    (∀ x, HasDerivAt f0' (f0'' x) x) ∧
    (∀ x, HasDerivAt f1' (f1'' x) x) ∧
    (∀ x, HasDerivAt f2' (f2'' x) x) ∧
    HasDerivAt f0''
      (-(1 + ε * (3 * (k : ℝ) ^ 2 + 1) * Real.cos (k * t)) * Real.cos t +
        ε * (k : ℝ) * ((k : ℝ) ^ 2 + 3) * Real.sin (k * t) * Real.sin t) t ∧
    HasDerivAt f1''
      ((1 + ε * (3 * (k : ℝ) ^ 2 + 1) * Real.cos (k * t)) * Real.sin t +
        ε * (k : ℝ) * ((k : ℝ) ^ 2 + 3) * Real.sin (k * t) * Real.cos t) t ∧
    HasDerivAt f2'' (-ε * (k : ℝ) ^ 3 * Real.cos (k * t)) t := by
  intro ε f0 f1 f2 f0' f1' f2' f0'' f1'' f2''
  have hsk : ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.sin (k * s)) ((k : ℝ) * Real.cos (k * x)) x := fun x ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin ((k : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (k : ℝ))
  have hck : ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.cos (k * s)) (-(k : ℝ) * Real.sin (k * x)) x := fun x ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos ((k : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (k : ℝ))
  have hrad : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ 1 + ε * Real.cos (k * s))
      (-ε * (k : ℝ) * Real.sin (k * x)) x := fun x ↦ by
    convert ((hasDerivAt_const x (1 : ℝ)).add ((hck x).const_mul ε)) using 1
    ring
  have hf0 : ∀ x, HasDerivAt f0 (f0' x) x := fun x ↦ by
    dsimp only [f0, f0']
    convert ((hrad x).mul (Real.hasDerivAt_sin x)) using 1
    ring
  have hf1 : ∀ x, HasDerivAt f1 (f1' x) x := fun x ↦ by
    dsimp only [f1, f1']
    convert ((hrad x).mul (Real.hasDerivAt_cos x)) using 1
    ring
  have hf2 : ∀ x, HasDerivAt f2 (f2' x) x := fun x ↦ by
    dsimp only [f2, f2']
    convert ((hsk x).const_mul ε) using 1
    ring
  have hf0' : ∀ x, HasDerivAt f0' (f0'' x) x := fun x ↦ by
    dsimp only [f0', f0'']
    have hA := ((hrad x).mul (Real.hasDerivAt_cos x))
    have hB := (((hsk x).const_mul (ε * (k : ℝ))).mul (Real.hasDerivAt_sin x))
    convert hA.sub hB using 1
    ring
  have hf1' : ∀ x, HasDerivAt f1' (f1'' x) x := fun x ↦ by
    dsimp only [f1', f1'']
    have hA := ((hrad x).neg.mul (Real.hasDerivAt_sin x))
    have hB := (((hsk x).const_mul (ε * (k : ℝ))).mul (Real.hasDerivAt_cos x))
    convert hA.sub hB using 1
    simp only [Pi.neg_apply]
    ring
  have hf2' : ∀ x, HasDerivAt f2' (f2'' x) x := fun x ↦ by
    dsimp only [f2', f2'']
    convert ((hck x).const_mul (ε * (k : ℝ))) using 1
    ring
  have hrad2 : HasDerivAt (fun s : ℝ ↦ 1 + ε * ((k : ℝ) ^ 2 + 1) * Real.cos (k * s))
      (-ε * (k : ℝ) * ((k : ℝ) ^ 2 + 1) * Real.sin (k * t)) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).add
      ((hck t).const_mul (ε * ((k : ℝ) ^ 2 + 1)))) using 1
    ring
  refine ⟨hf0, hf1, hf2, hf0', hf1', hf2', ?_, ?_, ?_⟩
  · dsimp only [f0'']
    have hA := (hrad2.neg.mul (Real.hasDerivAt_sin t))
    have hB := (((hsk t).const_mul (2 * ε * (k : ℝ))).mul (Real.hasDerivAt_cos t))
    convert hA.sub hB using 1
    simp only [Pi.neg_apply]
    ring
  · dsimp only [f1'']
    have hA := (hrad2.neg.mul (Real.hasDerivAt_cos t))
    have hB := (((hsk t).const_mul (2 * ε * (k : ℝ))).mul (Real.hasDerivAt_sin t))
    convert hA.add hB using 1
    simp only [Pi.neg_apply]
    ring
  · dsimp only [f2'']
    convert ((hsk t).const_mul (-ε * (k : ℝ) ^ 2)) using 1
    ring

private lemma oneTurn_poly_pos {k ck : ℝ} (hk : 5 ≤ k)
    (hck_l : -1 ≤ ck) (hck_u : ck ≤ 1) (hck2 : ck ^ 2 ≤ 1)
    (hck3_u : ck ^ 3 ≤ 1) (hsk2ck_u : ℝ) (hsk2ck : hsk2ck_u ≤ 1) :
    0 < 16 * k ^ 6 + 4 * k ^ 6 * ck - 4 * k ^ 4 * ck +
      32 * k ^ 4 * (1 - 2 * ck ^ 2) - 32 * k ^ 2 * ck ^ 2 -
      128 * k ^ 4 * ck - 64 * k ^ 2 * (3 * ck ^ 3 + 4 * hsk2ck_u) -
      64 * ck ^ 3 := by
  have hk2 : 25 ≤ k ^ 2 := by nlinarith
  have hk4 : 25 * k ^ 2 ≤ k ^ 4 := by nlinarith
  have hk6 : 25 * k ^ 4 ≤ k ^ 6 := by nlinarith
  have hk2_nn : 0 ≤ k ^ 2 := by positivity
  have hk4_nn : 0 ≤ k ^ 4 := by positivity
  have hk6_nn : 0 ≤ k ^ 6 := by positivity
  nlinarith

private lemma wronskian_oneTurnPerturb3D_pos {k : ℕ} (hk : 5 ≤ k) (t : ℝ) :
    0 < wronskian 3 (oneTurnPerturb3D k) t := by
  have hk_real : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  obtain ⟨hf0, hf1, hf2, hf0', hf1', hf2', hf0'', hf1'', hf2''⟩ :=
    oneTurnPerturb3D_derivs k t
  have hcd : ContDiff ℝ 3 (oneTurnPerturb3D k) := (contDiff_oneTurnPerturb3D k).of_le (by norm_num)
  rw [wronskian_three_eq hcd t]
  dsimp only
  have hfn0 : (fun s ↦ oneTurnPerturb3D k s 0) =
      fun s ↦ (1 + (4 / (k : ℝ) ^ 2) * Real.cos (k * s)) * Real.sin s := rfl
  have hfn1 : (fun s ↦ oneTurnPerturb3D k s 1) =
      fun s ↦ (1 + (4 / (k : ℝ) ^ 2) * Real.cos (k * s)) * Real.cos s := rfl
  have hfn2 : (fun s ↦ oneTurnPerturb3D k s 2) =
      fun s ↦ (4 / (k : ℝ) ^ 2) * Real.sin (k * s) := rfl
  rw [hfn0, hfn1, hfn2, iteratedDeriv_one_eq hf0, iteratedDeriv_one_eq hf1,
    iteratedDeriv_one_eq hf2, iteratedDeriv_two_eq hf0 hf0', iteratedDeriv_two_eq hf1 hf1',
    iteratedDeriv_two_eq hf2 hf2', iteratedDeriv_three_eq_at hf0 hf0' hf0'',
    iteratedDeriv_three_eq_at hf1 hf1' hf1'', iteratedDeriv_three_eq_at hf2 hf2' hf2'']
  dsimp only
  set s1 := Real.sin t
  set c1 := Real.cos t
  set sk := Real.sin (k * t)
  set ck := Real.cos (k * t)
  have h1 : s1 ^ 2 + c1 ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hk1 : sk ^ 2 + ck ^ 2 = 1 := Real.sin_sq_add_cos_sq (k * t)
  have hck_abs : |ck| ≤ 1 := Real.abs_cos_le_one (k * t)
  obtain ⟨hck_l, hck_u⟩ := abs_le.1 hck_abs
  have hck2 : ck ^ 2 ≤ 1 := by nlinarith
  have hck3 : |ck ^ 3| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg ck) hck_abs
  have hsk2ck : |sk ^ 2 * ck| ≤ 1 := by
    rw [abs_mul, abs_sq]
    calc
      sk ^ 2 * |ck| ≤ 1 * 1 := mul_le_mul (by nlinarith) hck_abs (abs_nonneg ck) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨_, hck3_u⟩ := abs_le.1 hck3
  obtain ⟨_, hsk2ck_u⟩ := abs_le.1 hsk2ck
  have hlb := oneTurn_poly_pos hk_real hck_l hck_u hck2 hck3_u (sk ^ 2 * ck) hsk2ck_u
  rw [← mul_pos_iff_of_pos_left (by positivity : 0 < (k : ℝ) ^ 5)]
  refine lt_of_lt_of_eq hlb ?_
  field_simp
  ring_nf
  have hs1_2 : s1 ^ 2 = 1 - c1 ^ 2 := by linear_combination h1
  have hsk_2 : sk ^ 2 = 1 - ck ^ 2 := by linear_combination hk1
  rw [hs1_2, hsk_2]
  ring

/-- **Valid 3D Theorem I (`C¹` topology)**: for every `δ > 0`, the once-covered circle `c_1` in `ℝ³`
admits a smooth `2π`-periodic nondegenerate perturbation `γ` within `δ` of `c_1` in the `C¹`
norm (`k = 0, 1`). -/
theorem c1_one_turn_perturbation_three (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsNondegenerateCurve 3 γ ∧
      ∀ k : ℕ, k ≤ 1 → ∀ t : ℝ,
        ‖iteratedDeriv k γ t - iteratedDeriv k (coveredCircle 3 1) t‖ < δ := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hδ (by norm_num : (0 : ℝ) < 12))
  let N : ℕ := max 5 (m + 1)
  have hN5 : 5 ≤ N := le_max_left 5 (m + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h12 : 12 / (N : ℝ) < δ := by
    have hm1 : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right 5 (m + 1)
    have hinv : 1 / (N : ℝ) < δ / 12 :=
      (one_div_le_one_div_of_le (by positivity) hm1).trans_lt hm
    calc
      12 / (N : ℝ) = 12 * (1 / (N : ℝ)) := by ring
      _ < 12 * (δ / 12) := mul_lt_mul_of_pos_left hinv (by norm_num)
      _ = δ := by ring
  refine ⟨oneTurnPerturb3D N, ⟨(contDiff_oneTurnPerturb3D N).of_le (by norm_num),
    periodic_oneTurnPerturb3D N, fun t ↦ (wronskian_oneTurnPerturb3D_pos hN5 t).ne'⟩, ?_⟩
  intro k hk t
  have hcc : ContDiff ℝ 1 (coveredCircle 3 1) := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
    rw [show coveredCircle 3 1 = e ∘ fun s (j : Fin 3) ↦
      if j.val = 0 then Real.sin ((1 : ℕ) * s)
      else if j.val = 1 then Real.cos ((1 : ℕ) * s) else 0 from rfl,
      e.comp_contDiff_iff, contDiff_pi]
    intro j
    split_ifs <;> fun_prop
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · simp only [iteratedDeriv_zero]
    have hsq : ‖oneTurnPerturb3D N t - coveredCircle 3 1 t‖ ^ 2 = (4 / (N : ℝ) ^ 2) ^ 2 := by
      have hcov0 : coveredCircle 3 1 t 0 = Real.sin t := by simp
      have hcov1 : coveredCircle 3 1 t 1 = Real.cos t := by simp
      have hcov2 : coveredCircle 3 1 t 2 = 0 := by simp
      have hp0 : oneTurnPerturb3D N t 0 =
          (1 + (4 / (N : ℝ) ^ 2) * Real.cos (N * t)) * Real.sin t := rfl
      have hp1 : oneTurnPerturb3D N t 1 =
          (1 + (4 / (N : ℝ) ^ 2) * Real.cos (N * t)) * Real.cos t := rfl
      have hp2 : oneTurnPerturb3D N t 2 = (4 / (N : ℝ) ^ 2) * Real.sin (N * t) := rfl
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [hp0, hp1, hp2, hcov0, hcov1, hcov2]
      calc
        _ = (4 / (N : ℝ) ^ 2) ^ 2 *
              (Real.cos (N * t) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) +
                Real.sin (N * t) ^ 2) := by ring
        _ = (4 / (N : ℝ) ^ 2) ^ 2 := by
            rw [Real.sin_sq_add_cos_sq t, mul_one, add_comm, Real.sin_sq_add_cos_sq (N * t),
              mul_one]
    have hnorm : ‖oneTurnPerturb3D N t - coveredCircle 3 1 t‖ = 4 / (N : ℝ) ^ 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hle : 4 / (N : ℝ) ^ 2 ≤ 12 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      nlinarith
    exact (hnorm.trans_le hle).trans_lt h12
  · obtain ⟨hf0, hf1, hf2, _, _, _, _, _, _⟩ := oneTurnPerturb3D_derivs N t
    have hcd1 : ContDiff ℝ 1 (oneTurnPerturb3D N) :=
      (contDiff_oneTurnPerturb3D N).of_le (by norm_num)
    have e0 := euc3_iteratedDeriv_apply hcd1 0 t (k := 1)
    have e1 := euc3_iteratedDeriv_apply hcd1 1 t (k := 1)
    have e2 := euc3_iteratedDeriv_apply hcd1 2 t (k := 1)
    have ec0 := euc3_iteratedDeriv_apply hcc 0 t (k := 1)
    have ec1 := euc3_iteratedDeriv_apply hcc 1 t (k := 1)
    have ec2 := euc3_iteratedDeriv_apply hcc 2 t (k := 1)
    have hfn0 : (fun s ↦ oneTurnPerturb3D N s 0) =
        fun s ↦ (1 + (4 / (N : ℝ) ^ 2) * Real.cos (N * s)) * Real.sin s := rfl
    have hfn1 : (fun s ↦ oneTurnPerturb3D N s 1) =
        fun s ↦ (1 + (4 / (N : ℝ) ^ 2) * Real.cos (N * s)) * Real.cos s := rfl
    have hfn2 : (fun s ↦ oneTurnPerturb3D N s 2) =
        fun s ↦ (4 / (N : ℝ) ^ 2) * Real.sin (N * s) := rfl
    rw [hfn0, iteratedDeriv_one_eq hf0] at e0
    rw [hfn1, iteratedDeriv_one_eq hf1] at e1
    rw [hfn2, iteratedDeriv_one_eq hf2] at e2
    have hcov0 : (fun s ↦ coveredCircle 3 1 s 0) = Real.sin := funext fun _ ↦ by simp
    have hcov1 : (fun s ↦ coveredCircle 3 1 s 1) = Real.cos := funext fun _ ↦ by simp
    have hcov2 : (fun s : ℝ ↦ coveredCircle 3 1 s 2) = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [hcov0, iteratedDeriv_one_eq Real.hasDerivAt_sin] at ec0
    rw [hcov1, iteratedDeriv_one_eq Real.hasDerivAt_cos] at ec1
    rw [hcov2, iteratedDeriv_one_eq (fun x ↦ hasDerivAt_const x (0 : ℝ))] at ec2
    have hsq :
        ‖iteratedDeriv 1 (oneTurnPerturb3D N) t - iteratedDeriv 1 (coveredCircle 3 1) t‖ ^ 2 ≤
          (12 / (N : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, e0, e1, e2, ec0, ec1, ec2, sub_zero, Real.norm_eq_abs, sq_abs]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have ha0 : |(1 + 4 / (N : ℝ) ^ 2 * Real.cos (N * t)) * Real.cos t -
          4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.sin (N * t) * Real.sin t - Real.cos t| ≤
          8 / (N : ℝ) := by
        have hrew : (1 + 4 / (N : ℝ) ^ 2 * Real.cos (N * t)) * Real.cos t -
            4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.sin (N * t) * Real.sin t - Real.cos t =
            (4 / (N : ℝ) ^ 2) * (Real.cos (N * t) * Real.cos t -
              (N : ℝ) * Real.sin (N * t) * Real.sin t) := by ring
        rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
        have htri : |Real.cos (N * t) * Real.cos t - (N : ℝ) * Real.sin (N * t) * Real.sin t| ≤
            1 + (N : ℝ) := by
          have h1 :=
            abs_sub (Real.cos (N * t) * Real.cos t) ((N : ℝ) * Real.sin (N * t) * Real.sin t)
          have h2 : |Real.cos (N * t) * Real.cos t| ≤ 1 := by
            rw [abs_mul]
            calc
              |Real.cos (N * t)| * |Real.cos t| ≤ 1 * 1 :=
                mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
                  (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have h3 : |(N : ℝ) * Real.sin (N * t) * Real.sin t| ≤ (N : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hN_pos.le]
            calc
              (N : ℝ) * |Real.sin (N * t)| * |Real.sin t| ≤ (N : ℝ) * 1 * 1 :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hN_pos.le)
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
              _ = (N : ℝ) := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 4 / (N : ℝ) ^ 2)
        have hle8 : 4 / (N : ℝ) ^ 2 * (1 + (N : ℝ)) ≤ 8 / (N : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hN_pos]
          nlinarith
        exact hmul.trans hle8
      have ha1 : |-(1 + 4 / (N : ℝ) ^ 2 * Real.cos (N * t)) * Real.sin t -
          4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.sin (N * t) * Real.cos t - (-Real.sin t)| ≤
          8 / (N : ℝ) := by
        have hrew : -(1 + 4 / (N : ℝ) ^ 2 * Real.cos (N * t)) * Real.sin t -
            4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.sin (N * t) * Real.cos t - (-Real.sin t) =
            -(4 / (N : ℝ) ^ 2) * (Real.cos (N * t) * Real.sin t +
              (N : ℝ) * Real.sin (N * t) * Real.cos t) := by ring
        rw [hrew, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        have htri : |Real.cos (N * t) * Real.sin t + (N : ℝ) * Real.sin (N * t) * Real.cos t| ≤
            1 + (N : ℝ) := by
          have h1 :=
            abs_add_le (Real.cos (N * t) * Real.sin t) ((N : ℝ) * Real.sin (N * t) * Real.cos t)
          have h2 : |Real.cos (N * t) * Real.sin t| ≤ 1 := by
            rw [abs_mul]
            calc
              |Real.cos (N * t)| * |Real.sin t| ≤ 1 * 1 :=
                mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
                  (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have h3 : |(N : ℝ) * Real.sin (N * t) * Real.cos t| ≤ (N : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hN_pos.le]
            calc
              (N : ℝ) * |Real.sin (N * t)| * |Real.cos t| ≤ (N : ℝ) * 1 * 1 :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hN_pos.le)
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              _ = (N : ℝ) := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 4 / (N : ℝ) ^ 2)
        have hle8 : 4 / (N : ℝ) ^ 2 * (1 + (N : ℝ)) ≤ 8 / (N : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hN_pos]
          nlinarith
        exact hmul.trans hle8
      have ha2 : |4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.cos (N * t)| ≤ 4 / (N : ℝ) := by
        have hrew : 4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.cos (N * t) =
            (4 / (N : ℝ)) * Real.cos (N * t) := by
          field_simp
        rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      have hs0 : ((1 + 4 / (N : ℝ) ^ 2 * Real.cos (N * t)) * Real.cos t -
          4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.sin (N * t) * Real.sin t - Real.cos t) ^ 2 ≤
          (8 / (N : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ha0 2
      have hs1 : (-(1 + 4 / (N : ℝ) ^ 2 * Real.cos (N * t)) * Real.sin t -
          4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.sin (N * t) * Real.cos t - (-Real.sin t)) ^ 2 ≤
          (8 / (N : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
      have hs2 : (4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.cos (N * t)) ^ 2 ≤ (4 / (N : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ha2 2
      calc
        ((1 + 4 / (N : ℝ) ^ 2 * Real.cos (N * t)) * Real.cos t -
            4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.sin (N * t) * Real.sin t - Real.cos t) ^ 2 +
          (-(1 + 4 / (N : ℝ) ^ 2 * Real.cos (N * t)) * Real.sin t -
            4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.sin (N * t) * Real.cos t - (-Real.sin t)) ^ 2 +
          (4 / (N : ℝ) ^ 2 * (N : ℝ) * Real.cos (N * t)) ^ 2
          ≤ (8 / (N : ℝ)) ^ 2 + (8 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) ^ 2 :=
            add_le_add (add_le_add hs0 hs1) hs2
        _ = (12 / (N : ℝ)) ^ 2 := by ring
    have hnorm_le :
        ‖iteratedDeriv 1 (oneTurnPerturb3D N) t - iteratedDeriv 1 (coveredCircle 3 1) t‖ ≤
          12 / (N : ℝ) := by
      calc
        ‖iteratedDeriv 1 (oneTurnPerturb3D N) t - iteratedDeriv 1 (coveredCircle 3 1) t‖
          = Real.sqrt (‖iteratedDeriv 1 (oneTurnPerturb3D N) t -
              iteratedDeriv 1 (coveredCircle 3 1) t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((12 / (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 12 / (N : ℝ) := Real.sqrt_sq (by positivity)
    exact hnorm_le.trans_lt h12

/-! ### 5. Valid 3D Theorem II: Locally Convex Regular Homotopy from `c_2` -/

/-- Smooth regular homotopy `H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)` deforming
`coveredCircle 3 2` at `s = 0` through closed locally convex curves to a closed nondegenerate
curve at `s = 1`. -/
noncomputable def twoTurnHomotopy3D (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let u := Real.smoothTransition s
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Real.sin (2 * t) + (3 / 2) * u * Real.cos t,
      Real.cos (2 * t) + (3 / 2) * u * Real.sin t,
      u * Real.cos (3 * t)]

theorem twoTurnHomotopy3D_def (s t : ℝ) :
    twoTurnHomotopy3D s t =
      let u := Real.smoothTransition s
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sin (2 * t) + (3 / 2) * u * Real.cos t,
          Real.cos (2 * t) + (3 / 2) * u * Real.sin t,
          u * Real.cos (3 * t)] := rfl

private lemma contDiff_twoTurnHomotopy3D :
    ContDiff ℝ ∞ (Function.uncurry twoTurnHomotopy3D) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hfun : Function.uncurry twoTurnHomotopy3D = e ∘ fun p : ℝ × ℝ ↦
      let u := Real.smoothTransition p.1
      ![Real.sin (2 * p.2) + (3 / 2) * u * Real.cos p.2,
        Real.cos (2 * p.2) + (3 / 2) * u * Real.sin p.2,
        u * Real.cos (3 * p.2)] := by
    ext p i
    rfl
  rw [hfun, e.comp_contDiff_iff, contDiff_pi]
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.smoothTransition p.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hs1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sin p.2) :=
    Real.contDiff_sin.comp contDiff_snd
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.cos p.2) :=
    Real.contDiff_cos.comp contDiff_snd
  have hs2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sin (2 * p.2)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hc2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.cos (2 * p.2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have hc3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.cos (3 * p.2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  intro i
  fin_cases i
  · exact hs2.add ((contDiff_const.mul hu).mul hc1)
  · exact hc2.add ((contDiff_const.mul hu).mul hs1)
  · exact hu.mul hc3

private lemma twoTurnHomotopy3D_derivs (s t : ℝ) :
    let u := Real.smoothTransition s
    let x0 : ℝ → ℝ := fun r ↦ Real.sin (2 * r) + (3 / 2) * u * Real.cos r
    let x1 : ℝ → ℝ := fun r ↦ Real.cos (2 * r) + (3 / 2) * u * Real.sin r
    let x2 : ℝ → ℝ := fun r ↦ u * Real.cos (3 * r)
    let x0' : ℝ → ℝ := fun r ↦ 2 * Real.cos (2 * r) - (3 / 2) * u * Real.sin r
    let x1' : ℝ → ℝ := fun r ↦ -2 * Real.sin (2 * r) + (3 / 2) * u * Real.cos r
    let x2' : ℝ → ℝ := fun r ↦ -3 * u * Real.sin (3 * r)
    let x0'' : ℝ → ℝ := fun r ↦ -4 * Real.sin (2 * r) - (3 / 2) * u * Real.cos r
    let x1'' : ℝ → ℝ := fun r ↦ -4 * Real.cos (2 * r) - (3 / 2) * u * Real.sin r
    let x2'' : ℝ → ℝ := fun r ↦ -9 * u * Real.cos (3 * r)
    (∀ r, HasDerivAt x0 (x0' r) r) ∧
    (∀ r, HasDerivAt x1 (x1' r) r) ∧
    (∀ r, HasDerivAt x2 (x2' r) r) ∧
    (∀ r, HasDerivAt x0' (x0'' r) r) ∧
    (∀ r, HasDerivAt x1' (x1'' r) r) ∧
    (∀ r, HasDerivAt x2' (x2'' r) r) ∧
    HasDerivAt x0'' (-8 * Real.cos (2 * t) + (3 / 2) * u * Real.sin t) t ∧
    HasDerivAt x1'' (8 * Real.sin (2 * t) - (3 / 2) * u * Real.cos t) t ∧
    HasDerivAt x2'' (27 * u * Real.sin (3 * t)) t := by
  intro u x0 x1 x2 x0' x1' x2' x0'' x1'' x2''
  have hs2 : ∀ r : ℝ,
      HasDerivAt (fun z : ℝ ↦ Real.sin (2 * z)) (2 * Real.cos (2 * r)) r := fun r ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (2 * r)).comp r ((hasDerivAt_id r).const_mul 2)
  have hc2 : ∀ r : ℝ,
      HasDerivAt (fun z : ℝ ↦ Real.cos (2 * z)) (-2 * Real.sin (2 * r)) r := fun r ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (2 * r)).comp r ((hasDerivAt_id r).const_mul 2)
  have hs3 : ∀ r : ℝ,
      HasDerivAt (fun z : ℝ ↦ Real.sin (3 * z)) (3 * Real.cos (3 * r)) r := fun r ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (3 * r)).comp r ((hasDerivAt_id r).const_mul 3)
  have hc3 : ∀ r : ℝ,
      HasDerivAt (fun z : ℝ ↦ Real.cos (3 * z)) (-3 * Real.sin (3 * r)) r := fun r ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (3 * r)).comp r ((hasDerivAt_id r).const_mul 3)
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only [x0, x0']
    convert (hs2 r).add ((Real.hasDerivAt_cos r).const_mul ((3 / 2) * u)) using 1
    ring
  · dsimp only [x1, x1']
    convert (hc2 r).add ((Real.hasDerivAt_sin r).const_mul ((3 / 2) * u)) using 1
  · dsimp only [x2, x2']
    convert (hc3 r).const_mul u using 1
    ring
  · dsimp only [x0', x0'']
    convert ((hc2 r).const_mul 2).sub ((Real.hasDerivAt_sin r).const_mul ((3 / 2) * u)) using 1
    ring
  · dsimp only [x1', x1'']
    convert ((hs2 r).const_mul (-2)).add ((Real.hasDerivAt_cos r).const_mul ((3 / 2) * u))
      using 1
    ring
  · dsimp only [x2', x2'']
    convert (hs3 r).const_mul (-3 * u) using 1
    ring
  · dsimp only [x0'']
    convert ((hs2 t).const_mul (-4)).sub ((Real.hasDerivAt_cos t).const_mul ((3 / 2) * u))
      using 1
    ring
  · dsimp only [x1'']
    convert ((hc2 t).const_mul (-4)).sub ((Real.hasDerivAt_sin t).const_mul ((3 / 2) * u))
      using 1
    ring
  · dsimp only [x2'']
    convert (hc3 t).const_mul (-9 * u) using 1
    ring

private lemma isLocallyConvex3D_twoTurnHomotopy3D (s : ℝ) :
    IsLocallyConvex3D (twoTurnHomotopy3D s) := by
  have hcd : ContDiff ℝ 3 (twoTurnHomotopy3D s) := by
    have hcomp :
        twoTurnHomotopy3D s = (Function.uncurry twoTurnHomotopy3D) ∘ fun r : ℝ ↦ (s, r) := rfl
    rw [hcomp]
    exact (contDiff_twoTurnHomotopy3D.comp
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ s)).prodMk contDiff_id)).of_le (by norm_num)
  refine ⟨hcd, fun t ↦ ?_, fun t ↦ ?_⟩
  · ext i
    simp only [twoTurnHomotopy3D, WithLp.equiv_symm_apply_ofLp]
    have hs2p : Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t) := by
      simpa [mul_add, mul_comm (2 : ℝ) (2 * Real.pi)] using
        Real.sin_add_nat_mul_two_pi (2 * t) 2
    have hc2p : Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t) := by
      simpa [mul_add, mul_comm (2 : ℝ) (2 * Real.pi)] using
        Real.cos_add_nat_mul_two_pi (2 * t) 2
    have hc3p : Real.cos (3 * (t + 2 * Real.pi)) = Real.cos (3 * t) := by
      simpa [mul_add, mul_comm (3 : ℝ) (2 * Real.pi)] using
        Real.cos_add_nat_mul_two_pi (3 * t) 3
    fin_cases i <;>
      simp only [hs2p, hc2p, hc3p, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · obtain ⟨hx0, hx1, _, hx0', hx1', _, _, _, _⟩ := twoTurnHomotopy3D_derivs s t
    have e01 := euc3_iteratedDeriv_apply (hcd.of_le (by norm_num)) 0 t (k := 1)
    have e11 := euc3_iteratedDeriv_apply (hcd.of_le (by norm_num)) 1 t (k := 1)
    have e02 := euc3_iteratedDeriv_apply (hcd.of_le (by norm_num)) 0 t (k := 2)
    have e12 := euc3_iteratedDeriv_apply (hcd.of_le (by norm_num)) 1 t (k := 2)
    have hfn0 : (fun r ↦ twoTurnHomotopy3D s r 0) =
        fun r ↦ Real.sin (2 * r) + (3 / 2) * Real.smoothTransition s * Real.cos r := rfl
    have hfn1 : (fun r ↦ twoTurnHomotopy3D s r 1) =
        fun r ↦ Real.cos (2 * r) + (3 / 2) * Real.smoothTransition s * Real.sin r := rfl
    rw [hfn0, iteratedDeriv_one_eq hx0] at e01
    rw [hfn1, iteratedDeriv_one_eq hx1] at e11
    rw [hfn0, iteratedDeriv_two_eq hx0 hx0'] at e02
    rw [hfn1, iteratedDeriv_two_eq hx1 hx1'] at e12
    intro hzero
    have h2 :
        (iteratedDeriv 1 (twoTurnHomotopy3D s) t 0) *
          (iteratedDeriv 2 (twoTurnHomotopy3D s) t 1) -
        (iteratedDeriv 1 (twoTurnHomotopy3D s) t 1) *
          (iteratedDeriv 2 (twoTurnHomotopy3D s) t 0) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hzero
    rw [e01, e11, e02, e12] at h2
    dsimp only at h2
    set u := Real.smoothTransition s
    have hu_nn : 0 ≤ u := Real.smoothTransition.nonneg s
    have hu_le : u ≤ 1 := Real.smoothTransition.le_one s
    have htrig :
        (2 * Real.cos (2 * t) - 3 / 2 * u * Real.sin t) *
          (-4 * Real.cos (2 * t) - 3 / 2 * u * Real.sin t) -
        (-2 * Real.sin (2 * t) + 3 / 2 * u * Real.cos t) *
          (-4 * Real.sin (2 * t) - 3 / 2 * u * Real.cos t) =
        -8 + 9 / 4 * u ^ 2 + 3 * u * Real.sin (3 * t) := by
      have h3t : Real.sin (3 * t) =
          Real.sin (2 * t) * Real.cos t + Real.cos (2 * t) * Real.sin t := by
        rw [show (3 : ℝ) * t = 2 * t + t by ring, Real.sin_add]
      have hsc1 : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      have hsc2 : Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (2 * t)
      rw [h3t]
      calc
        _ = -8 * (Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2) +
              9 / 4 * u ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) +
              3 * u * (Real.sin (2 * t) * Real.cos t + Real.cos (2 * t) * Real.sin t) := by ring
        _ = -8 + 9 / 4 * u ^ 2 +
              3 * u * (Real.sin (2 * t) * Real.cos t + Real.cos (2 * t) * Real.sin t) := by
            rw [hsc2, hsc1]; ring
    rw [htrig] at h2
    have hsin3 : Real.sin (3 * t) ≤ 1 := (abs_le.1 (Real.abs_sin_le_one (3 * t))).2
    nlinarith

private lemma wronskian_twoTurnHomotopy3D_one (t : ℝ) :
    0 < wronskian 3 (twoTurnHomotopy3D 1) t := by
  have hcd : ContDiff ℝ 3 (twoTurnHomotopy3D 1) := by
    have hcomp :
        twoTurnHomotopy3D 1 = (Function.uncurry twoTurnHomotopy3D) ∘ fun r : ℝ ↦ ((1 : ℝ), r) :=
      rfl
    rw [hcomp]
    exact (contDiff_twoTurnHomotopy3D.comp
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ))).prodMk contDiff_id)).of_le
      (by norm_num)
  obtain ⟨hx0, hx1, hx2, hx0', hx1', hx2', hx0'', hx1'', hx2''⟩ := twoTurnHomotopy3D_derivs 1 t
  have hu : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  rw [wronskian_three_eq hcd t]
  dsimp only
  have hfn0 : (fun r ↦ twoTurnHomotopy3D 1 r 0) =
      fun r ↦ Real.sin (2 * r) + (3 / 2) * Real.smoothTransition 1 * Real.cos r := rfl
  have hfn1 : (fun r ↦ twoTurnHomotopy3D 1 r 1) =
      fun r ↦ Real.cos (2 * r) + (3 / 2) * Real.smoothTransition 1 * Real.sin r := rfl
  have hfn2 : (fun r ↦ twoTurnHomotopy3D 1 r 2) =
      fun r ↦ Real.smoothTransition 1 * Real.cos (3 * r) := rfl
  rw [hfn0, hfn1, hfn2, iteratedDeriv_one_eq hx0, iteratedDeriv_one_eq hx1,
    iteratedDeriv_one_eq hx2, iteratedDeriv_two_eq hx0 hx0', iteratedDeriv_two_eq hx1 hx1',
    iteratedDeriv_two_eq hx2 hx2', iteratedDeriv_three_eq_at hx0 hx0' hx0'',
    iteratedDeriv_three_eq_at hx1 hx1' hx1'', iteratedDeriv_three_eq_at hx2 hx2' hx2'', hu]
  have hsc1 : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hs2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
  have hc2 : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
    linear_combination Real.cos_two_mul t + 2 * hsc1
  have hs3 : Real.sin (3 * t) = 3 * Real.sin t - 4 * Real.sin t ^ 3 := Real.sin_three_mul t
  have hc3 : Real.cos (3 * t) = Real.cos t * (1 - 4 * Real.sin t ^ 2) := by
    linear_combination Real.cos_three_mul t + 4 * Real.cos t * hsc1
  have hc_sq : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linear_combination hsc1
  have hpoly :
      4 * ((((-2 * Real.sin (2 * t) + 3 / 2 * 1 * Real.cos t) *
                (-9 * 1 * Real.cos (3 * t)) -
              (-3 * 1 * Real.sin (3 * t)) *
                (-4 * Real.cos (2 * t) - 3 / 2 * 1 * Real.sin t)) *
            (-8 * Real.cos (2 * t) + 3 / 2 * 1 * Real.sin t)) +
          (((-3 * 1 * Real.sin (3 * t)) *
                (-4 * Real.sin (2 * t) - 3 / 2 * 1 * Real.cos t) -
              (2 * Real.cos (2 * t) - 3 / 2 * 1 * Real.sin t) *
                (-9 * 1 * Real.cos (3 * t))) *
            (8 * Real.sin (2 * t) - 3 / 2 * 1 * Real.cos t)) +
          (((2 * Real.cos (2 * t) - 3 / 2 * 1 * Real.sin t) *
                (-4 * Real.cos (2 * t) - 3 / 2 * 1 * Real.sin t) -
              (-2 * Real.sin (2 * t) + 3 / 2 * 1 * Real.cos t) *
                (-4 * Real.sin (2 * t) - 3 / 2 * 1 * Real.cos t)) *
            (27 * 1 * Real.sin (3 * t)))) =
        324 - 264 * Real.sin (3 * t) + 72 * Real.sin (3 * t) ^ 2 := by
    rw [hs2, hc2, hs3, hc3]
    ring_nf
    rw [hc_sq]
    ring
  have hs3_le : Real.sin (3 * t) ≤ 1 := (abs_le.1 (Real.abs_sin_le_one (3 * t))).2
  have hs3_sq : 0 ≤ Real.sin (3 * t) ^ 2 := sq_nonneg (Real.sin (3 * t))
  linarith

/-- **Valid 3D Theorem II (Locally convex regular homotopy)**: the twice-covered circle
`coveredCircle 3 2` is smoothly regularly homotopic through closed locally convex space curves
(`γ' × γ'' ≠ 0`) to a closed nondegenerate curve in `ℝ³`. -/
theorem regular_homotopy_two_turn_three :
    ∃ H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (Function.uncurry H) ∧
      H 0 = coveredCircle 3 2 ∧
      (∀ s : ℝ, IsLocallyConvex3D (H s)) ∧
      IsNondegenerateCurve 3 (H 1) := by
  refine ⟨twoTurnHomotopy3D, contDiff_twoTurnHomotopy3D, ?_,
    isLocallyConvex3D_twoTurnHomotopy3D, ?_⟩
  · ext t i
    have hu : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    simp only [twoTurnHomotopy3D, hu, coveredCircle_apply, Nat.cast_ofNat]
    fin_cases i <;> simp
  · refine ⟨(isLocallyConvex3D_twoTurnHomotopy3D 1).1,
      (isLocallyConvex3D_twoTurnHomotopy3D 1).2.1,
      fun t ↦ (wronskian_twoTurnHomotopy3D_one t).ne'⟩

end Papers.arxiv_2606_10606
