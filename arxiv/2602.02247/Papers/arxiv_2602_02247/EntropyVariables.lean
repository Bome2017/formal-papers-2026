module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Koellermeier, "A new Energy Equation
   Derivation for the Shallow Water Linearized Moment Equations", arXiv:2602.02247,
   https://arxiv.org/abs/2602.02247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02247.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Entropy Variables, Multiplier Identity, and Convexity for SWLME

Formalization of the convective energy formulation, entropy variables `(q_1, q_2, q_{u,i})`,
entropy-variable multiplier identity yielding total energy conservation for classical SWLME
solutions, convexity of convective energy on `h > 0`, and non-vacuous classical SWLME witnesses,
formalized under standard Lean axioms.

## Main declarations

* Convective energy equivalence and partial derivatives: `swlmeConvEnergy_eq_swlmeTotalEnergy`,
  `hasDerivAt_swlmeConvEnergy_h`, `deriv_swlmeConvEnergy_h`, `hasDerivAt_swlmeConvEnergy_q`,
  `deriv_swlmeConvEnergy_q`, `hasDerivAt_swlmeConvEnergy_r`, `deriv_swlmeConvEnergy_r`.
* Entropy-variable multiplier identity and energy conservation:
  `swlme_entropy_multiplier_residual_eq`, `swlme_energy_conservation_via_entropy_vars`.
* Convexity of the convective energy: `convexOn_swlmeConvEnergy`.
* Classical SWLME solution witnesses: `downslopeShearSWLME_isClassicalSolution`,
  `steadySinSWLME_isClassicalSolution`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_02247

/-! ### Convective Energy and Partial Derivatives (Entropy Variables) -/

section ConvectiveDerivatives

/-- Expressing convective energy `swlmeConvEnergy` in primitive variables `(h, u_m, u_i)` recovers
the total mechanical energy for nonzero water depth `h ≠ 0`. -/
theorem swlmeConvEnergy_eq_swlmeTotalEnergy (N : ℕ) (g b : ℝ) {h : ℝ} (hh : h ≠ 0)
    (u_m : ℝ) (u : ℕ → ℝ) :
    swlmeConvEnergy N g b h (h * u_m) (fun i ↦ h * u i) =
      h * u_m ^ 2 / 2 + (h / 2) * ∑ i ∈ Finset.Icc 1 N, u i ^ 2 / (2 * (i : ℝ) + 1) +
        g * h ^ 2 / 2 + g * h * b := by
  rw [swlmeConvEnergy_apply]
  have hsum :
      ∑ i ∈ Finset.Icc 1 N, (h * u i) ^ 2 / (2 * (i : ℝ) + 1) =
        h ^ 2 * ∑ i ∈ Finset.Icc 1 N, u i ^ 2 / (2 * (i : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  field_simp

/-- Partial derivative (`HasDerivAt`) of convective energy with respect to water depth `h` at
fixed `(q, r)` equals the first entropy variable `swlmeEntropyVarH`. -/
theorem hasDerivAt_swlmeConvEnergy_h (N : ℕ) (g b : ℝ) {h : ℝ} (hh : h ≠ 0)
    (u_m : ℝ) (u : ℕ → ℝ) {q : ℝ} (hq : q = h * u_m)
    {r : ℕ → ℝ} (hr : ∀ i ∈ Finset.Icc 1 N, r i = h * u i) :
    HasDerivAt (fun h' ↦ swlmeConvEnergy N g b h' q r)
      (swlmeEntropyVarH N g b h u_m u) h := by
  let C : ℝ := q ^ 2 / 2 + (1 / 2) * ∑ i ∈ Finset.Icc 1 N, r i ^ 2 / (2 * (i : ℝ) + 1)
  have hfn : (fun h' ↦ swlmeConvEnergy N g b h' q r) =
      fun h' ↦ C * h'⁻¹ + (g / 2) * h' ^ 2 + (g * b) * h' := by
    ext h'
    rw [swlmeConvEnergy_apply]
    dsimp only [C]
    ring
  rw [hfn]
  have hd1 := ((hasDerivAt_id' h).inv hh).const_mul C
  have hd2 := (hasDerivAt_pow 2 h).const_mul (g / 2)
  have hd3 := (hasDerivAt_id' h).const_mul (g * b)
  convert (hd1.add hd2).add hd3 using 1
  rw [swlmeEntropyVarH_apply]
  have hsum :
      ∑ i ∈ Finset.Icc 1 N, r i ^ 2 / (2 * (i : ℝ) + 1) =
        h ^ 2 * ∑ i ∈ Finset.Icc 1 N, u i ^ 2 / (2 * (i : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hr i hi]
    ring
  dsimp only [C]
  rw [hq, hsum]
  field_simp
  ring

/-- Partial derivative (`deriv`) of convective energy with respect to water depth `h` at fixed
`(q, r)` equals the first entropy variable `swlmeEntropyVarH`. -/
theorem deriv_swlmeConvEnergy_h (N : ℕ) (g b : ℝ) {h : ℝ} (hh : h ≠ 0)
    (u_m : ℝ) (u : ℕ → ℝ) {q : ℝ} (hq : q = h * u_m)
    {r : ℕ → ℝ} (hr : ∀ i ∈ Finset.Icc 1 N, r i = h * u i) :
    deriv (fun h' ↦ swlmeConvEnergy N g b h' q r) h = swlmeEntropyVarH N g b h u_m u :=
  (hasDerivAt_swlmeConvEnergy_h N g b hh u_m u hq hr).deriv

/-- Partial derivative (`HasDerivAt`) of convective energy with respect to discharge `q = h u_m` at
fixed `(h, r)` equals the second entropy variable `swlmeEntropyVarQ`. -/
theorem hasDerivAt_swlmeConvEnergy_q (N : ℕ) (g b : ℝ) {h : ℝ} (hh : h ≠ 0)
    (u_m : ℝ) (r : ℕ → ℝ) {q : ℝ} (hq : q = h * u_m) :
    HasDerivAt (fun q' ↦ swlmeConvEnergy N g b h q' r) (swlmeEntropyVarQ u_m) q := by
  let C : ℝ :=
    (1 / (2 * h)) * ∑ i ∈ Finset.Icc 1 N, r i ^ 2 / (2 * (i : ℝ) + 1) + g * h ^ 2 / 2 + g * h * b
  have hfn : (fun q' ↦ swlmeConvEnergy N g b h q' r) =
      fun q' ↦ (1 / (2 * h)) * (q' * q') + C := by
    ext q'
    rw [swlmeConvEnergy_apply]
    dsimp only [C]
    ring
  rw [hfn]
  have hsq : HasDerivAt (fun q' : ℝ ↦ q' * q') (1 * q + q * 1) q :=
    (hasDerivAt_id' q).mul (hasDerivAt_id' q)
  have hd := (hsq.const_mul (1 / (2 * h))).add_const C
  convert hd using 1
  rw [swlmeEntropyVarQ_apply, hq]
  field_simp
  ring

/-- Partial derivative (`deriv`) of convective energy with respect to discharge `q = h u_m` at fixed
`(h, r)` equals the second entropy variable `swlmeEntropyVarQ`. -/
theorem deriv_swlmeConvEnergy_q (N : ℕ) (g b : ℝ) {h : ℝ} (hh : h ≠ 0)
    (u_m : ℝ) (r : ℕ → ℝ) {q : ℝ} (hq : q = h * u_m) :
    deriv (fun q' ↦ swlmeConvEnergy N g b h q' r) q = swlmeEntropyVarQ u_m :=
  (hasDerivAt_swlmeConvEnergy_q N g b hh u_m r hq).deriv

/-- Partial derivative (`HasDerivAt`) of convective energy with respect to the `i`-th moment
variable `r_i = h u_i` equals `swlmeEntropyVarR`. -/
theorem hasDerivAt_swlmeConvEnergy_r (N : ℕ) (g b : ℝ) {h : ℝ} (hh : h ≠ 0)
    (q : ℝ) (u : ℕ → ℝ) (r : ℕ → ℝ) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) (hri : r i = h * u i) :
    HasDerivAt (fun r_i' ↦ swlmeConvEnergy N g b h q (Function.update r i r_i'))
      (swlmeEntropyVarR u i) (r i) := by
  let restSum : ℝ := ∑ k ∈ (Finset.Icc 1 N).erase i, r k ^ 2 / (2 * (k : ℝ) + 1)
  have hsum : ∀ r_i' : ℝ,
      ∑ k ∈ Finset.Icc 1 N, Function.update r i r_i' k ^ 2 / (2 * (k : ℝ) + 1) =
        r_i' ^ 2 / (2 * (i : ℝ) + 1) + restSum := by
    intro r_i'
    rw [← Finset.add_sum_erase _ _ hi, Function.update_self]
    refine congrArg (r_i' ^ 2 / (2 * (i : ℝ) + 1) + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  let C : ℝ := q ^ 2 / (2 * h) + (1 / (2 * h)) * restSum + g * h ^ 2 / 2 + g * h * b
  have hfn :
      (fun r_i' ↦ swlmeConvEnergy N g b h q (Function.update r i r_i')) =
        fun r_i' ↦ ((1 / (2 * h)) / (2 * (i : ℝ) + 1)) * (r_i' * r_i') + C := by
    ext r_i'
    rw [swlmeConvEnergy_apply, hsum r_i']
    dsimp only [C]
    ring
  rw [hfn]
  have hsq : HasDerivAt (fun r_i' : ℝ ↦ r_i' * r_i') (1 * r i + r i * 1) (r i) :=
    (hasDerivAt_id' (r i)).mul (hasDerivAt_id' (r i))
  have hd := (hsq.const_mul ((1 / (2 * h)) / (2 * (i : ℝ) + 1))).add_const C
  convert hd using 1
  rw [swlmeEntropyVarR_apply, hri]
  have hi_ne : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Partial derivative (`deriv`) of convective energy with respect to the `i`-th moment variable
`r_i = h u_i` equals `swlmeEntropyVarR`. -/
theorem deriv_swlmeConvEnergy_r (N : ℕ) (g b : ℝ) {h : ℝ} (hh : h ≠ 0)
    (q : ℝ) (u : ℕ → ℝ) (r : ℕ → ℝ) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) (hri : r i = h * u i) :
    deriv (fun r_i' ↦ swlmeConvEnergy N g b h q (Function.update r i r_i')) (r i) =
      swlmeEntropyVarR u i :=
  (hasDerivAt_swlmeConvEnergy_r N g b hh q u r hi hri).deriv

end ConvectiveDerivatives

/-! ### Entropy-Variable Multiplier Identity and Energy Conservation -/

section EntropyMultiplier

private theorem swlmeContinuityRes_expand {h u_m : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hhx : DiffXAt h p) (humx : DiffXAt u_m p) :
    swlmeContinuityRes h u_m p = dt h p + (dx h p * u_m p + h p * dx u_m p) := by
  rw [swlmeContinuityRes_apply, dx_mul hhx humx]

private theorem swlmeMomentumRes_expand (N : ℕ) (g : ℝ) (b : ℝ → ℝ) {h u_m : ℝ × ℝ → ℝ}
    {u : ℕ → ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hht : DiffTAt h p) (hhx : DiffXAt h p)
    (humt : DiffTAt u_m p) (humx : DiffXAt u_m p)
    (hux : ∀ j ∈ Finset.Icc 1 N, DiffXAt (u j) p) :
    swlmeMomentumRes N g b h u_m u p =
      (dt h p * u_m p + h p * dt u_m p) +
        (dx h p * u_m p ^ 2 + h p * (2 * u_m p * dx u_m p)) +
        (dx h p * ∑ j ∈ Finset.Icc 1 N, u j p ^ 2 / (2 * (j : ℝ) + 1) +
          h p * ∑ j ∈ Finset.Icc 1 N, (2 * u j p * dx (u j) p) / (2 * (j : ℝ) + 1)) +
        g * (2 * h p * dx h p) / 2 + g * h p * deriv b p.2 := by
  have h1x : DiffXAt (fun q ↦ h q * u_m q ^ 2) p := diffXAt_mul hhx (diffXAt_sq humx)
  have hsum_x : DiffXAt (fun q ↦ ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1)) p :=
    diffXAt_finset_sum _ fun j hj ↦ diffXAt_div_const (diffXAt_sq (hux j hj)) _
  have h2x : DiffXAt (fun q ↦ h q * ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1)) p :=
    diffXAt_mul hhx hsum_x
  have h3x : DiffXAt (fun q ↦ g * h q ^ 2 / 2) p :=
    diffXAt_div_const (diffXAt_const_mul g (diffXAt_sq hhx)) 2
  rw [swlmeMomentumRes_apply, dt_mul hht humt, dx_add (diffXAt_add h1x h2x) h3x,
    dx_add h1x h2x, dx_mul hhx (diffXAt_sq humx), dx_sq humx, dx_mul hhx hsum_x,
    dx_finset_sum _ fun j hj ↦ diffXAt_div_const (diffXAt_sq (hux j hj)) _,
    dx_div_const _ 2, dx_const_mul g _ p, dx_sq hhx]
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 N, dx (fun q ↦ u j q ^ 2 / (2 * (j : ℝ) + 1)) p =
        ∑ j ∈ Finset.Icc 1 N, (2 * u j p * dx (u j) p) / (2 * (j : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [dx_div_const, dx_sq (hux j hj)]
  rw [hsum_eq]
  ring

private theorem swlmeMomentRes_expand {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ} {i : ℕ}
    {p : ℝ × ℝ} (hht : DiffTAt h p) (hhx : DiffXAt h p) (humx : DiffXAt u_m p)
    (huit : DiffTAt (u i) p) (huix : DiffXAt (u i) p) :
    swlmeMomentRes h u_m u i p =
      (dt h p * u i p + h p * dt (u i) p) +
        ((2 * dx h p * u_m p + 2 * h p * dx u_m p) * u i p +
          2 * h p * u_m p * dx (u i) p) -
        u_m p * (dx h p * u i p + h p * dx (u i) p) := by
  have h2hum : DiffXAt (fun q ↦ 2 * h q * u_m q) p :=
    diffXAt_mul (diffXAt_const_mul 2 hhx) humx
  rw [swlmeMomentRes_apply, dt_mul hht huit, dx_mul h2hum huix,
    dx_mul (diffXAt_const_mul 2 hhx) humx, dx_const_mul 2 h p, dx_mul hhx huix]

private theorem dt_swlmeTotalEnergy_expand (N : ℕ) (g : ℝ) (b : ℝ → ℝ) {h u_m : ℝ × ℝ → ℝ}
    {u : ℕ → ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hht : DiffTAt h p) (humt : DiffTAt u_m p)
    (hut : ∀ i ∈ Finset.Icc 1 N, DiffTAt (u i) p) :
    dt (swlmeTotalEnergy N g b h u_m u) p =
      (dt h p * u_m p ^ 2 + h p * (2 * u_m p * dt u_m p)) / 2 +
        ((dt h p / 2) * ∑ i ∈ Finset.Icc 1 N, u i p ^ 2 / (2 * (i : ℝ) + 1) +
          (h p / 2) * ∑ i ∈ Finset.Icc 1 N, (2 * u i p * dt (u i) p) / (2 * (i : ℝ) + 1)) +
        g * (2 * h p * dt h p) / 2 + g * dt h p * b p.2 := by
  have t1 : DiffTAt (fun q ↦ h q * u_m q ^ 2 / 2) p :=
    diffTAt_div_const (diffTAt_mul hht (diffTAt_sq humt)) 2
  have tsum : DiffTAt (fun q ↦ ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1)) p :=
    diffTAt_finset_sum _ fun i hi ↦ diffTAt_div_const (diffTAt_sq (hut i hi)) _
  have t2 : DiffTAt (fun q ↦ (h q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1)) p :=
    diffTAt_mul (diffTAt_div_const hht 2) tsum
  have t3 : DiffTAt (fun q ↦ g * h q ^ 2 / 2) p :=
    diffTAt_div_const (diffTAt_const_mul g (diffTAt_sq hht)) 2
  have t4 : DiffTAt (fun q ↦ g * h q * b q.2) p :=
    diffTAt_mul (diffTAt_const_mul g hht) (diffTAt_snd b p)
  rw [dt_congr (swlmeTotalEnergy_apply N g b h u_m u),
    dt_add (diffTAt_add (diffTAt_add t1 t2) t3) t4, dt_add (diffTAt_add t1 t2) t3, dt_add t1 t2,
    dt_div_const _ 2, dt_mul hht (diffTAt_sq humt), dt_sq humt,
    dt_mul (diffTAt_div_const hht 2) tsum, dt_div_const h 2,
    dt_finset_sum _ fun i hi ↦ diffTAt_div_const (diffTAt_sq (hut i hi)) _,
    dt_div_const _ 2, dt_const_mul g _ p, dt_sq hht,
    dt_mul (diffTAt_const_mul g hht) (diffTAt_snd b p), dt_const_mul g h p, dt_snd b p]
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 N, dt (fun q ↦ u i q ^ 2 / (2 * (i : ℝ) + 1)) p =
        ∑ i ∈ Finset.Icc 1 N, (2 * u i p * dt (u i) p) / (2 * (i : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dt_div_const, dt_sq (hut i hi)]
  rw [hsum_eq]
  ring

private theorem dx_swlmeEnergyFlux_expand (N : ℕ) (g : ℝ) (b : ℝ → ℝ) {h u_m : ℝ × ℝ → ℝ}
    {u : ℕ → ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hhx : DiffXAt h p) (humx : DiffXAt u_m p)
    (hbx : DifferentiableAt ℝ b p.2) (hux : ∀ i ∈ Finset.Icc 1 N, DiffXAt (u i) p) :
    dx (swlmeEnergyFlux N g b h u_m u) p =
      (dx h p * u_m p ^ 3 + h p * (3 * u_m p ^ 2 * dx u_m p)) / 2 +
        ((3 * dx h p * u_m p + 3 * h p * dx u_m p) / 2 *
            ∑ i ∈ Finset.Icc 1 N, u i p ^ 2 / (2 * (i : ℝ) + 1) +
          (3 * h p * u_m p / 2) *
            ∑ i ∈ Finset.Icc 1 N, (2 * u i p * dx (u i) p) / (2 * (i : ℝ) + 1)) +
        ((g * dx h p * u_m p + g * h p * dx u_m p) * (h p + b p.2) +
          g * h p * u_m p * (dx h p + deriv b p.2)) := by
  have x1 : DiffXAt (fun q ↦ h q * u_m q ^ 3 / 2) p :=
    diffXAt_div_const (diffXAt_mul hhx (diffXAt_cube humx)) 2
  have xsum : DiffXAt (fun q ↦ ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1)) p :=
    diffXAt_finset_sum _ fun i hi ↦ diffXAt_div_const (diffXAt_sq (hux i hi)) _
  have x3hum : DiffXAt (fun q ↦ 3 * h q * u_m q) p :=
    diffXAt_mul (diffXAt_const_mul 3 hhx) humx
  have x2 : DiffXAt
      (fun q ↦ (3 * h q * u_m q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1)) p :=
    diffXAt_mul (diffXAt_div_const x3hum 2) xsum
  have xghu : DiffXAt (fun q ↦ g * h q * u_m q) p :=
    diffXAt_mul (diffXAt_const_mul g hhx) humx
  have x3 : DiffXAt (fun q ↦ g * h q * u_m q * (h q + b q.2)) p :=
    diffXAt_mul xghu (diffXAt_add hhx (diffXAt_snd hbx))
  rw [dx_congr (swlmeEnergyFlux_apply N g b h u_m u), dx_add (diffXAt_add x1 x2) x3,
    dx_add x1 x2, dx_div_const _ 2, dx_mul hhx (diffXAt_cube humx), dx_cube humx,
    dx_mul (diffXAt_div_const x3hum 2) xsum, dx_div_const _ 2,
    dx_mul (diffXAt_const_mul 3 hhx) humx, dx_const_mul 3 h p,
    dx_finset_sum _ fun i hi ↦ diffXAt_div_const (diffXAt_sq (hux i hi)) _,
    dx_mul xghu (diffXAt_add hhx (diffXAt_snd hbx)),
    dx_mul (diffXAt_const_mul g hhx) humx, dx_const_mul g h p,
    dx_add hhx (diffXAt_snd hbx), dx_snd b p]
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 N, dx (fun q ↦ u i q ^ 2 / (2 * (i : ℝ) + 1)) p =
        ∑ i ∈ Finset.Icc 1 N, (2 * u i p * dx (u i) p) / (2 * (i : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dx_div_const, dx_sq (hux i hi)]
  rw [hsum_eq]

/-- Contracting the SWLME residuals against the entropy variables `(q_1, q_2, q_{u,i})` reproduces
the space-time energy balance divergence `∂_t e + ∂_x f` pointwise for any regular state. -/
theorem swlme_entropy_multiplier_residual_eq {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hReg : IsSWLMERegular N b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    swlmeEntropyVarH N g (b x) (h (t, x)) (u_m (t, x)) (fun i ↦ u i (t, x)) *
        swlmeContinuityRes h u_m (t, x) +
      swlmeEntropyVarQ (u_m (t, x)) * swlmeMomentumRes N g b h u_m u (t, x) +
      ∑ i ∈ Finset.Icc 1 N,
        swlmeEntropyVarR (fun k ↦ u k (t, x)) i * swlmeMomentRes h u_m u i (t, x) =
      dt (swlmeTotalEnergy N g b h u_m u) (t, x) +
        dx (swlmeEnergyFlux N g b h u_m u) (t, x) := by
  obtain ⟨hht, hhx, humt, humx, hbx, hu⟩ := (isSWLMERegular_iff N b I Ω h u_m u).mp hReg t ht x hx
  have hut : ∀ i ∈ Finset.Icc 1 N, DiffTAt (u i) (t, x) := fun i hi ↦ (hu i hi).1
  have hux : ∀ i ∈ Finset.Icc 1 N, DiffXAt (u i) (t, x) := fun i hi ↦ (hu i hi).2
  rw [swlmeEntropyVarH_apply, swlmeEntropyVarQ_apply,
    swlmeContinuityRes_expand hhx humx,
    swlmeMomentumRes_expand N g b hht hhx humt humx hux,
    dt_swlmeTotalEnergy_expand N g b hht humt hut,
    dx_swlmeEnergyFlux_expand N g b hhx humx hbx hux]
  let S : ℝ := ∑ i ∈ Finset.Icc 1 N, u i (t, x) ^ 2 / (2 * (i : ℝ) + 1)
  let St : ℝ := ∑ i ∈ Finset.Icc 1 N, (2 * u i (t, x) * dt (u i) (t, x)) / (2 * (i : ℝ) + 1)
  let Sx : ℝ := ∑ i ∈ Finset.Icc 1 N, (2 * u i (t, x) * dx (u i) (t, x)) / (2 * (i : ℝ) + 1)
  have hmoment_sum :
      ∑ i ∈ Finset.Icc 1 N,
          swlmeEntropyVarR (fun k ↦ u k (t, x)) i * swlmeMomentRes h u_m u i (t, x) =
        (dt h (t, x) + dx h (t, x) * u_m (t, x) + 2 * h (t, x) * dx u_m (t, x)) * S +
          (h (t, x) / 2) * St + (h (t, x) * u_m (t, x) / 2) * Sx := by
    have hterm : ∀ i ∈ Finset.Icc 1 N,
        swlmeEntropyVarR (fun k ↦ u k (t, x)) i * swlmeMomentRes h u_m u i (t, x) =
          (dt h (t, x) + dx h (t, x) * u_m (t, x) + 2 * h (t, x) * dx u_m (t, x)) *
              (u i (t, x) ^ 2 / (2 * (i : ℝ) + 1)) +
            (h (t, x) / 2) * ((2 * u i (t, x) * dt (u i) (t, x)) / (2 * (i : ℝ) + 1)) +
            (h (t, x) * u_m (t, x) / 2) *
              ((2 * u i (t, x) * dx (u i) (t, x)) / (2 * (i : ℝ) + 1)) := by
      intro i hi
      rw [swlmeEntropyVarR_apply, swlmeMomentRes_expand hht hhx humx (hut i hi) (hux i hi)]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [S, St, Sx]
  rw [hmoment_sum]
  change
    (-u_m (t, x) ^ 2 / 2 - (1 / 2) * S + g * (h (t, x) + b x)) *
        (dt h (t, x) + (dx h (t, x) * u_m (t, x) + h (t, x) * dx u_m (t, x))) +
      u_m (t, x) *
        ((dt h (t, x) * u_m (t, x) + h (t, x) * dt u_m (t, x)) +
          (dx h (t, x) * u_m (t, x) ^ 2 + h (t, x) * (2 * u_m (t, x) * dx u_m (t, x))) +
          (dx h (t, x) * S + h (t, x) * Sx) +
          g * (2 * h (t, x) * dx h (t, x)) / 2 + g * h (t, x) * deriv b x) +
      ((dt h (t, x) + dx h (t, x) * u_m (t, x) + 2 * h (t, x) * dx u_m (t, x)) * S +
        (h (t, x) / 2) * St + (h (t, x) * u_m (t, x) / 2) * Sx) =
    ((dt h (t, x) * u_m (t, x) ^ 2 + h (t, x) * (2 * u_m (t, x) * dt u_m (t, x))) / 2 +
        ((dt h (t, x) / 2) * S + (h (t, x) / 2) * St) +
        g * (2 * h (t, x) * dt h (t, x)) / 2 + g * dt h (t, x) * b x) +
      ((dx h (t, x) * u_m (t, x) ^ 3 + h (t, x) * (3 * u_m (t, x) ^ 2 * dx u_m (t, x))) / 2 +
        ((3 * dx h (t, x) * u_m (t, x) + 3 * h (t, x) * dx u_m (t, x)) / 2 * S +
          (3 * h (t, x) * u_m (t, x) / 2) * Sx) +
        ((g * dx h (t, x) * u_m (t, x) + g * h (t, x) * dx u_m (t, x)) * (h (t, x) + b x) +
          g * h (t, x) * u_m (t, x) * (dx h (t, x) + deriv b x)))
  ring

/-- Alternative derivation of the SWLME total energy conservation law `∂_t e + ∂_x f = 0` via the
entropy-variable contraction of the vanishing PDE residuals. -/
theorem swlme_energy_conservation_via_entropy_vars {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    dt (swlmeTotalEnergy N g b h u_m u) (t, x) +
      dx (swlmeEnergyFlux N g b h u_m u) (t, x) = 0 := by
  obtain ⟨hReg, hRes⟩ := (isSWLMESolution_iff_residuals N g b I Ω h u_m u).mp hSol
  obtain ⟨hC, hM, hU⟩ := hRes t ht x hx
  rw [← swlme_entropy_multiplier_residual_eq hReg ht hx, hC, hM]
  have hsum :
      ∑ i ∈ Finset.Icc 1 N,
          swlmeEntropyVarR (fun k ↦ u k (t, x)) i * swlmeMomentRes h u_m u i (t, x) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hU i hi, mul_zero]
  rw [hsum]
  ring

end EntropyMultiplier

/-! ### Convexity of Convective Energy -/

section Convexity

private theorem quad_div_two_mul_convex {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (y₁ y₂ : ℝ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    (a * y₁ + c * y₂) ^ 2 / (2 * (a * h₁ + c * h₂)) ≤
      a * (y₁ ^ 2 / (2 * h₁)) + c * (y₂ ^ 2 / (2 * h₂)) := by
  have hac_pos : 0 < a * h₁ + c * h₂ := by
    by_cases ha0 : a = 0
    · have hc1 : c = 1 := by linarith
      rw [ha0, hc1]
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  rw [← sub_nonneg]
  have hdiff :
      a * (y₁ ^ 2 / (2 * h₁)) + c * (y₂ ^ 2 / (2 * h₂)) -
          (a * y₁ + c * y₂) ^ 2 / (2 * (a * h₁ + c * h₂)) =
        a * c * (y₁ * h₂ - h₁ * y₂) ^ 2 / (2 * h₁ * h₂ * (a * h₁ + c * h₂)) := by
    have h1 : (2 * h₁) ≠ 0 := by positivity
    have h2 : (2 * h₂) ≠ 0 := by positivity
    have h3 : (2 * (a * h₁ + c * h₂)) ≠ 0 := by positivity
    field_simp
    ring
  rw [hdiff]
  positivity

/-- The convective energy `e(h, q, r)` is convex on the physical half-space `h > 0` for
nonnegative gravity `0 ≤ g`. -/
theorem convexOn_swlmeConvEnergy (N : ℕ) {g : ℝ} (hg : 0 ≤ g) (b : ℝ) :
    ConvexOn ℝ {x : ℝ × ℝ × (ℕ → ℝ) | 0 < x.1}
      (fun x ↦ swlmeConvEnergy N g b x.1 x.2.1 x.2.2) := by
  refine ⟨fun x hx y hy a c ha hc hac ↦ ?_, fun x hx y hy a c ha hc hac ↦ ?_⟩
  · change 0 < a * x.1 + c * y.1
    change 0 < x.1 at hx
    change 0 < y.1 at hy
    by_cases ha0 : a = 0
    · have hc1 : c = 1 := by linarith
      rw [ha0, hc1]
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  · change swlmeConvEnergy N g b (a * x.1 + c * y.1)
        (a * x.2.1 + c * y.2.1) (a • x.2.2 + c • y.2.2) ≤
      a * swlmeConvEnergy N g b x.1 x.2.1 x.2.2 + c * swlmeConvEnergy N g b y.1 y.2.1 y.2.2
    change 0 < x.1 at hx
    change 0 < y.1 at hy
    simp only [swlmeConvEnergy_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hq := quad_div_two_mul_convex hx hy x.2.1 y.2.1 ha hc hac
    have hsum :
        (1 / (2 * (a * x.1 + c * y.1))) *
            ∑ i ∈ Finset.Icc 1 N, (a * x.2.2 i + c * y.2.2 i) ^ 2 / (2 * (i : ℝ) + 1) ≤
          a * ((1 / (2 * x.1)) * ∑ i ∈ Finset.Icc 1 N, x.2.2 i ^ 2 / (2 * (i : ℝ) + 1)) +
            c * ((1 / (2 * y.1)) * ∑ i ∈ Finset.Icc 1 N, y.2.2 i ^ 2 / (2 * (i : ℝ) + 1)) := by
      have hterm : ∀ i ∈ Finset.Icc 1 N,
          (1 / (2 * (i : ℝ) + 1)) * ((a * x.2.2 i + c * y.2.2 i) ^ 2 / (2 * (a * x.1 + c * y.1))) ≤
            (1 / (2 * (i : ℝ) + 1)) *
              (a * (x.2.2 i ^ 2 / (2 * x.1)) + c * (y.2.2 i ^ 2 / (2 * y.1))) := fun i _ ↦
        mul_le_mul_of_nonneg_left (quad_div_two_mul_convex hx hy (x.2.2 i) (y.2.2 i) ha hc hac)
          (by positivity)
      have hsum_le := Finset.sum_le_sum hterm
      have hl :
          (1 / (2 * (a * x.1 + c * y.1))) *
              ∑ i ∈ Finset.Icc 1 N, (a * x.2.2 i + c * y.2.2 i) ^ 2 / (2 * (i : ℝ) + 1) =
            ∑ i ∈ Finset.Icc 1 N,
              (1 / (2 * (i : ℝ) + 1)) *
                ((a * x.2.2 i + c * y.2.2 i) ^ 2 / (2 * (a * x.1 + c * y.1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hr :
          a * ((1 / (2 * x.1)) * ∑ i ∈ Finset.Icc 1 N, x.2.2 i ^ 2 / (2 * (i : ℝ) + 1)) +
              c * ((1 / (2 * y.1)) * ∑ i ∈ Finset.Icc 1 N, y.2.2 i ^ 2 / (2 * (i : ℝ) + 1)) =
            ∑ i ∈ Finset.Icc 1 N,
              (1 / (2 * (i : ℝ) + 1)) *
                (a * (x.2.2 i ^ 2 / (2 * x.1)) + c * (y.2.2 i ^ 2 / (2 * y.1))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hl, hr]
      exact hsum_le
    have hpot :
        g * (a * x.1 + c * y.1) ^ 2 / 2 ≤
          a * (g * x.1 ^ 2 / 2) + c * (g * y.1 ^ 2 / 2) := by
      have hsq : (a * x.1 + c * y.1) ^ 2 ≤ a * x.1 ^ 2 + c * y.1 ^ 2 := by
        have h1a : 1 - a = c := by linarith
        have h1c : 1 - c = a := by linarith
        have hid :
            a * x.1 ^ 2 + c * y.1 ^ 2 - (a * x.1 + c * y.1) ^ 2 =
              a * c * (x.1 - y.1) ^ 2 := by
          calc
            a * x.1 ^ 2 + c * y.1 ^ 2 - (a * x.1 + c * y.1) ^ 2
              = a * (1 - a) * x.1 ^ 2 + c * (1 - c) * y.1 ^ 2 - 2 * a * c * x.1 * y.1 := by ring
            _ = a * c * (x.1 - y.1) ^ 2 := by rw [h1a, h1c]; ring
        have hnn : 0 ≤ a * c * (x.1 - y.1) ^ 2 := by positivity
        linarith
      nlinarith
    have hbed :
        g * (a * x.1 + c * y.1) * b = a * (g * x.1 * b) + c * (g * y.1 * b) := by ring
    linarith

end Convexity

/-! ### Non-Vacuous Classical SWLME Solution Witnesses -/

section Witnesses

/-- Time-dependent accelerating downslope shear flow on linear bed topography `b(x) = x` is a
classical `1`-moment SWLME solution with explicit quadratic-in-`t` energy and cubic-in-`t` flux. -/
theorem downslopeShearSWLME_isClassicalSolution :
    IsSWLMESolution 1 1 (fun x ↦ x) Set.univ Set.univ
        (fun _ ↦ 1) (fun q ↦ -q.1) (fun _ _ ↦ 1) ∧
      ∀ t x : ℝ,
        swlmeTotalEnergy 1 1 (fun x ↦ x) (fun _ ↦ 1) (fun q ↦ -q.1) (fun _ _ ↦ 1) (t, x) =
          t ^ 2 / 2 + 2 / 3 + x ∧
        swlmeEnergyFlux 1 1 (fun x ↦ x) (fun _ ↦ 1) (fun q ↦ -q.1) (fun _ _ ↦ 1) (t, x) =
          -t ^ 3 / 2 - 3 * t / 2 - t * x := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isSWLMERegular_iff]
    intro t _ x _
    refine ⟨diffTAt_const 1 (t, x), diffXAt_const 1 (t, x), ?_, ?_, differentiableAt_id, ?_⟩
    · rw [diffTAt_iff]
      exact differentiableAt_id.neg
    · rw [diffXAt_iff]
      exact differentiableAt_const (-t)
    · intro i _
      exact ⟨diffTAt_const 1 (t, x), diffXAt_const 1 (t, x)⟩
  · intro t _ x _
    refine ⟨?_, ?_, ?_⟩
    · rw [dt_const 1 (t, x), dx_apply]
      have hconst : (fun y : ℝ ↦ (1 : ℝ) * (-(t, y).1)) = fun _ ↦ -t := by
        ext y
        ring
      rw [hconst, deriv_const]
      ring
    · have hdt : dt (fun q : ℝ × ℝ ↦ (1 : ℝ) * (-q.1)) (t, x) = -1 := by
        rw [dt_apply]
        have hfn : (fun s : ℝ ↦ (1 : ℝ) * (-(s, x).1)) = fun s ↦ -s := by
          ext s
          ring
        rw [hfn, deriv.fun_neg, deriv_id'']
      have hdx :
          dx (fun q : ℝ × ℝ ↦
            (1 : ℝ) * (-q.1) ^ 2 +
              (1 : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) ^ 2 / (2 * (j : ℝ) + 1) +
              (1 : ℝ) * (1 : ℝ) ^ 2 / 2) (t, x) = 0 := by
        rw [dx_apply]
        have hconst :
            (fun y : ℝ ↦
              (1 : ℝ) * (-(t, y).1) ^ 2 +
                (1 : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) ^ 2 / (2 * (j : ℝ) + 1) +
                (1 : ℝ) * (1 : ℝ) ^ 2 / 2) =
              fun _ ↦
                (-t) ^ 2 + ∑ j ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) ^ 2 / (2 * (j : ℝ) + 1) +
                  1 / 2 := by
          ext y
          ring
        rw [hconst, deriv_const]
      rw [hdt, hdx, deriv_id'']
      ring
    · intro i _
      have hdt : dt (fun q : ℝ × ℝ ↦ (1 : ℝ) * (1 : ℝ)) (t, x) = 0 := dt_const _ (t, x)
      have hdx1 : dx (fun q : ℝ × ℝ ↦ 2 * (1 : ℝ) * (-q.1) * (1 : ℝ)) (t, x) = 0 := by
        rw [dx_apply]
        have hconst : (fun y : ℝ ↦ 2 * (1 : ℝ) * (-(t, y).1) * (1 : ℝ)) = fun _ ↦ -2 * t := by
          ext y
          ring
        rw [hconst, deriv_const]
      have hdx2 : dx (fun q : ℝ × ℝ ↦ (1 : ℝ) * (1 : ℝ)) (t, x) = 0 := dx_const _ (t, x)
      rw [hdt, hdx1, hdx2]
      ring
  · intro t x
    rw [swlmeTotalEnergy_apply, swlmeEnergyFlux_apply]
    have hsum : ∑ i ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) ^ 2 / (2 * (i : ℝ) + 1) = 1 / 3 := by
      simp
      norm_num
    rw [hsum]
    constructor <;> ring

/-- Spatially varying steady-state flow with non-zero vertical shear moment `u_1` and curved
bottom topography `b` is a classical `1`-moment SWLME solution on `ℝ × ℝ`. -/
theorem steadySinSWLME_isClassicalSolution :
    let h : ℝ × ℝ → ℝ := fun q ↦ 2 + Real.sin q.2
    let u_m : ℝ × ℝ → ℝ := fun q ↦ 1 / (2 + Real.sin q.2)
    let u : ℕ → ℝ × ℝ → ℝ := fun _ q ↦ 2 + Real.sin q.2
    let b : ℝ → ℝ :=
      fun x ↦ -1 / (2 * (2 + Real.sin x) ^ 2) - (2 + Real.sin x) ^ 2 / 2 - (2 + Real.sin x)
    IsSWLMESolution 1 1 b Set.univ Set.univ h u_m u ∧
      ∀ t x : ℝ, 1 ≤ h (t, x) ∧ 0 < u_m (t, x) ∧ 1 ≤ u 1 (t, x) := by
  intro h u_m u b
  let φ : ℝ → ℝ := fun y ↦ 2 + Real.sin y
  have hφ_ge : ∀ y : ℝ, 1 ≤ φ y := fun y ↦ by
    have hs := Real.neg_one_le_sin y
    dsimp only [φ]
    linarith
  have hφ_ne : ∀ y : ℝ, φ y ≠ 0 := fun y ↦ by
    have := hφ_ge y
    linarith
  have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (Real.cos y) y := fun y ↦
    (Real.hasDerivAt_sin y).const_add 2
  have hb_deriv_at : ∀ x : ℝ,
      HasDerivAt b (Real.cos x / φ x ^ 3 - φ x * Real.cos x - Real.cos x) x := by
    intro x
    have hφx := hφ_deriv x
    have hne := hφ_ne x
    have hp2 : HasDerivAt (fun y ↦ 2 * φ y ^ 2) (4 * φ x * Real.cos x) x := by
      convert (hφx.pow 2).const_mul 2 using 1
      ring
    have hd1 : HasDerivAt (fun y ↦ (-1 : ℝ) / (2 * φ y ^ 2)) (Real.cos x / φ x ^ 3) x := by
      convert (hasDerivAt_const x (-1 : ℝ)).div hp2 (by positivity) using 1
      field_simp
      ring
    have hd2 : HasDerivAt (fun y ↦ φ y ^ 2 / 2) (φ x * Real.cos x) x := by
      convert (hφx.pow 2).div_const 2 using 1
      ring
    exact (hd1.sub hd2).sub hφx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isSWLMERegular_iff]
    intro t _ x _
    have hφx : DifferentiableAt ℝ φ x := (hφ_deriv x).differentiableAt
    have hht : DiffTAt h (t, x) := diffTAt_const (2 + Real.sin x) (t, x)
    have humt : DiffTAt u_m (t, x) := diffTAt_const (1 / (2 + Real.sin x)) (t, x)
    have humx : DiffXAt u_m (t, x) := by
      rw [diffXAt_iff]
      convert hφx.inv (hφ_ne x) using 1
      ext y
      simp [u_m, φ]
    refine ⟨hht, hφx, humt, humx, (hb_deriv_at x).differentiableAt, ?_⟩
    intro i _
    exact ⟨diffTAt_const (2 + Real.sin x) (t, x), hφx⟩
  · intro t _ x _
    have hφx := hφ_deriv x
    have hne := hφ_ne x
    refine ⟨?_, ?_, ?_⟩
    · have hdt : dt h (t, x) = 0 := dt_const (2 + Real.sin x) (t, x)
      rw [hdt, dx_apply]
      have hconst : (fun y : ℝ ↦ h (t, y) * u_m (t, y)) = fun _ ↦ 1 := by
        ext y
        have hy := hφ_ne y
        change φ y * (1 / φ y) = 1
        field_simp
      rw [hconst, deriv_const, add_zero]
    · have hdt : dt (fun q ↦ h q * u_m q) (t, x) = 0 :=
        dt_const ((2 + Real.sin x) * (1 / (2 + Real.sin x))) (t, x)
      have hdx_flux :
          dx (fun q ↦ h q * u_m q ^ 2 + h q * ∑ j ∈ Finset.Icc 1 1, u j q ^ 2 / (2 * (j : ℝ) + 1) +
            1 * h q ^ 2 / 2) (t, x) =
            -Real.cos x / φ x ^ 2 + φ x ^ 2 * Real.cos x + φ x * Real.cos x := by
        rw [dx_apply]
        have hfn :
            (fun y : ℝ ↦
              h (t, y) * u_m (t, y) ^ 2 +
                h (t, y) * ∑ j ∈ Finset.Icc 1 1, u j (t, y) ^ 2 / (2 * (j : ℝ) + 1) +
                1 * h (t, y) ^ 2 / 2) =
              fun y ↦ (φ y)⁻¹ + φ y ^ 3 / 3 + φ y ^ 2 / 2 := by
          ext y
          have hy := hφ_ne y
          have hsum1 : ∑ j ∈ Finset.Icc 1 1, u j (t, y) ^ 2 / (2 * (j : ℝ) + 1) = φ y ^ 2 / 3 := by
            simp only [Finset.Icc_self, Finset.sum_singleton, u, φ]
            norm_num
          change φ y * (1 / φ y) ^ 2 +
            φ y * ∑ j ∈ Finset.Icc 1 1, u j (t, y) ^ 2 / (2 * (j : ℝ) + 1) +
            1 * φ y ^ 2 / 2 = (φ y)⁻¹ + φ y ^ 3 / 3 + φ y ^ 2 / 2
          rw [hsum1]
          field_simp
        rw [hfn]
        have hd1 : HasDerivAt (fun y ↦ (φ y)⁻¹) (-Real.cos x / φ x ^ 2) x := hφx.inv hne
        have hd2 : HasDerivAt (fun y ↦ φ y ^ 3 / 3) (φ x ^ 2 * Real.cos x) x := by
          convert (hφx.pow 3).div_const 3 using 1
          ring
        have hd3 : HasDerivAt (fun y ↦ φ y ^ 2 / 2) (φ x * Real.cos x) x := by
          convert (hφx.pow 2).div_const 2 using 1
          ring
        exact ((hd1.add hd2).add hd3).deriv
      rw [hdt, hdx_flux, (hb_deriv_at x).deriv]
      change 0 + (-Real.cos x / φ x ^ 2 + φ x ^ 2 * Real.cos x + φ x * Real.cos x) =
        -1 * φ x * (Real.cos x / φ x ^ 3 - φ x * Real.cos x - Real.cos x)
      field_simp
      ring
    · intro i hi
      have hi1 : i = 1 := by
        rw [Finset.mem_Icc] at hi
        omega
      subst hi1
      have hdt : dt (fun q ↦ h q * u 1 q) (t, x) = 0 :=
        dt_const ((2 + Real.sin x) * (2 + Real.sin x)) (t, x)
      have hdx1 : dx (fun q ↦ 2 * h q * u_m q * u 1 q) (t, x) = 2 * Real.cos x := by
        rw [dx_apply]
        have hfn : (fun y : ℝ ↦ 2 * h (t, y) * u_m (t, y) * u 1 (t, y)) = fun y ↦ 2 * φ y := by
          ext y
          have hy := hφ_ne y
          change 2 * φ y * (1 / φ y) * φ y = 2 * φ y
          field_simp
        rw [hfn]
        exact (hφx.const_mul 2).deriv
      have hdx2 : dx (fun q ↦ h q * u 1 q) (t, x) = 2 * φ x * Real.cos x := by
        rw [dx_apply]
        have hfn : (fun y : ℝ ↦ h (t, y) * u 1 (t, y)) = fun y ↦ φ y ^ 2 := by
          ext y
          change φ y * φ y = φ y ^ 2
          ring
        rw [hfn]
        convert (hφx.pow 2).deriv using 1
        ring
      rw [hdt, hdx1, hdx2]
      change 0 + 2 * Real.cos x = (1 / φ x) * (2 * φ x * Real.cos x)
      field_simp
      ring
  · intro t x
    have hx1 := hφ_ge x
    refine ⟨hx1, ?_, hx1⟩
    change 0 < 1 / φ x
    positivity

end Witnesses

end Papers.arxiv_2602_02247

end

end
