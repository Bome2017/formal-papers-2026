module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, "Mixed Minkowski-Covering
   Inequalities for Convex Bodies and Lattices", arXiv:2606.06291,
   https://arxiv.org/abs/2606.06291. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Rogers–Shephard Section–Projection Inequality

Complete proof of the Rogers–Shephard section–projection inequality (Rogers and Shephard,
*Convex bodies associated with a given convex body*, J. London Math. Soc. **33** (1958),
Theorem 1), as used in Section 3 of `arXiv:2606.06291`:

$$\mathrm{vol}_n(K) \ge \frac{r!(n-r)!}{n!} \mathrm{vol}_r(K \cap L)
  \mathrm{vol}_{n-r}(\pi_L(K)).$$

## Main declarations

- `Papers.«arxiv-2606.06291».integral_one_sub_rpow_inv_pow_general`: evaluation of the Beta
  layer-cake integral $\int_0^1 (1 - u^{1/r})^m \, du = \binom{r + m}{r}^{-1}$ for $r \ge 1$.
- `Papers.«arxiv-2606.06291».setIntegral_one_sub_gauge_pow_general`: evaluation of the radial
  gauge integral $\int_\Omega (1 - g_\Omega(y))^r \, dy = \mathrm{vol}_m(\Omega) /
  \binom{r + m}{r}$ for $r \ge 1$.
- `Papers.«arxiv-2606.06291».rogers_shephard_section_projection`: the Rogers–Shephard
  section–projection inequality for a convex body `K` with `0 ∈ interior K` and a subspace `V ≤ E`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.06291`), Section 3
(Rogers–Shephard section–projection inequality).
-/

public section

open Filter MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2606_06291

section BetaLayerCake

/-- Beta integral `∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b = (a ! * b !) / (a + b + 1)!`. -/
lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    rw [integral_pow, show ((a + 1).factorial : ℝ) = (a + 1 : ℝ) * (a.factorial : ℝ) by
      rw [Nat.factorial_succ]; push_cast; ring]
    have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    simp only [one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
    field_simp [ha, ha1]
  | succ b ih =>
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (b + 1))
        (-((b + 1 : ℝ) * (1 - t) ^ b)) t := fun t _ ↦
      (show ((b + 1 : ℕ) : ℝ) * (1 - t) ^ (b + 1 - 1) * (-1) = -((b + 1 : ℝ) * (1 - t) ^ b) by
        simp only [Nat.add_sub_cancel]; push_cast; ring) ▸
        ((hasDerivAt_id' t).const_sub (1 : ℝ)).pow (b + 1)
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (a + 1) / (a + 1 : ℝ)) (t ^ a) t := fun t _ ↦ by
      have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
      exact (show ((a + 1 : ℕ) : ℝ) * t ^ a / (a + 1 : ℝ) = t ^ a by
        push_cast; field_simp [ha1]) ▸ (hasDerivAt_pow (a + 1) t).div_const (a + 1 : ℝ)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [show (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (b + 1) * t ^ a from
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, hibp,
      show (1 - (1 : ℝ)) ^ (b + 1) * ((1 : ℝ) ^ (a + 1) / (a + 1 : ℝ)) -
        (1 - (0 : ℝ)) ^ (b + 1) * ((0 : ℝ) ^ (a + 1) / (a + 1 : ℝ)) = 0 by
        simp [zero_pow (Nat.succ_ne_zero a)], zero_sub,
      show -(∫ t in (0 : ℝ)..1, -((b + 1 : ℝ) * (1 - t) ^ b) * (t ^ (a + 1) / (a + 1 : ℝ))) =
          ((b + 1 : ℝ) / (a + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b by
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      ih (a + 1), show a + 1 + b + 1 = a + (b + 1) + 1 by omega,
      show ((a + 1).factorial : ℝ) = (a + 1 : ℝ) * (a.factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring,
      show ((b + 1).factorial : ℝ) = (b + 1 : ℝ) * (b.factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring]
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    have hden : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [ha1, hden]

/-- Generalized Beta layer-cake integral for `r ≠ 0`:
`∫ u in (0 : ℝ)..1, (1 - u ^ (r : ℝ)⁻¹) ^ m = ((Nat.choose (r + m) r : ℝ))⁻¹`. -/
theorem integral_one_sub_rpow_inv_pow_general {r : ℕ} (hr : r ≠ 0) (m : ℕ) :
    ∫ u in (0 : ℝ)..1, (1 - u ^ (r : ℝ)⁻¹) ^ m = ((Nat.choose (r + m) r : ℝ))⁻¹ := by
  have hpos : (0 : ℝ) < (r : ℝ)⁻¹ := by positivity
  have hg : Continuous (fun u : ℝ ↦ (1 - u ^ (r : ℝ)⁻¹) ^ m) :=
    (continuous_const.sub (continuous_id.rpow_const fun _ ↦ Or.inr hpos.le)).pow m
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun t _ ↦ by simpa using hasDerivAt_pow r t)
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ (r : ℝ) * t ^ (r - 1)) (Set.uIcc 0 1)) hg
  simp only [zero_pow hr, one_pow, Function.comp_apply] at hsub
  rw [← hsub, show ∫ t in (0 : ℝ)..1, (1 - (t ^ r) ^ (r : ℝ)⁻¹) ^ m * ((r : ℝ) * t ^ (r - 1)) =
      (r : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (r - 1) * (1 - t) ^ m by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [← Real.rpow_natCast t r, Real.rpow_rpow_inv ht.1 (Nat.cast_ne_zero.mpr hr)]
    ring, integral_pow_mul_one_sub_pow (r - 1) m, show r - 1 + m + 1 = r + m by omega]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r m)
  rw [Nat.add_sub_cancel_left] at hchoose
  have hchoose_real : ((Nat.choose (r + m) r : ℝ)) * (r.factorial : ℝ) * (m.factorial : ℝ) =
      ((r + m).factorial : ℝ) := by exact_mod_cast hchoose
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hrfact : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hr).symm
  have hden : ((r + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_ne : (Nat.choose (r + m) r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hrfact] at hchoose_real
  field_simp [hr_ne, hden, hch_ne]
  linear_combination hchoose_real

private lemma mem_smul_iff_gauge_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set F} (hΩ_conv : Convex ℝ Ω) (hΩ_cpt : IsCompact Ω)
    (hΩ_int : (0 : F) ∈ interior Ω) {t : ℝ} (ht : 0 ≤ t) (y : F) :
    y ∈ t • Ω ↔ gauge Ω y ≤ t := by
  have hΩ_nhds : Ω ∈ 𝓝 (0 : F) := mem_interior_iff_mem_nhds.mp hΩ_int
  have hmem1 : ∀ z : F, z ∈ Ω ↔ gauge Ω z ≤ 1 := fun z ↦ by
    simpa [hΩ_cpt.isClosed.closure_eq] using
      (gauge_le_one_iff_mem_closure hΩ_conv hΩ_nhds (x := z)).symm
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hΩ_ne : Ω.Nonempty := ⟨0, interior_subset hΩ_int⟩
    have hΩ_abs : Absorbent ℝ Ω := absorbent_nhds_zero hΩ_nhds
    have hΩ_bdd : Bornology.IsVonNBounded ℝ Ω :=
      (NormedSpace.isVonNBounded_iff ℝ).mpr hΩ_cpt.isBounded
    rw [zero_smul_set hΩ_ne]
    change y ∈ ({0} : Set F) ↔ gauge Ω y ≤ 0
    rw [mem_singleton_iff]
    exact ⟨fun hy ↦ by simp [hy],
      fun h ↦ (gauge_eq_zero hΩ_abs hΩ_bdd).mp (le_antisymm h (gauge_nonneg y))⟩
  · rw [mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne', hmem1,
      gauge_smul_of_nonneg (inv_nonneg.mpr ht_pos.le), smul_eq_mul, inv_mul_le_one₀ ht_pos]

/-- **Radial gauge integral of exponent `r ≥ 1`**: for any compact convex set `Ω` with
`0 ∈ interior Ω` in an `m`-dimensional real normed space,
$$\int_\Omega (1 - \mathrm{gauge}_\Omega(y))^r \, dy
  = \frac{\mathrm{vol}_m(\Omega)}{\binom{r + m}{r}}.$$ -/
theorem setIntegral_one_sub_gauge_pow_general {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [(volume : Measure F).IsAddHaarMeasure] {Ω : Set F} (hΩ_conv : Convex ℝ Ω)
    (hΩ_cpt : IsCompact Ω) (hΩ_int : (0 : F) ∈ interior Ω) {r : ℕ} (hr : r ≠ 0) :
    ∫ y in Ω, (1 - gauge Ω y) ^ r =
      volume.real Ω / (Nat.choose (r + Module.finrank ℝ F) r : ℝ) := by
  set m : ℕ := Module.finrank ℝ F
  have hΩ_nhds : Ω ∈ 𝓝 (0 : F) := mem_interior_iff_mem_nhds.mp hΩ_int
  let f : F → ℝ := fun y ↦ (1 - gauge Ω y) ^ r
  have hf_cont : Continuous f := (continuous_const.sub (continuous_gauge hΩ_conv hΩ_nhds)).pow r
  have hf_int : Integrable f (volume.restrict Ω) := hf_cont.continuousOn.integrableOn_compact hΩ_cpt
  have hf_nn : 0 ≤ᵐ[volume.restrict Ω] f :=
    ae_restrict_of_forall_mem hΩ_cpt.isClosed.measurableSet fun y hy ↦
      pow_nonneg (sub_nonneg.mpr (gauge_le_one_of_mem hy)) r
  have hf_bdd : f ≤ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) :=
    ae_restrict_of_forall_mem hΩ_cpt.isClosed.measurableSet fun y hy ↦
      pow_le_one₀ (sub_nonneg.mpr (gauge_le_one_of_mem hy)) (sub_le_self 1 (gauge_nonneg y))
  rw [hf_int.integral_eq_integral_Ioc_meas_le hf_nn hf_bdd]
  have hslice : ∀ t ∈ Ioc (0 : ℝ) 1,
      (volume.restrict Ω).real {y : F | t ≤ f y} = (1 - t ^ (r : ℝ)⁻¹) ^ m * volume.real Ω := by
    intro t ht
    set s : ℝ := 1 - t ^ (r : ℝ)⁻¹
    have hs_nn : 0 ≤ s := sub_nonneg.mpr (Real.rpow_le_one ht.1.le ht.2 (by positivity))
    have hset : {y : F | t ≤ f y} ∩ Ω = s • Ω := by
      ext y
      rw [mem_inter_iff, mem_ofPred_eq, mem_smul_iff_gauge_le hΩ_conv hΩ_cpt hΩ_int hs_nn]
      constructor
      · rintro ⟨htf, hyΩ⟩
        have h1g : 0 ≤ 1 - gauge Ω y := sub_nonneg.mpr (gauge_le_one_of_mem hyΩ)
        have hpow := Real.rpow_le_rpow ht.1.le htf (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
        rw [Real.pow_rpow_inv_natCast h1g hr] at hpow
        linarith
      · intro hgy
        have hgy1 : gauge Ω y ≤ 1 := hgy.trans (sub_le_self 1 (Real.rpow_nonneg ht.1.le _))
        have hyΩ : y ∈ Ω := by
          simpa [hΩ_cpt.isClosed.closure_eq] using
            (gauge_le_one_iff_mem_closure hΩ_conv hΩ_nhds).mp hgy1
        refine ⟨?_, hyΩ⟩
        have hpow := pow_le_pow_left₀ (Real.rpow_nonneg ht.1.le _) (by linarith :
          t ^ (r : ℝ)⁻¹ ≤ 1 - gauge Ω y) r
        rwa [Real.rpow_inv_natCast_pow ht.1.le hr] at hpow
    have hmeas : MeasurableSet {y : F | t ≤ f y} :=
      (isClosed_le continuous_const hf_cont).measurableSet
    rw [measureReal_def, Measure.restrict_apply hmeas, hset,
      Measure.addHaar_smul_of_nonneg volume hs_nn Ω, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs_nn m), ← measureReal_def]
  rw [setIntegral_congr_fun measurableSet_Ioc hslice, integral_mul_const,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_one_sub_rpow_inv_pow_general hr m,
    inv_mul_eq_div]

end BetaLayerCake

section RogersShephard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Rogers–Shephard section–projection inequality** (Rogers and Shephard 1958, Theorem 1):
for a convex body `K` with `0 ∈ interior K` in an `n`-dimensional real inner product space `E` and
any subspace `V ≤ E` of dimension `r`,
$$\mathrm{vol}_n(K) \ge \frac{r!(n-r)!}{n!}
  \mathrm{vol}_r(K \cap V)\,\mathrm{vol}_{n-r}(\pi_{Vᗮ}(K)).$$ -/
theorem rogers_shephard_section_projection {K : ConvexBody E}
    (h0K : (0 : E) ∈ interior (K : Set E)) (V : Submodule ℝ E) :
    (((Module.finrank ℝ V).factorial : ℝ) * ((Module.finrank ℝ Vᗮ).factorial : ℝ) /
        ((Module.finrank ℝ E).factorial : ℝ)) *
      (volume.real (V.subtype ⁻¹' (K : Set E)) *
        volume.real (Vᗮ.orthogonalProjectionOnto '' (K : Set E))) ≤
      volume.real (K : Set E) := by
  let Kproj : ConvexBody Vᗮ := {
    carrier := Vᗮ.orthogonalProjectionOnto '' (K : Set E)
    convex' := K.convex.linear_image Vᗮ.orthogonalProjectionOnto.toLinearMap
    isCompact' := K.isCompact.image Vᗮ.orthogonalProjectionOnto.continuous
    nonempty' := K.nonempty.image _
  }
  set Ω : Set Vᗮ := (Kproj : Set Vᗮ)
  set S : Set V := V.subtype ⁻¹' (K : Set E)
  set r : ℕ := Module.finrank ℝ V
  set m : ℕ := Module.finrank ℝ Vᗮ
  have hdim_sum : r + m = Module.finrank ℝ E := Submodule.finrank_add_finrank_orthogonal V
  rcases eq_or_ne r 0 with hr0 | hr
  · have hV_bot : V = ⊥ := Submodule.finrank_eq_zero.1 hr0
    have hS_univ : S = Set.univ := by
      ext x
      simp only [S, mem_preimage, Submodule.coe_subtype, mem_univ, iff_true]
      have hx0 : (x : E) = 0 := (Submodule.mem_bot ℝ).1 (hV_bot ▸ x.2)
      rw [hx0]
      exact interior_subset h0K
    have hS_vol : volume.real S = 1 := by
      have hpar : parallelepiped (stdOrthonormalBasis ℝ V) = Set.univ := by
        ext x
        simp only [mem_parallelepiped_iff, mem_univ, iff_true]
        refine ⟨0, Set.left_mem_Icc.2 zero_le_one, ?_⟩
        ext
        have hx0 : (x : E) = 0 := (Submodule.mem_bot ℝ).1 (hV_bot ▸ x.2)
        simp [hx0]
      have huniv : volume (Set.univ : Set V) = 1 := by
        rw [← hpar, (stdOrthonormalBasis ℝ V).volume_parallelepiped]
      rw [hS_univ, measureReal_def, huniv, ENNReal.toReal_one]
    have hΩ_sub : Ω ⊆ Vᗮ.subtype ⁻¹' (K : Set E) := by
      rintro y ⟨x, hxK, rfl⟩
      have hx_orth : x - (Vᗮ.orthogonalProjectionOnto x : E) ∈ Vᗮᗮ :=
        Submodule.sub_starProjection_mem_orthogonal x
      rw [Submodule.orthogonal_orthogonal] at hx_orth
      have hx0 : x - (Vᗮ.orthogonalProjectionOnto x : E) = 0 :=
        (Submodule.mem_bot ℝ).1 (hV_bot ▸ hx_orth)
      rw [sub_eq_zero] at hx0
      change (Vᗮ.orthogonalProjectionOnto x : E) ∈ K
      rwa [← hx0]
    have hΩ_vol : volume.real Ω ≤ volume.real (K : Set E) := by
      have hVort_top : Vᗮ = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      let e : Vᗮ ≃ₗᵢ[ℝ] E := {
        toFun := Subtype.val
        invFun := fun z ↦ ⟨z, hVort_top.symm ▸ Submodule.mem_top⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun _ ↦ rfl
      }
      have hpre : Vᗮ.subtype ⁻¹' (K : Set E) = e ⁻¹' (K : Set E) := by ext y; rfl
      have h2 : volume.real (Vᗮ.subtype ⁻¹' (K : Set E)) = volume.real (K : Set E) := by
        rw [hpre, measureReal_def,
          e.measurePreserving.measure_preimage K.isClosed.nullMeasurableSet, ← measureReal_def]
      have hfin : volume (Vᗮ.subtype ⁻¹' (K : Set E)) ≠ ⊤ := by
        rw [hpre, e.measurePreserving.measure_preimage K.isClosed.nullMeasurableSet]
        exact K.isCompact.measure_lt_top.ne
      exact (ENNReal.toReal_mono hfin (measure_mono hΩ_sub)).trans_eq h2
    have hm_eq : m = Module.finrank ℝ E := by omega
    have hcoeff1 : ((r.factorial : ℝ) * (m.factorial : ℝ) /
        ((Module.finrank ℝ E).factorial : ℝ)) = 1 := by
      rw [hr0, hm_eq, Nat.factorial_zero, Nat.cast_one, one_mul,
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    calc (((Module.finrank ℝ V).factorial : ℝ) * ((Module.finrank ℝ Vᗮ).factorial : ℝ) /
            ((Module.finrank ℝ E).factorial : ℝ)) *
          (volume.real S * volume.real Ω)
        = 1 * (1 * volume.real Ω) := by dsimp only [r, m] at hcoeff1; rw [hcoeff1, hS_vol]
      _ = volume.real Ω := by ring
      _ ≤ volume.real (K : Set E) := hΩ_vol
  have hΩ_int : (0 : Vᗮ) ∈ interior Ω := by
    have hsurj : Function.Surjective Vᗮ.orthogonalProjectionOnto := fun y ↦ ⟨(y : E), by simp⟩
    exact mem_interior.2 ⟨Vᗮ.orthogonalProjectionOnto '' interior (K : Set E),
      Set.image_mono interior_subset,
      Vᗮ.orthogonalProjectionOnto.isOpenMap hsurj _ isOpen_interior, ⟨0, h0K, map_zero _⟩⟩
  have hS_cpt : IsCompact S := by
    obtain ⟨R, hR⟩ := K.isBounded.subset_closedBall (0 : E)
    refine Metric.isCompact_of_isClosed_isBounded (K.isClosed.preimage continuous_subtype_val)
      ((Metric.isBounded_closedBall (x := (0 : V)) (r := R)).subset fun x hx ↦ ?_)
    simpa [Metric.mem_closedBall, Subtype.dist_eq] using hR hx
  have hS_lt_top : volume S ≠ ⊤ := hS_cpt.measure_lt_top.ne
  let fiber : Vᗮ → Set V := fun y ↦ {x : V | (y : E) + (x : E) ∈ K}
  have hfiber_bound : ∀ y ∈ Ω,
      ENNReal.ofReal ((1 - gauge Ω y) ^ r) * volume S ≤ volume (fiber y) := by
    intro y hyΩ
    by_cases hy0 : y = 0
    · subst hy0
      have hfib0 : fiber 0 = S := by ext x; simp [fiber, S]
      simp [hfib0]
    · set g : ℝ := gauge Ω y
      have hg_pos : 0 < g := (ConvexBody.gauge_pos_iff (K := Kproj) hΩ_int).2 hy0
      have hg_le1 : g ≤ 1 := gauge_le_one_of_mem hyΩ
      have h1g_nn : 0 ≤ 1 - g := sub_nonneg.2 hg_le1
      have hz_mem : g⁻¹ • y ∈ Ω := by
        have h1 : g⁻¹ • y ∈ (1 : ℝ) • Ω :=
          (mem_smul_iff_gauge_le Kproj.convex Kproj.isCompact hΩ_int zero_le_one
            (g⁻¹ • y)).2 (by
            rw [gauge_smul_of_nonneg (inv_nonneg.2 hg_pos.le), smul_eq_mul,
              inv_mul_cancel₀ hg_pos.ne'])
        simpa using h1
      obtain ⟨xz, hxzK, hxz_proj⟩ := hz_mem
      let vz : V := V.orthogonalProjectionOnto xz
      have hxz_decomp : ((g⁻¹ • y : Vᗮ) : E) + (vz : E) = xz := by
        rw [← hxz_proj]
        simp [vz, add_comm]
      have hsub : (g • vz : V) +ᵥ ((1 - g) • S) ⊆ fiber y := by
        intro w hw
        rw [mem_vadd_set] at hw
        rcases hw with ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
        rw [mem_ofPred_eq, vadd_eq_add, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
        have hconv := K.convex hxS hxzK h1g_nn hg_pos.le (sub_add_cancel 1 g)
        have heq : (1 - g) • (x : E) + g • xz = (y : E) + (g • (vz : E) + (1 - g) • (x : E)) := by
          rw [← hxz_decomp, smul_add, Submodule.coe_smul, smul_smul,
            mul_inv_cancel₀ hg_pos.ne', one_smul]
          abel
        rwa [← heq]
      calc ENNReal.ofReal ((1 - g) ^ r) * volume S
          = volume ((1 - g) • S) := by
              rw [Measure.addHaar_smul_of_nonneg volume h1g_nn S]
        _ = volume ((g • vz : V) +ᵥ ((1 - g) • S)) := by
              rw [MeasureTheory.measure_vadd]
        _ ≤ volume (fiber y) := measure_mono hsub
  have hK_meas : MeasurableSet (K : Set E) := K.isClosed.measurableSet
  have hvolK : volume (K : Set E) = ∫⁻ y : Vᗮ, volume (fiber y) := by
    have h1 : volume (K : Set E) = ∫⁻ x, (K : Set E).indicator (fun _ ↦ 1) x :=
      (lintegral_indicator_one hK_meas).symm
    rw [h1, V.lintegral_eq_lintegral_lintegral_add (aemeasurable_const.indicator hK_meas)]
    refine lintegral_congr fun y ↦ ?_
    have hfib_meas : MeasurableSet (fiber y) :=
      hK_meas.preimage (continuous_const.add continuous_subtype_val).measurable
    rw [← lintegral_indicator_one hfib_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases h : (y : E) + (x : E) ∈ K <;> simp [fiber, h]
  have hΩ_nhds : Ω ∈ 𝓝 (0 : Vᗮ) := mem_interior_iff_mem_nhds.mp hΩ_int
  let f : Vᗮ → ℝ := fun y ↦ (1 - gauge Ω y) ^ r
  have hf_cont : Continuous f :=
    (continuous_const.sub (continuous_gauge Kproj.convex hΩ_nhds)).pow r
  have hf_int : IntegrableOn f Ω volume := hf_cont.continuousOn.integrableOn_compact Kproj.isCompact
  have hf_nn : 0 ≤ᵐ[volume.restrict Ω] f :=
    ae_restrict_of_forall_mem Kproj.isClosed.measurableSet fun y hy ↦
      pow_nonneg (sub_nonneg.mpr (gauge_le_one_of_mem hy)) r
  have hlint_eq : ENNReal.ofReal (∫ y in Ω, f y) = ∫⁻ y in Ω, ENNReal.ofReal (f y) :=
    ofReal_integral_eq_lintegral_ofReal hf_int hf_nn
  have h_enn : ENNReal.ofReal (volume.real S * ∫ y in Ω, f y) ≤ volume (K : Set E) := by
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hS_lt_top,
      hlint_eq, ← lintegral_const_mul' _ _ hS_lt_top, hvolK]
    calc ∫⁻ y in Ω, volume S * ENNReal.ofReal (f y)
        ≤ ∫⁻ y in Ω, volume (fiber y) :=
          setLIntegral_mono' Kproj.isClosed.measurableSet fun y hy ↦ by
            rw [mul_comm]; exact hfiber_bound y hy
      _ ≤ ∫⁻ y : Vᗮ, volume (fiber y) := setLIntegral_le_lintegral _ _
  have hnonneg : 0 ≤ volume.real S * ∫ y in Ω, f y :=
    mul_nonneg ENNReal.toReal_nonneg
      (setIntegral_nonneg Kproj.isClosed.measurableSet fun y hy ↦
        pow_nonneg (sub_nonneg.mpr (gauge_le_one_of_mem hy)) r)
  have hreal := ENNReal.toReal_mono K.isCompact.measure_lt_top.ne h_enn
  rw [← measureReal_def, ENNReal.toReal_ofReal hnonneg] at hreal
  dsimp only [f] at hreal
  rw [setIntegral_one_sub_gauge_pow_general Kproj.convex Kproj.isCompact hΩ_int hr] at hreal
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r m)
  rw [Nat.add_sub_cancel_left] at hchoose
  have hchoose_real : ((Nat.choose (r + m) r : ℝ)) * (r.factorial : ℝ) * (m.factorial : ℝ) =
      ((r + m).factorial : ℝ) := by exact_mod_cast hchoose
  have hch_ne : (Nat.choose (r + m) r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hfact_ne : ((Module.finrank ℝ E).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hdim_sum] at hchoose_real hch_ne
  have hcoeff : ((r.factorial : ℝ) * (m.factorial : ℝ) / ((Module.finrank ℝ E).factorial : ℝ)) =
      ((Nat.choose (r + m) r : ℝ))⁻¹ := by
    rw [hdim_sum]
    field_simp [hch_ne, hfact_ne]
    linear_combination hchoose_real
  calc (((Module.finrank ℝ V).factorial : ℝ) * ((Module.finrank ℝ Vᗮ).factorial : ℝ) /
          ((Module.finrank ℝ E).factorial : ℝ)) *
        (volume.real S * volume.real Ω)
      = volume.real S * (volume.real Ω / (Nat.choose (r + m) r : ℝ)) := by
          dsimp only [r, m] at hcoeff ⊢
          rw [hcoeff]; ring
    _ ≤ volume.real (K : Set E) := hreal

end RogersShephard

end Papers.arxiv_2606_06291

end
