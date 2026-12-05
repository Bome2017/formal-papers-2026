module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei ShuAng, "A Proof for Generalized
   Egalitarianism", arXiv:2610.40312 (v1), https://arxiv.org/abs/2610.40312v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40312.SmoothApproximation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classification of Positive Normalized Functionals Satisfying the Bilinear Identity

This module formalizes Subsection 4.1 of `arXiv:2610.40312v1`, classifying every positive linear
functional $T : V \to \mathbb{R}$ on the endpoint-vanishing smooth direction space $V$ that is
normalized at a reference gap $q \in V$ ($T(q) = 1$) and satisfies the bilinear compatibility
identity $T((hk)') = c\,T(h)\,T(k)$ for some scalar $c \in \mathbb{R}$. Exactly three pairs
$(c, T)$ satisfy these conditions: the normalized Lorenz-area functional $(0, A(\cdot)/A(q))$ and
the two normalized endpoint-slope functionals $(2q'(0), (\cdot)'(0)/q'(0))$ and
$(2q'(1), (\cdot)'(1)/q'(1))$.

## Main declarations

* `Papers.arxiv_2610_40312.prodDerivDir`: the canonical product-derivative direction
  $(hk)' \in V$ associated to $h, k \in V$.
* `Papers.arxiv_2610_40312.iteratedDerivIcc_two_mul`: second-order Leibniz formula
  $(fg)'' = f''g + 2f'g' + fg''$ on $[0, 1]$.
* `Papers.arxiv_2610_40312.IsNormalizedBilinearDirFunctional`: positivity, normalization
  $T(q) = 1$, and bilinear compatibility $T((hk)') = c\,T(h)\,T(k)$ for $T : V \to \mathbb{R}$.
* `Papers.arxiv_2610_40312.areaDirFunctional`,
  `Papers.arxiv_2610_40312.leftEndpointDirFunctional`, and
  `Papers.arxiv_2610_40312.rightEndpointDirFunctional`: the three candidate linear functionals
  $T_A(h) = A(h)/A(q)$, $T_{\mathrm{left}}(h) = h'(0)/q'(0)$, and
  $T_{\mathrm{right}}(h) = h'(1)/q'(1)$ on $V$.
* `Papers.arxiv_2610_40312.mulRefGapFunctional` and
  `Papers.arxiv_2610_40312.mulRefGapFunctional_mul`: the auxiliary algebra homomorphism
  $S(f) = T(qf)$ on $C^\infty([0, 1])$ when $c \ne 0$.
* `Papers.arxiv_2610_40312.pointRemainder` and
  `Papers.arxiv_2610_40312.mulRefGapFunctional_eq_extendIcc_evalPoint`: smooth integral
  factorization $f(x) - f(p) = (x - p)\,r_{f, p}(x)$ and point-evaluation identity $S(f) = f(p)$.
* `Papers.arxiv_2610_40312.isNormalizedBilinearDirFunctional_iff`,
  `Papers.arxiv_2610_40312.functional_classification`,
  `Papers.arxiv_2610_40312.existsUnique_candidate_of_isNormalizedBilinearDirFunctional`, and
  `Papers.arxiv_2610_40312.eq_areaDirFunctional_of_ne_endpoints`: complete classification,
  converse verification, and mutual exclusivity of the three candidate pairs.

## Source correspondence

* Subsection 4.1 (`\label{subsec:classification}`, lines 2873–3238 of `arXiv:2610.40312v1`),
  Lemma 3 (`\label{lem:functional-classification}`, lines 2887–2901) and its five-part proof:
  * Part (i) ($c = 0$, lines 2907–2950): `map_eq_zero_of_lorenzArea_eq_zero`,
    `eq_areaDirFunctional_of_coeff_zero`.
  * Part (ii) ($c \ne 0$ multiplicativity,
    lines 2952–2986): `mulRefGapFunctional`, `mulRefGapFunctional_mul`.
  * Part (iii) (point evaluation, lines 2988–3035):
    `pointRemainder`, `contDiffOn_and_iteratedDeriv_pointRemainder`, `sub_eq_mul_pointRemainder`,
    `mulRefGapFunctional_eq_extendIcc_evalPoint`.
  * Part (iv) (endpoint localization,
    lines 3037–3081): `evalPoint_deriv_constraint`, `evalPoint_eq_zero_or_one`,
    `eq_endpointDirFunctional_of_coeff_ne_zero`.
  * Part (v) (verification and exclusivity, lines 3083–3237):
    `isNormalizedBilinearDirFunctional_area`, `isNormalizedBilinearDirFunctional_leftEndpoint`,
    `isNormalizedBilinearDirFunctional_rightEndpoint`,
    `rightEndpoint_lt_area_and_area_lt_leftEndpoint_prodDerivDir_self`,
    `areaDirFunctional_ne_leftEndpointDirFunctional`,
    `areaDirFunctional_ne_rightEndpointDirFunctional`,
    `leftEndpointDirFunctional_ne_rightEndpointDirFunctional`,
    `isNormalizedBilinearDirFunctional_iff`, `functional_classification`,
    `existsUnique_candidate_of_isNormalizedBilinearDirFunctional`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open MeasureTheory Filter Set
open scoped unitInterval Topology ContDiff

/-! ### 1. Product-derivative directions, second-order Leibniz rule, and candidate functionals -/

/-- The smooth direction $(hk)' \in V$ associated to $h, k \in V$. -/
noncomputable def prodDerivDir (h k : SmoothDirection) : SmoothDirection :=
  ⟨smoothDeriv (h.1 * k.1), smoothDeriv_mul_mem_smoothDirection h.2 k.2⟩

@[simp]
theorem coe_prodDerivDir (h k : SmoothDirection) :
    (prodDerivDir h k : C(unitInterval, ℝ)) = smoothDeriv (h.1 * k.1) := rfl

theorem prodDerivDir_comm (h k : SmoothDirection) : prodDerivDir h k = prodDerivDir k h := by
  apply Subtype.ext; change smoothDeriv (h.1 * k.1) = smoothDeriv (k.1 * h.1); rw [mul_comm]

/-- First derivative of `smoothDeriv f` on $[0, 1]$ equals the second derivative of $f$. -/
theorem derivIcc_smoothDeriv {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivIcc (smoothDeriv f) x = iteratedDerivIcc 2 f x := by
  rw [derivIcc_def, iteratedDerivIcc_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact derivWithin_congr (fun y hy ↦ extendIcc_smoothDeriv_of_mem_smoothIcc hf hy)
    (extendIcc_smoothDeriv_of_mem_smoothIcc hf hx)

/-- Second-order Leibniz rule $(fg)'' = f''g + 2f'g' + fg''$ on $[0, 1]$. -/
theorem iteratedDerivIcc_two_mul {f g : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (f * g) x =
      iteratedDerivIcc 2 f x * extendIcc g x + 2 * derivIcc f x * derivIcc g x +
        extendIcc f x * iteratedDerivIcc 2 g x := by
  rw [iteratedDerivIcc_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  change derivWithin (derivIcc (f * g)) (Set.Icc 0 1) x = _
  rw [derivWithin_congr (fun y hy ↦ derivIcc_mul hf hg hy) (derivIcc_mul hf hg hx)]
  have h1 := (hasDerivWithinAt_derivIcc hf hx).mul (hasDerivWithinAt_extendIcc hg hx)
  have h2 := (hasDerivWithinAt_extendIcc hf hx).mul (hasDerivWithinAt_derivIcc hg hx)
  exact ((h1.add h2).congr_deriv (by ring)).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

/-- Left-endpoint derivative $(hk)''(0) = 2h'(0)k'(0)$ for $h, k \in V$. -/
theorem derivIcc_prodDerivDir_zero (h k : SmoothDirection) :
    derivIcc (prodDerivDir h k).1 0 = 2 * derivIcc h.1 0 * derivIcc k.1 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  rw [coe_prodDerivDir, derivIcc_smoothDeriv (mul_mem_smoothIcc h.2.1 k.2.1) h0,
    iteratedDerivIcc_two_mul h.2.1 k.2.1 h0, extendIcc_of_le_zero _ le_rfl,
    extendIcc_of_le_zero _ le_rfl, h.2.2.1, k.2.2.1]
  ring

/-- Right-endpoint derivative $(hk)''(1) = 2h'(1)k'(1)$ for $h, k \in V$. -/
theorem derivIcc_prodDerivDir_one (h k : SmoothDirection) :
    derivIcc (prodDerivDir h k).1 1 = 2 * derivIcc h.1 1 * derivIcc k.1 1 := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [coe_prodDerivDir, derivIcc_smoothDeriv (mul_mem_smoothIcc h.2.1 k.2.1) h1,
    iteratedDerivIcc_two_mul h.2.1 k.2.1 h1, extendIcc_of_one_le _ le_rfl,
    extendIcc_of_one_le _ le_rfl, h.2.2.2, k.2.2.2]
  ring

/-- Positivity, normalization at $q$, and bilinear compatibility $T((hk)') = c\,T(h)\,T(k)$ for a
linear functional $T : V \to \mathbb{R}$ and scalar $c \in \mathbb{R}$. -/
def IsNormalizedBilinearDirFunctional (q : C(unitInterval, ℝ))
    (T : SmoothDirection →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  (∀ h : SmoothDirection, (∀ x : unitInterval, 0 ≤ h.1 x) → 0 ≤ T h) ∧
    (∀ hq : q ∈ SmoothDirection, T ⟨q, hq⟩ = 1) ∧
    (∀ h k : SmoothDirection, ∀ hhk : smoothDeriv (h.1 * k.1) ∈ SmoothDirection,
      T ⟨smoothDeriv (h.1 * k.1), hhk⟩ = c * T h * T k)

theorem isNormalizedBilinearDirFunctional_def (q : C(unitInterval, ℝ))
    (T : SmoothDirection →ₗ[ℝ] ℝ) (c : ℝ) :
    IsNormalizedBilinearDirFunctional q T c ↔
      (∀ h : SmoothDirection, (∀ x : unitInterval, 0 ≤ h.1 x) → 0 ≤ T h) ∧
        (∀ hq : q ∈ SmoothDirection, T ⟨q, hq⟩ = 1) ∧
        (∀ h k : SmoothDirection, ∀ hhk : smoothDeriv (h.1 * k.1) ∈ SmoothDirection,
          T ⟨smoothDeriv (h.1 * k.1), hhk⟩ = c * T h * T k) := Iff.rfl

theorem IsNormalizedBilinearDirFunctional.map_nonneg
    {q : C(unitInterval, ℝ)} {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ}
    (hT : IsNormalizedBilinearDirFunctional q T c) (h : SmoothDirection)
    (hh : ∀ x : unitInterval, 0 ≤ h.1 x) : 0 ≤ T h := hT.1 h hh

theorem IsNormalizedBilinearDirFunctional.map_refGap
    {q : C(unitInterval, ℝ)} {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ}
    (hT : IsNormalizedBilinearDirFunctional q T c) (hq : q ∈ SmoothDirection) :
    T ⟨q, hq⟩ = 1 := hT.2.1 hq

theorem IsNormalizedBilinearDirFunctional.map_prodDeriv
    {q : C(unitInterval, ℝ)} {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ}
    (hT : IsNormalizedBilinearDirFunctional q T c) (h k : SmoothDirection)
    (hhk : smoothDeriv (h.1 * k.1) ∈ SmoothDirection) :
    T ⟨smoothDeriv (h.1 * k.1), hhk⟩ = c * T h * T k := hT.2.2 h k hhk

/-- Evaluation of a normalized bilinear direction functional on `prodDerivDir h k`. -/
theorem IsNormalizedBilinearDirFunctional.map_prodDerivDir
    {q : C(unitInterval, ℝ)} {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ}
    (hT : IsNormalizedBilinearDirFunctional q T c) (h k : SmoothDirection) :
    T (prodDerivDir h k) = c * T h * T k :=
  hT.map_prodDeriv h k (smoothDeriv_mul_mem_smoothDirection h.2 k.2)

/-- Constructor for `IsNormalizedBilinearDirFunctional` stated directly on `prodDerivDir`. -/
theorem IsNormalizedBilinearDirFunctional.of_prodDerivDir
    {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection) {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ}
    (hpos : ∀ h : SmoothDirection, (∀ x : unitInterval, 0 ≤ h.1 x) → 0 ≤ T h)
    (hnorm : T ⟨q, hq⟩ = 1)
    (hbilin : ∀ h k : SmoothDirection, T (prodDerivDir h k) = c * T h * T k) :
    IsNormalizedBilinearDirFunctional q T c :=
  ⟨hpos, fun _ ↦ hnorm, fun h k _ ↦ hbilin h k⟩

/-- Normalized area functional $T_A(h) := A(h) / A(q)$ on $V$. -/
noncomputable def areaDirFunctional (q : C(unitInterval, ℝ)) : SmoothDirection →ₗ[ℝ] ℝ where
  toFun h := lorenzArea h.1 / lorenzArea q
  map_add' h k := by change lorenzArea (h.1 + k.1) / _ = _; rw [lorenzArea_add, add_div]
  map_smul' a h := by
    change lorenzArea (a • h.1) / _ = _
    rw [lorenzArea_smul, smul_eq_mul, mul_div_assoc, RingHom.id_apply]

@[simp]
theorem areaDirFunctional_apply (q : C(unitInterval, ℝ)) (h : SmoothDirection) :
    areaDirFunctional q h = lorenzArea h.1 / lorenzArea q := rfl

/-- Normalized left-endpoint slope functional $T_{\mathrm{left}}(h) := h'(0) / q'(0)$ on $V$. -/
noncomputable def leftEndpointDirFunctional (q : C(unitInterval, ℝ)) :
    SmoothDirection →ₗ[ℝ] ℝ where
  toFun h := derivIcc h.1 0 / derivIcc q 0
  map_add' h k := by
    change derivIcc (h.1 + k.1) 0 / _ = _
    rw [derivIcc_add h.2.1 k.2.1 ⟨le_rfl, zero_le_one⟩, add_div]
  map_smul' a h := by
    change derivIcc (a • h.1) 0 / _ = _
    rw [derivIcc_smul a h.2.1 ⟨le_rfl, zero_le_one⟩, smul_eq_mul, mul_div_assoc, RingHom.id_apply]

@[simp]
theorem leftEndpointDirFunctional_apply (q : C(unitInterval, ℝ)) (h : SmoothDirection) :
    leftEndpointDirFunctional q h = derivIcc h.1 0 / derivIcc q 0 := rfl

/-- Normalized right-endpoint slope functional $T_{\mathrm{right}}(h) := h'(1) / q'(1)$ on $V$. -/
noncomputable def rightEndpointDirFunctional (q : C(unitInterval, ℝ)) :
    SmoothDirection →ₗ[ℝ] ℝ where
  toFun h := derivIcc h.1 1 / derivIcc q 1
  map_add' h k := by
    change derivIcc (h.1 + k.1) 1 / _ = _
    rw [derivIcc_add h.2.1 k.2.1 ⟨zero_le_one, le_rfl⟩, add_div]
  map_smul' a h := by
    change derivIcc (a • h.1) 1 / _ = _
    rw [derivIcc_smul a h.2.1 ⟨zero_le_one, le_rfl⟩, smul_eq_mul, mul_div_assoc, RingHom.id_apply]

@[simp]
theorem rightEndpointDirFunctional_apply (q : C(unitInterval, ℝ)) (h : SmoothDirection) :
    rightEndpointDirFunctional q h = derivIcc h.1 1 / derivIcc q 1 := rfl

/-! ### 2. Part (i): The zero-coefficient case ($c = 0$) -/

private theorem hasDerivAt_primitiveRaw (v : C(unitInterval, ℝ)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, extendIcc v s) (extendIcc v x) x :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_extendIcc v 0 x)
    ((continuous_extendIcc v).stronglyMeasurableAtFilter volume (𝓝 x))
    (continuous_extendIcc v).continuousAt

private theorem continuous_primitiveRaw (v : C(unitInterval, ℝ)) :
    Continuous (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, extendIcc v s) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_primitiveRaw v x).continuousAt

private noncomputable def dirPrimitive (v : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ofContinuousOn (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, extendIcc v s)
    (continuous_primitiveRaw v).continuousOn

private theorem derivWithin_primitiveRaw (v : C(unitInterval, ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivWithin (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, extendIcc v s) (Set.Icc 0 1) x =
      extendIcc v x :=
  (hasDerivAt_primitiveRaw v x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

private theorem dirPrimitive_mem_smoothIcc {v : C(unitInterval, ℝ)} (hv : v ∈ SmoothIcc) :
    dirPrimitive v ∈ SmoothIcc := by
  have hF_smooth : ContDiffOn ℝ ∞ (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, extendIcc v s) (Set.Icc 0 1) := by
    refine contDiffOn_infty.mpr fun n ↦ ?_
    rcases n with _ | n
    · exact contDiffOn_zero.mpr (continuous_primitiveRaw v).continuousOn
    · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin uniqueDiffOn_Icc_zero_one]
      refine ⟨fun x _ ↦ (hasDerivAt_primitiveRaw v x).differentiableAt.differentiableWithinAt,
        by simp, (hv.of_le (by simp)).congr fun x hx ↦ derivWithin_primitiveRaw v hx⟩
  exact hF_smooth.congr fun x hx ↦ extendIcc_ofContinuousOn_eq_on _ _ hx

private theorem derivIcc_dirPrimitive (v : C(unitInterval, ℝ)) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivIcc (dirPrimitive v) x = extendIcc v x := by
  rw [derivIcc_def, dirPrimitive, derivWithin_congr
    (fun y hy ↦ extendIcc_ofContinuousOn_eq_on _ (continuous_primitiveRaw v).continuousOn hy)
    (extendIcc_ofContinuousOn_eq_on _ (continuous_primitiveRaw v).continuousOn hx)]
  exact derivWithin_primitiveRaw v hx

private theorem smoothDeriv_dirPrimitive {v : C(unitInterval, ℝ)} (hv : v ∈ SmoothIcc) :
    smoothDeriv (dirPrimitive v) = v := by
  ext x
  rw [smoothDeriv_apply_of_mem_smoothIcc (dirPrimitive_mem_smoothIcc hv),
    derivIcc_dirPrimitive v x.2, extendIcc_coe]

private theorem dirPrimitive_mem_smoothDirection {v : C(unitInterval, ℝ)}
    (hv : v ∈ SmoothDirection) (harea : lorenzArea v = 0) :
    dirPrimitive v ∈ SmoothDirection :=
  ⟨dirPrimitive_mem_smoothIcc hv.1, intervalIntegral.integral_same, by
    change ∫ s in (0 : ℝ)..1, extendIcc v s = 0; rwa [← lorenzArea_def]⟩

/-- When $c = 0$, a normalized bilinear direction functional vanishes on every zero-area direction
$v \in V$. -/
theorem map_eq_zero_of_lorenzArea_eq_zero {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} (hT : IsNormalizedBilinearDirFunctional q T 0)
    (v : SmoothDirection) (harea : lorenzArea v.1 = 0) :
    T v = 0 := by
  have hH : dirPrimitive v.1 ∈ SmoothDirection := dirPrimitive_mem_smoothDirection v.2 harea
  have hH'0 : derivIcc (dirPrimitive v.1) 0 = 0 := by
    rw [derivIcc_dirPrimitive v.1 ⟨le_rfl, zero_le_one⟩, extendIcc_of_le_zero _ le_rfl, v.2.2.1]
  have hH'1 : derivIcc (dirPrimitive v.1) 1 = 0 := by
    rw [derivIcc_dirPrimitive v.1 ⟨zero_le_one, le_rfl⟩, extendIcc_of_one_le _ le_rfl, v.2.2.2]
  have hk_mem : divRefGap q (dirPrimitive v.1) ∈ SmoothDirection :=
    ⟨divRefGap_mem_smoothIcc q (dirPrimitive v.1),
      by rw [divRefGap_zero hq hH, hH'0, zero_div], by rw [divRefGap_one hq hH, hH'1, zero_div]⟩
  let qDir : SmoothDirection := ⟨q, hq.mem_smoothDirection⟩
  let kDir : SmoothDirection := ⟨divRefGap q (dirPrimitive v.1), hk_mem⟩
  have hv_eq : v = prodDerivDir qDir kDir := by
    apply Subtype.ext; rw [coe_prodDerivDir]
    change v.1 = smoothDeriv (q * divRefGap q (dirPrimitive v.1))
    rw [mul_divRefGap hq hH, smoothDeriv_dirPrimitive v.2.1]
  rw [hv_eq, hT.map_prodDerivDir qDir kDir, zero_mul, zero_mul]

/-- Part (i): if $c = 0$, then $T = T_A$ (`areaDirFunctional q`). -/
theorem eq_areaDirFunctional_of_coeff_zero {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} (hT : IsNormalizedBilinearDirFunctional q T 0) :
    T = areaDirFunctional q := by
  ext h
  let qDir : SmoothDirection := ⟨q, hq.mem_smoothDirection⟩
  let a : ℝ := lorenzArea h.1 / lorenzArea q
  have hq_area_ne : lorenzArea q ≠ 0 := (lorenzArea_refGap_pos hq).ne'
  have hv_area : lorenzArea (h - a • qDir).1 = 0 := by
    change lorenzArea (h.1 - a • q) = 0
    rw [lorenzArea_sub, lorenzArea_smul, div_mul_cancel₀ _ hq_area_ne, sub_self]
  have hzero := map_eq_zero_of_lorenzArea_eq_zero hq hT (h - a • qDir) hv_area
  rw [map_sub, map_smul, smul_eq_mul, hT.map_refGap hq.mem_smoothDirection, mul_one,
    sub_eq_zero] at hzero
  exact hzero

/-! ### 3. Part (ii): Multiplicative functional $S(f) = T(qf)$ when $c \ne 0$ -/

/-- Auxiliary functional $S(f) := T(qf)$ on $C^\infty([0, 1])$ (returning $0$ outside
$C^\infty([0, 1])$). -/
noncomputable def mulRefGapFunctional {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection)
    (T : SmoothDirection →ₗ[ℝ] ℝ) (f : C(unitInterval, ℝ)) : ℝ :=
  @dite _ (f ∈ SmoothIcc) (Classical.propDecidable _)
    (fun hf ↦ T ⟨q * f, mul_mem_smoothDirection hq hf⟩) (fun _ ↦ 0)

theorem mulRefGapFunctional_of_mem {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection)
    (T : SmoothDirection →ₗ[ℝ] ℝ) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    mulRefGapFunctional hq T f = T ⟨q * f, mul_mem_smoothDirection hq hf⟩ := by
  dsimp [mulRefGapFunctional]; split_ifs; rfl

theorem mulRefGapFunctional_one {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c) :
    mulRefGapFunctional hq T 1 = 1 := by
  rw [mulRefGapFunctional_of_mem hq T one_mem_smoothIcc]
  have heq : (⟨q * 1, mul_mem_smoothDirection hq one_mem_smoothIcc⟩ : SmoothDirection) = ⟨q, hq⟩ :=
    Subtype.ext (mul_one q)
  rw [heq, hT.map_refGap hq]

theorem mulRefGapFunctional_add {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection)
    (T : SmoothDirection →ₗ[ℝ] ℝ) {f g : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) :
    mulRefGapFunctional hq T (f + g) =
      mulRefGapFunctional hq T f + mulRefGapFunctional hq T g := by
  rw [mulRefGapFunctional_of_mem hq T (add_mem_smoothIcc hf hg),
    mulRefGapFunctional_of_mem hq T hf, mulRefGapFunctional_of_mem hq T hg, ← map_add]
  exact congrArg T (Subtype.ext (mul_add q f g))

theorem mulRefGapFunctional_smul {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection)
    (T : SmoothDirection →ₗ[ℝ] ℝ) (a : ℝ) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    mulRefGapFunctional hq T (a • f) = a * mulRefGapFunctional hq T f := by
  rw [mulRefGapFunctional_of_mem hq T (smul_mem_smoothIcc a hf), mulRefGapFunctional_of_mem hq T hf]
  have heq : (⟨q * (a • f), mul_mem_smoothDirection hq (smul_mem_smoothIcc a hf)⟩ :
      SmoothDirection) = a • ⟨q * f, mul_mem_smoothDirection hq hf⟩ :=
    Subtype.ext (mul_smul_comm a q f)
  rw [heq, map_smul, smul_eq_mul]

theorem mulRefGapFunctional_sub {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection)
    (T : SmoothDirection →ₗ[ℝ] ℝ) {f g : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) :
    mulRefGapFunctional hq T (f - g) =
      mulRefGapFunctional hq T f - mulRefGapFunctional hq T g := by
  rw [sub_eq_add_neg, mulRefGapFunctional_add hq T hf (neg_mem_smoothIcc hg)]
  have hneg : -g = (-1 : ℝ) • g := by ext x; simp
  rw [hneg, mulRefGapFunctional_smul hq T (-1) hg]; ring

theorem mulRefGapFunctional_nonneg {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c)
    {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hf_nonneg : ∀ x : unitInterval, 0 ≤ f x) :
    0 ≤ mulRefGapFunctional hq.mem_smoothDirection T f := by
  rw [mulRefGapFunctional_of_mem hq.mem_smoothDirection T hf]
  exact hT.map_nonneg _ fun x ↦ mul_nonneg (refGap_nonneg hq x) (hf_nonneg x)

/-- Part (ii): when $c \ne 0$, the functional $S(f) = T(qf)$ is multiplicative on
$C^\infty([0, 1])$. -/
theorem mulRefGapFunctional_mul {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c)
    (hc : c ≠ 0) {f g : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) :
    mulRefGapFunctional hq T (f * g) =
      mulRefGapFunctional hq T f * mulRefGapFunctional hq T g := by
  let qDir : SmoothDirection := ⟨q, hq⟩
  let qf : SmoothDirection := ⟨q * f, mul_mem_smoothDirection hq hf⟩
  let qg : SmoothDirection := ⟨q * g, mul_mem_smoothDirection hq hg⟩
  let qfg : SmoothDirection := ⟨q * (f * g), mul_mem_smoothDirection hq (mul_mem_smoothIcc hf hg)⟩
  have hprod_eq : prodDerivDir qDir qfg = prodDerivDir qf qg := by
    apply Subtype.ext
    change smoothDeriv (q * (q * (f * g))) = smoothDeriv ((q * f) * (q * g))
    exact congrArg smoothDeriv (by ring)
  have h1 := hT.map_prodDerivDir qDir qfg
  rw [hprod_eq, hT.map_prodDerivDir qf qg, hT.map_refGap hq, mul_one] at h1
  rw [mulRefGapFunctional_of_mem hq T (mul_mem_smoothIcc hf hg),
    mulRefGapFunctional_of_mem hq T hf, mulRefGapFunctional_of_mem hq T hg]
  exact mul_left_cancel₀ hc (by linarith)

/-! ### 4. Part (iii): Evaluation at a single point $p = S(E) \in [0, 1]$ -/

/-- Candidate evaluation point $p := S(E) = T(qE)$ associated to $T$ and $q$. -/
noncomputable def evalPoint {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection)
    (T : SmoothDirection →ₗ[ℝ] ℝ) : ℝ :=
  mulRefGapFunctional hq T equalityCurve

theorem evalPoint_mem_Icc {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c) :
    evalPoint hq.mem_smoothDirection T ∈ Set.Icc (0 : ℝ) 1 := by
  let hqDir := hq.mem_smoothDirection
  have hp0 : 0 ≤ evalPoint hqDir T :=
    mulRefGapFunctional_nonneg hq hT equalityCurve_mem_smoothIcc fun x ↦ x.2.1
  have hp1_sub : 0 ≤ mulRefGapFunctional hqDir T (1 - equalityCurve) :=
    mulRefGapFunctional_nonneg hq hT
      (sub_mem_smoothIcc one_mem_smoothIcc equalityCurve_mem_smoothIcc)
      fun x ↦ sub_nonneg.mpr x.2.2
  rw [mulRefGapFunctional_sub hqDir T one_mem_smoothIcc equalityCurve_mem_smoothIcc,
    mulRefGapFunctional_one hqDir hT, ← evalPoint] at hp1_sub
  exact ⟨hp0, by linarith⟩

private theorem affine_seg_mem_Icc {p s x : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    p + s * (x - p) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [show p + s * (x - p) = (1 - s) * p + s * x by ring]
  constructor <;> nlinarith [hp.1, hp.2, hs.1, hs.2, hx.1, hx.2]

/-- Smooth difference-quotient remainder $r_{f, p}(x) := \int_0^1 f'(p + s(x - p))\,ds$. -/
noncomputable def pointRemainder (f : C(unitInterval, ℝ)) (p x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, derivIcc f (p + s * (x - p))

/-- Smoothness and iterated derivative formula
$r_{f, p}^{(j)}(x) = \int_0^1 s^j f^{(j+1)}(p + s(x - p))\,ds$ on $[0, 1]$. -/
theorem contDiffOn_and_iteratedDeriv_pointRemainder {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (pointRemainder f p) (Set.Icc 0 1) ∧
      ∀ (j : ℕ), ∀ x ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin j (pointRemainder f p) (Set.Icc 0 1) x =
          ∫ s in (0 : ℝ)..1, s ^ j * iteratedDerivIcc (j + 1) f (p + s * (x - p)) := by
  let K : ℕ → ℝ → ℝ → ℝ := fun j s x ↦ s ^ j * iteratedDerivIcc (j + 1) f (p + s * (x - p))
  have hmap0 : Set.MapsTo (fun q : ℝ × ℝ ↦ p + q.1 * (q.2 - p))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1) :=
    fun _ hq ↦ affine_seg_mem_Icc hp hq.1 hq.2
  have hseg_cont : ContinuousOn (fun q : ℝ × ℝ ↦ p + q.1 * (q.2 - p))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (continuous_const.add (continuous_fst.mul (continuous_snd.sub continuous_const))).continuousOn
  have hK_cont : ∀ j : ℕ, ContinuousOn (Function.uncurry (K j)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    fun j ↦ (continuous_fst.pow j).continuousOn.mul
      ((continuousOn_iteratedDerivIcc (j + 1) hf).comp hseg_cont hmap0)
  have hK_deriv : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (K j s) (K (j + 1) s x) (Set.Icc 0 1) x := fun j s hs x hx ↦ by
    have hmap : Set.MapsTo (fun y : ℝ ↦ p + s * (y - p)) (Set.Icc 0 1) (Set.Icc 0 1) :=
      fun _ hy ↦ affine_seg_mem_Icc hp hs hy
    have hinner : HasDerivWithinAt (fun y : ℝ ↦ p + s * (y - p)) s (Set.Icc 0 1) x := by
      have h : HasDerivAt (fun y : ℝ ↦ p + s * (y - p)) (0 + s * (1 - 0)) x :=
        (hasDerivAt_const x p).add (((hasDerivAt_id' x).sub (hasDerivAt_const x p)).const_mul s)
      exact (h.congr_deriv (by ring)).hasDerivWithinAt
    have houter := hasDerivWithinAt_iteratedDerivIcc (j + 1) hf (affine_seg_mem_Icc hp hs hx)
    exact ((houter.scomp x hinner hmap).const_mul (s ^ j)).congr_deriv
      (by dsimp [K]; rw [pow_succ']; ring)
  have hF0_eq : ∀ y : ℝ, (∫ s in (0 : ℝ)..1, K 0 s y) = pointRemainder f p y := fun y ↦ by
    dsimp [K, pointRemainder]; simp
  refine ⟨(contDiffOn_paramIntegral_seq zero_lt_one hK_cont hK_deriv).congr fun y _ ↦
      (hF0_eq y).symm, fun j x hx ↦ ?_⟩
  have hiter := iteratedDerivWithin_paramIntegral_seq zero_lt_one hK_cont hK_deriv j hx
  rwa [iteratedDerivWithin_congr (fun y _ ↦ hF0_eq y) hx] at hiter

theorem contDiffOn_pointRemainder {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (pointRemainder f p) (Set.Icc 0 1) :=
  (contDiffOn_and_iteratedDeriv_pointRemainder hf hp).1

/-- Exact fundamental-theorem factorization $f(x) - f(p) = (x - p)\,r_{f, p}(x)$ for all
$x, p \in [0, 1]$. -/
theorem sub_eq_mul_pointRemainder {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {p x : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc f x - extendIcc f p = (x - p) * pointRemainder f p x := by
  rw [pointRemainder, ← intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun s ↦ extendIcc f (p + s * (x - p))
  have hg_cont : ContinuousOn g (Set.uIcc 0 1) :=
    (continuous_extendIcc f).comp_continuousOn
      (continuous_const.add (continuous_id'.mul continuous_const)).continuousOn
  have hg'_int : IntervalIntegrable (fun s ↦ (x - p) * derivIcc f (p + s * (x - p)))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((continuousOn_derivIcc hf).comp
      (continuous_const.add (continuous_id'.mul continuous_const)).continuousOn
      fun _ hs ↦ affine_seg_mem_Icc hp hs hx)
  have hg_deriv : ∀ s ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt g ((x - p) * derivIcc f (p + s * (x - p))) s := by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
    intro s hs
    have hmap : Set.MapsTo (fun r : ℝ ↦ p + r * (x - p)) (Set.Icc 0 1) (Set.Icc 0 1) :=
      fun _ hr ↦ affine_seg_mem_Icc hp hr hx
    have hinner : HasDerivWithinAt (fun r : ℝ ↦ p + r * (x - p)) (x - p) (Set.Icc 0 1) s :=
      (((hasDerivAt_const s p).add ((hasDerivAt_id' s).mul_const (x - p))).congr_deriv
        (by ring)).hasDerivWithinAt
    have hcomp := (hasDerivWithinAt_extendIcc hf
      (affine_seg_mem_Icc hp ⟨hs.1.le, hs.2.le⟩ hx)).scomp s hinner hmap
    exact (hcomp.congr_deriv (by simp [smul_eq_mul])).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hg_cont
    (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hg'_int]
  dsimp [g]
  rw [show p + 1 * (x - p) = x by ring, show p + 0 * (x - p) = p by ring]

/-- Part (iii): when $c \ne 0$, $S(f) = f(p)$ for every $f \in C^\infty([0, 1])$, where
$p = S(E) \in [0, 1]$. -/
theorem mulRefGapFunctional_eq_extendIcc_evalPoint {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c)
    (hc : c ≠ 0) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    mulRefGapFunctional hq.mem_smoothDirection T f =
      extendIcc f (evalPoint hq.mem_smoothDirection T) := by
  let hqDir := hq.mem_smoothDirection
  let p := evalPoint hqDir T
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := evalPoint_mem_Icc hq hT
  have hR_cont : ContinuousOn (pointRemainder f p) (Set.Icc 0 1) :=
    (contDiffOn_pointRemainder hf hp).continuousOn
  let R : C(unitInterval, ℝ) := ofContinuousOn (pointRemainder f p) hR_cont
  have hR_smooth : R ∈ SmoothIcc :=
    (contDiffOn_pointRemainder hf hp).congr fun x hx ↦ extendIcc_ofContinuousOn_eq_on _ hR_cont hx
  have hlin_smooth : equalityCurve - p • (1 : C(unitInterval, ℝ)) ∈ SmoothIcc :=
    sub_mem_smoothIcc equalityCurve_mem_smoothIcc (smul_mem_smoothIcc p one_mem_smoothIcc)
  have hf_decomp :
      f = extendIcc f p • (1 : C(unitInterval, ℝ)) + (equalityCurve - p • 1) * R := by
    ext x
    have hsub := sub_eq_mul_pointRemainder hf hp x.2
    rw [extendIcc_coe] at hsub
    dsimp [R]; simp only [mul_one]; linarith
  conv_lhs => rw [hf_decomp]
  rw [mulRefGapFunctional_add hqDir T (smul_mem_smoothIcc _ one_mem_smoothIcc)
      (mul_mem_smoothIcc hlin_smooth hR_smooth),
    mulRefGapFunctional_smul hqDir T (extendIcc f p) one_mem_smoothIcc,
    mulRefGapFunctional_one hqDir hT, mul_one,
    mulRefGapFunctional_mul hqDir hT hc hlin_smooth hR_smooth,
    mulRefGapFunctional_sub hqDir T equalityCurve_mem_smoothIcc
      (smul_mem_smoothIcc p one_mem_smoothIcc),
    mulRefGapFunctional_smul hqDir T p one_mem_smoothIcc, mulRefGapFunctional_one hqDir hT]
  change extendIcc f p + (p - p * 1) * mulRefGapFunctional hqDir T R = extendIcc f p
  ring

/-! ### 5. Part (iv): Endpoint localization $p \in \{0, 1\}$ and recovery of $(c, T)$ -/

/-- Evaluation-derivative constraint $2q'(p)f(p) + q(p)f'(p) = c\,f(p)$ at $p = S(E)$ when
$c \ne 0$. -/
theorem evalPoint_deriv_constraint {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c)
    (hc : c ≠ 0) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    let p := evalPoint hq.mem_smoothDirection T
    2 * derivIcc q p * extendIcc f p + extendIcc q p * derivIcc f p = c * extendIcc f p := by
  let hqDir := hq.mem_smoothDirection
  have hq_sm : q ∈ SmoothIcc := hqDir.1
  let p := evalPoint hqDir T
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := evalPoint_mem_Icc hq hT
  let g : C(unitInterval, ℝ) := (2 : ℝ) • (smoothDeriv q * f) + q * smoothDeriv f
  have hg_sm : g ∈ SmoothIcc :=
    add_mem_smoothIcc (smul_mem_smoothIcc 2 (mul_mem_smoothIcc (smoothDeriv_mem_smoothIcc q) hf))
      (mul_mem_smoothIcc hq_sm (smoothDeriv_mem_smoothIcc f))
  let qDir : SmoothDirection := ⟨q, hqDir⟩
  let qf : SmoothDirection := ⟨q * f, mul_mem_smoothDirection hqDir hf⟩
  have hderiv_eq : prodDerivDir qDir qf = ⟨q * g, mul_mem_smoothDirection hqDir hg_sm⟩ := by
    apply Subtype.ext; rw [coe_prodDerivDir]
    change smoothDeriv (q * (q * f)) = q * g
    rw [smoothDeriv_mul hq_sm (mul_mem_smoothIcc hq_sm hf), smoothDeriv_mul hq_sm hf]
    ext x; dsimp [g]; ring
  have hbilin := hT.map_prodDerivDir qDir qf
  rw [hderiv_eq, ← mulRefGapFunctional_of_mem hqDir T hg_sm, hT.map_refGap hqDir, mul_one,
    ← mulRefGapFunctional_of_mem hqDir T hf,
    mulRefGapFunctional_eq_extendIcc_evalPoint hq hT hc hg_sm,
    mulRefGapFunctional_eq_extendIcc_evalPoint hq hT hc hf] at hbilin
  dsimp [g] at hbilin
  rw [extendIcc_smoothDeriv_of_mem_smoothIcc hq_sm hp,
    extendIcc_smoothDeriv_of_mem_smoothIcc hf hp] at hbilin
  change 2 * derivIcc q p * extendIcc f p + extendIcc q p * derivIcc f p = c * extendIcc f p
  linarith

/-- Vanishing $q(p) = 0$ at $p = S(E)$ when $c \ne 0$. -/
theorem extendIcc_refGap_evalPoint_eq_zero {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c)
    (hc : c ≠ 0) :
    extendIcc q (evalPoint hq.mem_smoothDirection T) = 0 := by
  let p := evalPoint hq.mem_smoothDirection T
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := evalPoint_mem_Icc hq hT
  let f : C(unitInterval, ℝ) := equalityCurve - p • 1
  have hf_sm : f ∈ SmoothIcc :=
    sub_mem_smoothIcc equalityCurve_mem_smoothIcc (smul_mem_smoothIcc p one_mem_smoothIcc)
  have hcon := evalPoint_deriv_constraint hq hT hc hf_sm
  change 2 * derivIcc q p * extendIcc f p + extendIcc q p * derivIcc f p = c * extendIcc f p
    at hcon
  have hfp : extendIcc f p = 0 := by dsimp [f]; rw [extendIcc_equalityCurve_of_mem hp]; ring
  have hf'p : derivIcc f p = 1 := by
    dsimp [f]
    rw [derivIcc_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc p one_mem_smoothIcc) hp,
      derivIcc_equalityCurve hp, derivIcc_smul p one_mem_smoothIcc hp, derivIcc_one hp, mul_zero,
      sub_zero]
  rw [hfp, hf'p] at hcon; linarith

/-- Endpoint localization $p = 0 \vee p = 1$ when $c \ne 0$. -/
theorem evalPoint_eq_zero_or_one {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c)
    (hc : c ≠ 0) :
    evalPoint hq.mem_smoothDirection T = 0 ∨ evalPoint hq.mem_smoothDirection T = 1 := by
  let p := evalPoint hq.mem_smoothDirection T
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := evalPoint_mem_Icc hq hT
  have hqp : extendIcc q p = 0 := extendIcc_refGap_evalPoint_eq_zero hq hT hc
  rcases eq_or_lt_of_le hp.1 with hp0 | hp0
  · exact Or.inl hp0.symm
  · rcases eq_or_lt_of_le hp.2 with hp1 | hp1
    · exact Or.inr hp1
    · exact False.elim ((refGap_pos_on_Ioo hq ⟨hp0, hp1⟩).ne' hqp)

/-- Part (iv): if $c \ne 0$, then $(c, T)$ is either $(2q'(0), T_{\mathrm{left}})$ or
$(2q'(1), T_{\mathrm{right}})$. -/
theorem eq_endpointDirFunctional_of_coeff_ne_zero {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c)
    (hc : c ≠ 0) :
    (c = 2 * derivIcc q 0 ∧ T = leftEndpointDirFunctional q) ∨
      (c = 2 * derivIcc q 1 ∧ T = rightEndpointDirFunctional q) := by
  let hqDir := hq.mem_smoothDirection
  let p := evalPoint hqDir T
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := evalPoint_mem_Icc hq hT
  have hc_eq : c = 2 * derivIcc q p := by
    have hcon := evalPoint_deriv_constraint hq hT hc one_mem_smoothIcc
    change 2 * derivIcc q p * extendIcc 1 p + extendIcc q p * derivIcc 1 p = c * extendIcc 1 p
      at hcon
    rw [extendIcc_one, derivIcc_one hp] at hcon; linarith
  have hT_recover : ∀ h : SmoothDirection, T h = extendIcc (divRefGap q h.1) p := fun h ↦ by
    have hdiv_sm : divRefGap q h.1 ∈ SmoothIcc := divRefGap_mem_smoothIcc q h.1
    have hh_eq : h = ⟨q * divRefGap q h.1, mul_mem_smoothDirection hqDir hdiv_sm⟩ :=
      Subtype.ext (mul_divRefGap hq h.2).symm
    conv_lhs => rw [hh_eq]
    rw [← mulRefGapFunctional_of_mem hqDir T hdiv_sm,
      mulRefGapFunctional_eq_extendIcc_evalPoint hq hT hc hdiv_sm]
  have hp_cases : p = 0 ∨ p = 1 := evalPoint_eq_zero_or_one hq hT hc
  rcases hp_cases with hp0 | hp1
  · refine Or.inl ⟨by rwa [hp0] at hc_eq, ?_⟩
    ext h
    rw [hT_recover h, hp0, extendIcc_of_le_zero _ le_rfl, divRefGap_zero hq h.2,
      leftEndpointDirFunctional_apply]
  · refine Or.inr ⟨by rwa [hp1] at hc_eq, ?_⟩
    ext h
    rw [hT_recover h, hp1, extendIcc_of_one_le _ le_rfl, divRefGap_one hq h.2,
      rightEndpointDirFunctional_apply]

/-! ### 6. Part (v): Verification of the three candidates, mutual exclusivity, and Lemma 3 -/

/-- Nonnegativity of $A(h)$ for a pointwise nonnegative function $h \in C([0, 1])$. -/
theorem lorenzArea_nonneg_of_nonneg {h : C(unitInterval, ℝ)}
    (hh : ∀ x : unitInterval, 0 ≤ h x) : 0 ≤ lorenzArea h := by
  rw [lorenzArea_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ by
    rw [extendIcc_of_mem h hx]; exact hh ⟨x, hx⟩

private theorem inv_add_two_mem_Ioo_and_tendsto :
    (∀ n : ℕ, 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) (1 / 2 + 1 / 4)) ∧
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
  refine ⟨fun n ↦ ⟨by positivity, ?_⟩, ?_⟩
  · have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      (one_div_le_one_div (by positivity) (by norm_num)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact ht.congr fun n ↦ by dsimp; push_cast; ring

/-- Nonnegativity $h'(0) \ge 0$ for a pointwise nonnegative direction $h \in V$. -/
theorem derivIcc_zero_nonneg_of_nonneg (h : SmoothDirection)
    (hh : ∀ x : unitInterval, 0 ≤ h.1 x) : 0 ≤ derivIcc h.1 0 := by
  obtain ⟨hu_bd, hu_lim⟩ := inv_add_two_mem_Ioo_and_tendsto
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hu_Ioo : ∀ n : ℕ, u n ∈ Set.Ioo (0 : ℝ) 1 :=
    fun n ↦ ⟨(hu_bd n).1, by linarith [(hu_bd n).2]⟩
  have hu_nhds : Tendsto u atTop (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
      (Eventually.of_forall fun n ↦ ⟨⟨(hu_Ioo n).1.le, (hu_Ioo n).2.le⟩, (hu_Ioo n).1.ne'⟩)
  have hslope_lim := (hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_extendIcc h.2.1 ⟨le_rfl, zero_le_one⟩)).comp hu_nhds
  refine ge_of_tendsto' hslope_lim fun n ↦ ?_
  dsimp [Function.comp_def]
  have hn_mem : u n ∈ Set.Icc (0 : ℝ) 1 := ⟨(hu_Ioo n).1.le, (hu_Ioo n).2.le⟩
  rw [slope_def_field, sub_zero, extendIcc_of_le_zero _ le_rfl, h.2.2.1, sub_zero,
    extendIcc_of_mem h.1 hn_mem]
  exact div_nonneg (hh ⟨u n, hn_mem⟩) (hu_Ioo n).1.le

/-- Nonpositivity $h'(1) \le 0$ for a pointwise nonnegative direction $h \in V$. -/
theorem derivIcc_one_nonpos_of_nonneg (h : SmoothDirection)
    (hh : ∀ x : unitInterval, 0 ≤ h.1 x) : derivIcc h.1 1 ≤ 0 := by
  obtain ⟨hu_bd, hu_lim⟩ := inv_add_two_mem_Ioo_and_tendsto
  let v : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hv_Ioo : ∀ n : ℕ, v n ∈ Set.Ioo (0 : ℝ) 1 :=
    fun n ↦ ⟨by dsimp [v]; linarith [(hu_bd n).2], by dsimp [v]; linarith [(hu_bd n).1]⟩
  have hv_nhds : Tendsto v atTop (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v
      (by simpa [v] using tendsto_const_nhds.sub hu_lim)
      (Eventually.of_forall fun n ↦ ⟨⟨(hv_Ioo n).1.le, (hv_Ioo n).2.le⟩, (hv_Ioo n).2.ne⟩)
  have hslope_lim := (hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_extendIcc h.2.1 ⟨zero_le_one, le_rfl⟩)).comp hv_nhds
  refine le_of_tendsto' hslope_lim fun n ↦ ?_
  dsimp [Function.comp_def]
  have hn_mem : v n ∈ Set.Icc (0 : ℝ) 1 := ⟨(hv_Ioo n).1.le, (hv_Ioo n).2.le⟩
  rw [slope_def_field, extendIcc_of_one_le _ le_rfl, h.2.2.2, sub_zero,
    extendIcc_of_mem h.1 hn_mem]
  exact div_nonpos_of_nonneg_of_nonpos (hh ⟨v n, hn_mem⟩) (sub_nonpos.mpr (hv_Ioo n).2.le)

/-- Verification that $(0, T_A)$ satisfies `IsNormalizedBilinearDirFunctional`. -/
theorem isNormalizedBilinearDirFunctional_area {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    IsNormalizedBilinearDirFunctional q (areaDirFunctional q) 0 :=
  ⟨fun _ hh ↦ div_nonneg (lorenzArea_nonneg_of_nonneg hh) (lorenzArea_refGap_pos hq).le,
    fun _ ↦ div_self (lorenzArea_refGap_pos hq).ne',
    fun h k _ ↦ by
      rw [areaDirFunctional_apply]
      change lorenzArea (smoothDeriv (h.1 * k.1)) / lorenzArea q = _
      rw [lorenzArea_smoothDeriv_of_mem_smoothDirection (mul_mem_smoothDirection h.2 k.2.1),
        zero_div, zero_mul, zero_mul]⟩

/-- Verification that $(2q'(0), T_{\mathrm{left}})$ satisfies
`IsNormalizedBilinearDirFunctional`. -/
theorem isNormalizedBilinearDirFunctional_leftEndpoint {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) :
    IsNormalizedBilinearDirFunctional q (leftEndpointDirFunctional q) (2 * derivIcc q 0) :=
  ⟨fun h hh ↦ div_nonneg (derivIcc_zero_nonneg_of_nonneg h hh) (refGap_deriv_zero_pos hq).le,
    fun _ ↦ div_self (refGap_deriv_zero_pos hq).ne',
    fun h k hhk ↦ by
      have hq0_ne : derivIcc q 0 ≠ 0 := (refGap_deriv_zero_pos hq).ne'
      have heq : (⟨smoothDeriv (h.1 * k.1), hhk⟩ : SmoothDirection) = prodDerivDir h k := rfl
      rw [heq, leftEndpointDirFunctional_apply, leftEndpointDirFunctional_apply,
        leftEndpointDirFunctional_apply, derivIcc_prodDerivDir_zero]
      field_simp [hq0_ne]⟩

/-- Verification that $(2q'(1), T_{\mathrm{right}})$ satisfies
`IsNormalizedBilinearDirFunctional`. -/
theorem isNormalizedBilinearDirFunctional_rightEndpoint {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) :
    IsNormalizedBilinearDirFunctional q (rightEndpointDirFunctional q) (2 * derivIcc q 1) :=
  ⟨fun h hh ↦ div_nonneg_of_nonpos (derivIcc_one_nonpos_of_nonneg h hh)
      (refGap_deriv_one_neg hq).le,
    fun _ ↦ div_self (refGap_deriv_one_neg hq).ne,
    fun h k hhk ↦ by
      have hq1_ne : derivIcc q 1 ≠ 0 := (refGap_deriv_one_neg hq).ne
      have heq : (⟨smoothDeriv (h.1 * k.1), hhk⟩ : SmoothDirection) = prodDerivDir h k := rfl
      rw [heq, rightEndpointDirFunctional_apply, rightEndpointDirFunctional_apply,
        rightEndpointDirFunctional_apply, derivIcc_prodDerivDir_one]
      field_simp [hq1_ne]⟩

/-- Any normalized bilinear direction functional determines its scalar coefficient via
$c = T((q^2)')$. -/
theorem coeff_eq_map_prodDerivDir_self {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c) :
    c = T (prodDerivDir ⟨q, hq⟩ ⟨q, hq⟩) := by
  have h := hT.map_prodDerivDir ⟨q, hq⟩ ⟨q, hq⟩
  rw [hT.map_refGap hq, mul_one, mul_one] at h
  exact h.symm

/-- Equivalent scalar formula $c = 2\,T(qq')$ for any normalized bilinear direction functional. -/
theorem coeff_eq_two_mul_map_mul_smoothDeriv {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ} (hT : IsNormalizedBilinearDirFunctional q T c) :
    c = 2 * T ⟨q * smoothDeriv q, mul_mem_smoothDirection hq (smoothDeriv_mem_smoothIcc q)⟩ := by
  rw [coeff_eq_map_prodDerivDir_self hq hT]
  have heq : prodDerivDir ⟨q, hq⟩ ⟨q, hq⟩ =
      (2 : ℝ) • ⟨q * smoothDeriv q, mul_mem_smoothDirection hq (smoothDeriv_mem_smoothIcc q)⟩ := by
    apply Subtype.ext; rw [coe_prodDerivDir]
    change smoothDeriv (q * q) = (2 : ℝ) • (q * smoothDeriv q)
    rw [smoothDeriv_mul hq.1 hq.1]; ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    ring
  rw [heq, map_smul, smul_eq_mul]

/-- Value $T_A((q^2)') = 0$ on $(q^2)' \in V$. -/
theorem areaDirFunctional_prodDerivDir_self {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    areaDirFunctional q (prodDerivDir ⟨q, hq.mem_smoothDirection⟩ ⟨q, hq.mem_smoothDirection⟩) =
      0 := by
  have h := (isNormalizedBilinearDirFunctional_area hq).map_prodDerivDir
    ⟨q, hq.mem_smoothDirection⟩ ⟨q, hq.mem_smoothDirection⟩
  linarith

/-- Value $T_{\mathrm{left}}((q^2)') = 2q'(0)$ on $(q^2)' \in V$. -/
theorem leftEndpointDirFunctional_prodDerivDir_self {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) :
    leftEndpointDirFunctional q
        (prodDerivDir ⟨q, hq.mem_smoothDirection⟩ ⟨q, hq.mem_smoothDirection⟩) =
      2 * derivIcc q 0 :=
  (coeff_eq_map_prodDerivDir_self hq.mem_smoothDirection
    (isNormalizedBilinearDirFunctional_leftEndpoint hq)).symm

/-- Value $T_{\mathrm{right}}((q^2)') = 2q'(1)$ on $(q^2)' \in V$. -/
theorem rightEndpointDirFunctional_prodDerivDir_self {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) :
    rightEndpointDirFunctional q
        (prodDerivDir ⟨q, hq.mem_smoothDirection⟩ ⟨q, hq.mem_smoothDirection⟩) =
      2 * derivIcc q 1 :=
  (coeff_eq_map_prodDerivDir_self hq.mem_smoothDirection
    (isNormalizedBilinearDirFunctional_rightEndpoint hq)).symm

/-- Strict ordering $T_{\mathrm{right}}((q^2)') < T_A((q^2)') < T_{\mathrm{left}}((q^2)')$
separating the three candidate functionals on $(q^2)' \in V$. -/
theorem rightEndpoint_lt_area_and_area_lt_leftEndpoint_prodDerivDir_self
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    let qSq' := prodDerivDir ⟨q, hq.mem_smoothDirection⟩ ⟨q, hq.mem_smoothDirection⟩
    rightEndpointDirFunctional q qSq' < areaDirFunctional q qSq' ∧
      areaDirFunctional q qSq' < leftEndpointDirFunctional q qSq' := by
  dsimp only
  rw [rightEndpointDirFunctional_prodDerivDir_self hq, areaDirFunctional_prodDerivDir_self hq,
    leftEndpointDirFunctional_prodDerivDir_self hq]
  exact ⟨by linarith [refGap_deriv_one_neg hq], by linarith [refGap_deriv_zero_pos hq]⟩

/-- Distinctness $T_A \ne T_{\mathrm{left}}$ for any reference gap $q$. -/
theorem areaDirFunctional_ne_leftEndpointDirFunctional {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) : areaDirFunctional q ≠ leftEndpointDirFunctional q := by
  intro heq
  have hlt := (rightEndpoint_lt_area_and_area_lt_leftEndpoint_prodDerivDir_self hq).2
  rw [heq] at hlt; exact lt_irrefl _ hlt

/-- Distinctness $T_A \ne T_{\mathrm{right}}$ for any reference gap $q$. -/
theorem areaDirFunctional_ne_rightEndpointDirFunctional {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) : areaDirFunctional q ≠ rightEndpointDirFunctional q := by
  intro heq
  have hlt := (rightEndpoint_lt_area_and_area_lt_leftEndpoint_prodDerivDir_self hq).1
  rw [heq] at hlt; exact lt_irrefl _ hlt

/-- Distinctness $T_{\mathrm{left}} \ne T_{\mathrm{right}}$ for any reference gap $q$. -/
theorem leftEndpointDirFunctional_ne_rightEndpointDirFunctional {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) : leftEndpointDirFunctional q ≠ rightEndpointDirFunctional q := by
  intro heq
  obtain ⟨h1, h2⟩ := rightEndpoint_lt_area_and_area_lt_leftEndpoint_prodDerivDir_self hq
  rw [heq] at h2; exact lt_asymm h1 h2

/-- Complete characterization of pairs $(c, T)$ satisfying `IsNormalizedBilinearDirFunctional`:
$(c, T)$ is a solution if and only if it is one of $(0, T_A)$, $(2q'(0), T_{\mathrm{left}})$, or
$(2q'(1), T_{\mathrm{right}})$. -/
theorem isNormalizedBilinearDirFunctional_iff {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    (T : SmoothDirection →ₗ[ℝ] ℝ) (c : ℝ) :
    IsNormalizedBilinearDirFunctional q T c ↔
      (c = 0 ∧ T = areaDirFunctional q) ∨
        (c = 2 * derivIcc q 0 ∧ T = leftEndpointDirFunctional q) ∨
        (c = 2 * derivIcc q 1 ∧ T = rightEndpointDirFunctional q) := by
  constructor
  · intro hT
    by_cases hc : c = 0
    · subst hc; exact Or.inl ⟨rfl, eq_areaDirFunctional_of_coeff_zero hq hT⟩
    · exact Or.inr (eq_endpointDirFunctional_of_coeff_ne_zero hq hT hc)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isNormalizedBilinearDirFunctional_area hq
    · exact isNormalizedBilinearDirFunctional_leftEndpoint hq
    · exact isNormalizedBilinearDirFunctional_rightEndpoint hq

/-- Exclusive three-way classification of positive normalized linear functionals satisfying the
bilinear compatibility identity: any solution $(c, T)$ satisfies **exactly one** of the three
alternatives $(0, T_A)$, $(2q'(0), T_{\mathrm{left}})$, or $(2q'(1), T_{\mathrm{right}})$. -/
theorem functional_classification {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ}
    (hT : IsNormalizedBilinearDirFunctional q T c) :
    (c = 0 ∧ T = areaDirFunctional q ∧
        ¬(c = 2 * derivIcc q 0 ∧ T = leftEndpointDirFunctional q) ∧
        ¬(c = 2 * derivIcc q 1 ∧ T = rightEndpointDirFunctional q)) ∨
      (c = 2 * derivIcc q 0 ∧ T = leftEndpointDirFunctional q ∧
        ¬(c = 0 ∧ T = areaDirFunctional q) ∧
        ¬(c = 2 * derivIcc q 1 ∧ T = rightEndpointDirFunctional q)) ∨
      (c = 2 * derivIcc q 1 ∧ T = rightEndpointDirFunctional q ∧
        ¬(c = 0 ∧ T = areaDirFunctional q) ∧
        ¬(c = 2 * derivIcc q 0 ∧ T = leftEndpointDirFunctional q)) := by
  have hq0 : 0 < derivIcc q 0 := refGap_deriv_zero_pos hq
  have hq1 : derivIcc q 1 < 0 := refGap_deriv_one_neg hq
  rcases (isNormalizedBilinearDirFunctional_iff hq T c).mp hT with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, fun h ↦ by linarith [h.1], fun h ↦ by linarith [h.1]⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, fun h ↦ by linarith [h.1], fun h ↦ by linarith [h.1]⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, fun h ↦ by linarith [h.1], fun h ↦ by linarith [h.1]⟩)

/-- Unique-index formulation of the three-candidate classification table: for any solution $(c, T)$,
there exists a unique $i \in \mathrm{Fin}\,3$ matching $(c, T)$ to row $i$ of
$[(0, T_A), (2q'(0), T_{\mathrm{left}}), (2q'(1), T_{\mathrm{right}})]$. -/
theorem existsUnique_candidate_of_isNormalizedBilinearDirFunctional
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ}
    (hT : IsNormalizedBilinearDirFunctional q T c) :
    ∃! i : Fin 3,
      (c, T) =
        ![(0, areaDirFunctional q),
          (2 * derivIcc q 0, leftEndpointDirFunctional q),
          (2 * derivIcc q 1, rightEndpointDirFunctional q)] i := by
  have hq0 : 0 < derivIcc q 0 := refGap_deriv_zero_pos hq
  have hq1 : derivIcc q 1 < 0 := refGap_deriv_one_neg hq
  rcases (isNormalizedBilinearDirFunctional_iff hq T c).mp hT with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨0, rfl, fun j hj ↦ ?_⟩
    fin_cases j
    · rfl
    · have h := congrArg Prod.fst hj; dsimp at h; linarith
    · have h := congrArg Prod.fst hj; dsimp at h; linarith
  · refine ⟨1, rfl, fun j hj ↦ ?_⟩
    fin_cases j
    · have h := congrArg Prod.fst hj; dsimp at h; linarith
    · rfl
    · have h := congrArg Prod.fst hj; dsimp at h; linarith
  · refine ⟨2, rfl, fun j hj ↦ ?_⟩
    fin_cases j
    · have h := congrArg Prod.fst hj; dsimp at h; linarith
    · have h := congrArg Prod.fst hj; dsimp at h; linarith
    · rfl

/-- Elimination corollary: if $(c, T)$ satisfies `IsNormalizedBilinearDirFunctional` and $T$ is
neither $T_{\mathrm{left}}$ nor $T_{\mathrm{right}}$, then $c = 0$ and $T = T_A$. -/
theorem eq_areaDirFunctional_of_ne_endpoints {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {T : SmoothDirection →ₗ[ℝ] ℝ} {c : ℝ}
    (hT : IsNormalizedBilinearDirFunctional q T c)
    (h_not_left : T ≠ leftEndpointDirFunctional q)
    (h_not_right : T ≠ rightEndpointDirFunctional q) :
    c = 0 ∧ T = areaDirFunctional q := by
  rcases (isNormalizedBilinearDirFunctional_iff hq T c).mp hT with hA | hL | hR
  · exact hA
  · exact False.elim (h_not_left hL.2)
  · exact False.elim (h_not_right hR.2)

end Papers.arxiv_2610_40312
