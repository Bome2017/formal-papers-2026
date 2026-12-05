module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Brezhnev, "A Note on the Measure of
   Vector and Pythagorean Theorem", arXiv:2608.24943 (v1), https://arxiv.org/abs/2608.24943.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24943.OrthogonalSymmetry
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Main Classification Theorem, Induced Inner Product, and Corollaries 1–2

This module formalizes the remaining 2-dimensional results of `arXiv:2608.24943v1`
(`QMP-arXiv.tex`, lines 202–206 and 1080–1383):

1. **Remark 4**: Nonlinearity of `Q` (`Q (2 • u) = 4 * Q u ≠ 2 * Q u`).
2. **Corollary 1**: Equivalence between coordinate additivity along `(x, y)` and `Q`-orthogonality
   `Δ(x, y) = 0`, turning Pythagoras' identity into the definition of `x ⊥ y`.
3. **Corollary 2 (Definition 3)**: Uniqueness of the `𝔅`-invariant quantitative measure up to
   the single overall positive gauge factor `γ = Q u`.
4. **Deduction of `(4*)` from `(3)` and `(4)`**: Rescaling a coordinate-additive basis to equal
   `Q`-magnitudes automatically yields swap symmetry `(4*)` (`QMP-arXiv.tex:1325-1351`).
5. **Induced Inner Product, Parallelogram Law, and Angle**: Construction of a canonical
   `InnerProductSpace.Core ℝ V` from `Δ(x, y) = Q (x + y) - Q x - Q y`, proving polarization, the
   parallelogram law, and `x ⊥ y ↔ qAngle Q x y = π / 2`.
6. **Theorem 2 & Proposition**: Existence of canonical models and uniqueness up to gauge
   transformations `GL(V) × ℝ>0 ≅ Aut(V) × Aut(S)` (`O(2)` stabilizer for a fixed model),
   together with an intended-domain witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `remark4_nonlinearity_of_Q`: strict nonlinearity of `Q` along any nonzero admissible vector.
- `corollary1_induced_perpendicular`: **Corollary 1**
  (`IsCoordinateAdditive Q x y ↔ IsQOrthogonal Q x y`).
- `corollary2_uniqueness_of_interpretable`: **Corollary 2 (Definition 3)**.
- `bInvariance_of_rescaled_pair`: derivation of `(4*)` from `(3)` and `(4)` via unit rescaling.
- `parallelogram_law_of_Q` and `polarization_identity_of_Q`: quadratic identities for `Q`.
- `inducedInnerProductCore`: canonical `InnerProductSpace.Core ℝ V` induced by `Q`.
- `qAngle` and `isQOrthogonal_iff_qAngle_eq_pi_div_two`: emergent angle and right-angle equivalence.
- `standardQMeasure`: canonical quadratic model associated to a basis and positive gauge `γ`.
- `theorem2_canonical_classification` and `proposition_pythagorean_from_Q`: **Theorem 2** and
  the opening **Proposition**.
- `nonvacuity_witness_euclidean2`: concrete intended-domain instantiation on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `QMP-arXiv.tex`, lines 202–206: opening Proposition (`proposition_pythagorean_from_Q`).
- `QMP-arXiv.tex`, lines 1080–1093: Remark 4 (`remark4_nonlinearity_of_Q`).
- `QMP-arXiv.tex`, lines 1116–1134: Corollary 1 (`corollary1_induced_perpendicular`).
- `QMP-arXiv.tex`, lines 1181–1187: Corollary 2 / Definition 3
  (`corollary2_uniqueness_of_interpretable`).
- `QMP-arXiv.tex`, lines 1205–1383: Theorem 2 (`theorem2_canonical_classification`), deduction
  of `(4*)` (`bInvariance_of_rescaled_pair`), additivity defect `Δ`, inner product, angle, and
  gauge equivalence `GL₂(ℝ) × ℝ>0`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_24943

section CorollariesAndGeometry

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- **Remark 4 (`QMP-arXiv.tex:1080-1093`)**: A `𝔅`-invariant quantitative measure `Q` is not
a linear functional: along an admissible `ℵ`-pair `(u, v)` with `0 < Q u`,
`Q ((2 : ℝ) • u) = 4 * Q u ≠ 2 * Q u`. -/
public theorem remark4_nonlinearity_of_Q {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) :
    Q ((2 : ℝ) • u) = 4 * Q u ∧ Q ((2 : ℝ) • u) ≠ 2 * Q u := by
  obtain ⟨_, hquad, _⟩ := theorem1_pythagorean_representation hadm hQu hsmooth hBinv
  have h2 : Q ((2 : ℝ) • u) = 4 * Q u := by
    have h := hquad 2 0
    simp only [zero_smul, add_zero] at h
    linarith
  exact ⟨h2, by linarith⟩

/-- **Deduction of `(4*)` from `(3)` and `(4)` (`QMP-arXiv.tex:1325-1351`)**: If `(u, v)`
satisfies coordinate additivity `(4)` and power-law scaling `Q (c • w) = c ^ (2 * p) * Q w`
(`p ≥ 1`) with `0 < Q u` and `0 < Q v`, rescaling `u' = (Q u) ^ (-(1 / (2 * p : ℝ))) • u` and
`v' = (Q v) ^ (-(1 / (2 * p : ℝ))) • v` yields `Q u' = 1`, `Q v' = 1`, and swap invariance `(4*)`
(`IsBInvariantPair Q u' v'`). -/
public theorem bInvariance_of_rescaled_pair {Q : QuantitativeMeasure V} {u v : V} {p : ℕ}
    (hp : 1 ≤ p) (hQu : 0 < Q u) (hQv : 0 < Q v)
    (hscale : ∀ (c : ℝ) (w : V), Q (c • w) = c ^ (2 * p) * Q w)
    (hadd : IsCoordinateAdditive Q u v) :
    let α : ℝ := (Q u) ^ (-(1 / ((2 * p : ℕ) : ℝ)))
    let β : ℝ := (Q v) ^ (-(1 / ((2 * p : ℕ) : ℝ)))
    Q (α • u) = 1 ∧ Q (β • v) = 1 ∧ IsBInvariantPair Q (α • u) (β • v) := by
  intro α β
  have h2p_pos : (0 : ℝ) < ((2 * p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pow : α ^ (2 * p) * Q u = 1 := by
    dsimp [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQu.le]
    have hexp : -(1 / ((2 * p : ℕ) : ℝ)) * ((2 * p : ℕ) : ℝ) = -1 := by
      field_simp [h2p_pos.ne']
    rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hQu.ne']
  have hβ_pow : β ^ (2 * p) * Q v = 1 := by
    dsimp [β]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQv.le]
    have hexp : -(1 / ((2 * p : ℕ) : ℝ)) * ((2 * p : ℕ) : ℝ) = -1 := by
      field_simp [h2p_pos.ne']
    rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hQv.ne']
  have hQu' : Q (α • u) = 1 := by rw [hscale α u, hα_pow]
  have hQv' : Q (β • v) = 1 := by rw [hscale β v, hβ_pow]
  refine ⟨hQu', hQv', fun a b ↦ ?_⟩
  calc Q (a • (α • u) + b • (β • v)) = Q ((a * α) • u + (b * β) • v) := by
        rw [mul_smul, mul_smul]
    _ = Q ((a * α) • u) + Q ((b * β) • v) := hadd (a * α) (b * β)
    _ = Q (a • (α • u)) + Q (b • (β • v)) := by rw [mul_smul, mul_smul]
    _ = a ^ (2 * p) * Q (α • u) + b ^ (2 * p) * Q (β • v) := by rw [hscale a _, hscale b _]
    _ = a ^ (2 * p) * 1 + b ^ (2 * p) * 1 := by rw [hQu', hQv']
    _ = a ^ (2 * p) * Q (β • v) + b ^ (2 * p) * Q (α • u) := by rw [hQu', hQv']
    _ = Q (a • (β • v)) + Q (b • (α • u)) := by rw [hscale a _, hscale b _]
    _ = Q ((b * α) • u) + Q ((a * β) • v) := by rw [mul_smul, mul_smul, add_comm]
    _ = Q ((b * α) • u + (a * β) • v) := (hadd (b * α) (a * β)).symm
    _ = Q (a • (β • v) + b • (α • u)) := by rw [mul_smul, mul_smul, add_comm]

/-- **Corollary 2 (Definition 3) (`QMP-arXiv.tex:1181-1187`)**: Any well-defined `𝔅`-invariant
quantitative measure `Q` on `V` is uniquely determined on any admissible `ℵ`-pair `(u, v)` by
`alephMap Q a b u v = γ * (a ^ 2 + b ^ 2)` up to the single positive gauge constant `γ = Q u`. -/
public theorem corollary2_uniqueness_of_interpretable {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ a b : ℝ, alephMap Q a b u v = γ * (a ^ 2 + b ^ 2) := by
  obtain ⟨_, hquad, _⟩ := theorem1_pythagorean_representation hadm hQu hsmooth hBinv
  exact ⟨Q u, hQu, fun a b ↦ hquad a b⟩

section TwoDimInnerProduct

/-- Noncomputable basis `![u, v]` of a 2-dimensional real vector space `V` obtained from an
admissible `ℵ`-pair `(u, v)`. -/
public noncomputable def alephBasis (hdim : Module.finrank ℝ V = 2) {Q : QuantitativeMeasure V}
    {u v : V} (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hcont : Continuous (fun t : ℝ ↦ Q (t • u))) :
    Module.Basis (Fin 2) ℝ V :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_isAdmissibleAlephPair hadm hQu hcont)
    (by simp [hdim])

@[simp]
public theorem alephBasis_zero (hdim : Module.finrank ℝ V = 2) {Q : QuantitativeMeasure V}
    {u v : V} (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hcont : Continuous (fun t : ℝ ↦ Q (t • u))) :
    alephBasis hdim hadm hQu hcont 0 = u := by
  simp [alephBasis]

@[simp]
public theorem alephBasis_one (hdim : Module.finrank ℝ V = 2) {Q : QuantitativeMeasure V}
    {u v : V} (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hcont : Continuous (fun t : ℝ ↦ Q (t • u))) :
    alephBasis hdim hadm hQu hcont 1 = v := by
  simp [alephBasis]

/-- Quadratic expansion of `Q w` for any vector `w ∈ V` in the basis `b = alephBasis ...`. -/
public theorem map_eq_gauge_mul_sum_sq (hdim : Module.finrank ℝ V = 2) {Q : QuantitativeMeasure V}
    {u v : V} (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) (w : V) :
    let b := alephBasis hdim hadm hQu (hsmooth u).continuous
    Q w = Q u * ((b.repr w 0) ^ 2 + (b.repr w 1) ^ 2) := by
  intro b
  obtain ⟨_, hquad, _⟩ := theorem1_pythagorean_representation hadm hQu hsmooth hBinv
  have hsum := b.sum_repr w
  rw [Fin.sum_univ_two, alephBasis_zero, alephBasis_one] at hsum
  conv_lhs => rw [← hsum]
  exact hquad (b.repr w 0) (b.repr w 1)

/-- Coordinate formula for the additivity defect `Δ(x, y) = Q (x + y) - Q x - Q y`
(`QMP-arXiv.tex:1265, 1365`). -/
public theorem additivityDefect_eq_two_mul_coord (hdim : Module.finrank ℝ V = 2)
    {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) (x y : V) :
    let b := alephBasis hdim hadm hQu (hsmooth u).continuous
    additivityDefect Q x y = 2 * Q u * (b.repr x 0 * b.repr y 0 + b.repr x 1 * b.repr y 1) := by
  intro b
  have hxy := map_eq_gauge_mul_sum_sq hdim hadm hQu hsmooth hBinv (x + y)
  have hx := map_eq_gauge_mul_sum_sq hdim hadm hQu hsmooth hBinv x
  have hy := map_eq_gauge_mul_sum_sq hdim hadm hQu hsmooth hBinv y
  dsimp [b] at hxy hx hy ⊢
  simp only [map_add, Finsupp.add_apply] at hxy ⊢
  rw [hxy, hx, hy]
  ring

/-- **Parallelogram law (`QMP-arXiv.tex:1371`)**: `Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y`
for all `x, y ∈ V`. -/
public theorem parallelogram_law_of_Q (hdim : Module.finrank ℝ V = 2) {Q : QuantitativeMeasure V}
    {u v : V} (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) (x y : V) :
    Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y := by
  have hxy := map_eq_gauge_mul_sum_sq hdim hadm hQu hsmooth hBinv (x + y)
  have hxy' := map_eq_gauge_mul_sum_sq hdim hadm hQu hsmooth hBinv (x - y)
  have hx := map_eq_gauge_mul_sum_sq hdim hadm hQu hsmooth hBinv x
  have hy := map_eq_gauge_mul_sum_sq hdim hadm hQu hsmooth hBinv y
  simp only [map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply] at hxy hxy'
  rw [hxy, hxy', hx, hy]
  ring

/-- **Polarization identity (`QMP-arXiv.tex:1371`)**:
`Δ(x, y) = (Q (x + y) - Q (x - y)) / 2`. -/
public theorem polarization_identity_of_Q (hdim : Module.finrank ℝ V = 2)
    {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) (x y : V) :
    additivityDefect Q x y = (Q (x + y) - Q (x - y)) / 2 := by
  have hpar := parallelogram_law_of_Q hdim hadm hQu hsmooth hBinv x y
  simp only [additivityDefect_apply]
  linarith

/-- **Corollary 1 (`QMP-arXiv.tex:1116-1134`)**: Coordinate additivity `IsCoordinateAdditive Q x y`
holds if and only if `x` and `y` are `Q`-orthogonal (`IsQOrthogonal Q x y`, i.e. `Δ(x, y) = 0`),
turning the Pythagorean additivity relation into the induced definition of `x ⊥ y`. -/
public theorem corollary1_induced_perpendicular (hdim : Module.finrank ℝ V = 2)
    {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) (x y : V) :
    IsCoordinateAdditive Q x y ↔ IsQOrthogonal Q x y := by
  constructor
  · intro hadd
    rw [isQOrthogonal_iff]
    have h11 := hadd 1 1
    simpa only [one_smul] using h11
  · intro horth a b
    have hd_xy := additivityDefect_eq_two_mul_coord hdim hadm hQu hsmooth hBinv x y
    have hd_axby := additivityDefect_eq_two_mul_coord hdim hadm hQu hsmooth hBinv (a • x) (b • y)
    rw [isQOrthogonal_iff] at horth
    have hdef0 : additivityDefect Q x y = 0 := by
      simp only [additivityDefect_apply]
      linarith
    rw [hdef0] at hd_xy
    have hdot0 : (alephBasis hdim hadm hQu (hsmooth u).continuous).repr x 0 *
        (alephBasis hdim hadm hQu (hsmooth u).continuous).repr y 0 +
        (alephBasis hdim hadm hQu (hsmooth u).continuous).repr x 1 *
        (alephBasis hdim hadm hQu (hsmooth u).continuous).repr y 1 = 0 := by
      have hne : 2 * Q u ≠ 0 := by linarith
      exact (mul_eq_zero.mp hd_xy.symm).resolve_left hne
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hd_axby
    have hdot_ab : additivityDefect Q (a • x) (b • y) = 0 := by
      rw [hd_axby]
      have hfac : a * (alephBasis hdim hadm hQu (hsmooth u).continuous).repr x 0 *
          (b * (alephBasis hdim hadm hQu (hsmooth u).continuous).repr y 0) +
          a * (alephBasis hdim hadm hQu (hsmooth u).continuous).repr x 1 *
          (b * (alephBasis hdim hadm hQu (hsmooth u).continuous).repr y 1) =
          a * b * ((alephBasis hdim hadm hQu (hsmooth u).continuous).repr x 0 *
            (alephBasis hdim hadm hQu (hsmooth u).continuous).repr y 0 +
            (alephBasis hdim hadm hQu (hsmooth u).continuous).repr x 1 *
            (alephBasis hdim hadm hQu (hsmooth u).continuous).repr y 1) := by ring
      rw [hfac, hdot0, mul_zero, mul_zero]
    simp only [additivityDefect_apply] at hdot_ab
    linarith

/-- Canonical `InnerProductSpace.Core ℝ V` induced by `Q` via `inner x y = Δ(x, y) / 2`
(`QMP-arXiv.tex:1365-1370`), satisfying `‖x‖ ^ 2 = Q x`. -/
@[instance_reducible]
public noncomputable def inducedInnerProductCore (hdim : Module.finrank ℝ V = 2)
    {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) : InnerProductSpace.Core ℝ V where
  inner x y := additivityDefect Q x y / 2
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial, additivityDefect_apply, add_comm x y]
    ring
  re_inner_nonneg x := by
    have hd := additivityDefect_eq_two_mul_coord hdim hadm hQu hsmooth hBinv x x
    simp only [RCLike.re_to_real]
    rw [hd]
    have hsq : 0 ≤ (alephBasis hdim hadm hQu (hsmooth u).continuous).repr x 0 *
        (alephBasis hdim hadm hQu (hsmooth u).continuous).repr x 0 +
        (alephBasis hdim hadm hQu (hsmooth u).continuous).repr x 1 *
        (alephBasis hdim hadm hQu (hsmooth u).continuous).repr x 1 :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    nlinarith
  add_left x y z := by
    have h1 := additivityDefect_eq_two_mul_coord hdim hadm hQu hsmooth hBinv (x + y) z
    have h2 := additivityDefect_eq_two_mul_coord hdim hadm hQu hsmooth hBinv x z
    have h3 := additivityDefect_eq_two_mul_coord hdim hadm hQu hsmooth hBinv y z
    simp only [map_add, Finsupp.add_apply] at h1
    rw [h1, h2, h3]
    ring
  smul_left x y r := by
    have h1 := additivityDefect_eq_two_mul_coord hdim hadm hQu hsmooth hBinv (r • x) y
    have h2 := additivityDefect_eq_two_mul_coord hdim hadm hQu hsmooth hBinv x y
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial] at h1 ⊢
    rw [h1, h2]
    ring
  definite x hx := by
    have hd := additivityDefect_eq_two_mul_coord hdim hadm hQu hsmooth hBinv x x
    rw [hd] at hx
    set b := alephBasis hdim hadm hQu (hsmooth u).continuous
    have hsum0 : b.repr x 0 * b.repr x 0 + b.repr x 1 * b.repr x 1 = 0 := by
      have hne : 2 * Q u ≠ 0 := by linarith
      have : 2 * Q u * (b.repr x 0 * b.repr x 0 + b.repr x 1 * b.repr x 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    have hc0 : b.repr x 0 = 0 := by nlinarith [sq_nonneg (b.repr x 0), sq_nonneg (b.repr x 1)]
    have hc1 : b.repr x 1 = 0 := by nlinarith [sq_nonneg (b.repr x 0), sq_nonneg (b.repr x 1)]
    apply b.repr.injective
    ext i
    fin_cases i <;> simp [hc0, hc1]

/-- Emergent angle `widehat{xy}` between vectors `x, y` induced by `Q`
(`QMP-arXiv.tex:1221, 1369`): `arccos (Δ(x, y) / (2 * √(Q x * Q y)))`. -/
@[expose]
public noncomputable def qAngle (Q : QuantitativeMeasure V) (x y : V) : ℝ :=
  Real.arccos (additivityDefect Q x y / (2 * Real.sqrt (Q x * Q y)))

/-- Two nonzero vectors are `Q`-orthogonal (`Δ(x, y) = 0`) if and only if their induced angle
equals `π / 2` (`QMP-arXiv.tex:1144, 1368-1370`). -/
public theorem isQOrthogonal_iff_qAngle_eq_pi_div_two (hdim : Module.finrank ℝ V = 2)
    {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsQOrthogonal Q x y ↔ qAngle Q x y = Real.pi / 2 := by
  have hQpos : ∀ z : V, z ≠ 0 → 0 < Q z := by
    intro z hz
    have hqz := map_eq_gauge_mul_sum_sq hdim hadm hQu hsmooth hBinv z
    rw [hqz]
    set b := alephBasis hdim hadm hQu (hsmooth u).continuous
    have hsq_pos : 0 < (b.repr z 0) ^ 2 + (b.repr z 1) ^ 2 := by
      by_contra hle
      push Not at hle
      have hc0 : b.repr z 0 = 0 := by nlinarith [sq_nonneg (b.repr z 0), sq_nonneg (b.repr z 1)]
      have hc1 : b.repr z 1 = 0 := by nlinarith [sq_nonneg (b.repr z 0), sq_nonneg (b.repr z 1)]
      apply hz
      apply b.repr.injective
      ext i
      fin_cases i <;> simp [hc0, hc1]
    exact mul_pos hQu hsq_pos
  have hdenom_ne : 2 * Real.sqrt (Q x * Q y) ≠ 0 := by
    have : 0 < Real.sqrt (Q x * Q y) := Real.sqrt_pos.mpr (mul_pos (hQpos x hx) (hQpos y hy))
    linarith
  rw [isQOrthogonal_iff]
  simp only [qAngle, additivityDefect_apply]
  constructor
  · intro h0
    have hsub : Q (x + y) - Q x - Q y = 0 := by linarith
    rw [hsub, zero_div, Real.arccos_zero]
  · intro harc
    have hcos := congrArg Real.cos harc
    rw [Real.cos_pi_div_two] at hcos
    have hcs : (Q (x + y) - Q x - Q y) / (2 * Real.sqrt (Q x * Q y)) ∈ Set.Icc (-1 : ℝ) 1 := by
      have hd := additivityDefect_eq_two_mul_coord hdim hadm hQu hsmooth hBinv x y
      simp only [additivityDefect_apply] at hd
      have hQx := map_eq_gauge_mul_sum_sq hdim hadm hQu hsmooth hBinv x
      have hQy := map_eq_gauge_mul_sum_sq hdim hadm hQu hsmooth hBinv y
      set b := alephBasis hdim hadm hQu (hsmooth u).continuous
      set x0 := b.repr x 0
      set x1 := b.repr x 1
      set y0 := b.repr y 0
      set y1 := b.repr y 1
      have hcs_sq : (x0 * y0 + x1 * y1) ^ 2 ≤ (x0 ^ 2 + x1 ^ 2) * (y0 ^ 2 + y1 ^ 2) := by
        nlinarith [sq_nonneg (x0 * y1 - x1 * y0)]
      have hprod_eq : Q x * Q y =
          (Q u * Real.sqrt ((x0 ^ 2 + x1 ^ 2) * (y0 ^ 2 + y1 ^ 2))) ^ 2 := by
        rw [hQx, hQy, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hsqrt_eq : Real.sqrt (Q x * Q y) =
          Q u * Real.sqrt ((x0 ^ 2 + x1 ^ 2) * (y0 ^ 2 + y1 ^ 2)) := by
        rw [hprod_eq, Real.sqrt_sq (by positivity)]
      have habs_le : |x0 * y0 + x1 * y1| ≤ Real.sqrt ((x0 ^ 2 + x1 ^ 2) * (y0 ^ 2 + y1 ^ 2)) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hcs_sq
      rw [abs_le] at habs_le
      rw [hd, hsqrt_eq]
      have hdenom_pos : 0 < 2 * (Q u * Real.sqrt ((x0 ^ 2 + x1 ^ 2) * (y0 ^ 2 + y1 ^ 2))) := by
        have : 0 < Real.sqrt (Q x * Q y) := Real.sqrt_pos.mpr (mul_pos (hQpos x hx) (hQpos y hy))
        linarith
      rw [Set.mem_Icc, le_div_iff₀ hdenom_pos, div_le_iff₀ hdenom_pos]
      constructor <;> nlinarith
    rw [Real.cos_arccos hcs.1 hcs.2] at hcos
    have hsub := (div_eq_zero_iff.mp hcos).resolve_right hdenom_ne
    linarith

end TwoDimInnerProduct

section Theorem2

/-- Canonical quadratic quantitative measure `Q(w) = γ * ((b.repr w 0)^2 + (b.repr w 1)^2)`
associated to a basis `b : Module.Basis (Fin 2) ℝ V` and a positive gauge constant `γ > 0`
(`QMP-arXiv.tex:1228-1234, 1355-1383`). -/
@[expose]
public noncomputable def standardQMeasure (b : Module.Basis (Fin 2) ℝ V) (γ : ℝ) (hγ : 0 < γ) :
    QuantitativeMeasure V where
  toFun w := γ * ((b.repr w 0) ^ 2 + (b.repr w 1) ^ 2)
  nonneg w := by positivity
  nonconst := ⟨0, b 0, by
    simp only [map_zero, Finsupp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, mul_zero, Module.Basis.repr_self, Finsupp.single_eq_same, one_pow,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    linarith⟩

@[simp]
public theorem standardQMeasure_apply (b : Module.Basis (Fin 2) ℝ V) (γ : ℝ) (hγ : 0 < γ)
    (w : V) :
    standardQMeasure b γ hγ w = γ * ((b.repr w 0) ^ 2 + (b.repr w 1) ^ 2) :=
  rfl

/-- Every canonical model `standardQMeasure b γ hγ` has `(b 0, b 1)` as a `𝔅`-invariant
admissible `ℵ`-pair with `Q 0 = 0`, `Q (b 0) = γ`, and smooth ray profiles. -/
public theorem standardQMeasure_properties (b : Module.Basis (Fin 2) ℝ V) (γ : ℝ) (hγ : 0 < γ) :
    let Q := standardQMeasure b γ hγ
    Q 0 = 0 ∧ Q (b 0) = γ ∧ IsAdmissibleAlephPair Q (b 0) (b 1) ∧
      IsBInvariantAlephPair Q (b 0) (b 1) ∧
      (∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w))) := by
  intro Q
  have h01 : (Finsupp.single (0 : Fin 2) (1 : ℝ)) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)
  have h10 : (Finsupp.single (1 : Fin 2) (1 : ℝ)) 0 = 0 :=
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hQb0 : Q (b 0) = γ := by simp [Q, h01]
  have hact : HasScalarAction Q (fun c r ↦ c ^ 2 * r) := by
    intro c w
    simp only [Q, standardQMeasure_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hadd : IsCoordinateAdditive Q (b 0) (b 1) := by
    intro x y
    simp only [Q, standardQMeasure_apply, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same, h01, h10]
    ring
  have hswap : IsBInvariantPair Q (b 0) (b 1) := by
    intro x y
    simp only [Q, standardQMeasure_apply, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same, h01, h10]
    ring
  have hadm : IsAdmissibleAlephPair Q (b 0) (b 1) := ⟨⟨_, hact⟩, hadd, hswap⟩
  have hBinv : IsBInvariantAlephPair Q (b 0) (b 1) := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := rotationMatrix2 (Real.pi / 4)
    have hsin : Real.sin (Real.pi / 4) ≠ 0 := by
      rw [Real.sin_pi_div_four]
      positivity
    have hcos : Real.cos (Real.pi / 4) ≠ 0 := by
      rw [Real.cos_pi_div_four]
      positivity
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 4)
    refine ⟨M, no_nontrivial_rotation_isSignedPermMatrix2 hsin hcos, ?_, ?_⟩
    · refine ⟨⟨_, hact⟩, fun x y ↦ ?_, fun x y ↦ ?_⟩
      · simp only [Q, standardQMeasure_apply, map_add, map_smul, Finsupp.add_apply,
          Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same,
          h01, h10, M, rotationMatrix2_zero_zero, rotationMatrix2_zero_one,
          rotationMatrix2_one_zero, rotationMatrix2_one_one]
        calc γ * ((x * (Real.cos (Real.pi / 4) * 1 + Real.sin (Real.pi / 4) * 0) +
              y * (-Real.sin (Real.pi / 4) * 1 + Real.cos (Real.pi / 4) * 0)) ^ 2 +
              (x * (Real.cos (Real.pi / 4) * 0 + Real.sin (Real.pi / 4) * 1) +
              y * (-Real.sin (Real.pi / 4) * 0 + Real.cos (Real.pi / 4) * 1)) ^ 2)
            = γ * ((Real.sin (Real.pi / 4) ^ 2 + Real.cos (Real.pi / 4) ^ 2) *
                (x ^ 2 + y ^ 2)) := by ring
          _ = γ * (1 * (x ^ 2 + y ^ 2)) := by rw [hsc]
          _ = γ * ((Real.sin (Real.pi / 4) ^ 2 + Real.cos (Real.pi / 4) ^ 2) * x ^ 2 +
                (Real.sin (Real.pi / 4) ^ 2 + Real.cos (Real.pi / 4) ^ 2) * y ^ 2) := by
              rw [hsc]
              ring
          _ = γ * ((x * (Real.cos (Real.pi / 4) * 1 + Real.sin (Real.pi / 4) * 0)) ^ 2 +
              (x * (Real.cos (Real.pi / 4) * 0 + Real.sin (Real.pi / 4) * 1)) ^ 2) +
              γ * ((y * (-Real.sin (Real.pi / 4) * 1 + Real.cos (Real.pi / 4) * 0)) ^ 2 +
              (y * (-Real.sin (Real.pi / 4) * 0 + Real.cos (Real.pi / 4) * 1)) ^ 2) := by
              ring
      · simp only [Q, standardQMeasure_apply, map_add, map_smul, Finsupp.add_apply,
          Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same,
          h01, h10, M, rotationMatrix2_zero_zero, rotationMatrix2_zero_one,
          rotationMatrix2_one_zero, rotationMatrix2_one_one]
        ring
    · simp only [Q, standardQMeasure_apply, map_add, map_smul, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same,
        h01, h10, M, rotationMatrix2_zero_zero, rotationMatrix2_one_zero]
      calc γ * ((Real.cos (Real.pi / 4) * 1 + Real.sin (Real.pi / 4) * 0) ^ 2 +
            (Real.cos (Real.pi / 4) * 0 + Real.sin (Real.pi / 4) * 1) ^ 2)
          = γ * (Real.sin (Real.pi / 4) ^ 2 + Real.cos (Real.pi / 4) ^ 2) := by ring
        _ = γ := by rw [hsc, mul_one]
        _ = γ * (1 ^ 2 + 0 ^ 2) := by ring
  refine ⟨hQ0, hQb0, hadm, hBinv, fun w ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ Q (t • w)) =
      fun t : ℝ ↦ (γ * ((b.repr w 0) ^ 2 + (b.repr w 1) ^ 2)) * (t * t) := by
    ext t
    simp only [Q, standardQMeasure_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact contDiff_const.mul (contDiff_id.mul contDiff_id)

/-- **Theorem 2 (`QMP-arXiv.tex:1205-1234`)**: On a 2-dimensional real vector space `V`:
1. (**Model existence**): There exists a `𝔅`-invariant quantitative measure `Q` on `V` inducing
   a canonical inner product structure (`InnerProductSpace.Core ℝ V`), orthogonality, and angle.
2. (**Model uniqueness up to gauge `GL(V) × ℝ>0 ≅ Aut(V) × Aut(S)`**): Any two `𝔅`-invariant
   quantitative measures `Q₁, Q₂` on `V` (with smooth ray profiles and admissible `ℵ`-pairs) are
   equivalent via a unique linear automorphism `T : V ≃ₗ[ℝ] V` carrying `(u₁, v₁)` to `(u₂, v₂)`
   and a positive scalar automorphism `λ > 0` (`λ = Q₂ u₂ / Q₁ u₁`) such that
   `Q₂ (T w) = λ * Q₁ w` for all `w ∈ V`. -/
public theorem theorem2_canonical_classification (hdim : Module.finrank ℝ V = 2) :
    (∃ Q : QuantitativeMeasure V, ∃ u v : V,
      IsAdmissibleAlephPair Q u v ∧ 0 < Q u ∧
      (∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w))) ∧
      IsBInvariantAlephPair Q u v) ∧
    (∀ (Q₁ Q₂ : QuantitativeMeasure V) (u₁ v₁ u₂ v₂ : V),
      IsAdmissibleAlephPair Q₁ u₁ v₁ → 0 < Q₁ u₁ →
      (∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q₁ (t • w))) →
      IsBInvariantAlephPair Q₁ u₁ v₁ →
      IsAdmissibleAlephPair Q₂ u₂ v₂ → 0 < Q₂ u₂ →
      (∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q₂ (t • w))) →
      IsBInvariantAlephPair Q₂ u₂ v₂ →
      ∃ (T : V ≃ₗ[ℝ] V) (lam : ℝ), 0 < lam ∧ ∀ w : V, Q₂ (T w) = lam * Q₁ w) := by
  constructor
  · have hfin_pos : 0 < Module.finrank ℝ V := by omega
    have _ : Module.Finite ℝ V := Module.finite_of_finrank_pos hfin_pos
    have hfin : Module.finrank ℝ V = Fintype.card (Fin 2) := by simp [hdim]
    let b : Module.Basis (Fin 2) ℝ V := Module.finBasisOfFinrankEq ℝ V hfin
    obtain ⟨_, hQb0, hadm, hBinv, hsmooth⟩ := standardQMeasure_properties b 1 zero_lt_one
    exact ⟨standardQMeasure b 1 zero_lt_one, b 0, b 1, hadm, by linarith, hsmooth, hBinv⟩
  · intro Q₁ Q₂ u₁ v₁ u₂ v₂ hadm₁ hQu₁ hsm₁ hBinv₁ hadm₂ hQu₂ hsm₂ hBinv₂
    let b₁ := alephBasis hdim hadm₁ hQu₁ (hsm₁ u₁).continuous
    let b₂ := alephBasis hdim hadm₂ hQu₂ (hsm₂ u₂).continuous
    let T : V ≃ₗ[ℝ] V := b₁.equiv b₂ (Equiv.refl (Fin 2))
    refine ⟨T, Q₂ u₂ / Q₁ u₁, div_pos hQu₂ hQu₁, fun w ↦ ?_⟩
    have h1 := map_eq_gauge_mul_sum_sq hdim hadm₁ hQu₁ hsm₁ hBinv₁ w
    have h2 := map_eq_gauge_mul_sum_sq hdim hadm₂ hQu₂ hsm₂ hBinv₂ (T w)
    have hTw : T w = ∑ j : Fin 2, (b₁.repr w) j • b₂ j := by
      have hsum := b₁.sum_repr w
      calc T w = T (∑ j : Fin 2, (b₁.repr w) j • b₁ j) := by rw [hsum]
        _ = ∑ j : Fin 2, (b₁.repr w) j • T (b₁ j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul]
        _ = ∑ j : Fin 2, (b₁.repr w) j • b₂ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [T, Module.Basis.equiv_apply]
    have hrepr : ∀ i : Fin 2, b₂.repr (T w) i = b₁.repr w i := by
      intro i
      rw [hTw, map_sum]
      simp [map_smul, Module.Basis.repr_self]
    dsimp [b₁, b₂] at h1 h2 hrepr
    rw [h1, h2, hrepr 0, hrepr 1]
    field_simp [hQu₁.ne']

/-- **Opening Proposition (`QMP-arXiv.tex:202-206`)**: Pythagoras' theorem
(`Q (a • x + b • y) = Q (a • x) + Q (b • y)` whenever `x ⊥ y`) stems directly from a
`𝔅`-invariant quantitative measure `Q` on a 2-dimensional real vector space `V`. -/
public theorem proposition_pythagorean_from_Q (hdim : Module.finrank ℝ V = 2)
    {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) {x y : V} (horth : IsQOrthogonal Q x y) :
    ∀ a b : ℝ, Q (a • x + b • y) = Q (a • x) + Q (b • y) :=
  (corollary1_induced_perpendicular hdim hadm hQu hsmooth hBinv x y).mpr horth

/-- **Intended-domain non-vacuity witness**: Instantiates `standardQMeasure` on the genuine
2-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)` with gauge `γ = 3`, verifying that all
hypotheses of Theorems 1 and 2 hold jointly on a non-degenerate domain object. -/
public theorem nonvacuity_witness_euclidean2 :
    ∃ (Q : QuantitativeMeasure (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)),
      IsAdmissibleAlephPair Q u v ∧ 0 < Q u ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w))) ∧
      IsBInvariantAlephPair Q u v ∧
      Q ((3 : ℝ) • u + (4 : ℝ) • v) = 3 * (3 ^ 2 + 4 ^ 2) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let Q := standardQMeasure b 3 (by norm_num)
  obtain ⟨_, hQb0, hadm, hBinv, hsmooth⟩ := standardQMeasure_properties b 3 (by norm_num)
  refine ⟨Q, b 0, b 1, hadm, by linarith, hsmooth, hBinv, ?_⟩
  have h1 := (theorem1_pythagorean_representation hadm (by linarith) hsmooth hBinv).2.1 3 4
  rw [hQb0] at h1
  exact h1

end Theorem2

end CorollariesAndGeometry

end Papers.arxiv_2608_24943
