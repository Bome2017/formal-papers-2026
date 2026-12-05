module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum, II", arXiv:2610.19545, https://arxiv.org/abs/2610.19545. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19545.FiniteScaling

import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.BownikLondner
import PaperLib.Analysis.Fourier.CyclicPlancherel

/-!
# Finite Angle Selection (`arXiv:2610.19545v1`, Section 4)

Formalization of the finite-dimensional angle selection argument from James Tian, *Normalized
Orbit Frames and Essential Spectrum, II* (`arXiv:2610.19545v1`):

1. Finite modulated orbit vectors `x_n = (a_1(n) e^{i n θ_1}, …, a_K(n) e^{i n θ_K})` in `ℂ^K`,
   their Euclidean norms, Bessel bound, diagonal frame-operator entries, and identification with
   `finiteNormalizedOrbit`, proved under standard Lean axioms.
2. Equivalence between the self-adjoint operator-norm perturbation bound `‖S - Q • id‖ ≤ δ` and
   two-sided `(Q - δ, Q + δ)` frame bounds for any finite Bessel family on a complex Hilbert
   space, proved under standard Lean axioms.
3. Uniform finite angle selection for row-unit, column-`Q` real arrays via discrete Fourier
   candidate blocks on `ZMod (Q * K)` and the Bownik–Londner syndetic Riesz selector theorem
   (`InnerProductSpace.bownikLondner_selector_nat_factor`, proved in `PaperLib` under standard
   Lean axioms), together with finite normalized-orbit frame synthesis combining matrix scaling
   with angle selection.

## Main declarations

* `Papers.arxiv_2610_19545.finiteModulatedOrbit`,
  `Papers.arxiv_2610_19545.finiteModulatedOrbit_def`,
  `Papers.arxiv_2610_19545.finiteModulatedOrbit_apply`.
* `Papers.arxiv_2610_19545.norm_finiteModulatedOrbit_sq`,
  `Papers.arxiv_2610_19545.norm_finiteModulatedOrbit_eq_one`,
  `Papers.arxiv_2610_19545.isBesselFamily_finiteModulatedOrbit`,
  `Papers.arxiv_2610_19545.inner_single_frameCLM_finiteModulatedOrbit_self`,
  `Papers.arxiv_2610_19545.finiteModulatedOrbit_eq_finiteNormalizedOrbit`.
* `Papers.arxiv_2610_19545.frameBounds_iff_norm_frameCLM_sub_le`.
* `Papers.arxiv_2610_19545.prop_4_1`,
  `Papers.arxiv_2610_19545.prop_4_1_frameCLM_norm_le`,
  `Papers.arxiv_2610_19545.exists_finiteNormalizedOrbit_isHilbertFrame`.

## Source correspondence

From `orbit2.tex`, Section 4:

* Equations (4.1)–(4.2): `finiteModulatedOrbit`,
  `norm_finiteModulatedOrbit_sq`, `norm_finiteModulatedOrbit_eq_one`,
  `isBesselFamily_finiteModulatedOrbit`, `inner_single_frameCLM_finiteModulatedOrbit_self`,
  `finiteModulatedOrbit_eq_finiteNormalizedOrbit` (proved under standard Lean axioms).
* Equation (4.3) and operator-norm equivalence:
  `frameBounds_iff_norm_frameCLM_sub_le` (proved under standard Lean axioms).
* Proposition 4.1: `prop_4_1`, `prop_4_1_frameCLM_norm_le` (proved under standard Lean axioms
  using `InnerProductSpace.bownikLondner_selector_nat_factor` from `PaperLib`).
* Finite normalized-orbit frame synthesis:
  `exists_finiteNormalizedOrbit_isHilbertFrame` (proved under standard Lean axioms using
  `InnerProductSpace.bownikLondner_selector_nat_factor` from `PaperLib`).
-/

public section

open InnerProductSpace
open scoped Function InnerProductSpace ZMod

namespace Papers.arxiv_2610_19545

/-! ### Finite modulated orbit vectors and basic identities -/

section FiniteModulatedOrbit

/-- Finite modulated orbit vector `x_n = (a_1(n) e^{i n θ_1}, …, a_K(n) e^{i n θ_K})` in `ℂ^K`
associated to an amplitude array `a : Fin K → Fin N → ℝ` and angles `θ : Fin K → ℝ`. -/
noncomputable def finiteModulatedOrbit {K N : ℕ} (a : Fin K → Fin N → ℝ)
    (θ : Fin K → ℝ) (n : Fin N) : EuclideanSpace ℂ (Fin K) :=
  WithLp.toLp 2 fun j ↦
    ((a j n : ℝ) : ℂ) * Complex.exp ((n.1 : ℂ) * (θ j : ℂ) * Complex.I)

/-- Definitional equation for `finiteModulatedOrbit`. -/
theorem finiteModulatedOrbit_def {K N : ℕ} (a : Fin K → Fin N → ℝ) (θ : Fin K → ℝ) :
    finiteModulatedOrbit a θ = fun n ↦
      WithLp.toLp 2 fun j ↦
        ((a j n : ℝ) : ℂ) * Complex.exp ((n.1 : ℂ) * (θ j : ℂ) * Complex.I) := by
  rfl

/-- Coordinate evaluation formula for `finiteModulatedOrbit`. -/
@[simp, grind =]
theorem finiteModulatedOrbit_apply {K N : ℕ} (a : Fin K → Fin N → ℝ)
    (θ : Fin K → ℝ) (n : Fin N) (j : Fin K) :
    finiteModulatedOrbit a θ n j =
      ((a j n : ℝ) : ℂ) * Complex.exp ((n.1 : ℂ) * (θ j : ℂ) * Complex.I) := by
  rfl

private lemma norm_finiteModulatedOrbit_coord_sq {K N : ℕ} (a : Fin K → Fin N → ℝ)
    (θ : Fin K → ℝ) (n : Fin N) (j : Fin K) :
    ‖finiteModulatedOrbit a θ n j‖ ^ 2 = a j n ^ 2 := by
  rw [finiteModulatedOrbit_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp ((n.1 : ℂ) * (θ j : ℂ) * Complex.I)‖ = 1 := by
    have harg : (n.1 : ℂ) * (θ j : ℂ) * Complex.I = (((n.1 : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by
      push_cast; rfl
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, sq_abs]

/-- Squared Euclidean norm of `finiteModulatedOrbit a θ n` equals `∑ j, a j n ^ 2`. -/
theorem norm_finiteModulatedOrbit_sq {K N : ℕ} (a : Fin K → Fin N → ℝ)
    (θ : Fin K → ℝ) (n : Fin N) :
    ‖finiteModulatedOrbit a θ n‖ ^ 2 = ∑ j : Fin K, a j n ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ norm_finiteModulatedOrbit_coord_sq a θ n j

/-- When the `n`-th amplitude column has unit `ℓ²` norm, `finiteModulatedOrbit a θ n` is a unit
vector in `ℂ^K` for every choice of angles `θ`. -/
theorem norm_finiteModulatedOrbit_eq_one {K N : ℕ} {a : Fin K → Fin N → ℝ}
    (θ : Fin K → ℝ) {n : Fin N} (hn : ∑ j : Fin K, a j n ^ 2 = 1) :
    ‖finiteModulatedOrbit a θ n‖ = 1 := by
  have hsq : ‖finiteModulatedOrbit a θ n‖ ^ 2 = 1 :=
    (norm_finiteModulatedOrbit_sq a θ n).trans hn
  nlinarith [norm_nonneg (finiteModulatedOrbit a θ n)]

/-- Every row-normalized finite modulated orbit family of length `N` is an `N`-Bessel family in
`ℂ^K`. -/
theorem isBesselFamily_finiteModulatedOrbit {K N : ℕ} {a : Fin K → Fin N → ℝ}
    (ha : ∀ n : Fin N, ∑ j : Fin K, a j n ^ 2 = 1) (θ : Fin K → ℝ) :
    IsBesselFamily ℂ (finiteModulatedOrbit a θ) (N : ℝ) := by
  rw [isBesselFamily_iff]
  refine ⟨Nat.cast_nonneg N, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype]
  calc ∑ n : Fin N, ‖⟪finiteModulatedOrbit a θ n, x⟫_ℂ‖ ^ 2
      ≤ ∑ _n : Fin N, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hcs : ‖⟪finiteModulatedOrbit a θ n, x⟫_ℂ‖ ≤ ‖x‖ := by
          simpa [norm_finiteModulatedOrbit_eq_one θ (ha n), one_mul] using
            norm_inner_le_norm (finiteModulatedOrbit a θ n) x
        exact sq_le_sq.mpr (by simpa [abs_norm] using hcs)
    _ = (N : ℝ) * ‖x‖ ^ 2 := by simp

/-- Under the column-sum identity `∑ n, a j n ^ 2 = Q`, the `j`-th diagonal entry of the frame
operator of `finiteModulatedOrbit a θ` equals `Q`, independently of `θ`. -/
theorem inner_single_frameCLM_finiteModulatedOrbit_self {K N : ℕ} {a : Fin K → Fin N → ℝ}
    {θ : Fin K → ℝ} {B : ℝ} (hv : IsBesselFamily ℂ (finiteModulatedOrbit a θ) B)
    {j : Fin K} {Q : ℝ} (hcol : ∑ n : Fin N, a j n ^ 2 = Q) :
    ⟪EuclideanSpace.single j (1 : ℂ),
      hv.frameCLM (EuclideanSpace.single j (1 : ℂ))⟫_ℂ = (Q : ℂ) := by
  have hself := hv.inner_frameCLM_self (EuclideanSpace.single j (1 : ℂ))
  rw [tsum_fintype] at hself
  have hsum : (∑ n : Fin N,
      ‖⟪finiteModulatedOrbit a θ n, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2) = Q := by
    rw [← hcol]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj]
    exact norm_finiteModulatedOrbit_coord_sq a θ n j
  rw [← inner_conj_symm, hself, hsum]
  simp

/-- When `a j n` is the normalized moment amplitude associated to `g` and `r`,
`finiteModulatedOrbit a θ n` coincides with `finiteNormalizedOrbit g r θ n.1`. -/
theorem finiteModulatedOrbit_eq_finiteNormalizedOrbit {K N : ℕ} {a : Fin K → Fin N → ℝ}
    {g r : Fin K → ℝ} (θ : Fin K → ℝ) {n : Fin N}
    (ha : ∀ j : Fin K,
      a j n = g j * r j ^ n.1 / Real.sqrt (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n.1))) :
    finiteModulatedOrbit a θ n = finiteNormalizedOrbit g r θ n.1 := by
  ext j
  simp [ha j]

end FiniteModulatedOrbit

/-! ### Self-adjoint frame-operator perturbation equivalence -/

section FramePerturbation

private lemma re_inner_selfAdjoint_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (u v : H) :
    RCLike.re ⟪A v, u⟫_ℂ = RCLike.re ⟪A u, v⟫_ℂ := by
  have hadj : A.adjoint = A := by
    simpa [ContinuousLinearMap.star_eq_adjoint] using hA.star_eq
  calc RCLike.re ⟪A v, u⟫_ℂ
      = RCLike.re (starRingEnd ℂ ⟪u, A v⟫_ℂ) := by rw [inner_conj_symm]
    _ = RCLike.re ⟪u, A v⟫_ℂ := RCLike.conj_re _
    _ = RCLike.re ⟪u, A.adjoint v⟫_ℂ := by rw [hadj]
    _ = RCLike.re ⟪A u, v⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_right]

private lemma four_mul_re_inner_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (u v : H) :
    4 * RCLike.re ⟪A u, v⟫_ℂ =
      RCLike.re ⟪A (u + v), u + v⟫_ℂ - RCLike.re ⟪A (u - v), u - v⟫_ℂ := by
  have h1 : ⟪A (u + v), u + v⟫_ℂ = ⟪A u, u⟫_ℂ + ⟪A u, v⟫_ℂ + ⟪A v, u⟫_ℂ + ⟪A v, v⟫_ℂ := by
    simp only [map_add, inner_add_left, inner_add_right]
    ring
  have h2 : ⟪A (u - v), u - v⟫_ℂ = ⟪A u, u⟫_ℂ - ⟪A u, v⟫_ℂ - ⟪A v, u⟫_ℂ + ⟪A v, v⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  have hsym := re_inner_selfAdjoint_symm hA u v
  rw [h1, h2]
  simp only [map_add, map_sub, hsym]
  ring

private lemma opNorm_le_of_isSelfAdjoint_re_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} {δ : ℝ}
    (hA : IsSelfAdjoint A) (hδ : 0 ≤ δ)
    (hquad : ∀ h : H, |RCLike.re ⟪A h, h⟫_ℂ| ≤ δ * ‖h‖ ^ 2) :
    ‖A‖ ≤ δ := by
  refine A.opNorm_le_bound hδ fun h ↦ ?_
  by_cases hh : h = 0
  · simp [hh]
  by_cases hAh : A h = 0
  · rw [hAh, norm_zero]
    exact mul_nonneg hδ (norm_nonneg h)
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hAh_pos : 0 < ‖A h‖ := norm_pos_iff.mpr hAh
  let u : H := ((‖h‖⁻¹ : ℝ) : ℂ) • h
  let v : H := ((‖A h‖⁻¹ : ℝ) : ℂ) • A h
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hh_pos.ne']
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hAh_pos.ne']
  have hre_uv : RCLike.re ⟪A u, v⟫_ℂ = ‖h‖⁻¹ * ‖A h‖ := by
    have hinner : ⟪A u, v⟫_ℂ = (((‖h‖⁻¹ * ‖A h‖ : ℝ) : ℂ)) := by
      dsimp only [u, v]
      rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        Complex.conj_ofReal]
      simp only [RCLike.ofReal_eq_complex_ofReal]
      push_cast
      field_simp [hAh_pos.ne']
    rw [hinner]
    simp
  have hpol := four_mul_re_inner_selfAdjoint hA u v
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
    have hp := parallelogram_law_with_norm ℂ u v
    nlinarith [hu_norm, hv_norm]
  have hsum_le :
      RCLike.re ⟪A (u + v), u + v⟫_ℂ - RCLike.re ⟪A (u - v), u - v⟫_ℂ ≤ 4 * δ := by
    have hp := (le_abs_self _).trans (hquad (u + v))
    have hm := (neg_le_abs _).trans (hquad (u - v))
    calc RCLike.re ⟪A (u + v), u + v⟫_ℂ - RCLike.re ⟪A (u - v), u - v⟫_ℂ
        ≤ δ * ‖u + v‖ ^ 2 + δ * ‖u - v‖ ^ 2 := by linarith
      _ = δ * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by ring
      _ = 4 * δ := by rw [hpar]; ring
  have hbound : 4 * (‖h‖⁻¹ * ‖A h‖) ≤ 4 * δ := by
    linarith [hpol, hre_uv, hsum_le]
  have hinv_le : ‖h‖⁻¹ * ‖A h‖ ≤ δ := by linarith
  calc ‖A h‖ = ‖h‖ * (‖h‖⁻¹ * ‖A h‖) := by field_simp [hh_pos.ne']
    _ ≤ ‖h‖ * δ := mul_le_mul_of_nonneg_left hinv_le hh_pos.le
    _ = δ * ‖h‖ := mul_comm _ _

/-- For any finite Bessel family `x : ι → H` in a complex Hilbert space `H` and any `δ ≥ 0`, the
operator-norm bound `‖hv.frameCLM - Q • id‖ ≤ δ` holds if and only if `x` satisfies the two-sided
quadratic bounds `(Q - δ) ‖h‖² ≤ ∑ i, ‖⟪x i, h⟫‖² ≤ (Q + δ) ‖h‖²` for all `h : H`. -/
theorem frameBounds_iff_norm_frameCLM_sub_le {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : ι → H} {B Q δ : ℝ} (hv : IsBesselFamily ℂ x B) (hδ : 0 ≤ δ) :
    ‖hv.frameCLM - Q • ContinuousLinearMap.id ℂ H‖ ≤ δ ↔
      ∀ h : H,
        (Q - δ) * ‖h‖ ^ 2 ≤ ∑ i : ι, ‖⟪x i, h⟫_ℂ‖ ^ 2 ∧
        ∑ i : ι, ‖⟪x i, h⟫_ℂ‖ ^ 2 ≤ (Q + δ) * ‖h‖ ^ 2 := by
  let A : H →L[ℂ] H := hv.frameCLM - Q • ContinuousLinearMap.id ℂ H
  have hcoe : Q • ContinuousLinearMap.id ℂ H = (Q : ℂ) • ContinuousLinearMap.id ℂ H := by
    ext y
    simp
  have hre : ∀ h : H, RCLike.re ⟪A h, h⟫_ℂ = (∑ i : ι, ‖⟪x i, h⟫_ℂ‖ ^ 2) - Q * ‖h‖ ^ 2 := by
    intro h
    change RCLike.re ⟪hv.frameCLM h - (Q • ContinuousLinearMap.id ℂ H) h, h⟫_ℂ = _
    rw [hcoe, inner_sub_left, map_sub, hv.re_inner_frameCLM_self, tsum_fintype]
    change (∑ i : ι, ‖⟪x i, h⟫_ℂ‖ ^ 2) - Complex.re ⟪(Q : ℂ) • h, h⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) h
  constructor
  · intro hnorm h
    have hcs : |RCLike.re ⟪A h, h⟫_ℂ| ≤ δ * ‖h‖ ^ 2 := by
      calc |RCLike.re ⟪A h, h⟫_ℂ|
          ≤ ‖⟪A h, h⟫_ℂ‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖A h‖ * ‖h‖ := norm_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (A.le_opNorm h) (norm_nonneg h)
        _ ≤ (δ * ‖h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm (norm_nonneg h)) (norm_nonneg h)
        _ = δ * ‖h‖ ^ 2 := by ring
    rw [hre h, abs_le] at hcs
    constructor <;> linarith
  · intro hbounds
    have hA_sa : IsSelfAdjoint A := by
      have hid_sa : IsSelfAdjoint (Q • ContinuousLinearMap.id ℂ H) := by
        rw [hcoe, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
        ext u
        refine ext_inner_right ℂ fun v ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪u, (Q : ℂ) • v⟫_ℂ = ⟪(Q : ℂ) • u, v⟫_ℂ
        rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal]
      exact hv.isSelfAdjoint_frameCLM.sub hid_sa
    refine opNorm_le_of_isSelfAdjoint_re_inner_le hA_sa hδ fun h ↦ ?_
    rw [hre h, abs_le]
    obtain ⟨hl, hu⟩ := hbounds h
    constructor <;> linarith

end FramePerturbation

/-! ### Finite angle selection via discrete Fourier blocks and syndetic Riesz selectors -/

section AngleSelection

private def finZModEquiv (L : ℕ) [NeZero L] : Fin L ≃ ZMod L where
  toFun n := (n.1 : ZMod L)
  invFun m := ⟨m.val, ZMod.val_lt m⟩
  left_inv n := by
    ext
    exact ZMod.val_natCast_of_lt n.2
  right_inv m := ZMod.natCast_zmod_val m

private lemma stdAddChar_neg_natCast_mul {L : ℕ} [NeZero L] (n : ℕ) (l : ZMod L) :
    ZMod.stdAddChar (-((n : ZMod L) * l)) =
      Complex.exp (-((n : ℂ) * ((2 * Real.pi * (l.val : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  have hcast : (-((n : ZMod L) * l)) = (((-((n : ℤ) * (l.val : ℤ)) : ℤ) : ZMod L)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private noncomputable def dftCandidate {K Q : ℕ} (a : Fin K → Fin (Q * K) → ℝ)
    [NeZero (Q * K)] (p : Fin K × ZMod (Q * K)) : EuclideanSpace ℂ (ZMod (Q * K)) :=
  WithLp.toLp 2 fun m : ZMod (Q * K) ↦
    ((((Real.sqrt (Q : ℝ))⁻¹ * a p.1 ⟨m.val, ZMod.val_lt m⟩ : ℝ) : ℂ) *
      ZMod.stdAddChar (-(m * p.2)))

private lemma norm_dftCandidate_eq_one {K Q : ℕ} (hQ : 0 < Q) [NeZero (Q * K)]
    {a : Fin K → Fin (Q * K) → ℝ}
    (ha_col : ∀ j : Fin K, ∑ n : Fin (Q * K), a j n ^ 2 = (Q : ℝ))
    (p : Fin K × ZMod (Q * K)) :
    ‖dftCandidate a p‖ = 1 := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hsq : ‖dftCandidate a p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ m : ZMod (Q * K),
        ‖dftCandidate a p m‖ ^ 2 = (Q : ℝ)⁻¹ * a p.1 ⟨m.val, ZMod.val_lt m⟩ ^ 2 := by
      intro m
      dsimp only [dftCandidate]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hchar : ‖ZMod.stdAddChar (-(m * p.2))‖ = 1 := by
        have hm : m = (m.val : ZMod (Q * K)) := (ZMod.natCast_zmod_val m).symm
        rw [hm, stdAddChar_neg_natCast_mul]
        have harg : -((m.val : ℂ) *
            ((2 * Real.pi * (p.2.val : ℝ) / ((Q * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
            (((-((m.val : ℝ) * (2 * Real.pi * (p.2.val : ℝ) / ((Q * K : ℕ) : ℝ)))) : ℝ) : ℂ) *
              Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hchar, mul_one, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hQ_pos.le]
    calc ∑ m : ZMod (Q * K), ‖dftCandidate a p m‖ ^ 2
        = ∑ m : ZMod (Q * K), (Q : ℝ)⁻¹ * a p.1 ⟨m.val, ZMod.val_lt m⟩ ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ hcoord m
      _ = (Q : ℝ)⁻¹ * ∑ m : ZMod (Q * K), a p.1 ⟨m.val, ZMod.val_lt m⟩ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (Q : ℝ)⁻¹ * ∑ n : Fin (Q * K), a p.1 n ^ 2 := by
          congr 1
          exact (Fintype.sum_equiv (finZModEquiv (Q * K)) _ _ fun n ↦ by
            simp [finZModEquiv, ZMod.val_natCast_of_lt n.2]).symm
      _ = 1 := by rw [ha_col p.1, inv_mul_cancel₀ hQ_pos.ne']
  nlinarith [norm_nonneg (dftCandidate a p)]

private lemma conj_stdAddChar {L : ℕ} [NeZero L] (x : ZMod L) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hx : x = ((x.val : ℤ) : ZMod L) := by simp
  have hnx : -x = ((-(x.val : ℤ) : ℤ) : ZMod L) := by simp
  nth_rw 1 [hx]
  rw [hnx, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    Int.cast_neg, Int.cast_natCast]
  ring

private lemma isBesselFamily_dftCandidate {K Q : ℕ} (hQ : 0 < Q) [NeZero (Q * K)]
    {a : Fin K → Fin (Q * K) → ℝ}
    (ha_row : ∀ n : Fin (Q * K), ∑ j : Fin K, a j n ^ 2 = 1) :
    IsBesselFamily ℂ (dftCandidate a) (K : ℝ) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [isBesselFamily_iff]
  refine ⟨Nat.cast_nonneg K, fun z ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype]
  have hgroup : ∀ j : Fin K,
      ∑ l : ZMod (Q * K), ‖⟪dftCandidate a (j, l), z⟫_ℂ‖ ^ 2 =
        (K : ℝ) * ∑ m : ZMod (Q * K), a j ⟨m.val, ZMod.val_lt m⟩ ^ 2 * ‖z m‖ ^ 2 := by
    intro j
    let f : ZMod (Q * K) → ℂ := fun m ↦ ((a j ⟨m.val, ZMod.val_lt m⟩ : ℝ) : ℂ) * z m
    have hinner : ∀ l : ZMod (Q * K),
        ⟪dftCandidate a (j, l), z⟫_ℂ = (((Real.sqrt (Q : ℝ))⁻¹ : ℝ) : ℂ) * (𝓕 f (-l)) := by
      intro l
      rw [PiLp.inner_apply, ZMod.dft_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [dftCandidate, f]
      rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, conj_stdAddChar,
        neg_neg, smul_eq_mul, mul_neg, neg_neg]
      push_cast
      ring
    calc ∑ l : ZMod (Q * K), ‖⟪dftCandidate a (j, l), z⟫_ℂ‖ ^ 2
        = ∑ l : ZMod (Q * K), (Q : ℝ)⁻¹ * ‖𝓕 f (-l)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hinner l, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
            Real.sq_sqrt hQ_pos.le]
      _ = (Q : ℝ)⁻¹ * ∑ l : ZMod (Q * K), ‖𝓕 f (-l)‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (Q : ℝ)⁻¹ * ∑ k : ZMod (Q * K), ‖𝓕 f k‖ ^ 2 := by
          congr 1
          exact Fintype.sum_equiv (Equiv.neg (ZMod (Q * K))) _ _ fun _ ↦ rfl
      _ = (Q : ℝ)⁻¹ * (((Q * K : ℕ) : ℝ) * ∑ m : ZMod (Q * K), ‖f m‖ ^ 2) := by
          rw [ZMod.sum_norm_dft_sq_eq f]
      _ = (K : ℝ) * ∑ m : ZMod (Q * K), a j ⟨m.val, ZMod.val_lt m⟩ ^ 2 * ‖z m‖ ^ 2 := by
          have hnorm_f : ∀ m : ZMod (Q * K),
              ‖f m‖ ^ 2 = a j ⟨m.val, ZMod.val_lt m⟩ ^ 2 * ‖z m‖ ^ 2 := by
            intro m
            dsimp only [f]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          simp_rw [hnorm_f]
          push_cast
          field_simp [hQ_pos.ne']
  have heq :
      ∑ p : Fin K × ZMod (Q * K), ‖⟪dftCandidate a p, z⟫_ℂ‖ ^ 2 = (K : ℝ) * ‖z‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc ∑ j : Fin K, ∑ l : ZMod (Q * K), ‖⟪dftCandidate a (j, l), z⟫_ℂ‖ ^ 2
        = ∑ j : Fin K, (K : ℝ) * ∑ m : ZMod (Q * K),
            a j ⟨m.val, ZMod.val_lt m⟩ ^ 2 * ‖z m‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ hgroup j
      _ = (K : ℝ) * ∑ m : ZMod (Q * K),
            (∑ j : Fin K, a j ⟨m.val, ZMod.val_lt m⟩ ^ 2) * ‖z m‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul]
      _ = (K : ℝ) * ∑ m : ZMod (Q * K), ‖z m‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [ha_row ⟨m.val, ZMod.val_lt m⟩, one_mul]
      _ = (K : ℝ) * ‖z‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  exact heq.le

/-- For every `ε ∈ (0, 1)`, there exists a positive integer `Q` depending only on `ε` such that
for every `K : ℕ` and every real array `a : Fin K → Fin (Q * K) → ℝ` with unit row sums of squares
and column sums of squares equal to `Q`, there exist angles `θ : Fin K → ℝ` for which
`finiteModulatedOrbit a θ` has frame bounds `Q * (1 - ε)` and `Q * (1 + ε)` on `ℂ^K`. -/
theorem prop_4_1 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ (K : ℕ) (a : Fin K → Fin (Q * K) → ℝ),
        (∀ n : Fin (Q * K), ∑ j : Fin K, a j n ^ 2 = 1) →
        (∀ j : Fin K, ∑ n : Fin (Q * K), a j n ^ 2 = (Q : ℝ)) →
        ∃ θ : Fin K → ℝ,
          ∀ h : EuclideanSpace ℂ (Fin K),
            (Q : ℝ) * (1 - ε) * ‖h‖ ^ 2 ≤
              ∑ n : Fin (Q * K), ‖⟪finiteModulatedOrbit a θ n, h⟫_ℂ‖ ^ 2 ∧
            ∑ n : Fin (Q * K), ‖⟪finiteModulatedOrbit a θ n, h⟫_ℂ‖ ^ 2 ≤
              (Q : ℝ) * (1 + ε) * ‖h‖ ^ 2 := by
  obtain ⟨Q, hQ, hBL⟩ :=
    PaperLib.InnerProductSpace.bownikLondner_selector_nat_factor.{0, 0, 0} hε₀ hε₁
  refine ⟨Q, hQ, fun K a ha_row ha_col ↦ ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨Fin.elim0, fun h ↦ ?_⟩
    have hh : h = 0 := Subsingleton.elim h 0
    simp [hh]
  have hQK_pos : 0 < Q * K := Nat.mul_pos hQ hK
  have : NeZero (Q * K) := ⟨hQK_pos.ne'⟩
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let J : Fin K → Finset (Fin K × ZMod (Q * K)) := fun j ↦ {j} ×ˢ Finset.univ
  have hdisj : Pairwise (Disjoint on J) := by
    intro j₁ j₂ hj_ne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    have h₁ : p.1 = j₁ := Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).1
    have h₂ : p.1 = j₂ := Finset.mem_singleton.mp (Finset.mem_product.mp hp₂).1
    exact hj_ne (h₁.symm.trans h₂)
  have hcard : ∀ j : Fin K, (Q : ℝ) * (K : ℝ) ≤ ((J j).card : ℝ) := by
    intro j
    have hJ : (J j).card = Q * K := by
      simp [J, ZMod.card]
    rw [hJ, Nat.cast_mul]
  obtain ⟨sel, hsel, hriesz⟩ :=
    hBL ℂ hK_pos (norm_dftCandidate_eq_one hQ ha_col) (isBesselFamily_dftCandidate hQ ha_row)
      J hdisj hcard
  have hsel_fst : ∀ j : Fin K, (sel j).1 = j := fun j ↦
    Finset.mem_singleton.mp (Finset.mem_product.mp (hsel j)).1
  let l : Fin K → ZMod (Q * K) := fun j ↦ (sel j).2
  have hsel_eq : ∀ j : Fin K, sel j = (j, l j) := fun j ↦ Prod.ext (hsel_fst j) rfl
  let θ : Fin K → ℝ := fun j ↦ 2 * Real.pi * ((l j).val : ℝ) / ((Q * K : ℕ) : ℝ)
  refine ⟨θ, fun h ↦ ?_⟩
  have hlow := hriesz.le_norm_sum_sq Finset.univ (fun j : Fin K ↦ h j)
  have hhigh := hriesz.norm_sum_sq_le Finset.univ (fun j : Fin K ↦ h j)
  have hh_sq : (∑ j : Fin K, ‖h j‖ ^ 2) = ‖h‖ ^ 2 := (EuclideanSpace.norm_sq_eq h).symm
  rw [hh_sq] at hlow hhigh
  have hsum_ident :
      ∑ n : Fin (Q * K), ‖⟪finiteModulatedOrbit a θ n, h⟫_ℂ‖ ^ 2 =
        (Q : ℝ) * ‖∑ j : Fin K, h j • dftCandidate a (sel j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Fintype.sum_equiv (finZModEquiv (Q * K)) _ _ fun n ↦ ?_
    have hn_coord :
        (∑ j : Fin K, h j • dftCandidate a (sel j)) (finZModEquiv (Q * K) n) =
          (((Real.sqrt (Q : ℝ))⁻¹ : ℝ) : ℂ) * ⟪finiteModulatedOrbit a θ n, h⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      have hsum_apply :
          (∑ j : Fin K, h j • dftCandidate a (sel j)) (finZModEquiv (Q * K) n) =
            ∑ j : Fin K, h j * dftCandidate a (sel j) (n.1 : ZMod (Q * K)) := by
        simp [finZModEquiv, WithLp.ofLp_sum, WithLp.ofLp_smul]
      rw [hsum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hn_fin : (⟨((n.1 : ZMod (Q * K)).val), ZMod.val_lt _⟩ : Fin (Q * K)) = n := by
        ext
        exact ZMod.val_natCast_of_lt n.2
      rw [hsel_eq j]
      dsimp only [dftCandidate, θ]
      rw [PiLp.toLp_apply, hn_fin, stdAddChar_neg_natCast_mul, RCLike.inner_apply,
        finiteModulatedOrbit_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hexp_conj :
          starRingEnd ℂ ((n.1 : ℂ) *
            ((2 * Real.pi * ((l j).val : ℝ) / ((Q * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
          -((n.1 : ℂ) *
            ((2 * Real.pi * ((l j).val : ℝ) / ((Q * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
        simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [hexp_conj]
      push_cast
      ring
    rw [hn_coord, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt hQ_pos.le, mul_inv_cancel_left₀ hQ_pos.ne']
  rw [hsum_ident]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hlow hQ_pos.le],
    by nlinarith [mul_le_mul_of_nonneg_left hhigh hQ_pos.le]⟩

/-- Operator-norm formulation of finite angle selection: for every `ε ∈ (0, 1)`, there exists a
positive integer `Q` depending only on `ε` such that for every `K : ℕ` and every row-unit,
column-`Q` real array `a : Fin K → Fin (Q * K) → ℝ`, there exist angles `θ : Fin K → ℝ` satisfying
`‖S - Q • id‖ ≤ ε * Q` for the frame operator `S` of `finiteModulatedOrbit a θ`. -/
theorem prop_4_1_frameCLM_norm_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ (K : ℕ) (a : Fin K → Fin (Q * K) → ℝ)
        (ha_row : ∀ n : Fin (Q * K), ∑ j : Fin K, a j n ^ 2 = 1),
        (∀ j : Fin K, ∑ n : Fin (Q * K), a j n ^ 2 = (Q : ℝ)) →
        ∃ θ : Fin K → ℝ,
          ‖(isBesselFamily_finiteModulatedOrbit ha_row θ).frameCLM -
            (Q : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin K))‖ ≤
            ε * (Q : ℝ) := by
  obtain ⟨Q, hQ, hprop⟩ := prop_4_1 hε₀ hε₁
  refine ⟨Q, hQ, fun K a ha_row ha_col ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := hprop K a ha_row ha_col
  refine ⟨θ, (frameBounds_iff_norm_frameCLM_sub_le
    (isBesselFamily_finiteModulatedOrbit ha_row θ)
    (mul_nonneg hε₀.le (Nat.cast_nonneg Q))).mpr fun h ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hθ h
  constructor <;> linarith

/-- Synthesis of finite matrix scaling and finite angle selection: for every `ε ∈ (0, 1)`, there
exists a positive integer `Q` (independent of `K` and `r`) such that for every `K > 0` and every
positive nondecreasing sequence `r : Fin K → ℝ`, there exist positive unit-norm weights
`g : Fin K → ℝ` and angles `θ : Fin K → ℝ` for which the first `Q * K` vectors of
`finiteNormalizedOrbit g r θ` form a `(Q * (1 - ε), Q * (1 + ε))`-frame for `ℂ^K` with frame
operator satisfying `‖S - Q • id‖ ≤ ε * Q`. -/
theorem exists_finiteNormalizedOrbit_isHilbertFrame {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ {K : ℕ}, 0 < K → ∀ (r : Fin K → ℝ), (∀ j, 0 < r j) → Monotone r →
        ∃ g θ : Fin K → ℝ,
          (∀ j, 0 < g j) ∧
          (∑ j, g j ^ 2 = 1) ∧
          IsHilbertFrame ℂ (fun n : Fin (Q * K) ↦ finiteNormalizedOrbit g r θ n.1)
            ((Q : ℝ) * (1 - ε)) ((Q : ℝ) * (1 + ε)) ∧
          ‖(isBesselFamily_finiteNormalizedOrbit g r θ (Q * K)).frameCLM -
            (Q : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin K))‖ ≤
            ε * (Q : ℝ) := by
  obtain ⟨Q, hQ, hprop⟩ := prop_4_1 hε₀ hε₁
  refine ⟨Q, hQ, fun {K} hK r hr_pos hr_mono ↦ ?_⟩
  obtain ⟨g, hg_pos, hg_sum, hg_col⟩ := lem_2_1 hK hQ r hr_pos hr_mono
  let a : Fin K → Fin (Q * K) → ℝ := fun j n ↦
    g j * r j ^ n.1 / Real.sqrt (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n.1))
  have hm_pos : ∀ n : ℕ, 0 < ∑ i : Fin K, g i ^ 2 * r i ^ (2 * n) := fun n ↦
    Finset.sum_pos (fun i _ ↦ mul_pos (sq_pos_of_pos (hg_pos i)) (pow_pos (hr_pos i) _))
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have ha_sq : ∀ (j : Fin K) (n : Fin (Q * K)),
      a j n ^ 2 =
        (g j ^ 2 * r j ^ (2 * n.1)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n.1)) := by
    intro j n
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt (hm_pos n.1).le, mul_pow, ← pow_mul, mul_comm n.1 2]
  have ha_row : ∀ n : Fin (Q * K), ∑ j : Fin K, a j n ^ 2 = 1 := by
    intro n
    simp_rw [ha_sq _ n, ← Finset.sum_div]
    exact div_self (hm_pos n.1).ne'
  have ha_col : ∀ j : Fin K, ∑ n : Fin (Q * K), a j n ^ 2 = (Q : ℝ) := by
    intro j
    simp_rw [ha_sq j]
    rw [Fin.sum_univ_eq_sum_range
      (fun n ↦ (g j ^ 2 * r j ^ (2 * n)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)))]
    exact hg_col j
  obtain ⟨θ, hθ⟩ := hprop K a ha_row ha_col
  have horbit_eq : ∀ n : Fin (Q * K),
      finiteNormalizedOrbit g r θ n.1 = finiteModulatedOrbit a θ n := fun n ↦
    (finiteModulatedOrbit_eq_finiteNormalizedOrbit θ fun _ ↦ rfl).symm
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hframe_bounds : ∀ h : EuclideanSpace ℂ (Fin K),
      (Q : ℝ) * (1 - ε) * ‖h‖ ^ 2 ≤
        ∑ n : Fin (Q * K), ‖⟪finiteNormalizedOrbit g r θ n.1, h⟫_ℂ‖ ^ 2 ∧
      ∑ n : Fin (Q * K), ‖⟪finiteNormalizedOrbit g r θ n.1, h⟫_ℂ‖ ^ 2 ≤
        (Q : ℝ) * (1 + ε) * ‖h‖ ^ 2 := by
    intro h
    simp_rw [horbit_eq]
    exact hθ h
  refine ⟨g, θ, hg_pos, hg_sum, ?_, ?_⟩
  · rw [isHilbertFrame_iff]
    refine ⟨mul_pos hQ_pos (by linarith), by nlinarith, fun h ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype]
    exact hframe_bounds h
  · refine (frameBounds_iff_norm_frameCLM_sub_le
      (isBesselFamily_finiteNormalizedOrbit g r θ (Q * K))
      (mul_nonneg hε₀.le hQ_pos.le)).mpr fun h ↦ ?_
    obtain ⟨hl, hu⟩ := hframe_bounds h
    constructor <;> linarith

end AngleSelection

end Papers.arxiv_2610_19545
