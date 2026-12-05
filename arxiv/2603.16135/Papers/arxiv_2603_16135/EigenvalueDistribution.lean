module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Funano, "A note on the distribution of
   Neumann eigenvalues of the Laplacian on a Euclidean convex domain", arXiv:2603.16135,
   https://arxiv.org/abs/2603.16135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16135.SpectralBounds
public import Papers.arxiv_2603_16135.OrthotopePartition

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Universal Distribution Inequalities for Neumann Eigenvalues (`arXiv:2603.16135`)

Proves the main theorem of Kei Funano's *A note on the distribution of Neumann eigenvalues of the
Laplacian on a Euclidean convex domain* (`arXiv:2603.16135`): there exists an explicit universal
numeric constant `c > 0` such that for every dimension `n ≥ 1`, every bounded convex domain
`Ω ⊆ ℝ^n`, and all positive integers `k ≥ l ≥ 1`,

`(1 / (c n^{10})) (k / l)^{2 / n} μ_l(Ω) ≤ μ_k(Ω) ≤ c n^{10} (k / l)^2 μ_l(Ω)`.

## Main declarations

* `Papers.arxiv_2603_16135.mainTheoremConst`: explicit universal constant
  `92^4 * partitionDiamConst^2 = 92^4 * 24^2 > 0`.
* `Papers.arxiv_2603_16135.orthotope_neumannEigenvalue_upper`,
  `Papers.arxiv_2603_16135.orthotope_neumannEigenvalue_lower`: two-sided universal eigenvalue
  ratio bounds on Euclidean orthotopes with dimensional factor `n^3`.
* `Papers.arxiv_2603_16135.neumannEigenvalue_distribution_upper`,
  `Papers.arxiv_2603_16135.neumannEigenvalue_distribution_lower`,
  `Papers.arxiv_2603_16135.neumannEigenvalue_distribution_bounds`: explicit-constant two-sided
  distribution bounds on arbitrary bounded convex domains in `ℝ^n`.
* `Papers.arxiv_2603_16135.exists_universal_const_neumannEigenvalue_distribution`: universal
  constant statement matching the main theorem of `arXiv:2603.16135`.
* `Papers.arxiv_2603_16135.anisotropicOrthotope3D`,
  `Papers.arxiv_2603_16135.anisotropicOrthotope3D_distribution_active`,
  `Papers.arxiv_2603_16135.unitBall3D_distribution_active`: concrete three-dimensional intended
  domain witnesses verifying joint hypothesis satisfiability and strict positivity of the bounds.

## Source correspondence

* `main.tex`, Section 1 (`\label{MTHM}`, lines 131–135) and
  Section 3 (lines 210–227).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_16135

open MeasureTheory Metric Set TopologicalSpace Bornology

/-! ### Explicit Universal Constant for the Main Theorem -/

/-- Explicit universal numeric constant `(92)^4 * c_0^2 = 92^4 * 24^2` appearing in the proof of
the main theorem. -/
def mainTheoremConst : ℝ := (92 : ℝ) ^ 4 * partitionDiamConst ^ 2

theorem mainTheoremConst_def : mainTheoremConst = (92 : ℝ) ^ 4 * partitionDiamConst ^ 2 := by
  rfl

theorem mainTheoremConst_pos : 0 < mainTheoremConst := by
  rw [mainTheoremConst_def]
  have hc : 0 < partitionDiamConst := partitionDiamConst_pos
  positivity

private lemma one_le_pi_sq : (1 : ℝ) ≤ Real.pi ^ 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

private lemma rpow_three_halves_sq {n : ℕ} :
    ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
  rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-! ### Step 1: Eigenvalue Ratio Bounds on Euclidean Orthotopes -/

/-- Upper eigenvalue ratio bound on an orthotope `R` in `ℝ^n` (`1 ≤ n`): for `1 ≤ l ≤ k`,
`μ_k(R) ≤ partitionDiamConst^2 * n^3 * (k / l)^2 * μ_l(R)`. -/
theorem orthotope_neumannEigenvalue_upper {n : ℕ} (hn : 1 ≤ n)
    {R : Opens (EuclideanSpace ℝ (Fin n))} (hR : IsOrthotope R)
    {k l : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) :
    TauCeti.PDE.neumannEigenvalue R k ≤
      partitionDiamConst ^ 2 * (n : ℝ) ^ 3 * ((k : ℝ) / (l : ℝ)) ^ 2 *
        TauCeti.PDE.neumannEigenvalue R l := by
  have hk : 1 ≤ k := hl.trans hkl
  have hμk_pos : 0 < TauCeti.PDE.neumannEigenvalue R k := hR.neumannEigenvalue_pos hn hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < partitionDiamConst := partitionDiamConst_pos
  obtain ⟨l', Ωi, hll', hpart, hdiam⟩ := orthotope_convexPartition_upper hn hR hl hkl
  set D : ℝ := partitionDiamConst * (n : ℝ) ^ ((3 : ℝ) / 2) *
    ((k : ℝ) / ((l : ℝ) * Real.sqrt (TauCeti.PDE.neumannEigenvalue R k)))
  have hD_pos : 0 < D := by positivity
  have hbpw : Real.pi ^ 2 / D ^ 2 ≤ TauCeti.PDE.neumannEigenvalue R l :=
    buser_convexPartition_payne_weinberger hn hll' hR.isBoundedConvexDomain hpart hdiam
  have h1_le : 1 / D ^ 2 ≤ TauCeti.PDE.neumannEigenvalue R l :=
    (div_le_div_of_nonneg_right one_le_pi_sq (sq_nonneg D)).trans hbpw
  have hD_sq : D ^ 2 =
      partitionDiamConst ^ 2 * (n : ℝ) ^ 3 *
        ((k : ℝ) ^ 2 / ((l : ℝ) ^ 2 * TauCeti.PDE.neumannEigenvalue R k)) := by
    dsimp [D]
    rw [mul_pow, mul_pow, rpow_three_halves_sq, div_pow, mul_pow, Real.sq_sqrt hμk_pos.le]
  have hinv : 1 / D ^ 2 =
      (l : ℝ) ^ 2 * TauCeti.PDE.neumannEigenvalue R k /
        (partitionDiamConst ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 2) := by
    rw [hD_sq]
    field_simp [hc_pos.ne', hn_pos.ne', hk_pos.ne', hl_pos.ne', hμk_pos.ne']
  rw [hinv, div_le_iff₀ (by positivity)] at h1_le
  have hrew : partitionDiamConst ^ 2 * (n : ℝ) ^ 3 * ((k : ℝ) / (l : ℝ)) ^ 2 *
      TauCeti.PDE.neumannEigenvalue R l =
      TauCeti.PDE.neumannEigenvalue R l *
        (partitionDiamConst ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 2) / (l : ℝ) ^ 2 := by
    rw [div_pow]
    field_simp [hl_pos.ne']
  rw [hrew, le_div_iff₀ (sq_pos_of_pos hl_pos), mul_comm (TauCeti.PDE.neumannEigenvalue R k)]
  exact h1_le

/-- Lower eigenvalue ratio bound on an orthotope `R` in `ℝ^n` (`1 ≤ n`), expressed in the dual
upper-bound form `μ_l(R) ≤ partitionDiamConst^2 * n^3 * (l / k)^{2/n} * μ_k(R)` for `1 ≤ l ≤ k`. -/
theorem orthotope_neumannEigenvalue_lower_dual {n : ℕ} (hn : 1 ≤ n)
    {R : Opens (EuclideanSpace ℝ (Fin n))} (hR : IsOrthotope R)
    {k l : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) :
    TauCeti.PDE.neumannEigenvalue R l ≤
      partitionDiamConst ^ 2 * (n : ℝ) ^ 3 *
        ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        TauCeti.PDE.neumannEigenvalue R k := by
  have hk : 1 ≤ k := hl.trans hkl
  have hμl_pos : 0 < TauCeti.PDE.neumannEigenvalue R l := hR.neumannEigenvalue_pos hn hl
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < partitionDiamConst := partitionDiamConst_pos
  obtain ⟨k', Ωi, hkk', hpart, hdiam⟩ := orthotope_convexPartition_lower hn hR hl hkl
  set D : ℝ := partitionDiamConst * (n : ℝ) ^ ((3 : ℝ) / 2) *
    ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) *
    (1 / Real.sqrt (TauCeti.PDE.neumannEigenvalue R l))
  have hbpw : Real.pi ^ 2 / D ^ 2 ≤ TauCeti.PDE.neumannEigenvalue R k :=
    buser_convexPartition_payne_weinberger hn hkk' hR.isBoundedConvexDomain hpart hdiam
  have h1_le : 1 / D ^ 2 ≤ TauCeti.PDE.neumannEigenvalue R k :=
    (div_le_div_of_nonneg_right one_le_pi_sq (sq_nonneg D)).trans hbpw
  have hrpow_sq : (((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 =
      ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hrpow_pos : 0 < ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos hl_pos hk_pos) _
  have hD_sq : D ^ 2 =
      partitionDiamConst ^ 2 * (n : ℝ) ^ 3 *
        ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) /
        TauCeti.PDE.neumannEigenvalue R l := by
    dsimp [D]
    rw [mul_pow, mul_pow, mul_pow, rpow_three_halves_sq, hrpow_sq, one_div, inv_pow,
      Real.sq_sqrt hμl_pos.le, ← div_eq_mul_inv]
  have hinv : 1 / D ^ 2 =
      TauCeti.PDE.neumannEigenvalue R l /
        (partitionDiamConst ^ 2 * (n : ℝ) ^ 3 *
          ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [hD_sq, one_div_div]
  rw [hinv, div_le_iff₀ (by positivity)] at h1_le
  linarith [show TauCeti.PDE.neumannEigenvalue R k *
      (partitionDiamConst ^ 2 * (n : ℝ) ^ 3 * ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) =
    partitionDiamConst ^ 2 * (n : ℝ) ^ 3 *
      ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) * TauCeti.PDE.neumannEigenvalue R k by ring]

/-- Lower eigenvalue ratio bound on an orthotope `R` in `ℝ^n` (`1 ≤ n`): for `1 ≤ l ≤ k`,
`(1 / (partitionDiamConst^2 * n^3)) * (k / l)^{2/n} * μ_l(R) ≤ μ_k(R)`. -/
theorem orthotope_neumannEigenvalue_lower {n : ℕ} (hn : 1 ≤ n)
    {R : Opens (EuclideanSpace ℝ (Fin n))} (hR : IsOrthotope R)
    {k l : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) :
    1 / (partitionDiamConst ^ 2 * (n : ℝ) ^ 3) *
        ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        TauCeti.PDE.neumannEigenvalue R l ≤
      TauCeti.PDE.neumannEigenvalue R k := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hl.trans hkl)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < partitionDiamConst := partitionDiamConst_pos
  have hdual := orthotope_neumannEigenvalue_lower_dual hn hR hl hkl
  have hinv_rpow : ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
      ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (k : ℝ) / (l : ℝ) * ((l : ℝ) / (k : ℝ)) = 1 := by
      field_simp [hl_pos.ne', hk_pos.ne']
    rw [h1, Real.one_rpow]
  have hrpow_pos : 0 < ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos hk_pos hl_pos) _
  have hmul := mul_le_mul_of_nonneg_left hdual
    (by positivity : 0 ≤ 1 / (partitionDiamConst ^ 2 * (n : ℝ) ^ 3) *
      ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)))
  refine hmul.trans_eq ?_
  have hcancel : 1 / (partitionDiamConst ^ 2 * (n : ℝ) ^ 3) *
      ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
      (partitionDiamConst ^ 2 * (n : ℝ) ^ 3 *
        ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        TauCeti.PDE.neumannEigenvalue R k) =
      (1 / (partitionDiamConst ^ 2 * (n : ℝ) ^ 3) *
        (partitionDiamConst ^ 2 * (n : ℝ) ^ 3)) *
        (((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
        TauCeti.PDE.neumannEigenvalue R k := by ring
  rw [hcancel, one_div_mul_cancel (by positivity), hinv_rpow, one_mul, one_mul]

/-! ### Step 2: Orthotope-Sandwich Transfer and Proof of the Main Theorem -/

/-- Symmetric orthotope-sandwich transfer: if `(1/√n) R ≤ mapOpen e Ω ≤ n R` for an orthotope `R`
and `μ_p(R) ≤ B * μ_q(R)` (`0 ≤ B`), then `μ_p(Ω) ≤ 92^4 * n^7 * B * μ_q(Ω)`. -/
private lemma sandwich_eigenvalue_transfer {n : ℕ} (hn : 1 ≤ n)
    {Ω R : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hR : IsOrthotope R)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (hinner : TauCeti.PDE.scaleOpen (1 / Real.sqrt n)
      (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) R ≤
      TauCeti.PDE.mapOpen e Ω)
    (houter : TauCeti.PDE.mapOpen e Ω ≤
      TauCeti.PDE.scaleOpen (n : ℝ) (Nat.cast_pos.mpr hn) R)
    {p q : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hR_ineq : TauCeti.PDE.neumannEigenvalue R p ≤ B * TauCeti.PDE.neumannEigenvalue R q) :
    TauCeti.PDE.neumannEigenvalue Ω p ≤
      (92 : ℝ) ^ 4 * (n : ℝ) ^ 7 * B * TauCeti.PDE.neumannEigenvalue Ω q := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hinv_pos : 0 < 1 / Real.sqrt n := one_div_pos.mpr hsqrt_pos
  set Ω' := TauCeti.PDE.mapOpen e Ω
  set Rin := TauCeti.PDE.scaleOpen (1 / Real.sqrt n) hinv_pos R
  set Rout := TauCeti.PDE.scaleOpen (n : ℝ) hn_pos R
  have hΩ' : IsBoundedConvexDomain Ω' := hΩ.mapOpen e
  have hRin : IsBoundedConvexDomain Rin := hR.isBoundedConvexDomain.scaleOpen hinv_pos
  have hRout : IsBoundedConvexDomain Rout := hR.isBoundedConvexDomain.scaleOpen hn_pos
  have hmono_in : TauCeti.PDE.neumannEigenvalue Ω' p ≤
      (92 : ℝ) ^ 2 * (n : ℝ) ^ 2 * TauCeti.PDE.neumannEigenvalue Rin p :=
    neumannEigenvalue_domain_monotonicity hn hRin hΩ' hinner p
  have hscale_in : TauCeti.PDE.neumannEigenvalue Rin p =
      (n : ℝ) * TauCeti.PDE.neumannEigenvalue R p := by
    rw [TauCeti.PDE.neumannEigenvalue_scaleOpen, div_pow, one_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hmono_out : TauCeti.PDE.neumannEigenvalue Rout q ≤
      (92 : ℝ) ^ 2 * (n : ℝ) ^ 2 * TauCeti.PDE.neumannEigenvalue Ω' q :=
    neumannEigenvalue_domain_monotonicity hn hΩ' hRout houter q
  have hscale_out : TauCeti.PDE.neumannEigenvalue Rout q =
      TauCeti.PDE.neumannEigenvalue R q / (n : ℝ) ^ 2 :=
    TauCeti.PDE.neumannEigenvalue_scaleOpen (n : ℝ) hn_pos R q
  have hRq_le : TauCeti.PDE.neumannEigenvalue R q ≤
      (92 : ℝ) ^ 2 * (n : ℝ) ^ 4 * TauCeti.PDE.neumannEigenvalue Ω q := by
    rw [hscale_out, div_le_iff₀ (pow_pos hn_pos 2)] at hmono_out
    have hmap_q : TauCeti.PDE.neumannEigenvalue Ω' q = TauCeti.PDE.neumannEigenvalue Ω q :=
      TauCeti.PDE.neumannEigenvalue_mapOpen e Ω q
    rw [hmap_q] at hmono_out
    linarith [show (92 : ℝ) ^ 2 * (n : ℝ) ^ 2 * TauCeti.PDE.neumannEigenvalue Ω q * (n : ℝ) ^ 2 =
      (92 : ℝ) ^ 2 * (n : ℝ) ^ 4 * TauCeti.PDE.neumannEigenvalue Ω q by ring]
  have hmap_p : TauCeti.PDE.neumannEigenvalue Ω p = TauCeti.PDE.neumannEigenvalue Ω' p :=
    (TauCeti.PDE.neumannEigenvalue_mapOpen e Ω p).symm
  calc
    TauCeti.PDE.neumannEigenvalue Ω p
      ≤ (92 : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) * TauCeti.PDE.neumannEigenvalue R p) := by
        rw [hmap_p, ← hscale_in]
        exact hmono_in
    _ = (92 : ℝ) ^ 2 * (n : ℝ) ^ 3 * TauCeti.PDE.neumannEigenvalue R p := by ring
    _ ≤ (92 : ℝ) ^ 2 * (n : ℝ) ^ 3 * (B * TauCeti.PDE.neumannEigenvalue R q) :=
        mul_le_mul_of_nonneg_left hR_ineq (by positivity)
    _ ≤ (92 : ℝ) ^ 2 * (n : ℝ) ^ 3 *
          (B * ((92 : ℝ) ^ 2 * (n : ℝ) ^ 4 * TauCeti.PDE.neumannEigenvalue Ω q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRq_le hB) (by positivity)
    _ = (92 : ℝ) ^ 4 * (n : ℝ) ^ 7 * B * TauCeti.PDE.neumannEigenvalue Ω q := by ring

/-- Explicit-constant upper bound of the main theorem: for every bounded convex domain `Ω` in
`ℝ^n` (`1 ≤ n`) and all integers `1 ≤ l ≤ k`,
`μ_k(Ω) ≤ mainTheoremConst * n^{10} * (k / l)^2 * μ_l(Ω)`. -/
theorem neumannEigenvalue_distribution_upper {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω)
    {k l : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) :
    TauCeti.PDE.neumannEigenvalue Ω k ≤
      mainTheoremConst * (n : ℝ) ^ 10 * ((k : ℝ) / (l : ℝ)) ^ 2 *
        TauCeti.PDE.neumannEigenvalue Ω l := by
  obtain ⟨e, R, hR, hinner, houter⟩ := exists_orthotope_scale_sandwich hn hΩ
  have htrans := sandwich_eigenvalue_transfer hn hΩ hR e hinner houter
    (B := partitionDiamConst ^ 2 * (n : ℝ) ^ 3 * ((k : ℝ) / (l : ℝ)) ^ 2)
    (by positivity) (orthotope_neumannEigenvalue_upper hn hR hl hkl)
  refine htrans.trans_eq ?_
  rw [mainTheoremConst_def]
  ring

/-- Explicit-constant lower bound of the main theorem: for every bounded convex domain `Ω` in
`ℝ^n` (`1 ≤ n`) and all integers `1 ≤ l ≤ k`,
`(1 / (mainTheoremConst * n^{10})) * (k / l)^{2 / n} * μ_l(Ω) ≤ μ_k(Ω)`. -/
theorem neumannEigenvalue_distribution_lower {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω)
    {k l : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) :
    1 / (mainTheoremConst * (n : ℝ) ^ 10) *
        ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        TauCeti.PDE.neumannEigenvalue Ω l ≤
      TauCeti.PDE.neumannEigenvalue Ω k := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hl.trans hkl)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < mainTheoremConst := mainTheoremConst_pos
  obtain ⟨e, R, hR, hinner, houter⟩ := exists_orthotope_scale_sandwich hn hΩ
  have hdual_Ω : TauCeti.PDE.neumannEigenvalue Ω l ≤
      mainTheoremConst * (n : ℝ) ^ 10 *
        ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        TauCeti.PDE.neumannEigenvalue Ω k := by
    have htrans := sandwich_eigenvalue_transfer hn hΩ hR e hinner houter
      (B := partitionDiamConst ^ 2 * (n : ℝ) ^ 3 * ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)))
      (by positivity) (orthotope_neumannEigenvalue_lower_dual hn hR hl hkl)
    refine htrans.trans_eq ?_
    rw [mainTheoremConst_def]
    ring
  have hinv_rpow : ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
      ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (k : ℝ) / (l : ℝ) * ((l : ℝ) / (k : ℝ)) = 1 := by
      field_simp [hl_pos.ne', hk_pos.ne']
    rw [h1, Real.one_rpow]
  have hmul := mul_le_mul_of_nonneg_left hdual_Ω
    (by positivity : 0 ≤ 1 / (mainTheoremConst * (n : ℝ) ^ 10) *
      ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)))
  refine hmul.trans_eq ?_
  have hcancel : 1 / (mainTheoremConst * (n : ℝ) ^ 10) *
      ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
      (mainTheoremConst * (n : ℝ) ^ 10 *
        ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        TauCeti.PDE.neumannEigenvalue Ω k) =
      (1 / (mainTheoremConst * (n : ℝ) ^ 10) * (mainTheoremConst * (n : ℝ) ^ 10)) *
        (((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          ((l : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) *
        TauCeti.PDE.neumannEigenvalue Ω k := by ring
  rw [hcancel, one_div_mul_cancel (by positivity), hinv_rpow, one_mul, one_mul]

/-- Explicit-constant two-sided universal distribution bounds for Neumann eigenvalues on a bounded
convex domain `Ω` in `ℝ^n` (`1 ≤ n`, `1 ≤ l ≤ k`). -/
theorem neumannEigenvalue_distribution_bounds {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω)
    {k l : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) :
    1 / (mainTheoremConst * (n : ℝ) ^ 10) *
        ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        TauCeti.PDE.neumannEigenvalue Ω l ≤
      TauCeti.PDE.neumannEigenvalue Ω k ∧
    TauCeti.PDE.neumannEigenvalue Ω k ≤
      mainTheoremConst * (n : ℝ) ^ 10 * ((k : ℝ) / (l : ℝ)) ^ 2 *
        TauCeti.PDE.neumannEigenvalue Ω l :=
  ⟨neumannEigenvalue_distribution_lower hn hΩ hl hkl,
    neumannEigenvalue_distribution_upper hn hΩ hl hkl⟩

/-- **Main Theorem**: there exists a universal numeric constant `c > 0` such that for every
dimension `n ≥ 1`, every bounded convex domain `Ω` in `ℝ^n`, and all integers `k ≥ l ≥ 1`,
`(1 / (c n^{10})) (k / l)^{2 / n} μ_l(Ω) ≤ μ_k(Ω) ≤ c n^{10} (k / l)^2 μ_l(Ω)`. -/
theorem exists_universal_const_neumannEigenvalue_distribution :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))}, IsBoundedConvexDomain Ω →
          ∀ {k l : ℕ}, 1 ≤ l → l ≤ k →
            1 / (c * (n : ℝ) ^ 10) *
                ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
                TauCeti.PDE.neumannEigenvalue Ω l ≤
              TauCeti.PDE.neumannEigenvalue Ω k ∧
            TauCeti.PDE.neumannEigenvalue Ω k ≤
              c * (n : ℝ) ^ 10 * ((k : ℝ) / (l : ℝ)) ^ 2 *
                TauCeti.PDE.neumannEigenvalue Ω l :=
  ⟨mainTheoremConst, mainTheoremConst_pos, @neumannEigenvalue_distribution_bounds⟩

/-! ### Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Three-dimensional anisotropic open orthotope `(-1, 1) × (-2, 2) × (-3, 3)` in `ℝ^3`. -/
def anisotropicOrthotope3D : Opens (EuclideanSpace ℝ (Fin 3)) :=
  Convex.orthotopeOpen ![1, 2, 3]

theorem isOrthotope_anisotropicOrthotope3D : IsOrthotope anisotropicOrthotope3D := by
  refine isOrthotope_orthotopeOpen fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Non-vacuity and active positivity check of the two-sided distribution bounds on the 3D
anisotropic orthotope `(-1, 1) × (-2, 2) × (-3, 3)` at `(l, k) = (2, 5)`. -/
theorem anisotropicOrthotope3D_distribution_active :
    IsBoundedConvexDomain anisotropicOrthotope3D ∧
    0 < 1 / (mainTheoremConst * (3 : ℝ) ^ 10) *
          ((5 : ℝ) / (2 : ℝ)) ^ ((2 : ℝ) / (3 : ℝ)) *
          TauCeti.PDE.neumannEigenvalue anisotropicOrthotope3D 2 ∧
    1 / (mainTheoremConst * (3 : ℝ) ^ 10) *
        ((5 : ℝ) / (2 : ℝ)) ^ ((2 : ℝ) / (3 : ℝ)) *
        TauCeti.PDE.neumannEigenvalue anisotropicOrthotope3D 2 ≤
      TauCeti.PDE.neumannEigenvalue anisotropicOrthotope3D 5 ∧
    TauCeti.PDE.neumannEigenvalue anisotropicOrthotope3D 5 ≤
      mainTheoremConst * (3 : ℝ) ^ 10 * ((5 : ℝ) / (2 : ℝ)) ^ 2 *
        TauCeti.PDE.neumannEigenvalue anisotropicOrthotope3D 2 := by
  have hO : IsOrthotope anisotropicOrthotope3D := isOrthotope_anisotropicOrthotope3D
  have hdom : IsBoundedConvexDomain anisotropicOrthotope3D := hO.isBoundedConvexDomain
  have hμ2 : 0 < TauCeti.PDE.neumannEigenvalue anisotropicOrthotope3D 2 :=
    hO.neumannEigenvalue_pos (by decide) (by decide)
  have hc : 0 < mainTheoremConst := mainTheoremConst_pos
  have hbds := neumannEigenvalue_distribution_bounds (n := 3) (by decide) hdom
    (l := 2) (k := 5) (by decide) (by decide)
  refine ⟨hdom, by positivity, ?_, ?_⟩
  · simpa using hbds.1
  · simpa using hbds.2

/-- Non-vacuity and active positivity check of the two-sided distribution bounds on the 3D open
unit Euclidean ball `unitBallDomain 3` at `(l, k) = (2, 7)`. -/
theorem unitBall3D_distribution_active :
    IsBoundedConvexDomain (unitBallDomain 3) ∧
    0 < TauCeti.PDE.neumannEigenvalue (unitBallDomain 3) 2 ∧
    1 / (mainTheoremConst * (3 : ℝ) ^ 10) *
        ((7 : ℝ) / (2 : ℝ)) ^ ((2 : ℝ) / (3 : ℝ)) *
        TauCeti.PDE.neumannEigenvalue (unitBallDomain 3) 2 ≤
      TauCeti.PDE.neumannEigenvalue (unitBallDomain 3) 7 ∧
    TauCeti.PDE.neumannEigenvalue (unitBallDomain 3) 7 ≤
      mainTheoremConst * (3 : ℝ) ^ 10 * ((7 : ℝ) / (2 : ℝ)) ^ 2 *
        TauCeti.PDE.neumannEigenvalue (unitBallDomain 3) 2 := by
  have hdom : IsBoundedConvexDomain (unitBallDomain 3) := isBoundedConvexDomain_unitBallDomain 3
  have hμ1 : 0 < TauCeti.PDE.neumannEigenvalue (unitBallDomain 3) 1 :=
    hdom.neumannEigenvalue_one_pos (by decide)
  have hmono : Monotone (TauCeti.PDE.neumannEigenvalue (unitBallDomain 3)) :=
    hdom.monotone_neumannEigenvalue (by decide)
  have hμ2 : 0 < TauCeti.PDE.neumannEigenvalue (unitBallDomain 3) 2 :=
    hμ1.trans_le (hmono (by decide : 1 ≤ 2))
  have hbds := neumannEigenvalue_distribution_bounds (n := 3) (by decide) hdom
    (l := 2) (k := 7) (by decide) (by decide)
  refine ⟨hdom, hμ2, ?_, ?_⟩
  · simpa using hbds.1
  · simpa using hbds.2

end Papers.arxiv_2603_16135

end
