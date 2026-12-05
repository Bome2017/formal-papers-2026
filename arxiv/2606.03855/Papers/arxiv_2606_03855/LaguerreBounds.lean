module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Annie Cuyt,
   "Approximation by short exponential sums with geometric error decay based on Gauss
   quadrature", arXiv:2606.03855 (v2), https://arxiv.org/abs/2606.03855. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Papers.arxiv_2606_03855.GaussLaguerre

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Laguerre Generating Function, Parametric Integral, and Szegő Exponential Bound

Develops the analytic Laguerre polynomial bounds required for Theorem 2.1 of
`arXiv:2606.03855v2`:

1. **Generating function** (Eq. (2.1) `\label{gene}`, Szegő (5.1.9)):
   `HasSum (fun n ↦ z ^ n * L_n(s)) ((1 - z)⁻¹ * exp (-s * z / (1 - z)))` for `|z| < 1`.
2. **Parametric integral & Laguerre series of `tildeG`** (Eq. (1.1) `\label{rep11}`):
   `1 / (x + a) = ∫ s in Ioi 0, tildeG a b x s * exp (-s)` and the Laguerre expansion of
   `tildeG a b x s` for `x > a * (b / 2 - 1)`.
3. **Szegő exponential bound** (Szegő (7.21.3)) & **quadrature exponential sum bound**:
   `exp (-t / 2) * |L_n(t)| ≤ 1` for all `t ≥ 0` and `n : ℕ`, and
   `∑ k : Fin N, w_{N,k}^{(L)} * exp (t_{N,k}^{(L)} / 2) < 2` for `1 ≤ N`.

## Main declarations

* `Papers.arxiv_2606_03855.hasSum_pow_mul_eval_laguerre`: Laguerre generating function
  (Eq. (2.1)).
* `Papers.arxiv_2606_03855.tildeG`, `Papers.arxiv_2606_03855.one_div_add_eq_integral_tildeG`,
  `Papers.arxiv_2606_03855.hasSum_laguerre_tildeG`: parametric kernel, integral representation
  (Eq. (1.1)), and Laguerre expansion.
* `Papers.arxiv_2606_03855.szego_exp_neg_half_mul_abs_eval_laguerre_le`,
  `Papers.arxiv_2606_03855.sum_laguerreWeight_mul_exp_half_lt_two`: Szegő exponential bound and
  Gauss–Laguerre exponential weight sum bound.

## Source correspondence (`arXiv:2606.03855v2`, `Exponential_quadrature_revisedb.tex`)

* Section 1, Eq. (1.1); Section 2.1.1, Eq. (2.1) and
  Theorem 2.1 proof estimates.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2606_03855

private lemma sum_range_add_choose (m i : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (k + i).choose i = (m + i + 1).choose (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + i = (m + i) + 1 := by omega
    rw [h1, Nat.choose_succ_succ (m + i + 1) i, Nat.add_comm]

private lemma hasSum_choose_add_mul_pow {w : ℝ} (hw : |w| < 1) :
    ∀ i : ℕ, HasSum (fun m : ℕ ↦ ((m + i).choose i : ℝ) * w ^ m) ((1 - w)⁻¹ ^ (i + 1))
  | 0 => by simpa using hasSum_geometric_of_abs_lt_one hw
  | i + 1 => by
    have ih := hasSum_choose_add_mul_pow hw i
    have hgeom := hasSum_geometric_of_abs_lt_one hw
    have hnorm_ih : Summable (fun m : ℕ ↦ ‖((m + i).choose i : ℝ) * w ^ m‖) := by
      have hpos := hasSum_choose_add_mul_pow (w := |w|) (by rwa [abs_abs]) i
      refine hpos.summable.congr fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
    have hnorm_geom : Summable (fun m : ℕ ↦ ‖w ^ m‖) := by
      simpa [Real.norm_eq_abs, abs_pow] using (summable_geometric_of_abs_lt_one hw)
    have hprod :
        HasSum
          (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), (((k + i).choose i : ℝ) * w ^ k) * w ^ (m - k))
          ((1 - w)⁻¹ ^ (i + 1) * (1 - w)⁻¹) :=
      (hasSum_sum_range_mul_of_summable_norm hnorm_ih hnorm_geom).trans_eq
        (by rw [ih.tsum_eq, hgeom.tsum_eq])
    refine (hprod.congr_fun fun m ↦ ?_).trans_eq (by ring_nf)
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (((k + i).choose i : ℝ) * w ^ k) * w ^ (m - k) = ((k + i).choose i : ℝ) * w ^ m := by
      intro k hk
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hkm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    norm_cast
    rw [sum_range_add_choose m i]
    ring_nf

private lemma eval_genLaguerre_zero_eq_sum (n : ℕ) (s : ℝ) :
    (Polynomial.genLaguerre ℝ 0 n).eval s =
      ∑ i ∈ Finset.range (n + 1), ((-s) ^ i / (i.factorial : ℝ)) * (n.choose i : ℝ) := by
  rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_genLaguerre ℝ 0 n ▸ Nat.lt_succ_self n),
    Polynomial.natDegree_genLaguerre ℝ 0 n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_genLaguerre_of_le ℝ 0 hin, zero_add]
  have hrc : Ring.choose ((n : ℝ)) (n - i) = (n.choose i : ℝ) := by
    rw [Ring.choose_natCast, Nat.choose_symm hin]
  rw [hrc, neg_pow]
  ring

/-- **Laguerre generating function** (Eq. (2.1) `\label{gene}`, Szegő (5.1.9)):
for `|z| < 1` and `s : ℝ`,
`HasSum (fun n : ℕ ↦ z ^ n * (Polynomial.genLaguerre ℝ 0 n).eval s)
  ((1 - z)⁻¹ * exp (-s * z / (1 - z)))`. -/
theorem hasSum_pow_mul_eval_laguerre {z : ℝ} (hz : |z| < 1) (s : ℝ) :
    HasSum (fun n : ℕ ↦ z ^ n * (Polynomial.genLaguerre ℝ 0 n).eval s)
      ((1 - z)⁻¹ * Real.exp (-s * z / (1 - z))) := by
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hz).2)
  let f : (Σ _ : ℕ, ℕ) → ℝ := fun p ↦
    ((-s) ^ p.1 / (p.1.factorial : ℝ)) * (((p.2 + p.1).choose p.1 : ℝ) * z ^ (p.2 + p.1))
  have hrow : ∀ i : ℕ,
      HasSum (fun m : ℕ ↦ f ⟨i, m⟩)
        ((1 - z)⁻¹ * ((-s * z / (1 - z)) ^ i / (i.factorial : ℝ))) := by
    intro i
    have hch := (hasSum_choose_add_mul_pow hz i).mul_left
      (((-s) ^ i / (i.factorial : ℝ)) * z ^ i)
    refine (hch.congr_fun fun m ↦ ?_).trans_eq ?_
    · dsimp only [f]
      rw [pow_add z m i]
      ring
    · rw [div_pow, mul_pow, pow_succ' (1 - z)⁻¹ i, inv_pow]
      field_simp [h1z_ne, Nat.cast_ne_zero.mpr i.factorial_ne_zero]
  have hcol : HasSum (fun i : ℕ ↦ (1 - z)⁻¹ * ((-s * z / (1 - z)) ^ i / (i.factorial : ℝ)))
      ((1 - z)⁻¹ * Real.exp (-s * z / (1 - z))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-s * z / (1 - z))).mul_left (1 - z)⁻¹
  have hsum_f_norm : Summable (fun p : (Σ _ : ℕ, ℕ) ↦ ‖f p‖) := by
    have h1az_pos : 0 < 1 - |z| := sub_pos.mpr hz
    have hrow_abs : ∀ i : ℕ,
        HasSum (fun m : ℕ ↦ ‖f ⟨i, m⟩‖)
          ((1 - |z|)⁻¹ * ((|s| * |z| / (1 - |z|)) ^ i / (i.factorial : ℝ))) := by
      intro i
      have hch := (hasSum_choose_add_mul_pow (w := |z|) (by rwa [abs_abs]) i).mul_left
        (((|s|) ^ i / (i.factorial : ℝ)) * |z| ^ i)
      refine (hch.congr_fun fun m ↦ ?_).trans_eq ?_
      · dsimp only [f]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast,
          abs_mul, Nat.abs_cast, abs_pow, pow_add |z| m i]
        ring
      · rw [div_pow, mul_pow, pow_succ' (1 - |z|)⁻¹ i, inv_pow]
        field_simp [h1az_pos.ne', Nat.cast_ne_zero.mpr i.factorial_ne_zero]
    have hcol_abs :
        HasSum (fun i : ℕ ↦ (1 - |z|)⁻¹ * ((|s| * |z| / (1 - |z|)) ^ i / (i.factorial : ℝ)))
          ((1 - |z|)⁻¹ * Real.exp (|s| * |z| / (1 - |z|))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (|s| * |z| / (1 - |z|))).mul_left (1 - |z|)⁻¹
    exact summable_sigma_of_nonneg (fun p ↦ norm_nonneg _) |>.mpr
      ⟨fun i ↦ (hrow_abs i).summable,
       hcol_abs.summable.congr fun i ↦ (hrow_abs i).tsum_eq.symm⟩
  have hsum_f : Summable f := hsum_f_norm.of_norm
  have hcol' := HasSum.sigma hsum_f.hasSum hrow
  have hsigma : HasSum f ((1 - z)⁻¹ * Real.exp (-s * z / (1 - z))) := by
    rw [← hcol'.unique hcol]
    exact hsum_f.hasSum
  let e : (Σ _ : ℕ, ℕ) ≃ { q : ℕ × ℕ // q.2 ≤ q.1 } :=
    { toFun := fun p ↦ ⟨(p.2 + p.1, p.1), Nat.le_add_left p.1 p.2⟩
      invFun := fun q ↦ ⟨q.1.2, q.1.1 - q.1.2⟩
      left_inv := fun ⟨i, m⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨n, i⟩, hi⟩ ↦ by
        ext <;> simp [Nat.sub_add_cancel hi] }
  let g : ℕ × ℕ → ℝ := fun q ↦ if q.2 ≤ q.1 then f ⟨q.2, q.1 - q.2⟩ else 0
  have hg_sum : HasSum g ((1 - z)⁻¹ * Real.exp (-s * z / (1 - z))) := by
    have h1 : HasSum (fun q : { q : ℕ × ℕ // q.2 ≤ q.1 } ↦ g q.1)
        ((1 - z)⁻¹ * Real.exp (-s * z / (1 - z))) := by
      refine ((e.symm.hasSum_iff).mpr hsigma).congr_fun fun q ↦ ?_
      dsimp only [g]
      simp only [q.2, ↓reduceIte]
      rfl
    exact (hasSum_subtype_iff_of_support_subset (s := { q : ℕ × ℕ | q.2 ≤ q.1 }) fun q hq ↦ by
      by_contra hnot
      rw [Set.mem_ofPred_eq] at hnot
      rw [Function.mem_support] at hq
      dsimp only [g] at hq
      simp only [hnot, ↓reduceIte] at hq
      exact hq rfl).mp h1
  have hg_summable : Summable g := hg_sum.summable
  have houter : HasSum (fun n : ℕ ↦ ∑' i : ℕ, g (n, i))
      ((1 - z)⁻¹ * Real.exp (-s * z / (1 - z))) :=
    hg_sum.prod_fiberwise fun n ↦
      (hg_summable.comp_injective fun a b h ↦ (Prod.mk.inj h).2).hasSum
  refine houter.congr_fun fun n ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun i hi ↦ ?_, eval_genLaguerre_zero_eq_sum,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    dsimp only [g, f]
    simp only [hin, ↓reduceIte, Nat.sub_add_cancel hin]
    ring
  · dsimp only [g]
    have hnot : ¬ i ≤ n := fun hin ↦ hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
    simp only [hnot, ↓reduceIte]

/-- Parametric kernel `g̃_{b,x}(s) = (1 / (ab)) * exp (-s * ((x + a) / (ab) - 1))`
(Section 1, Eq. (1.1)). -/
@[expose] def tildeG (a b x s : ℝ) : ℝ :=
  (1 / (a * b)) * Real.exp (-s * ((x + a) / (a * b) - 1))

/-- **Parametric integral representation** of `1 / (x + a)` (Eq. (1.1) `\label{rep11}`):
for `0 < a`, `0 < b`, and `0 < x + a`,
`1 / (x + a) = ∫ s in Ioi 0, tildeG a b x s * exp (-s)`. -/
theorem one_div_add_eq_integral_tildeG {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hxa : 0 < x + a) :
    1 / (x + a) = ∫ s in Set.Ioi (0 : ℝ), tildeG a b x s * Real.exp (-s) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hr : 0 < (x + a) / (a * b) := div_pos hxa hab
  have hfn : (fun s : ℝ ↦ tildeG a b x s * Real.exp (-s)) =
      fun s : ℝ ↦ (1 / (a * b)) * (s ^ ((1 : ℝ) - 1) * Real.exp (-(((x + a) / (a * b)) * s))) := by
    ext s
    dsimp only [tildeG]
    rw [sub_self, Real.rpow_zero, one_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfn, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr]
  simp only [Real.rpow_one, Real.Gamma_one, one_div]
  field_simp [hab.ne', hxa.ne']

/-- **Laguerre series expansion of `tildeG a b x s`** (Theorem 2.1 proof):
for `0 < a`, `0 < b`, `a * (b / 2 - 1) < x`, and `s : ℝ`,
`HasSum (fun n ↦ (1 / (x + a)) * (1 - a * b / (x + a)) ^ n * L_n(s)) (tildeG a b x s)`. -/
theorem hasSum_laguerre_tildeG {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : a * (b / 2 - 1) < x) (s : ℝ) :
    HasSum (fun n : ℕ ↦
        (1 / (x + a)) * (1 - a * b / (x + a)) ^ n * (Polynomial.genLaguerre ℝ 0 n).eval s)
      (tildeG a b x s) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hxa : 0 < x + a := by linarith
  have hz_lt1 : 1 - a * b / (x + a) < 1 := by
    rw [sub_lt_self_iff]
    exact div_pos hab hxa
  have hz_gt_neg1 : -1 < 1 - a * b / (x + a) := by
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hxa]
    linarith
  have hz : |1 - a * b / (x + a)| < 1 := abs_lt.mpr ⟨hz_gt_neg1, hz_lt1⟩
  have hgen := (hasSum_pow_mul_eval_laguerre hz s).mul_left (1 / (x + a))
  refine (hgen.congr_fun fun n ↦ by ring).trans_eq ?_
  have h1z : 1 - (1 - a * b / (x + a)) = a * b / (x + a) := by ring
  dsimp only [tildeG]
  rw [h1z]
  have hexp_arg : -s * (1 - a * b / (x + a)) / (a * b / (x + a)) =
      -s * ((x + a) / (a * b) - 1) := by
    field_simp [hab.ne', hxa.ne']
  rw [hexp_arg]
  field_simp [hab.ne', hxa.ne']

private lemma aeval_hermite_add :
    ∀ (n : ℕ) (x a : ℝ),
      aeval (x + a) (Polynomial.hermite n) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * a ^ (n - k) * aeval x (Polynomial.hermite k)
  | 0, x, a => by simp
  | n + 1, x, a => by
    rw [Polynomial.hermite_succ n, Polynomial.derivative_hermite, map_sub, map_mul,
      aeval_X, map_nsmul, nsmul_eq_mul, aeval_hermite_add n x a]
    cases n with
    | zero =>
      simp [Finset.sum_range_succ]
      ring
    | succ m =>
      rw [Nat.add_sub_cancel, aeval_hermite_add m x a]
      have hstep : ∀ k : ℕ,
          x * aeval x (Polynomial.hermite k) =
            aeval x (Polynomial.hermite (k + 1)) +
              (k : ℝ) * aeval x (Polynomial.hermite (k - 1)) := by
        intro k
        have hs := congrArg (aeval x) (Polynomial.hermite_succ k)
        rw [map_sub, map_mul, aeval_X, Polynomial.derivative_hermite, map_nsmul,
          nsmul_eq_mul] at hs
        linarith
      have hsplit :
          (x + a) *
              ∑ k ∈ Finset.range (m + 2),
                ((m + 1).choose k : ℝ) * a ^ (m + 1 - k) * aeval x (Polynomial.hermite k) =
            (∑ k ∈ Finset.range (m + 2),
                ((m + 1).choose k : ℝ) * a ^ (m + 1 - k) * aeval x (Polynomial.hermite (k + 1))) +
              (∑ k ∈ Finset.range (m + 2),
                ((m + 1).choose k : ℝ) * (k : ℝ) * a ^ (m + 1 - k) *
                  aeval x (Polynomial.hermite (k - 1))) +
              (∑ k ∈ Finset.range (m + 2),
                ((m + 1).choose k : ℝ) * a ^ (m + 2 - k) * aeval x (Polynomial.hermite k)) := by
        rw [add_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hexp : a * a ^ (m + 1 - k) = a ^ (m + 2 - k) := by
          rw [← pow_succ', show (m + 1 - k) + 1 = m + 2 - k by omega]
        calc x * (((m + 1).choose k : ℝ) * a ^ (m + 1 - k) * aeval x (Polynomial.hermite k)) +
              a * (((m + 1).choose k : ℝ) * a ^ (m + 1 - k) * aeval x (Polynomial.hermite k))
            = ((m + 1).choose k : ℝ) * a ^ (m + 1 - k) *
                (x * aeval x (Polynomial.hermite k)) +
                ((m + 1).choose k : ℝ) * (a * a ^ (m + 1 - k)) *
                  aeval x (Polynomial.hermite k) := by
              ring
          _ = ((m + 1).choose k : ℝ) * a ^ (m + 1 - k) *
                (aeval x (Polynomial.hermite (k + 1)) +
                  (k : ℝ) * aeval x (Polynomial.hermite (k - 1))) +
                ((m + 1).choose k : ℝ) * a ^ (m + 2 - k) * aeval x (Polynomial.hermite k) := by
              rw [hstep k, hexp]
          _ = ((m + 1).choose k : ℝ) * a ^ (m + 1 - k) * aeval x (Polynomial.hermite (k + 1)) +
                ((m + 1).choose k : ℝ) * (k : ℝ) * a ^ (m + 1 - k) *
                  aeval x (Polynomial.hermite (k - 1)) +
                ((m + 1).choose k : ℝ) * a ^ (m + 2 - k) * aeval x (Polynomial.hermite k) := by
              ring
      have hcancel :
          (∑ k ∈ Finset.range (m + 2),
              ((m + 1).choose k : ℝ) * (k : ℝ) * a ^ (m + 1 - k) *
                aeval x (Polynomial.hermite (k - 1))) =
            ((m : ℝ) + 1) *
              ∑ j ∈ Finset.range (m + 1),
                (m.choose j : ℝ) * a ^ (m - j) * aeval x (Polynomial.hermite j) := by
        rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, zero_mul, add_zero,
          Finset.mul_sum]
        congr 2
        ext j
        have hch : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j :=
          (Nat.add_one_mul_choose_eq m j).symm
        have hch_r : ((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
            ((m : ℝ) + 1) * (m.choose j : ℝ) := by
          exact_mod_cast hch
        simp only [Nat.add_sub_add_right, Nat.add_sub_cancel, Nat.cast_add_one]
        calc ((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) * a ^ (m - j) *
              aeval x (Polynomial.hermite j)
            = (((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * a ^ (m - j) *
                aeval x (Polynomial.hermite j) := by ring
          _ = ((m : ℝ) + 1) *
                ((m.choose j : ℝ) * a ^ (m - j) * aeval x (Polynomial.hermite j)) := by
              rw [hch_r]; ring
      rw [hsplit, hcancel, Nat.cast_add_one, add_right_comm, add_sub_cancel_right]
      rw [Finset.sum_range_succ
            (fun k ↦ ((m + 1).choose k : ℝ) * a ^ (m + 1 - k) *
              aeval x (Polynomial.hermite (k + 1))),
          Finset.sum_range_succ'
            (fun k ↦ ((m + 1).choose k : ℝ) * a ^ (m + 2 - k) *
              aeval x (Polynomial.hermite k)),
          Finset.sum_range_succ
            (fun k ↦ ((m + 1 + 1).choose k : ℝ) * a ^ (m + 1 + 1 - k) *
              aeval x (Polynomial.hermite k)),
          Finset.sum_range_succ'
            (fun k ↦ ((m + 1 + 1).choose k : ℝ) * a ^ (m + 1 + 1 - k) *
              aeval x (Polynomial.hermite k))]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.sub_self, pow_zero]
      have hmid :
          (∑ k ∈ Finset.range (m + 1),
              ((m + 1).choose k : ℝ) * a ^ (m + 1 - k) * aeval x (Polynomial.hermite (k + 1))) +
            (∑ k ∈ Finset.range (m + 1),
              ((m + 1).choose (k + 1) : ℝ) * a ^ (m + 2 - (k + 1)) *
                aeval x (Polynomial.hermite (k + 1))) =
            ∑ k ∈ Finset.range (m + 1),
              ((m + 1 + 1).choose (k + 1) : ℝ) * a ^ (m + 1 + 1 - (k + 1)) *
                aeval x (Polynomial.hermite (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        congr 2
        ext k
        have hsub : m + 1 - k = m + 1 + 1 - (k + 1) := by omega
        have hpas : ((m + 1 + 1).choose (k + 1) : ℝ) =
            ((m + 1).choose k : ℝ) + ((m + 1).choose (k + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ (m + 1) k
        rw [hsub, hpas]
        ring
      linarith

private lemma eval_genLaguerre_zero_eq_integral_hermite_shift (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Polynomial.genLaguerre ℝ 0 n).eval t =
      (1 / ((n.factorial : ℝ) * Real.sqrt (2 * Real.pi))) *
        ∫ y : ℝ,
          aeval (y - Real.sqrt t) (Polynomial.hermite n) *
            aeval (y + Real.sqrt t) (Polynomial.hermite n) *
            Real.exp (-(y ^ 2 / 2)) := by
  set a : ℝ := Real.sqrt t
  have ha_sq : a ^ 2 = t := Real.sq_sqrt ht
  have hfn :
      (fun y : ℝ ↦
        aeval (y - a) (Polynomial.hermite n) *
          aeval (y + a) (Polynomial.hermite n) *
          Real.exp (-(y ^ 2 / 2))) =
      fun y : ℝ ↦
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * (-a) ^ (n - j) * ((n.choose k : ℝ) * a ^ (n - k))) *
            (aeval y (Polynomial.hermite j) * aeval y (Polynomial.hermite k) *
              Real.exp (-(y ^ 2 / 2))) := by
    ext y
    rw [sub_eq_add_neg, aeval_hermite_add n y (-a), aeval_hermite_add n y a,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_jk : ∀ j k : ℕ,
      Integrable (fun y : ℝ ↦
        ((n.choose j : ℝ) * (-a) ^ (n - j) * ((n.choose k : ℝ) * a ^ (n - k))) *
          (aeval y (Polynomial.hermite j) * aeval y (Polynomial.hermite k) *
            Real.exp (-(y ^ 2 / 2)))) := by
    intro j k
    let c : ℝ := (n.choose j : ℝ) * (-a) ^ (n - j) * ((n.choose k : ℝ) * a ^ (n - k))
    have h1 := (TauCeti.integrable_aeval_mul_gaussian
      (Polynomial.hermite j * Polynomial.hermite k)).const_mul c
    refine h1.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [c]
    simp only [map_mul]
  rw [hfn, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
  have hinner : ∀ j ∈ Finset.range (n + 1),
      (∫ y : ℝ, ∑ k ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (-a) ^ (n - j) * ((n.choose k : ℝ) * a ^ (n - k))) *
          (aeval y (Polynomial.hermite j) * aeval y (Polynomial.hermite k) *
            Real.exp (-(y ^ 2 / 2)))) =
      ((n.choose j : ℝ) * (-a) ^ (n - j) * ((n.choose j : ℝ) * a ^ (n - j))) *
        ((j.factorial : ℝ) * Real.sqrt (2 * Real.pi)) := by
    intro j hj
    rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
    simp_rw [integral_const_mul, TauCeti.integral_hermite_mul_hermite_mul_gaussian]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro hnot
      exact absurd hj hnot
  rw [Finset.sum_congr rfl hinner, Finset.mul_sum, eval_genLaguerre_zero_eq_sum,
    ← Finset.sum_flip]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hch_symm : (n.choose (n - i) : ℝ) = (n.choose i : ℝ) := by
    exact_mod_cast Nat.choose_symm hin
  have hpow : (-a) ^ (n - i) * a ^ (n - i) = (-t) ^ (n - i) := by
    rw [← mul_pow, neg_mul, ← sq, ha_sq]
  have hch_fac : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos two_pos Real.pi_pos)
  have hni_fac_ne : ((n - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (n - i).factorial_ne_zero
  rw [hch_symm]
  symm
  calc (1 / ((n.factorial : ℝ) * Real.sqrt (2 * Real.pi))) *
        ((n.choose i : ℝ) * (-a) ^ (n - i) * ((n.choose i : ℝ) * a ^ (n - i)) *
          ((i.factorial : ℝ) * Real.sqrt (2 * Real.pi)))
      = (((n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ)) /
          (n.factorial : ℝ)) *
          (((-a) ^ (n - i) * a ^ (n - i)) / ((n - i).factorial : ℝ) * (n.choose i : ℝ)) *
          (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) := by
        field_simp [hfac_ne, hpi_ne, hni_fac_ne]
    _ = ((-t) ^ (n - i) / ((n - i).factorial : ℝ)) * (n.choose i : ℝ) := by
        rw [hch_fac, div_self hfac_ne, hpow, div_self hpi_ne, one_mul, mul_one]

/-- **Szegő exponential bound for Laguerre polynomials** (Szegő (7.21.3)):
`exp (-t / 2) * |(Polynomial.genLaguerre ℝ 0 n).eval t| ≤ 1` for all `0 ≤ t` and `n : ℕ`. -/
theorem szego_exp_neg_half_mul_abs_eval_laguerre_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / 2) * |(Polynomial.genLaguerre ℝ 0 n).eval t| ≤ 1 := by
  set a : ℝ := Real.sqrt t
  have ha_sq : a ^ 2 = t := Real.sq_sqrt ht
  set C : ℝ := (n.factorial : ℝ) * Real.sqrt (2 * Real.pi)
  have hC_pos : 0 < C := mul_pos (Nat.cast_pos.mpr n.factorial_pos)
    (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))
  let f : ℝ → ℝ := fun y ↦
    aeval (y - a) (Polynomial.hermite n) * Real.exp (-((y - a) ^ 2 / 4))
  let g : ℝ → ℝ := fun y ↦
    aeval (y + a) (Polynomial.hermite n) * Real.exp (-((y + a) ^ 2 / 4))
  have hfg_eq : (fun y : ℝ ↦ f y * g y) =
      fun y : ℝ ↦
        Real.exp (-t / 2) *
          (aeval (y - a) (Polynomial.hermite n) *
            aeval (y + a) (Polynomial.hermite n) *
            Real.exp (-(y ^ 2 / 2))) := by
    ext y
    dsimp only [f, g]
    have hexp :
        Real.exp (-((y - a) ^ 2 / 4)) * Real.exp (-((y + a) ^ 2 / 4)) =
          Real.exp (-t / 2) * Real.exp (-(y ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linarith [ha_sq]
    calc (aeval (y - a) (Polynomial.hermite n) * Real.exp (-((y - a) ^ 2 / 4))) *
          (aeval (y + a) (Polynomial.hermite n) * Real.exp (-((y + a) ^ 2 / 4)))
        = aeval (y - a) (Polynomial.hermite n) * aeval (y + a) (Polynomial.hermite n) *
            (Real.exp (-((y - a) ^ 2 / 4)) * Real.exp (-((y + a) ^ 2 / 4))) := by ring
      _ = Real.exp (-t / 2) *
            (aeval (y - a) (Polynomial.hermite n) *
              aeval (y + a) (Polynomial.hermite n) *
              Real.exp (-(y ^ 2 / 2))) := by rw [hexp]; ring
  let base : ℝ → ℝ := fun z ↦
    (aeval z (Polynomial.hermite n)) ^ 2 * Real.exp (-(z ^ 2 / 2))
  have hsq_base : Integrable base ∧ (∫ z : ℝ, base z) = C := by
    have hfn : base =
        fun z : ℝ ↦
          aeval z (Polynomial.hermite n * Polynomial.hermite n) * Real.exp (-(z ^ 2 / 2)) := by
      ext z; dsimp only [base]; simp [sq]
    refine ⟨?_, ?_⟩
    · rw [hfn]
      exact TauCeti.integrable_aeval_mul_gaussian _
    · have h1 := TauCeti.integral_hermite_mul_hermite_mul_gaussian n n
      simp only [↓reduceIte] at h1
      dsimp only [C]
      rw [← h1]
      congr 1
      ext z
      dsimp only [base]
      ring
  have hf_sq : (fun y : ℝ ↦ f y ^ 2) = fun y : ℝ ↦ base (y - a) := by
    ext y
    dsimp only [f, base]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hg_sq : (fun y : ℝ ↦ g y ^ 2) = fun y : ℝ ↦ base (y + a) := by
    ext y
    dsimp only [g, base]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hf_int_sq : Integrable (fun y : ℝ ↦ f y ^ 2) ∧ (∫ y : ℝ, f y ^ 2) = C := by
    rw [hf_sq]
    refine ⟨hsq_base.1.comp_sub_right a, ?_⟩
    rw [MeasureTheory.integral_sub_right_eq_self base a]
    exact hsq_base.2
  have hg_int_sq : Integrable (fun y : ℝ ↦ g y ^ 2) ∧ (∫ y : ℝ, g y ^ 2) = C := by
    rw [hg_sq]
    refine ⟨hsq_base.1.comp_add_right a, ?_⟩
    rw [MeasureTheory.integral_add_right_eq_self base a]
    exact hsq_base.2
  have hfg_int : Integrable (fun y : ℝ ↦ f y * g y) := by
    refine (hf_int_sq.1.add hg_int_sq.1).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · dsimp only [f, g]
      exact (((Polynomial.hermite n).continuous_aeval.comp (continuous_id.sub continuous_const)).mul
        (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).pow 2).div_const 4).neg)).mul
        (((Polynomial.hermite n).continuous_aeval.comp (continuous_id.add continuous_const)).mul
        (Real.continuous_exp.comp
          (((continuous_id.add continuous_const).pow 2).div_const 4).neg)) |>.aestronglyMeasurable
    · dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|f y| - |g y|), sq_abs (f y), sq_abs (g y)]
  have hcs : |∫ y : ℝ, f y * g y| ≤ C := by
    set J : ℝ := ∫ z : ℝ, f z * g z
    have hnonneg : 0 ≤ ∫ y : ℝ, (C * f y - J * g y) ^ 2 :=
      integral_nonneg fun y ↦ sq_nonneg _
    have hexp_sq :
        (fun y : ℝ ↦ (C * f y - J * g y) ^ 2) =
        fun y : ℝ ↦
          (C ^ 2 * f y ^ 2 - 2 * C * J * (f y * g y)) + J ^ 2 * g y ^ 2 := by
      ext y; ring
    rw [hexp_sq,
      integral_add (f := fun y ↦ C ^ 2 * f y ^ 2 - 2 * C * J * (f y * g y))
        (g := fun y ↦ J ^ 2 * g y ^ 2)
        ((hf_int_sq.1.const_mul _).sub (hfg_int.const_mul _))
        (hg_int_sq.1.const_mul _),
      integral_sub (hf_int_sq.1.const_mul _) (hfg_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hf_int_sq.2, hg_int_sq.2] at hnonneg
    have hquad : J ^ 2 ≤ C ^ 2 := by nlinarith
    have habs_sq : |J| ^ 2 ≤ C ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg J]
  have hrep : Real.exp (-t / 2) * (Polynomial.genLaguerre ℝ 0 n).eval t =
      (1 / C) * ∫ y : ℝ, f y * g y := by
    rw [eval_genLaguerre_zero_eq_integral_hermite_shift n ht, hfg_eq, integral_const_mul]
    ring
  rw [← abs_of_pos (Real.exp_pos (-t / 2)), ← abs_mul, hrep, abs_mul,
    abs_of_pos (one_div_pos.mpr hC_pos), one_div_mul_eq_div, div_le_one hC_pos]
  exact hcs

/-- **Exponential quadrature weight bound** (Theorem 2.1 proof, p. 6):
`∑ k : Fin N, w_{N,k}^{(L)} * exp (t_{N,k}^{(L)} / 2) < 2` for every `1 ≤ N`. -/
theorem sum_laguerreWeight_mul_exp_half_lt_two {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin N, laguerreWeight N k * Real.exp (laguerreNode N k / 2) < 2 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (s / 2)
  have hg : ContDiff ℝ (2 * N) g := by
    dsimp only [g]
    exact Real.contDiff_exp.comp (contDiff_id.div_const 2)
  have hint : IntegrableOn (fun s : ℝ ↦ g s * Real.exp (-s)) (Set.Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (a := 1) (r := 1 / 2) zero_lt_one (by norm_num)).congr_fun ?_ measurableSet_Ioi
    intro s _
    dsimp only [g]
    rw [sub_self, Real.rpow_zero, one_mul, ← Real.exp_add]
    congr 1
    ring
  have hderiv : ∀ m : ℕ, ∀ s : ℝ,
      iteratedDeriv m g s = (1 / 2 : ℝ) ^ m * Real.exp (s / 2) := by
    intro m
    induction m with
    | zero => intro s; simp [g]
    | succ m ih =>
      intro s
      rw [iteratedDeriv_succ, funext ih]
      have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) ^ m * Real.exp (x / 2))
          ((1 / 2 : ℝ) ^ m * (Real.exp (s / 2) * (1 / 2 : ℝ))) s :=
        (((hasDerivAt_id' s).div_const 2).exp).const_mul _
      rw [hd.deriv, pow_succ]
      ring
  have hpos : ∀ s > (0 : ℝ), 0 < iteratedDeriv (2 * N) g s := fun s _ ↦ by
    rw [hderiv]
    positivity
  have hrem := gaussLaguerreRemainder_pos_of_deriv_pos hN hg.contDiffOn hint hpos
  have hint_val : ∫ s in Set.Ioi (0 : ℝ), g s * Real.exp (-s) = 2 := by
    have hfn : (fun s : ℝ ↦ g s * Real.exp (-s)) =
        fun s : ℝ ↦ s ^ ((1 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * s)) := by
      ext s
      dsimp only [g]
      rw [sub_self, Real.rpow_zero, one_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hfn, Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  rw [gaussLaguerreRemainder_def, hint_val] at hrem
  linarith

end Papers.arxiv_2606_03855
