module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11273.TwoDiskDiscretization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Two-Disk Peanut Compression Nonzeroness Witnesses

This module proves that the resistance and mobility peanut compression matrices `resAMatrix` and
`mobAMatrix` (`arXiv:2606.11273v1`, Sections 3.3 and 4.4) are strictly nonzero on the concrete
two-disk discretization (`twoDiskMfsCenters`, `twoDiskMfsSources`, `twoDiskFineNodes`,
`twoDiskFineSources`, `twoDiskPeanutNodes`) whenever `tol_c ≤ 0` and `tol_f ≤ 0`:

1. `resAMatrix_witness_ne_zero`: `resAMatrix ... *ᵥ (0 ⊕ᵥ testCoarseForceStrengths) ≠ 0`,
   certified via the normal equations (`Matrix.isLeastSquaresSol_iff_normal_mulVec`) at entry
   `(Sum.inr (0, 1))` of `Cᵀ *ᵥ b`.
2. `mobAMatrix_witness_ne_zero`: `mobAMatrix ... *ᵥ (0 ⊕ᵥ (1, 0, -1, 0)) ≠ 0`, certified via
   the normal equations at entry `(Sum.inl (0, 0))` of `Cᵀ *ᵥ b`.

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `resAMatrix_witness_ne_zero`.
* `mobAMatrix_witness_ne_zero`.

## Source correspondence

* Sections 3.3 and 4.4 (`\eqref{Amat}`, `\eqref{peanut}`, `\eqref{peanut_mob}`):
  `resAMatrix_witness_ne_zero`, `mobAMatrix_witness_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Matrix Metric Set TauCeti.PDE

section NonzeroCompressionBounds

private abbrev FinePairIdxRw := (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2)

private lemma log_lt_of_taylor4 {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a)
    (h : x < 1 + a + a ^ 2 / 2 + a ^ 3 / 6) : Real.log x < a := by
  have hsum : (∑ k ∈ Finset.range 4, a ^ k / k.factorial) ≤ Real.exp a :=
    Real.sum_le_exp_of_nonneg ha 4
  have heval : (∑ k ∈ Finset.range 4, a ^ k / k.factorial) =
      1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  exact (Real.log_lt_log hx (h.trans_le (heval ▸ hsum))).trans_eq (Real.log_exp a)

private lemma stokesletMatrix_one_entry_rw (x y : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
    4 * Real.pi * stokesletMatrix 1 x y a b =
      (-Real.log ‖x - y‖) * (if a = b then 1 else 0) +
        ‖x - y‖ ^ (-2 : ℝ) * ((x a - y a) * (x b - y b)) := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [stokesletMatrix_def, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, PiLp.sub_apply, mul_one]
  rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]

private lemma strictDiagDom_mulVec_bound_rw {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {C_diag C_off : ℝ} (hgap : C_off < C_diag)
    (hdiag : ∀ r : ι, C_diag ≤ |A r r|)
    (hoff : ∀ r : ι, (∑ c ∈ Finset.univ.erase r, |A r c|) ≤ C_off)
    {v b : ι → ℝ} (hAv : A *ᵥ v = b) :
    ∀ c : ι, (C_diag - C_off) * |v c| ≤ sSup (Set.range fun r : ι ↦ |b r|) := by
  obtain ⟨r₀, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ι) (fun r ↦ |v r|) Finset.univ_nonempty
  have hr₀_eq : A r₀ r₀ * v r₀ = b r₀ - ∑ c ∈ Finset.univ.erase r₀, A r₀ c * v c := by
    have hpt := congrFun hAv r₀
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
      at hpt
    linarith
  have hsum_le : ∑ c ∈ Finset.univ.erase r₀, |A r₀ c| * |v c| ≤ C_off * |v r₀| := by
    calc ∑ c ∈ Finset.univ.erase r₀, |A r₀ c| * |v c|
        ≤ ∑ c ∈ Finset.univ.erase r₀, |A r₀ c| * |v r₀| :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ c))
            (abs_nonneg _)
      _ = (∑ c ∈ Finset.univ.erase r₀, |A r₀ c|) * |v r₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ C_off * |v r₀| := mul_le_mul_of_nonneg_right (hoff r₀) (abs_nonneg _)
  have htri : |A r₀ r₀| * |v r₀| ≤ |b r₀| + C_off * |v r₀| := by
    rw [← abs_mul, hr₀_eq]
    calc |b r₀ - ∑ c ∈ Finset.univ.erase r₀, A r₀ c * v c|
        ≤ |b r₀| + |∑ c ∈ Finset.univ.erase r₀, A r₀ c * v c| := abs_sub _ _
      _ ≤ |b r₀| + ∑ c ∈ Finset.univ.erase r₀, |A r₀ c * v c| :=
          add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ = |b r₀| + ∑ c ∈ Finset.univ.erase r₀, |A r₀ c| * |v c| := by simp_rw [abs_mul]
      _ ≤ |b r₀| + C_off * |v r₀| := add_le_add le_rfl hsum_le
  have hdiag_mul : C_diag * |v r₀| ≤ |A r₀ r₀| * |v r₀| :=
    mul_le_mul_of_nonneg_right (hdiag r₀) (abs_nonneg _)
  have hb_le : |b r₀| ≤ sSup (Set.range fun r : ι ↦ |b r|) :=
    le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨r₀, rfl⟩
  intro c
  have hc_mul : (C_diag - C_off) * |v c| ≤ (C_diag - C_off) * |v r₀| :=
    mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ c)) (sub_pos.mpr hgap).le
  linarith

private lemma stokeslet_abs_bound_of_log_bounds (x y : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2)
    {B : ℝ} (hpos : 0 < ‖x - y‖) (hlo : -B ≤ -Real.log ‖x - y‖)
    (hhi : -Real.log ‖x - y‖ + 1 ≤ B) :
    |4 * Real.pi * stokesletMatrix 1 x y a b| ≤ if a = b then B else 1 / 2 := by
  set d := x - y
  rw [stokesletMatrix_one_entry_rw]
  change |(-Real.log ‖d‖) * (if a = b then 1 else 0) + ‖d‖ ^ (-2 : ℝ) * (d a * d b)| ≤ _
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, mul_one]
    have hca : |d a| ≤ ‖d‖ := by simpa using PiLp.norm_apply_le d a
    have hsq : 0 ≤ ‖d‖ ^ (-2 : ℝ) * (d a * d a) :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_self_nonneg _)
    have hle1 : ‖d‖ ^ (-2 : ℝ) * (d a * d a) ≤ 1 := by
      rw [Real.rpow_neg hpos.le, Real.rpow_two]
      have hsq_le : d a * d a ≤ ‖d‖ ^ 2 := by
        simpa [sq, abs_mul_abs_self] using mul_le_mul hca hca (abs_nonneg _) (norm_nonneg _)
      calc (‖d‖ ^ 2)⁻¹ * (d a * d a) ≤ (‖d‖ ^ 2)⁻¹ * ‖d‖ ^ 2 := by gcongr
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [hab, ↓reduceIte, mul_zero, zero_add]
    have hnorm_sq : d a ^ 2 + d b ^ 2 = ‖d‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      have ha01 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
        fin_cases a <;> fin_cases b <;> simp_all
      rcases ha01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; ring]
    have h2ab : 2 * |d a * d b| ≤ ‖d‖ ^ 2 := by
      rw [← hnorm_sq, abs_mul, ← sq_abs (d a), ← sq_abs (d b)]
      nlinarith [sq_nonneg (|d a| - |d b|)]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos (-2 : ℝ)), Real.rpow_neg hpos.le,
      Real.rpow_two]
    calc (‖d‖ ^ 2)⁻¹ * |d a * d b| ≤ (‖d‖ ^ 2)⁻¹ * (‖d‖ ^ 2 / 2) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [hpos.ne']

private lemma fine_diag_block_bound_rw (i : Fin 2) (m : Fin 4) (a b : Fin 2) :
    (a = b → 500 ≤ 4 * Real.pi *
        stokesletMatrix 1 (twoDiskFineNodes i m) (twoDiskFineSources i m) a b ∧
      4 * Real.pi * stokesletMatrix 1 (twoDiskFineNodes i m) (twoDiskFineSources i m) a b ≤ 501) ∧
    (a ≠ b → 4 * Real.pi *
        stokesletMatrix 1 (twoDiskFineNodes i m) (twoDiskFineSources i m) a b = 0) := by
  set u := twoDiskFineNodes i m - twoDiskMfsCenters i
  have hu_norm : ‖u‖ = 1 := (twoDiskFineNodes_geom i).1 m
  have hexp_pos : 0 < Real.exp (-500) := Real.exp_pos _
  have hdiff : twoDiskFineNodes i m - twoDiskFineSources i m = Real.exp (-500) • u := by
    rw [twoDiskFineSources_def, twoDiskFineRadius_def]
    ext c; simp only [u, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hnorm_diff : ‖twoDiskFineNodes i m - twoDiskFineSources i m‖ = Real.exp (-500) := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hexp_pos.le, hu_norm, mul_one]
  have hlog_diff : -Real.log ‖twoDiskFineNodes i m - twoDiskFineSources i m‖ = 500 := by
    rw [hnorm_diff, Real.log_exp]; norm_num
  have hpow_diff : ‖twoDiskFineNodes i m - twoDiskFineSources i m‖ ^ (-2 : ℝ) =
      (Real.exp (-500) ^ 2)⁻¹ := by
    rw [hnorm_diff, Real.rpow_neg hexp_pos.le, Real.rpow_two]
  have hcoord : ∀ c : Fin 2, twoDiskFineNodes i m c - twoDiskFineSources i m c =
      Real.exp (-500) * u c := fun c ↦ by
    simpa [PiLp.sub_apply, PiLp.smul_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v c) hdiff
  have hu_bd : ∀ c : Fin 2, |u c| ≤ 1 := fun c ↦ by
    have hc := PiLp.norm_apply_le u c; rw [hu_norm] at hc; simpa using hc
  have hu_cross : u 0 * u 1 = 0 := by
    fin_cases i <;> fin_cases m <;>
      norm_num [u, PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
  rw [stokesletMatrix_one_entry_rw, hlog_diff, hpow_diff, hcoord a, hcoord b]
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
  · subst hab; simp only [↓reduceIte, mul_one]
    have hprod : (Real.exp (-500) ^ 2)⁻¹ *
        ((Real.exp (-500) * u a) * (Real.exp (-500) * u a)) = (u a) ^ 2 := by
      field_simp [hexp_pos.ne']
    rw [hprod]
    have hsq1 : (u a) ^ 2 ≤ 1 := by
      have h1 := sq_le_sq' (abs_le.mp (hu_bd a)).1 (abs_le.mp (hu_bd a)).2; linarith
    exact ⟨by linarith [sq_nonneg (u a)], by linarith⟩
  · simp only [hab, ↓reduceIte, mul_zero, zero_add]
    have h0 : u a * u b = 0 := by
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hu_cross
      · rw [mul_comm]; exact hu_cross
      · exact absurd rfl hab
    have h1 : (Real.exp (-500) * u a) * (Real.exp (-500) * u b) = 0 := by
      linear_combination (Real.exp (-500) ^ 2) * h0
    rw [h1, mul_zero]

private lemma fine_offDiag_dist_bounds_rw {i k : Fin 2} {m n : Fin 4}
    (hne : (i, m) ≠ (k, n)) :
    1 ≤ ‖twoDiskFineNodes i m - twoDiskFineSources k n‖ ∧
      ‖twoDiskFineNodes i m - twoDiskFineSources k n‖ ≤ 5 := by
  obtain ⟨_, _, hrf0, _⟩ := exp_neg_500_bounds
  have hrf_pos : 0 < twoDiskFineRadius := by linarith
  have hdc_le : ‖twoDiskMfsCenters i - twoDiskMfsCenters k‖ ≤ 3 := by
    have hsq : ‖twoDiskMfsCenters i - twoDiskMfsCenters k‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k <;> norm_num [PiLp.sub_apply, twoDiskMfsCenters_apply]
    nlinarith [norm_nonneg (twoDiskMfsCenters i - twoDiskMfsCenters k)]
  have hupper : ‖twoDiskFineNodes i m - twoDiskFineSources k n‖ ≤ 5 := by
    have htri : twoDiskFineNodes i m - twoDiskFineSources k n =
        (twoDiskFineNodes i m - twoDiskMfsCenters i) +
          (twoDiskMfsCenters i - twoDiskMfsCenters k) +
          (twoDiskMfsCenters k - twoDiskFineSources k n) := by abel
    rw [htri]
    have h1 := norm_add_le ((twoDiskFineNodes i m - twoDiskMfsCenters i) +
      (twoDiskMfsCenters i - twoDiskMfsCenters k)) (twoDiskMfsCenters k - twoDiskFineSources k n)
    have h2 := norm_add_le (twoDiskFineNodes i m - twoDiskMfsCenters i)
      (twoDiskMfsCenters i - twoDiskMfsCenters k)
    rw [norm_sub_rev (twoDiskMfsCenters k)] at h1
    linarith [(twoDiskFineNodes_geom i).1 m, (twoDiskFineSources_geom k).2.1 n]
  refine ⟨?_, hupper⟩
  by_cases hik : i = k
  · subst hik
    have hmn : m ≠ n := fun h ↦ hne (by rw [h])
    set u := twoDiskFineNodes i m - twoDiskMfsCenters i
    set v := twoDiskFineNodes i n - twoDiskMfsCenters i
    have hdiff : twoDiskFineNodes i m - twoDiskFineSources i n = u - twoDiskFineRadius • v := by
      dsimp [u, v]; rw [twoDiskFineSources_def]; abel
    have hinner : inner ℝ u v ≤ 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases m <;> fin_cases n
      all_goals
        first
        | exact absurd rfl hmn
        | (simp only [RCLike.inner_apply, conj_trivial];
            norm_num [u, v, PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsCenters_apply])
    have hsq : 1 ≤ ‖twoDiskFineNodes i m - twoDiskFineSources i n‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hrf_pos.le,
        (twoDiskFineNodes_geom i).1 m, (twoDiskFineNodes_geom i).1 n]
      nlinarith [sq_nonneg twoDiskFineRadius]
    nlinarith [norm_nonneg (twoDiskFineNodes i m - twoDiskFineSources i n)]
  · have hdc : ‖twoDiskMfsCenters i - twoDiskMfsCenters k‖ = 3 := by
      have hsq : ‖twoDiskMfsCenters i - twoDiskMfsCenters k‖ ^ 2 = (3 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases i <;> fin_cases k
        · exact absurd rfl hik
        · norm_num [PiLp.sub_apply, twoDiskMfsCenters_apply]
        · norm_num [PiLp.sub_apply, twoDiskMfsCenters_apply]
        · exact absurd rfl hik
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hdiff : twoDiskMfsCenters i - twoDiskMfsCenters k =
        (twoDiskMfsCenters i - twoDiskFineNodes i m) +
          (twoDiskFineNodes i m - twoDiskFineSources k n) +
          (twoDiskFineSources k n - twoDiskMfsCenters k) := by abel
    have htri1 := norm_add_le
      ((twoDiskMfsCenters i - twoDiskFineNodes i m) +
        (twoDiskFineNodes i m - twoDiskFineSources k n))
      (twoDiskFineSources k n - twoDiskMfsCenters k)
    have htri2 := norm_add_le (twoDiskMfsCenters i - twoDiskFineNodes i m)
      (twoDiskFineNodes i m - twoDiskFineSources k n)
    rw [← hdiff, hdc] at htri1
    rw [norm_sub_rev (twoDiskMfsCenters i) (twoDiskFineNodes i m)] at htri2
    linarith [(twoDiskFineNodes_geom i).1 m, (twoDiskFineSources_geom k).2.1 n]

private lemma fine_offDiag_entry_bound_rw {i k : Fin 2} {m n : Fin 4}
    (hne : (i, m) ≠ (k, n)) (a b : Fin 2) :
    |4 * Real.pi * stokesletMatrix 1 (twoDiskFineNodes i m) (twoDiskFineSources k n) a b| ≤
      if a = b then (2 : ℝ) else 1 / 2 := by
  obtain ⟨hlow, hup⟩ := fine_offDiag_dist_bounds_rw hne
  have hd_pos : 0 < ‖twoDiskFineNodes i m - twoDiskFineSources k n‖ :=
    lt_of_lt_of_le zero_lt_one hlow
  have hlog_ge : 0 ≤ Real.log ‖twoDiskFineNodes i m - twoDiskFineSources k n‖ :=
    Real.log_nonneg hlow
  have hlog_lt2 : Real.log ‖twoDiskFineNodes i m - twoDiskFineSources k n‖ < 2 :=
    (Real.log_le_log hd_pos hup).trans_lt
      (log_lt_of_taylor4 (by norm_num) (by norm_num) (by norm_num))
  exact stokeslet_abs_bound_of_log_bounds _ _ a b hd_pos (by linarith) (by linarith)

private lemma resFMatrix_scaled_diag_and_off_rw :
    let F := resFMatrix 1 (twoDiskFineNodes 0) (twoDiskFineNodes 1)
      (twoDiskFineSources 0) (twoDiskFineSources 1)
    let M : Matrix FinePairIdxRw FinePairIdxRw ℝ := (4 * Real.pi) • F
    (∀ r : FinePairIdxRw, 500 ≤ M r r ∧ M r r ≤ 501 ∧ 500 ≤ |M r r|) ∧
      (∀ r : FinePairIdxRw, (∑ c ∈ Finset.univ.erase r, |M r c|) ≤ 18) := by
  intro F M
  have hpt : ∀ r c : FinePairIdxRw,
      let src := Sum.elim (fun p : Fin 4 × Fin 2 ↦ twoDiskFineNodes 0 p.1)
        (fun p : Fin 4 × Fin 2 ↦ twoDiskFineNodes 1 p.1) r
      let dst := Sum.elim (fun p : Fin 4 × Fin 2 ↦ twoDiskFineSources 0 p.1)
        (fun p : Fin 4 × Fin 2 ↦ twoDiskFineSources 1 p.1) c
      let a := Sum.elim Prod.snd Prod.snd r
      let b := Sum.elim Prod.snd Prod.snd c
      M r c = 4 * Real.pi * stokesletMatrix 1 src dst a b := fun r c ↦ by
    rcases r with ⟨m, a⟩ | ⟨m, a⟩ <;> rcases c with ⟨n, b⟩ | ⟨n, b⟩ <;>
      simp [M, F, resFMatrix_def, mfsPairBlockMatrix_def, Matrix.smul_apply]
  have hdiag : ∀ r : FinePairIdxRw, 500 ≤ M r r ∧ M r r ≤ 501 ∧ 500 ≤ |M r r| := fun r ↦ by
    rcases r with ⟨m, a⟩ | ⟨m, a⟩
    · have h := (fine_diag_block_bound_rw 0 m a a).1 rfl; rw [hpt]
      exact ⟨h.1, h.2, h.1.trans (le_abs_self _)⟩
    · have h := (fine_diag_block_bound_rw 1 m a a).1 rfl; rw [hpt]
      exact ⟨h.1, h.2, h.1.trans (le_abs_self _)⟩
  let comp : FinePairIdxRw → Fin 2 := Sum.elim Prod.snd Prod.snd
  have hoff : ∀ r : FinePairIdxRw, (∑ c ∈ Finset.univ.erase r, |M r c|) ≤ 18 := fun r ↦ by
    have hle : ∀ c ∈ Finset.univ.erase r,
        |M r c| ≤ if comp c = comp r then (2 : ℝ) else 1 / 2 := fun c hc ↦ by
      have hrc := (Finset.ne_of_mem_erase hc).symm
      rcases r with ⟨m, a⟩ | ⟨m, a⟩ <;> rcases c with ⟨n, b⟩ | ⟨n, b⟩ <;>
        rw [hpt] <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
      · by_cases hmn : m = n
        · subst hmn; rw [(fine_diag_block_bound_rw 0 m a b).2 (fun h ↦ hrc (by rw [h])), abs_zero]
          split_ifs <;> norm_num
        · exact (fine_offDiag_entry_bound_rw (i := 0) (k := 0) (fun h ↦ hmn (congrArg Prod.snd h))
            a b).trans (by simp [comp, eq_comm])
      · exact (fine_offDiag_entry_bound_rw (i := 0) (k := 1) (fun h ↦ by cases congrArg Prod.fst h)
          a b).trans (by simp [comp, eq_comm])
      · exact (fine_offDiag_entry_bound_rw (i := 1) (k := 0) (fun h ↦ by cases congrArg Prod.fst h)
          a b).trans (by simp [comp, eq_comm])
      · by_cases hmn : m = n
        · subst hmn; rw [(fine_diag_block_bound_rw 1 m a b).2 (fun h ↦ hrc (by rw [h])), abs_zero]
          split_ifs <;> norm_num
        · exact (fine_offDiag_entry_bound_rw (i := 1) (k := 1) (fun h ↦ hmn (congrArg Prod.snd h))
            a b).trans (by simp [comp, eq_comm])
    have hsum20 : ∑ c : FinePairIdxRw, (if comp c = comp r then (2 : ℝ) else 1 / 2) = 20 := by
      rcases r with ⟨m, a⟩ | ⟨m, a⟩ <;>
        (simp only [comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_four,
          Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr];
         fin_cases a <;> norm_num)
    calc ∑ c ∈ Finset.univ.erase r, |M r c|
        ≤ ∑ c ∈ Finset.univ.erase r, (if comp c = comp r then (2 : ℝ) else 1 / 2) :=
          Finset.sum_le_sum hle
      _ = (∑ c : FinePairIdxRw, (if comp c = comp r then (2 : ℝ) else 1 / 2)) - 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]; simp
      _ = 18 := by rw [hsum20]; norm_num
  exact ⟨hdiag, hoff⟩

private lemma twoDiskPeanutNodes_apply_rw (p : Fin 4) (a : Fin 2) :
    twoDiskPeanutNodes p a =
      match p.1, a.1 with
      | 0, 0 => -1 | 1, 0 => 4 | 2, 0 => 3 / 2
      | 2, 1 => peanutNeckHeight 1 (twoDiskMfsCenters 0) (twoDiskMfsCenters 1) - 1
      | 3, 0 => 3 / 2
      | 3, 1 => -(peanutNeckHeight 1 (twoDiskMfsCenters 0) (twoDiskMfsCenters 1) - 1)
      | _, _ => 0 := rfl

private lemma twoDiskPeanutNodes_eq_zero : twoDiskPeanutNodes 0 = twoDiskFineNodes 0 2 := by
  ext a; fin_cases a <;>
    simp [twoDiskPeanutNodes_apply_rw, twoDiskFineNodes_apply, twoDiskMfsCenters_apply]

private lemma twoDiskPeanutNodes_eq_one : twoDiskPeanutNodes 1 = twoDiskFineNodes 1 0 := by
  ext a; fin_cases a
  · simp [twoDiskPeanutNodes_apply_rw, twoDiskFineNodes_apply, twoDiskMfsCenters_apply]; norm_num
  · simp [twoDiskPeanutNodes_apply_rw, twoDiskFineNodes_apply, twoDiskMfsCenters_apply]

private lemma twoDiskPeanut_neck_bounds :
    let h := peanutNeckHeight 1 (twoDiskMfsCenters 0) (twoDiskMfsCenters 1) - 1
    0 < h ∧ h < 2 / 5 := by
  have hnorm : ‖twoDiskMfsCenters 0 - twoDiskMfsCenters 1‖ = 3 := by
    have hsq : ‖twoDiskMfsCenters 0 - twoDiskMfsCenters 1‖ ^ 2 = 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, twoDiskMfsCenters_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hsq : peanutNeckHeight 1 (twoDiskMfsCenters 0) (twoDiskMfsCenters 1) =
      Real.sqrt (7 / 4) := by
    rw [peanutNeckHeight_def, hnorm]; norm_num
  have h1 : 1 < Real.sqrt (7 / 4) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt (7 / 4) < 7 / 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  dsimp only; rw [hsq]; exact ⟨by linarith, by linarith⟩

private lemma peanut_to_fine_entry_bound {p : Fin 4} (hp : p = 2 ∨ p = 3) (i : Fin 2)
    (n : Fin 4) (a b : Fin 2) :
    |4 * Real.pi * stokesletMatrix 1 (twoDiskPeanutNodes p) (twoDiskFineSources i n) a b| ≤
      if a = b then (1.7 : ℝ) else 1 / 2 := by
  obtain ⟨hh0, hh1⟩ := twoDiskPeanut_neck_bounds
  set h := peanutNeckHeight 1 (twoDiskMfsCenters 0) (twoDiskMfsCenters 1) - 1
  set d := twoDiskPeanutNodes p - twoDiskFineSources i n
  have hpx : twoDiskPeanutNodes p 0 = 3 / 2 := by rcases hp with rfl | rfl <;> rfl
  have hpy : |twoDiskPeanutNodes p 1| = h := by
    rcases hp with rfl | rfl
    · simp [twoDiskPeanutNodes_apply_rw, h, abs_of_pos hh0]
    · change |-h| = h
      rw [abs_neg, abs_of_pos hh0]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hx_lo : 1 / 2 ≤ |d 0| := by
    have hfx : |(twoDiskFineSources i n - twoDiskMfsCenters i) 0| ≤ 1 := by
      have h1 : |(twoDiskFineSources i n - twoDiskMfsCenters i) 0| ≤
          ‖twoDiskFineSources i n - twoDiskMfsCenters i‖ := by
        simpa using PiLp.norm_apply_le (twoDiskFineSources i n - twoDiskMfsCenters i) 0
      exact h1.trans ((twoDiskFineSources_geom i).2.1 n).le
    have hsub : d 0 = twoDiskPeanutNodes p 0 - twoDiskMfsCenters i 0 -
        (twoDiskFineSources i n - twoDiskMfsCenters i) 0 := by simp [d]
    rcases hi with rfl | rfl
    · have hc0 : twoDiskMfsCenters 0 0 = 0 := by simp [twoDiskMfsCenters_apply]
      have hgt : 1 / 2 ≤ d 0 := by rw [hsub, hpx, hc0]; linarith [(abs_le.mp hfx).2]
      exact hgt.trans (le_abs_self _)
    · have hc1 : twoDiskMfsCenters 1 0 = 3 := by simp [twoDiskMfsCenters_apply]
      have hlt : d 0 ≤ -(1 / 2) := by rw [hsub, hpx, hc1]; linarith [(abs_le.mp hfx).1]
      exact (by linarith : 1 / 2 ≤ -d 0).trans (neg_le_abs _)
  have hlow : 1 / 2 ≤ ‖d‖ := hx_lo.trans (by simpa using PiLp.norm_apply_le d 0)
  have hup : ‖d‖ ≤ 3 := by
    have hzc : ‖twoDiskPeanutNodes p - twoDiskMfsCenters i‖ ≤ 2 := by
      have hsq : ‖twoDiskPeanutNodes p - twoDiskMfsCenters i‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hx2 : |(twoDiskPeanutNodes p - twoDiskMfsCenters i) 0| ^ 2 = (3 / 2) ^ 2 := by
          rcases hi with rfl | rfl
          · simp [PiLp.sub_apply, hpx, twoDiskMfsCenters_apply]
          · simp [PiLp.sub_apply, hpx, twoDiskMfsCenters_apply]; norm_num
        have hy2 : |(twoDiskPeanutNodes p - twoDiskMfsCenters i) 1| ^ 2 = h ^ 2 := by
          rcases hi with rfl | rfl <;> simp [PiLp.sub_apply, hpy, twoDiskMfsCenters_apply]
        have hsq_h : h ^ 2 < (2 / 5 : ℝ) ^ 2 := pow_lt_pow_left₀ hh1 hh0.le (by norm_num)
        simp only [PiLp.sub_apply, Real.norm_eq_abs] at hx2 hy2 ⊢
        linarith
      nlinarith [norm_nonneg (twoDiskPeanutNodes p - twoDiskMfsCenters i)]
    have htri := norm_sub_le_norm_sub_add_norm_sub (twoDiskPeanutNodes p) (twoDiskMfsCenters i)
      (twoDiskFineSources i n)
    rw [norm_sub_rev (twoDiskMfsCenters i)] at htri
    linarith [(twoDiskFineSources_geom i).2.1 n]
  have hd_pos : 0 < ‖d‖ := lt_of_lt_of_le (by norm_num) hlow
  have hlog_lo : -0.7 < Real.log ‖d‖ := by
    have hlog2 : Real.log 2 < 0.7 := log_lt_of_taylor4 (by norm_num) (by norm_num) (by norm_num)
    have hle := Real.log_le_log (by norm_num) hlow
    rw [one_div, Real.log_inv] at hle
    linarith
  have hlog_hi : Real.log ‖d‖ < 1.2 :=
    (Real.log_le_log hd_pos hup).trans_lt
      (log_lt_of_taylor4 (by norm_num) (by norm_num) (by norm_num))
  exact stokeslet_abs_bound_of_log_bounds _ _ a b hd_pos (by linarith) (by linarith)

private lemma resDMatrix_mulVec_entry_rw (v : FinePairIdxRw → ℝ) (p : Fin 4) (a : Fin 2) :
    4 * Real.pi * (resDMatrix 1 twoDiskPeanutNodes (twoDiskFineSources 0)
      (twoDiskFineSources 1) *ᵥ v) (p, a) =
      ∑ i : Fin 2, ∑ n : Fin 4, ∑ d : Fin 2,
        (4 * Real.pi * stokesletMatrix 1 (twoDiskPeanutNodes p) (twoDiskFineSources i n) a d) *
          v (if i = 0 then Sum.inl (n, d) else Sum.inr (n, d)) := by
  rw [resDMatrix_def, Matrix.mulVec, dotProduct, Finset.mul_sum, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [mul_assoc, mfsBlockMatrix_apply]

private lemma peanut_resD_entry_bound (p : Fin 4) (hp : p = 2 ∨ p = 3) (a : Fin 2)
    (v : FinePairIdxRw → ℝ) {B : ℝ} (_hB : 0 ≤ B) (hv : ∀ c, |v c| ≤ B) :
    |4 * Real.pi * (resDMatrix 1 twoDiskPeanutNodes (twoDiskFineSources 0)
      (twoDiskFineSources 1) *ᵥ v) (p, a)| ≤ 17.6 * B := by
  have hle : ∀ i : Fin 2, ∀ n : Fin 4, ∑ d : Fin 2,
      |(4 * Real.pi * stokesletMatrix 1 (twoDiskPeanutNodes p) (twoDiskFineSources i n) a d) *
        v (if i = 0 then Sum.inl (n, d) else Sum.inr (n, d))| ≤ 2.2 * B := fun i n ↦ by
    rw [Fin.sum_univ_two]
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases ha with rfl | rfl
    · have hb0 := peanut_to_fine_entry_bound hp i n 0 0
      have hb1 := peanut_to_fine_entry_bound hp i n 0 1
      simp only [↓reduceIte] at hb0
      simp only [Fin.zero_ne_one, ↓reduceIte] at hb1
      have h0 := mul_le_mul hb0 (hv (if i = 0 then Sum.inl (n, 0) else Sum.inr (n, 0)))
        (abs_nonneg _) (by norm_num)
      have h1 := mul_le_mul hb1 (hv (if i = 0 then Sum.inl (n, 1) else Sum.inr (n, 1)))
        (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at h0 h1; linarith
    · have hb0 := peanut_to_fine_entry_bound hp i n 1 0
      have hb1 := peanut_to_fine_entry_bound hp i n 1 1
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hb0
      simp only [↓reduceIte] at hb1
      have h0 := mul_le_mul hb0 (hv (if i = 0 then Sum.inl (n, 0) else Sum.inr (n, 0)))
        (abs_nonneg _) (by norm_num)
      have h1 := mul_le_mul hb1 (hv (if i = 0 then Sum.inl (n, 1) else Sum.inr (n, 1)))
        (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at h0 h1; linarith
  have hsum : ∑ i : Fin 2, ∑ n : Fin 4, ∑ d : Fin 2,
      |(4 * Real.pi * stokesletMatrix 1 (twoDiskPeanutNodes p) (twoDiskFineSources i n) a d) *
        v (if i = 0 then Sum.inl (n, d) else Sum.inr (n, d))| ≤ 17.6 * B := by
    calc ∑ i : Fin 2, ∑ n : Fin 4, ∑ d : Fin 2,
          |(4 * Real.pi * stokesletMatrix 1 (twoDiskPeanutNodes p) (twoDiskFineSources i n) a d) *
            v (if i = 0 then Sum.inl (n, d) else Sum.inr (n, d))|
        ≤ ∑ _i : Fin 2, ∑ _n : Fin 4, (2.2 * B) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun n _ ↦ hle i n
      _ = 17.6 * B := by simp; ring
  rw [resDMatrix_mulVec_entry_rw]
  calc |∑ i : Fin 2, ∑ n : Fin 4, ∑ d : Fin 2,
        (4 * Real.pi * stokesletMatrix 1 (twoDiskPeanutNodes p) (twoDiskFineSources i n) a d) *
          v (if i = 0 then Sum.inl (n, d) else Sum.inr (n, d))|
      ≤ ∑ i : Fin 2, |∑ n : Fin 4, ∑ d : Fin 2,
          (4 * Real.pi * stokesletMatrix 1 (twoDiskPeanutNodes p) (twoDiskFineSources i n) a d) *
            v (if i = 0 then Sum.inl (n, d) else Sum.inr (n, d))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, ∑ n : Fin 4, |∑ d : Fin 2,
          (4 * Real.pi * stokesletMatrix 1 (twoDiskPeanutNodes p) (twoDiskFineSources i n) a d) *
            v (if i = 0 then Sum.inl (n, d) else Sum.inr (n, d))| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, ∑ n : Fin 4, ∑ d : Fin 2,
          |(4 * Real.pi * stokesletMatrix 1 (twoDiskPeanutNodes p) (twoDiskFineSources i n) a d) *
            v (if i = 0 then Sum.inl (n, d) else Sum.inr (n, d))| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun n _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ 17.6 * B := hsum

private lemma resQ_test_entry_rw (m : Fin 4) (a : Fin 2) :
    4 * Real.pi * (resQMatrix 1 (twoDiskFineNodes 0) (twoDiskMfsSources 1) *ᵥ
      testCoarseForceStrengths) (m, a) =
      4 * Real.pi * stokesletMatrix 1 (twoDiskFineNodes 0 m) (twoDiskMfsSources 1 0) a 1 +
        4 * Real.pi * stokesletMatrix 1 (twoDiskFineNodes 0 m) (twoDiskMfsSources 1 1) a 1 := by
  rw [resQMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, mfsBlockMatrix_apply, testCoarseForceStrengths_apply, mul_add]

/-- **Nonzeroness of the resistance peanut compression operator `resAMatrix`.**
On the concrete two-disk discretization (`tol_c ≤ 0`, `tol_f ≤ 0`), applying `resAMatrix` to
`0 ⊕ᵥ testCoarseForceStrengths` produces a strictly nonzero coarse strength vector (certified via
normal equations at the `(Sum.inr (0, 1))` entry of `Cᵀ *ᵥ b`). -/
theorem resAMatrix_witness_ne_zero {tol_c tol_f : ℝ} (htol_c : tol_c ≤ 0) (htol_f : tol_f ≤ 0) :
    let Xf₁ := twoDiskFineNodes 0
    let Xf₂ := twoDiskFineNodes 1
    let Yf₁ := twoDiskFineSources 0
    let Yf₂ := twoDiskFineSources 1
    let Y₁ := twoDiskMfsSources 0
    let Y₂ := twoDiskMfsSources 1
    let z := twoDiskPeanutNodes
    let lam := Sum.elim (0 : Fin 2 × Fin 2 → ℝ) testCoarseForceStrengths
    resAMatrix 1 z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ tol_c tol_f *ᵥ lam ≠ 0 := by
  intro Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ z lam h0
  set F := resFMatrix 1 Xf₁ Xf₂ Yf₁ Yf₂
  set C := resCMatrix 1 z Y₁ Y₂
  set q := resQMatrix 1 Xf₁ Y₂ *ᵥ testCoarseForceStrengths
  set beta := -(F.truncSvdPinv tol_f *ᵥ
    Sum.elim q (resQMatrix 1 Xf₂ Y₁ *ᵥ (0 : Fin 2 × Fin 2 → ℝ)))
  set b := sampleNodalVel z (mfsResPairCorrVel 1 Yf₁ Yf₂ beta)
  have hls := (peanut_res_leastSquares 1 z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ tol_c tol_f 0
    testCoarseForceStrengths).2 htol_c
  dsimp only at hls
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec] at hls
  have hzero_vec : (WithLp.toLp 2 (resAMatrix 1 z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ tol_c tol_f *ᵥ lam)).ofLp =
      0 := h0
  rw [hzero_vec, Matrix.mulVec_zero] at hls
  have hCTb : (Cᵀ *ᵥ b) (Sum.inr (0, 1)) = 0 := by
    have hpt := congrFun hls (Sum.inr (0, 1))
    change 0 = (Cᴴ *ᵥ b) (Sum.inr (0, 1)) at hpt
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpt
    exact hpt.symm
  have hunitF := isUnit_resFMatrix_witness
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).mp hunitF
  have hF_beta : F *ᵥ beta = -(Sum.elim q (0 : Fin 4 × Fin 2 → ℝ)) := by
    dsimp [beta]
    rw [Matrix.mulVec_zero, Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol_f, hunitF.pinv_eq_inv,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mulVec]
  obtain ⟨hdiag, hoff⟩ := resFMatrix_scaled_diag_and_off_rw
  obtain ⟨hq_abs, _⟩ := cross_rhs_bounds
  have hM_beta : ((4 * Real.pi) • F) *ᵥ beta = -((4 * Real.pi) • Sum.elim q 0) := by
    rw [Matrix.smul_mulVec, hF_beta, smul_neg]
  have hrhs_sup : sSup (Set.range fun r : FinePairIdxRw ↦
      |(-((4 * Real.pi) • Sum.elim q (0 : Fin 4 × Fin 2 → ℝ))) r|) ≤ 3 := by
    refine Real.sSup_le ?_ (by norm_num)
    rintro y ⟨r, rfl⟩
    rcases r with ⟨m, a⟩ | ⟨m, a⟩
    · simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, abs_neg, Sum.elim_inl]
      exact hq_abs m a
    · simp
  have hbeta_bd : ∀ c : FinePairIdxRw, |beta c| ≤ 3 / 482 := fun c ↦ by
    have hbd := strictDiagDom_mulVec_bound_rw (C_diag := 500) (C_off := 18) (by norm_num)
      (fun r ↦ (hdiag r).2.2) hoff hM_beta c
    linarith
  have hb0_eq : ∀ a : Fin 2, b (0, a) = (F *ᵥ beta) (Sum.inl (2, a)) := fun a ↦ by
    change sampleNodalVel z (mfsResPairCorrVel 1 Yf₁ Yf₂ beta) (0, a) =
      (resFMatrix 1 Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta) (Sum.inl (2, a))
    rw [resFMatrix_mulVec, Sum.elim_inl, sampleNodalVel_apply, sampleNodalVel_apply]
    dsimp only [z, Xf₁]; rw [twoDiskPeanutNodes_eq_zero]
  have hb1_eq : ∀ a : Fin 2, b (1, a) = (F *ᵥ beta) (Sum.inr (0, a)) := fun a ↦ by
    change sampleNodalVel z (mfsResPairCorrVel 1 Yf₁ Yf₂ beta) (1, a) =
      (resFMatrix 1 Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta) (Sum.inr (0, a))
    rw [resFMatrix_mulVec, Sum.elim_inr, sampleNodalVel_apply, sampleNodalVel_apply]
    dsimp only [z, Xf₂]; rw [twoDiskPeanutNodes_eq_one]
  have hb00 : 4 * Real.pi * b (0, 0) = 0 := by
    rw [hb0_eq 0, hF_beta, Pi.neg_apply, Sum.elim_inl]
    have hq20 : q (2, 0) = 0 := by
      have hmul : 4 * Real.pi * q (2, 0) = 0 := by
        dsimp [q, Xf₁, Y₂]
        rw [resQ_test_entry_rw, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw]
        norm_num [twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    simp [hq20]
  have hb01 : 2 < 4 * Real.pi * b (0, 1) := by
    rw [hb0_eq 1, hF_beta, Pi.neg_apply, Sum.elim_inl]
    have hq21 : (4 * Real.pi) * q (2, 1) < -2 := by
      have hn0 : ‖twoDiskFineNodes 0 2 - twoDiskMfsSources 1 0‖ = 9 / 2 := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply]
      have hn1 : ‖twoDiskFineNodes 0 2 - twoDiskMfsSources 1 1‖ = 7 / 2 := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply]
      have hmul : (4 * Real.pi) * q (2, 1) = -(Real.log (9 / 2) + Real.log (7 / 2)) := by
        dsimp [q, Xf₁, Y₂]
        rw [resQ_test_entry_rw, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw,
          hn0, hn1]
        norm_num [twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
        ring
      have hlog : 2 < Real.log (9 / 2) + Real.log (7 / 2) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        have hexp : Real.exp 2 < (9 / 2 : ℝ) * (7 / 2) := by
          have hsq : (Real.exp 1) ^ 2 < (9 / 2 : ℝ) * (7 / 2) := by
            nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
          rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp
      linarith
    linarith
  have hb1 : ∀ a : Fin 2, b (1, a) = 0 := fun a ↦ by
    rw [hb1_eq a, hF_beta, Pi.neg_apply, Sum.elim_inr, Pi.zero_apply, neg_zero]
  have hb23 : ∀ p : Fin 4, p = 2 ∨ p = 3 → ∀ a : Fin 2,
      |4 * Real.pi * b (p, a)| ≤ 17.6 * (3 / 482) := fun p hp a ↦ by
    have hbmul : b (p, a) = (resDMatrix 1 z Yf₁ Yf₂ *ᵥ beta) (p, a) :=
      (congrFun (resDMatrix_mulVec 1 z Yf₁ Yf₂ beta) (p, a)).symm
    rw [hbmul]
    exact peanut_resD_entry_bound p hp a beta (by norm_num) hbeta_bd
  have hC01 : 4 * Real.pi * C (0, 1) (Sum.inr (0, 1)) < -1 := by
    have hn : ‖z 0 - Y₂ 0‖ = 9 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, z, twoDiskPeanutNodes_apply_rw, Y₂, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hval : 4 * Real.pi * C (0, 1) (Sum.inr (0, 1)) = -Real.log (9 / 2) := by
      simp only [C, resCMatrix_def, Matrix.fromCols_apply_inr, mfsBlockMatrix_apply]
      rw [stokesletMatrix_one_entry_rw, hn]
      norm_num [z, twoDiskPeanutNodes_apply_rw, Y₂, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hlog1 : 1 < Real.log (9 / 2) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.trans (by norm_num))
    linarith
  have hC23 : ∀ p : Fin 4, p = 2 ∨ p = 3 →
      |4 * Real.pi * C (p, 0) (Sum.inr (0, 1))| ≤ 1 / 2 ∧
      |4 * Real.pi * C (p, 1) (Sum.inr (0, 1))| ≤ 5 / 4 := by
    intro p hp
    obtain ⟨hh0, hh1⟩ := twoDiskPeanut_neck_bounds
    set h := peanutNeckHeight 1 (twoDiskMfsCenters 0) (twoDiskMfsCenters 1) - 1
    set d := z p - Y₂ 0
    have hdx : d 0 = -2 := by
      rcases hp with rfl | rfl <;>
        simp [d, z, twoDiskPeanutNodes_apply_rw, Y₂, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply] <;> norm_num
    have hdy : |d 1| = h := by
      rcases hp with rfl | rfl
      · simp [d, h, z, twoDiskPeanutNodes_apply_rw, Y₂, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply, abs_of_pos hh0]
      · have hy0 : Y₂ 0 1 = 0 := by simp [Y₂, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
        have hz3 : z 3 1 = -h := rfl
        change |z 3 1 - Y₂ 0 1| = h
        rw [hz3, hy0, sub_zero, abs_neg, abs_of_pos hh0]
    have hnsq : 4 ≤ ‖d‖ ^ 2 ∧ ‖d‖ ^ 2 ≤ 5 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        hdy, sq_abs, hdx]
      have hhsq : h ^ 2 < 1 := by nlinarith
      exact ⟨by nlinarith [sq_nonneg h], by linarith⟩
    have hd_pos : 0 < ‖d‖ := by nlinarith [norm_nonneg d]
    have hpow : ‖d‖ ^ (-2 : ℝ) = (‖d‖ ^ 2)⁻¹ := by rw [Real.rpow_neg hd_pos.le, Real.rpow_two]
    have hentry (a : Fin 2) : 4 * Real.pi * C (p, a) (Sum.inr (0, 1)) =
        (-Real.log ‖d‖) * (if a = 1 then 1 else 0) + (‖d‖ ^ 2)⁻¹ * (d a * d 1) := by
      dsimp only [C]
      rw [resCMatrix_def, Matrix.fromCols_apply_inr, mfsBlockMatrix_apply,
        stokesletMatrix_one_entry_rw, ← hpow]
      rfl
    constructor
    · simp only [hentry 0, Fin.zero_ne_one, ↓reduceIte, mul_zero, zero_add, hdx]
      rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity)), abs_mul, abs_neg, abs_two, hdy]
      calc (‖d‖ ^ 2)⁻¹ * (2 * h) ≤ (4 : ℝ)⁻¹ * (2 * 1) :=
          mul_le_mul (inv_anti₀ (by norm_num) hnsq.1) (by linarith) (by positivity) (by norm_num)
        _ = 1 / 2 := by norm_num
    · simp only [hentry 1, ↓reduceIte, mul_one]
      have hlog_ge : 0 ≤ Real.log ‖d‖ := Real.log_nonneg (by nlinarith [norm_nonneg d])
      have hlog_le1 : Real.log ‖d‖ ≤ 1 := by
        have hsq_lt : ‖d‖ ^ 2 < (Real.exp 1) ^ 2 := by nlinarith [Real.exp_one_gt_d9]
        have hlt : ‖d‖ < Real.exp 1 := by nlinarith [norm_nonneg d, Real.exp_pos 1]
        exact (Real.log_lt_log hd_pos hlt).le.trans_eq (Real.log_exp 1)
      have hterm2 : 0 ≤ (‖d‖ ^ 2)⁻¹ * (d 1 * d 1) ∧ (‖d‖ ^ 2)⁻¹ * (d 1 * d 1) ≤ 1 / 4 := by
        have h1sq : d 1 * d 1 = h ^ 2 := by rw [← sq, ← sq_abs, hdy]
        have h2 : h ^ 2 ≤ 1 := by nlinarith
        rw [h1sq]; refine ⟨by positivity, ?_⟩
        calc (‖d‖ ^ 2)⁻¹ * h ^ 2 ≤ (4 : ℝ)⁻¹ * 1 := by gcongr; exact hnsq.1
          _ = 1 / 4 := by norm_num
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_neg : (4 * Real.pi) ^ 2 * (Cᵀ *ᵥ b) (Sum.inr (0, 1)) < 0 := by
    have hexp : (4 * Real.pi) ^ 2 * (Cᵀ *ᵥ b) (Sum.inr (0, 1)) =
        ∑ p : Fin 4, ∑ a : Fin 2, (4 * Real.pi * C (p, a) (Sum.inr (0, 1))) *
          (4 * Real.pi * b (p, a)) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Matrix.transpose_apply]; ring
    rw [hexp, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, hb00, hb1 0, hb1 1]
    simp only [mul_zero, zero_add, add_zero]
    have hp0 : (4 * Real.pi * C (0, 1) (Sum.inr (0, 1))) * (4 * Real.pi * b (0, 1)) < -2 := by
      nlinarith
    have hp20 : |(4 * Real.pi * C (2, 0) (Sum.inr (0, 1))) * (4 * Real.pi * b (2, 0))| ≤
        (1 / 2) * (17.6 * (3 / 482)) := by
      rw [abs_mul]
      exact mul_le_mul (hC23 2 (Or.inl rfl)).1 (hb23 2 (Or.inl rfl) 0) (abs_nonneg _) (by norm_num)
    have hp21 : |(4 * Real.pi * C (2, 1) (Sum.inr (0, 1))) * (4 * Real.pi * b (2, 1))| ≤
        (5 / 4) * (17.6 * (3 / 482)) := by
      rw [abs_mul]
      exact mul_le_mul (hC23 2 (Or.inl rfl)).2 (hb23 2 (Or.inl rfl) 1) (abs_nonneg _) (by norm_num)
    have hp30 : |(4 * Real.pi * C (3, 0) (Sum.inr (0, 1))) * (4 * Real.pi * b (3, 0))| ≤
        (1 / 2) * (17.6 * (3 / 482)) := by
      rw [abs_mul]
      exact mul_le_mul (hC23 3 (Or.inr rfl)).1 (hb23 3 (Or.inr rfl) 0) (abs_nonneg _) (by norm_num)
    have hp31 : |(4 * Real.pi * C (3, 1) (Sum.inr (0, 1))) * (4 * Real.pi * b (3, 1))| ≤
        (5 / 4) * (17.6 * (3 / 482)) := by
      rw [abs_mul]
      exact mul_le_mul (hC23 3 (Or.inr rfl)).2 (hb23 3 (Or.inr rfl) 1) (abs_nonneg _) (by norm_num)
    linarith [(le_abs_self _).trans hp20, (le_abs_self _).trans hp21,
      (le_abs_self _).trans hp30, (le_abs_self _).trans hp31]
  rw [hCTb, mul_zero] at hsum_neg
  exact lt_irrefl 0 hsum_neg

private lemma fine_B_rel_rw (i : Fin 2) :
    let B := rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i)
    let K := rigidBodyMatrix (twoDiskFineSources i) (twoDiskMfsCenters i)
    Bᵀ * B = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      (∀ vp : Fin 4 × Fin 2 → ℝ, Kᵀ *ᵥ vp = 0 → Bᵀ *ᵥ vp = 0) ∧
      (∀ (y : Fin 4 × Fin 2 → ℝ) {C : ℝ}, (∀ ma, |y ma| ≤ C) → ∀ j : Fin 3,
        |(Bᵀ *ᵥ y) j| ≤ 4 * C) ∧
      (∀ (w : Fin 3 → ℝ) {D : ℝ}, 0 ≤ D → (∀ j : Fin 3, |w j| ≤ D) → ∀ ma : Fin 4 × Fin 2,
        |(B *ᵥ w) ma| ≤ 2 * D) := by
  intro B K
  have hB_eq : B = rigidBodyMatrix (twoDiskFineNodes 0) 0 := by
    ext ⟨m, a⟩ j
    have hsub : twoDiskFineNodes i m - twoDiskMfsCenters i = twoDiskFineNodes 0 m - 0 := by
      ext c; fin_cases i <;> fin_cases m <;> fin_cases c <;>
        simp [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
    fin_cases j <;> simp [B, hsub]
  have hBB : Bᵀ * B = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hB_eq]; ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.transpose_apply, Fin.sum_univ_four, Fin.sum_univ_two,
        twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
  have hK : K = B * Matrix.diagonal ![1, 1, twoDiskFineRadius] := by
    ext ⟨m, a⟩ j
    rw [Matrix.mul_diagonal]
    have hsrc : twoDiskFineSources i m - twoDiskMfsCenters i =
        twoDiskFineRadius • (twoDiskFineNodes i m - twoDiskMfsCenters i) := by
      rw [twoDiskFineSources_def, add_sub_cancel_left]
    fin_cases j
    · simp [K, B]
    · simp [K, B]
    · simp [K, B, hsrc, planarPerp_smul, mul_comm]
  have hBT_zero : ∀ vp : Fin 4 × Fin 2 → ℝ, Kᵀ *ᵥ vp = 0 → Bᵀ *ᵥ vp = 0 := by
    intro vp hvp
    have hrf : twoDiskFineRadius ≠ 0 := by linarith [exp_neg_500_bounds.2.2.1]
    rw [hK, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec] at hvp
    ext j
    have hj := congrFun hvp j
    fin_cases j <;> simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hj
    · simpa using hj
    · simpa using hj
    · exact (mul_eq_zero.mp (by simpa using hj)).resolve_left hrf
  have hBT_bd : ∀ (y : Fin 4 × Fin 2 → ℝ) {C : ℝ}, (∀ ma, |y ma| ≤ C) → ∀ j : Fin 3,
      |(Bᵀ *ᵥ y) j| ≤ 4 * C := fun y C hy j ↦ by
    have hcol : ∑ ma : Fin 4 × Fin 2, |B ma j| = 4 := by
      rw [hB_eq, Fintype.sum_prod_type, Fin.sum_univ_four]
      fin_cases j <;>
        simp [Fin.sum_univ_two, twoDiskFineNodes_apply, twoDiskMfsCenters_apply] <;> norm_num
    rw [Matrix.mulVec, dotProduct]
    calc |∑ ma : Fin 4 × Fin 2, Bᵀ j ma * y ma|
        ≤ ∑ ma : Fin 4 × Fin 2, |Bᵀ j ma * y ma| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ma : Fin 4 × Fin 2, |B ma j| * |y ma| := by simp_rw [abs_mul, Matrix.transpose_apply]
      _ ≤ ∑ ma : Fin 4 × Fin 2, |B ma j| * C :=
          Finset.sum_le_sum fun ma _ ↦ mul_le_mul_of_nonneg_left (hy ma) (abs_nonneg _)
      _ = (∑ ma : Fin 4 × Fin 2, |B ma j|) * C := (Finset.sum_mul _ _ _).symm
      _ = 4 * C := by rw [hcol]
  have hB_bd : ∀ (w : Fin 3 → ℝ) {D : ℝ}, 0 ≤ D → (∀ j : Fin 3, |w j| ≤ D) →
      ∀ ma : Fin 4 × Fin 2, |(B *ᵥ w) ma| ≤ 2 * D := fun w D hD hw ma ↦ by
    have hrow : ∑ j : Fin 3, |B ma j| ≤ 2 := by
      rcases ma with ⟨m, a⟩
      rw [hB_eq, Fin.sum_univ_three]
      fin_cases m <;> fin_cases a <;>
        simp [twoDiskFineNodes_apply, twoDiskMfsCenters_apply] <;> norm_num
    rw [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin 3, B ma j * w j|
        ≤ ∑ j : Fin 3, |B ma j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 3, |B ma j| * |w j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin 3, |B ma j| * D :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
      _ = (∑ j : Fin 3, |B ma j|) * D := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * D := mul_le_mul_of_nonneg_right hrow hD
  exact ⟨hBB, hBT_zero, hBT_bd, hB_bd⟩

private lemma mfs_source_dipole_orthog (i : Fin 2) (a : ℝ) :
    let d : Fin 2 × Fin 2 → ℝ := fun nb ↦ if nb.2 = 0 then (if nb.1 = 0 then a else -a) else 0
    (rigidBodyMatrix (twoDiskMfsSources i) (twoDiskMfsCenters i))ᵀ *ᵥ d = 0 := by
  intro d
  have hy1 : ∀ j : Fin 2, (twoDiskMfsSources i j - twoDiskMfsCenters i) 1 = 0 := fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp [twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
  rw [rigidBodyMatrix_transpose_mulVec]; ext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · simp [Fin.sum_univ_two, d]
  · simp [Fin.sum_univ_two, d]
  · have hinner (j : Fin 2) :
        inner ℝ (WithLp.toLp 2 ![d (j, 0), d (j, 1)])
          (planarPerp (twoDiskMfsSources i j - twoDiskMfsCenters i)) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
        planarPerp_apply_zero, hy1 j, neg_zero, zero_mul, zero_add]
      have hd1 : (WithLp.toLp 2 ![d (j, 0), d (j, 1)]).ofLp 1 = 0 := by simp [d]
      rw [hd1, map_zero, mul_zero]
    change (∑ j : Fin 2, inner ℝ (WithLp.toLp 2 ![d (j, 0), d (j, 1)])
      (planarPerp (twoDiskMfsSources i j - twoDiskMfsCenters i))) = 0
    rw [Fin.sum_univ_two, hinner 0, hinner 1, add_zero]

private lemma mob_q_witness_vals :
    let Xf₁ := twoDiskFineNodes 0
    let Y₂ := twoDiskMfsSources 1
    let c₁ := twoDiskMfsCenters 1
    let lam₁ : Fin 2 × Fin 2 → ℝ := fun nb ↦ if nb.2 = 0 then (if nb.1 = 0 then 1 else -1) else 0
    let q := mobQMatrix 1 Xf₁ Y₂ c₁ *ᵥ lam₁
    4 * Real.pi * q (0, 0) = -Real.log (5 / 3) ∧
      4 * Real.pi * q (2, 0) = -Real.log (9 / 7) ∧
      4 * Real.pi * q (1, 0) = -(1 / 2) * Real.log (53 / 29) + 96 / 1537 ∧
      4 * Real.pi * q (3, 0) = -(1 / 2) * Real.log (53 / 29) + 96 / 1537 ∧
      4 * Real.pi * q (0, 1) = 0 ∧
      4 * Real.pi * q (2, 1) = 0 ∧
      4 * Real.pi * q (1, 1) = 124 / 1537 ∧
      4 * Real.pi * q (3, 1) = -(124 / 1537) := by
  intro Xf₁ Y₂ c₁ lam₁ q
  have hK1_lam : (rigidBodyMatrix Y₂ c₁)ᵀ *ᵥ lam₁ = 0 := mfs_source_dipole_orthog 1 1
  have hL1_lam : (1 - rigidBodyProj Y₂ c₁) *ᵥ lam₁ = lam₁ := by
    have hne : ∃ j₁ j₂, Y₂ j₁ ≠ Y₂ j₂ := ⟨0, 1, (twoDiskMfsSources_geom 1).1⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, rigidBodyProj_eq_mul_inv c₁ hne, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hK1_lam, Matrix.mulVec_zero,
      Matrix.mulVec_zero, sub_zero]
  have hq_eq : q = mfsBlockMatrix 1 Xf₁ Y₂ *ᵥ lam₁ := by
    dsimp [q]; rw [mobQMatrix_def, ← Matrix.mulVec_mulVec, hL1_lam]
  have hl00 : lam₁ (0, 0) = 1 := rfl
  have hl01 : lam₁ (0, 1) = 0 := rfl
  have hl10 : lam₁ (1, 0) = -1 := rfl
  have hl11 : lam₁ (1, 1) = 0 := rfl
  have hq_calc : ∀ m : Fin 4, ∀ a : Fin 2, 4 * Real.pi * q (m, a) =
      4 * Real.pi * stokesletMatrix 1 (Xf₁ m) (Y₂ 0) a 0 -
        4 * Real.pi * stokesletMatrix 1 (Xf₁ m) (Y₂ 1) a 0 := fun m a ↦ by
    rw [hq_eq, mfsBlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.of_apply, hl00, hl01, hl10, hl11]; ring
  have hsqrt_log : ∀ u v : ℝ, 0 < u → 0 < v →
      -Real.log (Real.sqrt u) - (-Real.log (Real.sqrt v)) = -(1 / 2) * Real.log (u / v) := by
    intro u v hu hv
    rw [Real.log_sqrt hu.le, Real.log_sqrt hv.le, Real.log_div hu.ne' hv.ne']; ring
  have hnorm_half : ∀ m : Fin 4, ∀ j : Fin 2, ∀ v : ℝ, 0 ≤ v →
      (Xf₁ m 0 - Y₂ j 0) ^ 2 + (Xf₁ m 1 - Y₂ j 1) ^ 2 = v ^ 2 → ‖Xf₁ m - Y₂ j‖ = v := by
    intro m j v hv hsq
    refine (sq_eq_sq₀ (norm_nonneg _) hv).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq
  have hn00 : ‖Xf₁ 0 - Y₂ 0‖ = 5 / 2 :=
    hnorm_half 0 0 (5 / 2) (by norm_num) (by norm_num [Xf₁, Y₂, twoDiskFineNodes_apply,
      twoDiskMfsSources_apply, twoDiskMfsCenters_apply])
  have hn01 : ‖Xf₁ 0 - Y₂ 1‖ = 3 / 2 :=
    hnorm_half 0 1 (3 / 2) (by norm_num) (by norm_num [Xf₁, Y₂, twoDiskFineNodes_apply,
      twoDiskMfsSources_apply, twoDiskMfsCenters_apply])
  have hn20 : ‖Xf₁ 2 - Y₂ 0‖ = 9 / 2 :=
    hnorm_half 2 0 (9 / 2) (by norm_num) (by norm_num [Xf₁, Y₂, twoDiskFineNodes_apply,
      twoDiskMfsSources_apply, twoDiskMfsCenters_apply])
  have hn21 : ‖Xf₁ 2 - Y₂ 1‖ = 7 / 2 :=
    hnorm_half 2 1 (7 / 2) (by norm_num) (by norm_num [Xf₁, Y₂, twoDiskFineNodes_apply,
      twoDiskMfsSources_apply, twoDiskMfsCenters_apply])
  have hsqrt_norm (m : Fin 4) (j : Fin 2) (v : ℝ)
      (h : (Xf₁ m 0 - Y₂ j 0) ^ 2 + (Xf₁ m 1 - Y₂ j 1) ^ 2 = v) :
      ‖Xf₁ m - Y₂ j‖ = Real.sqrt v := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using congrArg Real.sqrt h
  have hn10 : ‖Xf₁ 1 - Y₂ 0‖ = Real.sqrt (53 / 4) := hsqrt_norm 1 0 (53 / 4) (by
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply])
  have hn11 : ‖Xf₁ 1 - Y₂ 1‖ = Real.sqrt (29 / 4) := hsqrt_norm 1 1 (29 / 4) (by
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply])
  have hn30 : ‖Xf₁ 3 - Y₂ 0‖ = Real.sqrt (53 / 4) := hsqrt_norm 3 0 (53 / 4) (by
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply])
  have hn31 : ‖Xf₁ 3 - Y₂ 1‖ = Real.sqrt (29 / 4) := hsqrt_norm 3 1 (29 / 4) (by
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply])
  have hp53 : (Real.sqrt (53 / 4)) ^ (-2 : ℝ) = 4 / 53 := by
    rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]; norm_num
  have hp29 : (Real.sqrt (29 / 4)) ^ (-2 : ℝ) = 4 / 29 := by
    rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq_calc 0 0, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw, hn00, hn01]
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]; ring
  · rw [hq_calc 2 0, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw, hn20, hn21]
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]; ring
  · rw [hq_calc 1 0, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw, hn10, hn11,
      hp53, hp29]
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    have hl := hsqrt_log (53 / 4) (29 / 4) (by norm_num) (by norm_num)
    norm_num at hl; linarith
  · rw [hq_calc 3 0, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw, hn30, hn31,
      hp53, hp29]
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    have hl := hsqrt_log (53 / 4) (29 / 4) (by norm_num) (by norm_num)
    norm_num at hl; linarith
  · rw [hq_calc 0 1, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw]
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
  · rw [hq_calc 2 1, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw]
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
  · rw [hq_calc 1 1, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw, hn10, hn11,
      hp53, hp29]
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
  · rw [hq_calc 3 1, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw, hn30, hn31,
      hp53, hp29]
    norm_num [Xf₁, Y₂, twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]

private lemma mob_d_col_eq :
    let Y₁ := twoDiskMfsSources 0
    let Y₂ := twoDiskMfsSources 1
    let c₀ := twoDiskMfsCenters 0
    let c₁ := twoDiskMfsCenters 1
    let z := twoDiskPeanutNodes
    let d_vec : Fin 2 × Fin 2 → ℝ :=
      fun nb ↦ if nb.2 = 0 then (if nb.1 = 0 then 1 / 2 else -(1 / 2)) else 0
    mobCMatrix 1 z Y₁ c₀ Y₂ c₁ *ᵥ Sum.elim (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1) 0 =
      mfsBlockMatrix 1 z Y₁ *ᵥ d_vec := by
  intro Y₁ Y₂ c₀ c₁ z d_vec
  have hK0 : (rigidBodyMatrix Y₁ c₀)ᵀ *ᵥ d_vec = 0 := mfs_source_dipole_orthog 0 (1 / 2)
  have hne : ∃ j₁ j₂, Y₁ j₁ ≠ Y₁ j₂ := ⟨0, 1, (twoDiskMfsSources_geom 0).1⟩
  have hL0 : (1 - rigidBodyProj Y₁ c₀) *ᵥ Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 = d_vec := by
    have hdiff : Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 - d_vec =
        rigidBodyMatrix Y₁ c₀ *ᵥ ![1 / 2, 0, 0] := by
      have hr : ∀ j b, (rigidBodyMatrix Y₁ c₀ *ᵥ ![1 / 2, 0, 0]) (j, b) =
          if b = 0 then 1 / 2 else 0 := fun j b ↦ by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        rcases hb with rfl | rfl <;> simp
      ext ⟨j, b⟩; rw [Pi.sub_apply, hr j b]
      fin_cases j <;> fin_cases b <;> norm_num [d_vec, Pi.single_apply]
    have hL_range :
        (1 - rigidBodyProj Y₁ c₀) *ᵥ (rigidBodyMatrix Y₁ c₀ *ᵥ ![1 / 2, 0, 0]) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, rigidBodyProj_def, Matrix.mulVec_mulVec]
      have hmp : (rigidBodyMatrix Y₁ c₀ * (rigidBodyMatrix Y₁ c₀).pinv * rigidBodyMatrix Y₁ c₀) *ᵥ
          ![1 / 2, 0, 0] = rigidBodyMatrix Y₁ c₀ *ᵥ ![1 / 2, 0, 0] := by
        rw [Matrix.mul_pinv_mul_self]
      rw [hmp, sub_self]
    have hL_d : (1 - rigidBodyProj Y₁ c₀) *ᵥ d_vec = d_vec := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, rigidBodyProj_eq_mul_inv c₀ hne, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hK0, Matrix.mulVec_zero,
        Matrix.mulVec_zero, sub_zero]
    rw [show Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 =
      (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 - d_vec) + d_vec by abel,
      Matrix.mulVec_add, hdiff, hL_range, zero_add, hL_d]
  rw [mobCMatrix_def, ← Matrix.mulVec_mulVec, one_sub_pairFineRigidBodyProj_mulVec_elim,
    Matrix.mulVec_zero, hL0, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]

private lemma mob_cv_bounds :
    let Y₁ := twoDiskMfsSources 0
    let z := twoDiskPeanutNodes
    let d_vec : Fin 2 × Fin 2 → ℝ :=
      fun nb ↦ if nb.2 = 0 then (if nb.1 = 0 then 1 / 2 else -(1 / 2)) else 0
    let cv := mfsBlockMatrix 1 z Y₁ *ᵥ d_vec
    4 * Real.pi * cv (0, 0) < -(1 / 2) ∧
      4 * Real.pi * cv (0, 1) = 0 ∧
      4 * Real.pi * cv (1, 1) = 0 ∧
      |4 * Real.pi * cv (1, 0)| ≤ 0.13 ∧
      ∀ p : Fin 4, p = 2 ∨ p = 3 →
        |4 * Real.pi * cv (p, 0)| ≤ 0.35 ∧ |4 * Real.pi * cv (p, 1)| ≤ 0.18 := by
  intro Y₁ z d_vec cv
  have hrpow {x : ℝ} (hx : 0 ≤ x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg hx, Real.rpow_two]
  have hcv_eq : ∀ p : Fin 4, ∀ a : Fin 2, 4 * Real.pi * cv (p, a) =
      (1 / 2) * (4 * Real.pi * stokesletMatrix 1 (z p) (Y₁ 0) a 0 -
        4 * Real.pi * stokesletMatrix 1 (z p) (Y₁ 1) a 0) := fun p a ↦ by
    dsimp [cv]
    rw [mfsBlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [Matrix.of_apply, d_vec]; ring
  have hlog97_bd : 1 / 4 < Real.log (9 / 7) ∧ Real.log (9 / 7) < 0.255 := by
    refine ⟨?_, log_lt_of_taylor4 (by norm_num) (by norm_num) (by norm_num)⟩
    have hpow : Real.exp 1 < (9 / 7 : ℝ) ^ 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hl := Real.log_lt_log (Real.exp_pos 1) hpow
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcv_eq 0 0, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw]
    have hn0 : ‖z 0 - Y₁ 0‖ = 3 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hn1 : ‖z 0 - Y₁ 1‖ = 1 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hp0 : (3 / 2 : ℝ) ^ (-2 : ℝ) = 4 / 9 := by rw [hrpow (by norm_num)]; norm_num
    have hp1 : (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 := by rw [hrpow (by norm_num)]; norm_num
    rw [hn0, hn1, hp0, hp1]
    norm_num [z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    have hlog3 : 1 < Real.log 3 := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.trans (by norm_num))
    have hlog12 : Real.log (3 / 2) - Real.log (1 / 2) = Real.log 3 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  · rw [hcv_eq 0 1, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw]
    norm_num [z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
  · rw [hcv_eq 1 1, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw]
    norm_num [z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
  · rw [hcv_eq 1 0, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw]
    have hn0 : ‖z 1 - Y₁ 0‖ = 7 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hn1 : ‖z 1 - Y₁ 1‖ = 9 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hp0 : (7 / 2 : ℝ) ^ (-2 : ℝ) = 4 / 49 := by rw [hrpow (by norm_num)]; norm_num
    have hp1 : (9 / 2 : ℝ) ^ (-2 : ℝ) = 4 / 81 := by rw [hrpow (by norm_num)]; norm_num
    rw [hn0, hn1, hp0, hp1]
    norm_num [z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    have hdiv : Real.log (9 / 2) - Real.log (7 / 2) = Real.log (9 / 7) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [show (-Real.log (7 / 2) + Real.log (9 / 2)) = Real.log (9 / 2) - Real.log (7 / 2) by ring,
      hdiv, abs_of_pos (by linarith [hlog97_bd.1])]
    linarith [hlog97_bd.2]
  · intro p hp
    obtain ⟨hh0, hh1⟩ := twoDiskPeanut_neck_bounds
    set h := peanutNeckHeight 1 (twoDiskMfsCenters 0) (twoDiskMfsCenters 1) - 1
    set d₀ := z p - Y₁ 0
    set d₁ := z p - Y₁ 1
    have h0x : d₀ 0 = 1 := by
      rcases hp with rfl | rfl <;>
        simp [d₀, z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply] <;> norm_num
    have h1x : d₁ 0 = 2 := by
      rcases hp with rfl | rfl <;>
        simp [d₁, z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply] <;> norm_num
    have h0y : |d₀ 1| = h := by
      rcases hp with rfl | rfl
      · simp [d₀, h, z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply, abs_of_pos hh0]
      · have hy0 : Y₁ 0 1 = 0 := by simp [Y₁, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
        have hz3 : z 3 1 = -h := rfl
        change |z 3 1 - Y₁ 0 1| = h
        rw [hz3, hy0, sub_zero, abs_neg, abs_of_pos hh0]
    have h1y : d₁ 1 = d₀ 1 := by
      rcases hp with rfl | rfl <;>
        simp [d₀, d₁, z, twoDiskPeanutNodes_apply_rw, Y₁, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply]
    have hn0 : ‖d₀‖ ^ 2 = 1 + h ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        h0y, sq_abs, h0x]; ring
    have hn1 : ‖d₁‖ ^ 2 = 4 + h ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        h1y, h0y, sq_abs, h1x]; ring
    have hhsq : h ^ 2 < 4 / 25 := by nlinarith
    have hd0_pos : 0 < ‖d₀‖ := by nlinarith [norm_nonneg d₀, sq_nonneg h]
    have hd1_pos : 0 < ‖d₁‖ := by nlinarith [norm_nonneg d₁, sq_nonneg h]
    have hp0 : ‖d₀‖ ^ (-2 : ℝ) = (1 + h ^ 2)⁻¹ := by
      rw [Real.rpow_neg hd0_pos.le, Real.rpow_two, hn0]
    have hp1 : ‖d₁‖ ^ (-2 : ℝ) = (4 + h ^ 2)⁻¹ := by
      rw [Real.rpow_neg hd1_pos.le, Real.rpow_two, hn1]
    have hd₀_eq : z p - Y₁ 0 = d₀ := rfl
    have hd₁_eq : z p - Y₁ 1 = d₁ := rfl
    rw [hcv_eq p 0, hcv_eq p 1, stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw,
      stokesletMatrix_one_entry_rw, stokesletMatrix_one_entry_rw, hd₀_eq, hd₁_eq, hp0, hp1]
    constructor
    · simp only [↓reduceIte, mul_one]
      have hlog_eq : -Real.log ‖d₀‖ - (-Real.log ‖d₁‖) =
          (1 / 2) * Real.log ((4 + h ^ 2) / (1 + h ^ 2)) := by
        rw [Real.log_div (by positivity) (by positivity), ← hn0, ← hn1,
          Real.log_pow, Real.log_pow]; push_cast; ring
      have hlog_le : 0 ≤ Real.log ((4 + h ^ 2) / (1 + h ^ 2)) ∧
          Real.log ((4 + h ^ 2) / (1 + h ^ 2)) < 1.4 := by
        have hge1 : 1 ≤ (4 + h ^ 2) / (1 + h ^ 2) := (one_le_div (by positivity)).mpr (by linarith)
        have hlt4 : (4 + h ^ 2) / (1 + h ^ 2) ≤ 4 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith [sq_nonneg h])
        have hlog2 : Real.log 2 < 0.7 := log_lt_of_taylor4 (by norm_num) (by norm_num) (by norm_num)
        have hlog4 : Real.log 4 < 1.4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
        exact ⟨Real.log_nonneg hge1, (Real.log_le_log (by positivity) hlt4).trans_lt hlog4⟩
      have hf0 : 1 / 2 ≤ (1 + h ^ 2)⁻¹ :=
        (le_inv_comm₀ (by norm_num) (by positivity)).mpr (by linarith)
      have hf1_le : 4 * (4 + h ^ 2)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by positivity)]; linarith [sq_nonneg h]
      have hf_diff_le : (1 + h ^ 2)⁻¹ ≤ 4 * (4 + h ^ 2)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div (4 + h ^ 2), mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [sq_nonneg h]
      change |1 / 2 * (-Real.log ‖d₀‖ + (1 + h ^ 2)⁻¹ * (d₀ 0 * d₀ 0) -
        (-Real.log ‖d₁‖ + (4 + h ^ 2)⁻¹ * (d₁ 0 * d₁ 0)))| ≤ 0.35
      rw [h0x, h1x]
      rw [show 1 / 2 * (-Real.log ‖d₀‖ + (1 + h ^ 2)⁻¹ * (1 * 1) -
          (-Real.log ‖d₁‖ + (4 + h ^ 2)⁻¹ * (2 * 2))) =
        1 / 2 * ((-Real.log ‖d₀‖ - (-Real.log ‖d₁‖)) +
          ((1 + h ^ 2)⁻¹ - 4 * (4 + h ^ 2)⁻¹)) by ring, hlog_eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte, mul_zero, zero_add]
      change |1 / 2 * ((1 + h ^ 2)⁻¹ * (d₀ 1 * d₀ 0) - (4 + h ^ 2)⁻¹ * (d₁ 1 * d₁ 0))| ≤ 0.18
      rw [h0x, h1x, h1y]
      rw [show 1 / 2 * ((1 + h ^ 2)⁻¹ * (d₀ 1 * 1) - (4 + h ^ 2)⁻¹ * (d₀ 1 * 2)) =
        d₀ 1 * ((1 / 2) * ((1 + h ^ 2)⁻¹ - 2 * (4 + h ^ 2)⁻¹)) by ring, abs_mul, h0y]
      have hd_bd : 0 ≤ (1 + h ^ 2)⁻¹ - 2 * (4 + h ^ 2)⁻¹ ∧
          (1 + h ^ 2)⁻¹ - 2 * (4 + h ^ 2)⁻¹ ≤ 3 / 4 := by
        have hp_le : 2 * (4 + h ^ 2)⁻¹ ≤ (1 + h ^ 2)⁻¹ := by
          rw [inv_eq_one_div (4 + h ^ 2), inv_eq_one_div (1 + h ^ 2), mul_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [sq_nonneg h]
        have hi_le : (1 + h ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg h])
        have hi2_ge : 1 / 4 ≤ 2 * (4 + h ^ 2)⁻¹ := by
          rw [inv_eq_one_div, mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
        exact ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hd_bd.1)]
      calc h * (1 / 2 * ((1 + h ^ 2)⁻¹ - 2 * (4 + h ^ 2)⁻¹))
          ≤ (2 / 5) * (1 / 2 * (3 / 4)) :=
            mul_le_mul hh1.le (mul_le_mul_of_nonneg_left hd_bd.2 (by norm_num))
              (mul_nonneg (by norm_num) hd_bd.1) (by norm_num)
        _ ≤ 0.18 := by norm_num

/-- **Nonzeroness of the mobility peanut compression operator `mobAMatrix`.**
On the concrete two-disk discretization (`tol_c ≤ 0`, `tol_f ≤ 0`), applying `mobAMatrix` to the
dipole coarse force vector `0 ⊕ᵥ (1, 0, -1, 0)` (which vanishes under the second body's rigid-body
projector `L₁`) produces a strictly nonzero coarse strength vector (certified via normal equations
at `(Sum.inl (0, 0))` of `Cᵀ *ᵥ b`). -/
theorem mobAMatrix_witness_ne_zero {tol_c tol_f : ℝ} (htol_c : tol_c ≤ 0) (htol_f : tol_f ≤ 0) :
    let Xf₁ := twoDiskFineNodes 0
    let Xf₂ := twoDiskFineNodes 1
    let Yf₁ := twoDiskFineSources 0
    let Yf₂ := twoDiskFineSources 1
    let Y₁ := twoDiskMfsSources 0
    let Y₂ := twoDiskMfsSources 1
    let c₀ := twoDiskMfsCenters 0
    let c₁ := twoDiskMfsCenters 1
    let z := twoDiskPeanutNodes
    let lam₁ : Fin 2 × Fin 2 → ℝ := fun nb ↦ if nb.2 = 0 then (if nb.1 = 0 then 1 else -1) else 0
    let lam := Sum.elim (0 : Fin 2 × Fin 2 → ℝ) lam₁
    mobAMatrix 1 z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ c₀ Y₂ c₁ tol_c tol_f *ᵥ lam ≠ 0 := by
  intro Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ c₀ c₁ z lam₁ lam h0
  set Fm := mobFMatrix 1 Xf₁ Xf₂ Yf₁ c₀ Yf₂ c₁
  set C := mobCMatrix 1 z Y₁ c₀ Y₂ c₁
  set Fr := resFMatrix 1 Xf₁ Xf₂ Yf₁ Yf₂
  set B₀ := rigidBodyMatrix Xf₁ c₀
  set B₁ := rigidBodyMatrix Xf₂ c₁
  set q := mobQMatrix 1 Xf₁ Y₂ c₁ *ᵥ lam₁
  set beta := -(Fm.truncSvdPinv tol_f *ᵥ
    Sum.elim q (mobQMatrix 1 Xf₂ Y₁ c₀ *ᵥ (0 : Fin 2 × Fin 2 → ℝ)))
  set b := sampleNodalVel z (mfsPairCorrVel 1 Yf₁ c₀ Yf₂ c₁ beta)
  have hls := (peanut_mob_leastSquares 1 z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ c₀ Y₂ c₁ tol_c tol_f 0 lam₁).2 htol_c
  dsimp only at hls
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec] at hls
  have hzero_vec : (WithLp.toLp 2 (mobAMatrix 1 z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ c₀ Y₂ c₁ tol_c tol_f *ᵥ
      lam)).ofLp = 0 := h0
  rw [hzero_vec, Matrix.mulVec_zero] at hls
  have hCTb : (Cᵀ *ᵥ b) (Sum.inl (0, 0)) = 0 := by
    have hpt := congrFun hls (Sum.inl (0, 0))
    change 0 = (Cᴴ *ᵥ b) (Sum.inl (0, 0)) at hpt
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpt
    exact hpt.symm
  have hunitF := isUnit_mobFMatrix_witness
  have hdetF : IsUnit Fm.det := (Matrix.isUnit_iff_isUnit_det _).mp hunitF
  have hFm_beta : Fm *ᵥ beta = -(Sum.elim q (0 : Fin 4 × Fin 2 → ℝ)) := by
    dsimp [beta]
    rw [Matrix.mulVec_zero, Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol_f, hunitF.pinv_eq_inv,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mulVec]
  obtain ⟨hq00, hq20, hq10, hq30, hq01, hq21, hq11, hq31⟩ := mob_q_witness_vals
  have hlog53 : 1 / 2 < Real.log (5 / 3) ∧ Real.log (5 / 3) < 0.52 := by
    refine ⟨?_, log_lt_of_taylor4 (by norm_num) (by norm_num) (by norm_num)⟩
    have hpow : Real.exp 1 < (5 / 3 : ℝ) ^ 2 := Real.exp_one_lt_d9.trans (by norm_num)
    have hl := Real.log_lt_log (Real.exp_pos 1) hpow
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl; linarith
  have hlog97 : 1 / 4 < Real.log (9 / 7) ∧ Real.log (9 / 7) < 0.255 := by
    refine ⟨?_, log_lt_of_taylor4 (by norm_num) (by norm_num) (by norm_num)⟩
    have hpow : Real.exp 1 < (9 / 7 : ℝ) ^ 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hl := Real.log_lt_log (Real.exp_pos 1) hpow
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl; linarith
  have hlog5329 : 3 / 5 < Real.log (53 / 29) ∧ Real.log (53 / 29) < 0.61 := by
    refine ⟨?_, log_lt_of_taylor4 (by norm_num) (by norm_num) (by norm_num)⟩
    have hexp3 : Real.exp 3 < (53 / 29 : ℝ) ^ 5 := by
      have hsq : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 := by
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have hcb : (Real.exp 1) ^ 3 < (53 / 29 : ℝ) ^ 5 := by
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, hsq]
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hcb
    have hl := Real.log_lt_log (Real.exp_pos 3) hexp3
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl; linarith
  obtain ⟨hBB₀, hBT0_zero, hBT0_bd, _⟩ := fine_B_rel_rw 0
  obtain ⟨hBB₁, hBT1_zero, hBT1_bd, hB1_bd⟩ := fine_B_rel_rw 1
  set vp₀ := (1 - rigidBodyProj Yf₁ c₀) *ᵥ (beta ∘ Sum.inl)
  set vp₁ := (1 - rigidBodyProj Yf₂ c₁) *ᵥ (beta ∘ Sum.inr)
  set vp : FinePairIdxRw → ℝ := Sum.elim vp₀ vp₁
  set w₀ := (rigidBodyMatrix Yf₁ c₀)ᵀ *ᵥ (beta ∘ Sum.inl)
  set w₁ := (rigidBodyMatrix Yf₂ c₁)ᵀ *ᵥ (beta ∘ Sum.inr)
  have hBp₀ : B₀ᵀ *ᵥ vp₀ = 0 :=
    hBT0_zero vp₀ (rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj Yf₁ c₀ _)
  have hBp₁ : B₁ᵀ *ᵥ vp₁ = 0 :=
    hBT1_zero vp₁ (rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj Yf₂ c₁ _)
  have hsplit_beta : beta = Sum.elim (beta ∘ Sum.inl) (beta ∘ Sum.inr) := by ext (q | q) <;> rfl
  have hpart : Fm *ᵥ beta = Fr *ᵥ vp + Sum.elim (B₀ *ᵥ w₀) (B₁ *ᵥ w₁) := by
    dsimp [Fm, Fr]
    rw [mobFMatrix_def, Matrix.add_mulVec]
    have hp₁ : (mfsPairBlockMatrix 1 Xf₁ Xf₂ Yf₁ Yf₂ *
          (1 - pairFineRigidBodyProj Yf₁ c₀ Yf₂ c₁)) *ᵥ beta = Fr *ᵥ vp := by
      rw [← Matrix.mulVec_mulVec]
      conv_lhs => rw [hsplit_beta, one_sub_pairFineRigidBodyProj_mulVec_elim]
      rfl
    have hp₂ : Matrix.fromBlocks (B₀ * (rigidBodyMatrix Yf₁ c₀)ᵀ) 0 0
          (B₁ * (rigidBodyMatrix Yf₂ c₁)ᵀ) *ᵥ beta = Sum.elim (B₀ *ᵥ w₀) (B₁ *ᵥ w₁) := by
      conv_lhs => rw [hsplit_beta, Matrix.fromBlocks_mulVec]
      simp [Matrix.mulVec_mulVec, w₀, w₁]
    rw [hp₁, hp₂]
  set M_res : Matrix FinePairIdxRw FinePairIdxRw ℝ := (4 * Real.pi) • Fr
  set u : FinePairIdxRw → ℝ := -((4 * Real.pi) • Sum.elim q (0 : Fin 4 × Fin 2 → ℝ)) -
    (4 * Real.pi) • Sum.elim (B₀ *ᵥ w₀) (B₁ *ᵥ w₁)
  have hM_eq : M_res *ᵥ vp = u := by
    dsimp [M_res, u]; rw [Matrix.smul_mulVec]
    have h0' := congrArg ((4 * Real.pi) • ·) (hpart.symm.trans hFm_beta)
    rw [smul_add, smul_neg] at h0'
    exact eq_sub_of_add_eq h0'
  obtain ⟨hdiag, hoff⟩ := resFMatrix_scaled_diag_and_off_rw
  set E_err : Matrix FinePairIdxRw FinePairIdxRw ℝ := M_res - (500.5 : ℝ) • 1
  set M_perp : ℝ := sSup (Set.range fun r : FinePairIdxRw ↦ |vp r|)
  have hM_perp_nn : 0 ≤ M_perp := Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)
  have hvp_le : ∀ r : FinePairIdxRw, |vp r| ≤ M_perp := fun r ↦
    le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨r, rfl⟩
  have hE_bd : ∀ r : FinePairIdxRw, |(E_err *ᵥ vp) r| ≤ 18.5 * M_perp := fun r ↦ by
    have hrow : ∑ c : FinePairIdxRw, |E_err r c| ≤ 18.5 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      have hd : |E_err r r| ≤ 0.5 := by
        simp only [E_err, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
          smul_eq_mul, mul_one]
        exact abs_le.mpr ⟨by linarith [(hdiag r).1], by linarith [(hdiag r).2.1]⟩
      have ho : ∑ c ∈ Finset.univ.erase r, |E_err r c| ≤ 18 := by
        have hc : ∑ c ∈ Finset.univ.erase r, |E_err r c| =
            ∑ c ∈ Finset.univ.erase r, |M_res r c| :=
          Finset.sum_congr rfl fun c hc ↦ by
            have hrc := (Finset.ne_of_mem_erase hc).symm; simp [E_err, hrc]
        rw [hc]; exact hoff r
      linarith
    calc |(E_err *ᵥ vp) r|
        = |∑ c : FinePairIdxRw, E_err r c * vp c| := by rw [Matrix.mulVec, dotProduct]
      _ ≤ ∑ c : FinePairIdxRw, |E_err r c| * |vp c| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ (∑ c : FinePairIdxRw, |E_err r c|) * M_perp := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hvp_le c) (abs_nonneg _)
      _ ≤ 18.5 * M_perp := mul_le_mul_of_nonneg_right hrow hM_perp_nn
  have hM_decomp : M_res *ᵥ vp = (500.5 : ℝ) • vp + E_err *ᵥ vp := by
    rw [show M_res = (500.5 : ℝ) • 1 + E_err by dsimp [E_err]; abel, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hblock₀ : (4 : ℝ) • ((4 * Real.pi) • w₀) =
      -(B₀ᵀ *ᵥ ((4 * Real.pi) • q)) - B₀ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inl) := by
    have h0' : (500.5 : ℝ) • vp₀ + (E_err *ᵥ vp) ∘ Sum.inl + (4 * Real.pi) • (B₀ *ᵥ w₀) =
        -((4 * Real.pi) • q) := by
      ext ma
      have hpt := congrFun hM_eq (Sum.inl ma); rw [hM_decomp] at hpt
      simp only [vp, u, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Sum.elim_inl, Function.comp_apply] at hpt ⊢
      linarith
    have hB := congrArg (B₀ᵀ *ᵥ ·) h0'
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hBp₀, smul_zero, zero_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBB₀, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_neg, smul_comm (4 * Real.pi) (4 : ℝ) w₀] at hB
    exact eq_sub_of_add_eq' hB
  have hblock₁ : (4 : ℝ) • ((4 * Real.pi) • w₁) = -(B₁ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inr)) := by
    have h1' : (500.5 : ℝ) • vp₁ + (E_err *ᵥ vp) ∘ Sum.inr + (4 * Real.pi) • (B₁ *ᵥ w₁) = 0 := by
      ext ma
      have hpt := congrFun hM_eq (Sum.inr ma); rw [hM_decomp] at hpt
      simp only [vp, u, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Sum.elim_inr, Pi.zero_apply, neg_zero, mul_zero, zero_sub, Function.comp_apply] at hpt ⊢
      linarith
    have hB := congrArg (B₁ᵀ *ᵥ ·) h1'
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hBp₁, smul_zero, zero_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBB₁, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, smul_comm (4 * Real.pi) (4 : ℝ) w₁] at hB
    exact eq_neg_of_add_eq_zero_right hB
  have hw1_bd : ∀ j : Fin 3, |4 * Real.pi * w₁ j| ≤ 18.5 * M_perp := fun j ↦ by
    have hj := congrArg abs (congrFun hblock₁ j); rw [Pi.neg_apply, abs_neg] at hj
    have hb := hBT1_bd ((E_err *ᵥ vp) ∘ Sum.inr) (fun ma ↦ hE_bd (Sum.inr ma)) j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hj
    linarith
  have hBTq1 : (B₀ᵀ *ᵥ ((4 * Real.pi) • q)) 1 = 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp only [Fin.sum_univ_two, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    have hBcol : ∀ m a, B₀ (m, a) 1 = if a = 1 then 1 else 0 := fun m a ↦ by
      fin_cases m <;> fin_cases a <;> simp [B₀]
    simp only [hBcol, one_mul, zero_mul, ↓reduceIte, zero_ne_one, zero_add]
    rw [hq01, hq11, hq21, hq31]; ring
  have hBTq2 : (B₀ᵀ *ᵥ ((4 * Real.pi) • q)) 2 = 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp only [Fin.sum_univ_two, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [B₀, Xf₁, c₀]
    norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
    linarith [hq10, hq30, hq01, hq21]
  have hw0_1_bd : |4 * Real.pi * w₀ 1| ≤ 18.5 * M_perp := by
    have hj := congrFun hblock₀ 1
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hBTq1, neg_zero, zero_sub]
      at hj
    have hja := congrArg abs hj
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hja
    linarith [hBT0_bd ((E_err *ᵥ vp) ∘ Sum.inl) (fun ma ↦ hE_bd (Sum.inl ma)) 1]
  have hw0_2_bd : |4 * Real.pi * w₀ 2| ≤ 18.5 * M_perp := by
    have hj := congrFun hblock₀ 2
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hBTq2, neg_zero, zero_sub]
      at hj
    have hja := congrArg abs hj
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hja
    linarith [hBT0_bd ((E_err *ᵥ vp) ∘ Sum.inl) (fun ma ↦ hE_bd (Sum.inl ma)) 2]
  have hBTq0 : (B₀ᵀ *ᵥ ((4 * Real.pi) • q)) 0 =
      4 * Real.pi * q (0, 0) + 4 * Real.pi * q (1, 0) +
        4 * Real.pi * q (2, 0) + 4 * Real.pi * q (3, 0) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp only [Fin.sum_univ_two, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    norm_num [B₀]
  set avg := -(4 * Real.pi * q (0, 0) + 4 * Real.pi * q (1, 0) +
    4 * Real.pi * q (2, 0) + 4 * Real.pi * q (3, 0)) / 4
  set err_w0 : ℝ := -(B₀ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inl)) 0 / 4
  have hw0_0_eq : 4 * Real.pi * w₀ 0 = avg + err_w0 := by
    have hj := congrFun hblock₀ 0
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hBTq0] at hj
    dsimp [avg, err_w0]; linarith
  have herr_w0_bd : |err_w0| ≤ 18.5 * M_perp := by
    dsimp [err_w0]; rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [hBT0_bd ((E_err *ᵥ vp) ∘ Sum.inl) (fun ma ↦ hE_bd (Sum.inl ma)) 0]
  have havg_bd : 0.3062 < avg ∧ avg < 0.3152 := by
    dsimp [avg]; rw [hq00, hq10, hq20, hq30]; exact ⟨by linarith, by linarith⟩
  have hu_sup : sSup (Set.range fun r : FinePairIdxRw ↦ |u r|) ≤ 0.22 + 37 * M_perp := by
    refine Real.sSup_le ?_ (by positivity)
    rintro y ⟨r, rfl⟩
    dsimp only
    rcases r with ⟨m, a⟩ | ⟨m, a⟩
    · have hu_in : u (Sum.inl (m, a)) = -(4 * Real.pi * q (m, a)) -
          ((4 * Real.pi) • (B₀ *ᵥ w₀)) (m, a) := by simp [u]
      rw [hu_in]
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      rcases ha with rfl | rfl
      · have hBm0 : ((4 * Real.pi) • (B₀ *ᵥ w₀)) (m, 0) = 4 * Real.pi * w₀ 0 +
            (B₀ (m, 0) 2) * (4 * Real.pi * w₀ 2) := by
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          have hc0 : B₀ (m, 0) 0 = 1 := by fin_cases m <;> simp [B₀]
          have hc1 : B₀ (m, 0) 1 = 0 := by fin_cases m <;> simp [B₀]
          rw [hc0, hc1]; ring
        have hBm2_abs : |B₀ (m, 0) 2| ≤ 1 := by
          dsimp only [B₀, Xf₁, c₀]
          fin_cases m <;> norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
        have hdev : |-(4 * Real.pi * q (m, 0)) - avg| ≤ 0.22 := by
          have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
          rcases hm with rfl | rfl | rfl | rfl <;> [rw [hq00]; rw [hq10]; rw [hq20]; rw [hq30]] <;>
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hBm0, hw0_0_eq]
        have hsplit_eq :
            -(4 * Real.pi * q (m, 0)) - (avg + err_w0 + B₀ (m, 0) 2 * (4 * Real.pi * w₀ 2)) =
              (-(4 * Real.pi * q (m, 0)) - avg) - err_w0 -
                B₀ (m, 0) 2 * (4 * Real.pi * w₀ 2) := by ring
        rw [hsplit_eq]
        have htri :
            |-(4 * Real.pi * q (m, 0)) - avg - err_w0 - B₀ (m, 0) 2 * (4 * Real.pi * w₀ 2)| ≤
              |-(4 * Real.pi * q (m, 0)) - avg| + |err_w0| +
                |B₀ (m, 0) 2| * |4 * Real.pi * w₀ 2| := by
          rw [← abs_mul]; exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        have hprod : |B₀ (m, 0) 2| * |4 * Real.pi * w₀ 2| ≤ 18.5 * M_perp := by
          simpa using mul_le_mul hBm2_abs hw0_2_bd (abs_nonneg _) zero_le_one
        linarith
      · have hBm1 : ((4 * Real.pi) • (B₀ *ᵥ w₀)) (m, 1) =
            4 * Real.pi * w₀ 1 + B₀ (m, 1) 2 * (4 * Real.pi * w₀ 2) := by
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          have hc0 : B₀ (m, 1) 0 = 0 := by fin_cases m <;> simp [B₀]
          have hc1 : B₀ (m, 1) 1 = 1 := by fin_cases m <;> simp [B₀]
          rw [hc0, hc1]; ring
        have hBm2_abs : |B₀ (m, 1) 2| ≤ 1 := by
          dsimp only [B₀, Xf₁, c₀]
          fin_cases m <;> norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
        have hq_abs : |4 * Real.pi * q (m, 1)| ≤ 0.22 := by
          have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
          rcases hm with rfl | rfl | rfl | rfl <;> [rw [hq01]; rw [hq11]; rw [hq21]; rw [hq31]] <;>
            norm_num
        rw [hBm1]
        have htri : |-(4 * Real.pi * q (m, 1)) - (4 * Real.pi * w₀ 1 + B₀ (m, 1) 2 *
              (4 * Real.pi * w₀ 2))| ≤
            |4 * Real.pi * q (m, 1)| + |4 * Real.pi * w₀ 1| +
              |B₀ (m, 1) 2| * |4 * Real.pi * w₀ 2| := by
          rw [← abs_mul]
          calc |-(4 * Real.pi * q (m, 1)) - (4 * Real.pi * w₀ 1 + B₀ (m, 1) 2 *
                  (4 * Real.pi * w₀ 2))|
              ≤ |-(4 * Real.pi * q (m, 1))| +
                  |4 * Real.pi * w₀ 1 + B₀ (m, 1) 2 * (4 * Real.pi * w₀ 2)| := abs_sub _ _
            _ ≤ |4 * Real.pi * q (m, 1)| +
                  (|4 * Real.pi * w₀ 1| + |B₀ (m, 1) 2 * (4 * Real.pi * w₀ 2)|) := by
                rw [abs_neg]; exact add_le_add le_rfl (abs_add_le _ _)
            _ = _ := by rw [abs_mul]; ring
        have hprod : |B₀ (m, 1) 2| * |4 * Real.pi * w₀ 2| ≤ 18.5 * M_perp := by
          simpa using mul_le_mul hBm2_abs hw0_2_bd (abs_nonneg _) zero_le_one
        linarith
    · have hu_in : u (Sum.inr (m, a)) = -((4 * Real.pi) • (B₁ *ᵥ w₁)) (m, a) := by simp [u]
      rw [hu_in, abs_neg]
      have hbd := hB1_bd ((4 * Real.pi) • w₁) (by positivity) hw1_bd (m, a)
      rw [Matrix.mulVec_smul] at hbd
      change |((4 * Real.pi) • (B₁ *ᵥ w₁)) (m, a)| ≤ _ at hbd; linarith
  have hM_perp_bd : M_perp ≤ 0.22 / 445 := by
    have h482 : 482 * M_perp ≤ 0.22 + 37 * M_perp := by
      have hsub : M_perp ≤ (0.22 + 37 * M_perp) / 482 := by
        refine Real.sSup_le ?_ (by positivity)
        rintro y ⟨r, rfl⟩
        have hbd := strictDiagDom_mulVec_bound_rw (C_diag := 500) (C_off := 18) (by norm_num)
          (fun s ↦ (hdiag s).2.2) hoff hM_eq r
        linarith only [hbd, hu_sup]
      linarith only [hsub]
    linarith only [h482]
  have hb_eq_Dres : b = resDMatrix 1 z Yf₁ Yf₂ *ᵥ vp := by
    dsimp [b]
    rw [← mobDMatrix_mulVec 1 z Yf₁ c₀ Yf₂ c₁ beta, mobDMatrix_def, ← Matrix.mulVec_mulVec,
      hsplit_beta, one_sub_pairFineRigidBodyProj_mulVec_elim]; rfl
  have hb00_lt : 4 * Real.pi * b (0, 0) ≤ -0.042 := by
    have hb00_eq : 4 * Real.pi * b (0, 0) = u (Sum.inl (2, 0)) := by
      rw [hb_eq_Dres, ← hM_eq, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, resFMatrix_mulVec,
        Sum.elim_inl, resDMatrix_mulVec, sampleNodalVel_apply, sampleNodalVel_apply]
      dsimp only [z, Xf₁]; rw [twoDiskPeanutNodes_eq_zero]
    have hB0_20 : ((4 * Real.pi) • (B₀ *ᵥ w₀)) (2, 0) = 4 * Real.pi * w₀ 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      dsimp only [B₀, Xf₁, c₀]; norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
    rw [hb00_eq]
    have hu20 : u (Sum.inl (2, 0)) = -(4 * Real.pi * q (2, 0)) - 4 * Real.pi * w₀ 0 := by
      change -(4 * Real.pi * q (2, 0)) - ((4 * Real.pi) • (B₀ *ᵥ w₀)) (2, 0) = _; rw [hB0_20]
    rw [hu20, hw0_0_eq, hq20]
    linarith only [(abs_le.mp herr_w0_bd).1, hlog97.2, havg_bd.1, hM_perp_bd]
  have hb10_bd : |4 * Real.pi * b (1, 0)| ≤ 18.5 * M_perp := by
    have hb10_eq : 4 * Real.pi * b (1, 0) = u (Sum.inr (0, 0)) := by
      rw [hb_eq_Dres, ← hM_eq, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, resFMatrix_mulVec,
        Sum.elim_inr, resDMatrix_mulVec, sampleNodalVel_apply, sampleNodalVel_apply]
      dsimp only [z, Xf₂]; rw [twoDiskPeanutNodes_eq_one]
    have hB1_00 : ((4 * Real.pi) • (B₁ *ᵥ w₁)) (0, 0) = 4 * Real.pi * w₁ 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      dsimp only [B₁, Xf₂, c₁]; norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
    rw [hb10_eq]
    simp only [u, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr,
      Pi.zero_apply, mul_zero, neg_zero, zero_sub]
    change |-((4 * Real.pi) • (B₁ *ᵥ w₁)) (0, 0)| ≤ 18.5 * M_perp
    rw [hB1_00, abs_neg]; exact hw1_bd 0
  have hb23_bd : ∀ p : Fin 4, p = 2 ∨ p = 3 → ∀ a : Fin 2,
      |4 * Real.pi * b (p, a)| ≤ 17.6 * M_perp := fun p hp a ↦ by
    rw [hb_eq_Dres]; exact peanut_resD_entry_bound p hp a vp hM_perp_nn hvp_le
  let d_vec : Fin 2 × Fin 2 → ℝ :=
    fun nb ↦ if nb.2 = 0 then (if nb.1 = 0 then 1 / 2 else -(1 / 2)) else 0
  have hd_col : (C *ᵥ Sum.elim (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1) 0) =
      mfsBlockMatrix 1 z Y₁ *ᵥ d_vec := mob_d_col_eq
  have hC_dot : (Cᵀ *ᵥ b) (Sum.inl (0, 0)) = (mfsBlockMatrix 1 z Y₁ *ᵥ d_vec) ⬝ᵥ b := by
    have hdot : (Cᵀ *ᵥ b) (Sum.inl (0, 0)) =
        (Sum.elim (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℝ)) (0 : Fin 2 × Fin 2 → ℝ)) ⬝ᵥ
          (Cᵀ *ᵥ b) := by
      have hr : (∑ x : Fin 2 × Fin 2, Sum.elim (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℝ))
          (0 : Fin 2 × Fin 2 → ℝ) (Sum.inr x) * (Cᵀ *ᵥ b) (Sum.inr x)) = 0 := by simp
      rw [dotProduct, Fintype.sum_sum_type, hr, add_zero]
      simp only [Sum.elim_inl, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hd_col]
  set cv := mfsBlockMatrix 1 z Y₁ *ᵥ d_vec
  obtain ⟨hcv00, hcv01, hcv11, hcv10, hcv23⟩ := mob_cv_bounds
  have hsum_pos : 0 < (4 * Real.pi) ^ 2 * (Cᵀ *ᵥ b) (Sum.inl (0, 0)) := by
    rw [hC_dot]
    have hexp : (4 * Real.pi) ^ 2 * (cv ⬝ᵥ b) =
        ∑ p : Fin 4, ∑ a : Fin 2, (4 * Real.pi * cv (p, a)) * (4 * Real.pi * b (p, a)) := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hexp, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, hcv01, hcv11]
    simp only [zero_mul, add_zero]
    have hp0 : 0.021 < (4 * Real.pi * cv (0, 0)) * (4 * Real.pi * b (0, 0)) :=
      lt_of_lt_of_le (by linarith only [hcv00])
        (mul_le_mul_of_nonpos_left hb00_lt (by linarith only [hcv00]))
    have hlow (p : Fin 4) (a : Fin 2) {C₁ C₂ : ℝ} (hC : 0 ≤ C₁)
        (h1 : |4 * Real.pi * cv (p, a)| ≤ C₁) (h2 : |4 * Real.pi * b (p, a)| ≤ C₂) :
        -(C₁ * C₂) ≤ (4 * Real.pi * cv (p, a)) * (4 * Real.pi * b (p, a)) :=
      (abs_le.mp (by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hC)).1
    have hp10 := hlow 1 0 (by norm_num) hcv10 hb10_bd
    have hp20 := hlow 2 0 (by norm_num) (hcv23 2 (Or.inl rfl)).1 (hb23_bd 2 (Or.inl rfl) 0)
    have hp21 := hlow 2 1 (by norm_num) (hcv23 2 (Or.inl rfl)).2 (hb23_bd 2 (Or.inl rfl) 1)
    have hp30 := hlow 3 0 (by norm_num) (hcv23 3 (Or.inr rfl)).1 (hb23_bd 3 (Or.inr rfl) 0)
    have hp31 := hlow 3 1 (by norm_num) (hcv23 3 (Or.inr rfl)).2 (hb23_bd 3 (Or.inr rfl) 1)
    linarith only [hp0, hp10, hp20, hp21, hp30, hp31, hM_perp_bd]
  rw [hCTb, mul_zero] at hsum_pos
  exact lt_irrefl 0 hsum_pos

end NonzeroCompressionBounds

end Papers.arxiv_2606_11273

end
