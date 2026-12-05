module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zeng, Houde Liu, Kurunathan
   Ratnavelu, "A Counterexample to the Tang Zhang Schatten Norm Conjecture and Sharp Positive
   Results", arXiv:2608.15558, https://arxiv.org/abs/2608.15558. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2608_15558.BestConstants
public import Papers.arxiv_2608_15558.Defs
public import Papers.arxiv_2608_15558.RankOneOuter

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2608_15558.RankOneGram
import Papers.arxiv_2608_15558.RankOneScalar
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Sharp Rank-One Schatten and Operator-Norm Inequalities for arXiv:2608.15558

Formalizes §1 equiangular lower bounds (`1 < p`), Theorem `thm:rank-one` (`2 ≤ p < ∞`, `m ≥ 2`,
equality classification, `n ≥ m`), and Corollary `cor:rank-one-infinity` (`p = ∞`) from §3
(`sec:rank-one`) of `paper.tex`:
`schattenNorm_smul_one_add_rankOneOuter`, `schattenNorm_rankOne_equiangular_ratio`,
`exists_rankOne_tangZhangConst_extremal`, `tangZhangConst_le_*`, `schattenNorm_rankOne_sum_le`,
`schattenNorm_rankOne_sum_eq_iff`, `schattenNorm_rankOne_sum_eq_iff_symm`,
`card_le_of_schattenNorm_rankOne_sum_eq`, `l2_opNorm_rankOne_sum_le`,
`opNormAbsRankOneConst*_eq_sqrt`, `l2_opNorm_rankOne_unitary_conj`,
`l2_opNorm_abs_rankOne_unitary_conj`, `l2_opNorm_rankOne_sum_eq_iff`,
`l2_opNorm_rankOne_sum_eq_iff_symm`, and `card_le_of_l2_opNorm_rankOne_sum_eq`. Errata: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15558

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

/-! ### Equiangular Gram Schatten Norm and General `1 < p` Lower Bounds -/

/-- Schatten `p`-norm (`0 < p`) of `β • 1 + (λ - β) • w w*` on `Fin m` (`1 ≤ m`, `0 ≤ β ≤ λ`). -/
theorem schattenNorm_smul_one_add_rankOneOuter {m : ℕ} (hm : 1 ≤ m) {p β lam : ℝ} (_hp : 0 < p)
    (hβ : 0 ≤ β) (hβlam : β ≤ lam) {w : EuclideanSpace ℂ (Fin m)} (hw : ‖w‖ = 1) :
    schattenNorm p ((β : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) +
        ((lam - β : ℝ) : ℂ) • rankOneOuter w w) =
      (lam ^ p + ((m : ℝ) - 1) * β ^ p) ^ (1 / p) := by
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin m)) (show Orthonormal ℂ
      (({i₀} : Set (Fin m)).domRestrict fun i ↦ if i = i₀ then w else 0) from
      ⟨fun i ↦ by simp [Set.mem_singleton_iff.mp i.2, hw], fun i j hij ↦ absurd (Subtype.ext
        ((Set.mem_singleton_iff.mp i.2).trans (Set.mem_singleton_iff.mp j.2).symm)) hij⟩)
  have hb0 : b i₀ = w := by simpa using hb i₀ (Set.mem_singleton i₀)
  let G : Matrix (Fin m) (Fin m) ℂ := (β : ℂ) • 1 + ((lam - β : ℝ) : ℂ) • rankOneOuter w w
  have hG_herm : G.IsHermitian := .add (by simp [IsHermitian]) (by simp [IsHermitian])
  let μ : Fin m → ℝ := fun i ↦ if i = i₀ then lam else β
  have hμ_nonneg (i : Fin m) : 0 ≤ μ i := by dsimp only [μ]; split_ifs <;> linarith
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    by_cases hi : i = i₀; · by_cases hj : j = i₀ <;> simp [μ, hi, hj, hβlam]
    · have hj : j ≠ i₀ := fun h ↦ hi (Fin.ext (Nat.le_zero.mp (Fin.le_def.mp (h ▸ hij))))
      simp [μ, hi, hj]
  have hG_eig (i : Fin m) : G.toEuclideanLin (b i) = (μ i : ℂ) • b i := by
    have hlin : G.toEuclideanLin (b i) =
        (β : ℂ) • b i + ((lam - β : ℝ) : ℂ) • (⟪w, b i⟫_ℂ • w) := by
      simp only [G, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin,
        toLpLin_one, LinearMap.id_apply, toEuclideanLin_rankOneOuter]
    by_cases hi : i = i₀
    · subst hi; rw [hlin, (by rw [hb0]; simp [inner_self_eq_norm_sq_to_K, hw] : ⟪w, b i₀⟫_ℂ = 1),
        one_smul, hb0, Complex.ofReal_sub, sub_smul, add_sub_cancel]; simp [μ]
    · rw [hlin, (by rw [← hb0]; exact b.orthonormal.2 (Ne.symm hi) : ⟪w, b i⟫_ℂ = 0),
        zero_smul, smul_zero, add_zero]; simp [μ, hi]
  have hsing (k : Fin m) : G.toEuclideanLin.singularValues k = μ k :=
    (sq_eq_sq₀ (G.toEuclideanLin.singularValues_nonneg k) (hμ_nonneg k)).mp <|
      G.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b
        (fun _ _ hij ↦ pow_le_pow_left₀ (hμ_nonneg _) (hμ_anti hij) 2) (fun i ↦ by
          rw [LinearMap.comp_apply, hG_eig i, map_smul, ← toEuclideanLin_conjTranspose_eq_adjoint,
            hG_herm.eq, hG_eig i, smul_smul, ← Complex.ofReal_mul, sq]; norm_cast) k
  rw [schattenNorm_def, ← Equiv.sum_comp (Fin.castOrderIso (Fintype.card_fin m)).toEquiv.symm,
    Finset.sum_congr rfl fun i _ ↦ (by
      change (G.toEuclideanLin.singularValues (i : ℕ)) ^ p = (μ i) ^ p; rw [hsing i]),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (μ i) ^ p) (Finset.mem_univ i₀),
    Finset.sum_congr rfl fun i hi ↦ (by simp [μ, (Finset.mem_erase.mp hi).1] : (μ i) ^ p = β ^ p),
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one]; simp [μ]

private lemma tangZhang_inner_ids {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 2 ≤ m) :
    let x := tangZhangRoot p m
    1 - tangZhangInner p m = (m : ℝ) / (x + (m : ℝ) - 1) ∧
      1 + ((m : ℝ) - 1) * tangZhangInner p m = (m : ℝ) * x / (x + (m : ℝ) - 1) := by
  have hxm : 0 < tangZhangRoot p m + (m : ℝ) - 1 := by
    have := one_lt_tangZhangRoot hp (by omega : 1 ≤ m)
    have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; linarith
  rw [tangZhangInner_def]; exact ⟨by field_simp [hxm.ne']; ring, by field_simp [hxm.ne']; ring⟩

private lemma equiangular_gram_eq {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    {r s β lam : ℝ} (hr : 0 < r) (hβ : β = r * (1 - s))
    (hlam : lam = r * (1 + ((m : ℝ) - 1) * s)) {v : Fin m → EuclideanSpace ℂ ι}
    (hv : ∀ k, ‖v k‖ = 1) (hinner : ∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = (s : ℂ)) :
    let w : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun _ ↦ ((1 / √(m : ℝ) : ℝ) : ℂ))
    ‖w‖ = 1 ∧ (colWeightedMatrix (fun _ : Fin m ↦ r) v)ᴴ * colWeightedMatrix (fun _ ↦ r) v =
      (β : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + ((lam - β : ℝ) : ℂ) • rankOneOuter w w := by
  intro w; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨by nlinarith [norm_nonneg w, (show ‖w‖ ^ 2 = 1 by
    rw [EuclideanSpace.norm_sq_eq]; simp [w, hm_pos.le, mul_inv_cancel₀ hm_pos.ne'])], ?_⟩
  ext j k; rw [conjTranspose_colWeightedMatrix_mul_self_apply (fun _ ↦ hr.le) v j k,
    Real.sqrt_mul_self hr.le, RCLike.ofReal_eq_complex_ofReal, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, rankOneOuter_apply, (by
      dsimp only [w]; simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; rw [one_div, ← mul_inv, Real.mul_self_sqrt hm_pos.le, one_div] :
      w.ofLp j * star (w.ofLp k) = ((1 / (m : ℝ) : ℝ) : ℂ)),
    show lam - β = r * (m : ℝ) * s by rw [hlam, hβ]; ring]
  by_cases hjk : j = k
  · subst hjk; simp only [Matrix.one_apply_eq, mul_one,
      (by simp [inner_self_eq_norm_sq_to_K, hv j] : ⟪v j, v j⟫_ℂ = 1)]
    norm_cast; rw [hβ, one_div]; field_simp [hm_pos.ne']; ring
  · rw [Matrix.one_apply_ne hjk, mul_zero, zero_add, hinner j k hjk]
    norm_cast; rw [one_div]; field_simp [hm_pos.ne']

attribute [local instance] Classical.decEq in
private lemma rankOne_const_family_ids {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1)
    {v : Fin m → EuclideanSpace ℂ ι} (hv : ∀ k, ‖v k‖ = 1) :
    let A : Fin m → Matrix ι ι ℂ := fun k ↦ (r : ℂ) • rankOneOuter u (v k)
    A ≠ 0 ∧ (∀ k, (A k).rank = 1) ∧ ∑ k, A k = (r : ℂ) • rankOneOuter u (∑ k, v k) ∧
      ∑ k, CFC.abs (A k) =
        colWeightedMatrix (fun _ ↦ r) v * (colWeightedMatrix (fun _ ↦ r) v)ᴴ := by
  intro A; have hrk (k : Fin m) : (A k).rank = 1 := rank_smul_rankOneOuter_eq_one hr.ne'
    (fun h0 ↦ by simp [h0] at hu) (fun h0 ↦ by have hk := hv k; simp [h0] at hk)
  refine ⟨fun h0 ↦ by have h1 := hrk ⟨0, hm⟩; rw [h0] at h1; simp at h1, hrk, by
    ext i j; simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneOuter_apply,
      WithLp.ofLp_sum, Finset.sum_apply, star_sum, ← Finset.mul_sum],
    sum_abs_smul_rankOneOuter_eq_mul_conjTranspose (fun _ ↦ hr.le) (fun k _ ↦ ⟨hu, hv k⟩)⟩

/-- Exact Schatten `p`-norm ratio for a scaled rank-one equiangular family (`1 < p`, `2 ≤ m`). -/
theorem schattenNorm_rankOne_equiangular_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) {v : Fin m → EuclideanSpace ℂ ι}
    (hv : ∀ k, ‖v k‖ = 1) (hinner : ∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = (tangZhangInner p m : ℂ)) :
    let A : Fin m → Matrix ι ι ℂ := fun k ↦ (r : ℂ) • rankOneOuter u (v k)
    A ≠ 0 ∧ (∀ k, (A k).rank = 1) ∧
      schattenNorm p (∑ k, A k) = tangZhangConst p m * schattenNorm p (∑ k, CFC.abs (A k)) ∧
      schattenNorm p (∑ k, A k) / schattenNorm p (∑ k, CFC.abs (A k)) = tangZhangConst p m := by
  intro A; have hp0 : 0 < p := zero_lt_one.trans hp; have hm1 : 1 ≤ m := by omega
  have hm_cast : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  obtain ⟨hA_ne, hrk, hsum_A, habs_V⟩ := rankOne_const_family_ids hm1 hr hu hv
  set x := tangZhangRoot p m; set s := tangZhangInner p m
  have hx1 := one_lt_tangZhangRoot hp hm1; have hx0 : 0 < x := zero_lt_one.trans hx1
  have hxm_pos : 0 < x + (m : ℝ) - 1 := by linarith
  obtain ⟨h1s, h1ms⟩ := tangZhang_inner_ids hp hm
  have hv_sum_norm : ‖∑ k : Fin m, v k‖ = (m : ℝ) * √(x / (x + (m : ℝ) - 1)) := by
    have hrow (j : Fin m) : ⟪v j, ∑ k : Fin m, v k⟫_ℂ = ((1 + ((m : ℝ) - 1) * s : ℝ) : ℂ) := by
      rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        Finset.sum_congr rfl fun k hk ↦ hinner j k (Finset.ne_of_mem_erase hk).symm,
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub hm1, Nat.cast_one]
      simp [inner_self_eq_norm_sq_to_K, hv j]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, sum_inner, mul_pow,
      Real.sq_sqrt (div_nonneg hx0.le hxm_pos.le)]
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    dsimp only [s, x]; rw [h1ms]; ring
  have hnum : schattenNorm p (∑ k : Fin m, A k) = r * (m : ℝ) * √(x / (x + (m : ℝ) - 1)) := by
    rw [hsum_A, schattenNorm_smul hp0, Complex.norm_of_nonneg hr.le,
      schattenNorm_rankOneOuter hp0, hu, one_mul, hv_sum_norm, mul_assoc]
  let β : ℝ := r * (m : ℝ) / (x + (m : ℝ) - 1); let lam : ℝ := r * (m : ℝ) * x / (x + (m : ℝ) - 1)
  have hβ_pos : 0 < β := by positivity
  have hlam_eq_xβ : lam = x * β := by dsimp only [lam, β]; ring
  obtain ⟨hw_norm, hVV_eq⟩ := equiangular_gram_eq (β := β) (lam := lam) hm1 hr
    (by dsimp only [β]; rw [h1s]; ring) (by dsimp only [lam]; rw [h1ms]; ring) hv hinner
  have hden : schattenNorm p (∑ k, CFC.abs (A k)) = β * (x ^ p + (m : ℝ) - 1) ^ (1 / p) := by
    rw [habs_V, schattenNorm_mul_conjTranspose_self_eq hp0, hVV_eq,
      schattenNorm_smul_one_add_rankOneOuter hm1 hp0 hβ_pos.le
        (hlam_eq_xβ ▸ le_mul_of_one_le_left hβ_pos.le hx1.le) hw_norm, hlam_eq_xβ,
      Real.mul_rpow hx0.le hβ_pos.le, show x ^ p * β ^ p + ((m : ℝ) - 1) * β ^ p = β ^ p *
        (x ^ p + (m : ℝ) - 1) by ring, Real.mul_rpow (Real.rpow_nonneg hβ_pos.le p)
        (by linarith [Real.rpow_nonneg hx0.le p]), ← Real.rpow_mul hβ_pos.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one, add_sub_assoc]
  have hratio_mul : schattenNorm p (∑ k, A k) =
      tangZhangConst p m * schattenNorm p (∑ k, CFC.abs (A k)) := by
    rw [hnum, hden, tangZhangConst_def]; dsimp only [β, x] at *
    rw [Real.sqrt_div hx0.le, Real.sqrt_mul hx0.le]
    have hden_ne := (Real.rpow_pos_of_pos (show 0 < tangZhangRoot p m ^ p + (m : ℝ) - 1 by
      linarith [Real.rpow_pos_of_pos hx0 p]) (1 / p)).ne'
    field_simp [hden_ne, hxm_pos.ne', (Real.sqrt_pos.mpr hxm_pos).ne']
    rw [Real.sq_sqrt hxm_pos.le]
  exact ⟨hA_ne, hrk, hratio_mul,
    (div_eq_iff (schattenNorm_sum_abs_pos hp0 hA_ne).ne').mpr hratio_mul⟩

/-- For `1 < p` and `2 ≤ m ≤ n`, a nonzero rank-one `m`-tuple attains `tangZhangConst p m`. -/
theorem exists_rankOne_tangZhangConst_extremal {p : ℝ} {m n : ℕ} (hp : 1 < p) (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    ∃ A : Fin m → Matrix (Fin n) (Fin n) ℂ, A ≠ 0 ∧ (∀ k, (A k).rank = 1) ∧
      schattenNorm p (∑ k, A k) / schattenNorm p (∑ k, CFC.abs (A k)) = tangZhangConst p m := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨v, hv, hinner⟩ := exists_equiangular_unit_vectors hm1 hmn
    (tangZhangInner_pos hp hm1).le (tangZhangInner_lt_one hp hm)
  obtain ⟨hAne, hrk, -, hratio⟩ := schattenNorm_rankOne_equiangular_ratio hp hm one_pos
    ((EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.1 ⟨0, by omega⟩) hv hinner
  exact ⟨_, hAne, hrk, hratio⟩

/-- Lower bound `tangZhangConst p m ≤ schattenAbsRankOneConstFixed p m n`. -/
theorem tangZhangConst_le_schattenAbsRankOneConstFixed {p : ℝ} {m n : ℕ} (hp : 1 < p)
    (hm : 2 ≤ m) (hmn : m ≤ n) : tangZhangConst p m ≤ schattenAbsRankOneConstFixed p m n :=
  let ⟨_, _, hrk, hr⟩ := exists_rankOne_tangZhangConst_extremal hp hm hmn
  hr ▸ div_le_schattenAbsRankOneConstFixed hp.le ‹_› fun k ↦ (hrk k).le

/-- Lower bound `tangZhangConst p m ≤ schattenAbsRankOneConst p m`. -/
theorem tangZhangConst_le_schattenAbsRankOneConst {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 2 ≤ m) :
    tangZhangConst p m ≤ schattenAbsRankOneConst p m :=
  (tangZhangConst_le_schattenAbsRankOneConstFixed hp hm le_rfl).trans
    (schattenAbsRankOneConstFixed_le_schattenAbsRankOneConst hp.le (by omega))

/-- Lower bound `tangZhangConst p m ≤ schattenAbsConstFixed p m n`. -/
theorem tangZhangConst_le_schattenAbsConstFixed {p : ℝ} {m n : ℕ} (hp : 1 < p) (hm : 2 ≤ m)
    (hmn : m ≤ n) : tangZhangConst p m ≤ schattenAbsConstFixed p m n :=
  (tangZhangConst_le_schattenAbsRankOneConstFixed hp hm hmn).trans
    (schattenAbsRankOneConstFixed_le_schattenAbsConstFixed hp.le)

/-- Lower bound `tangZhangConst p m ≤ schattenAbsConst p m`. -/
theorem tangZhangConst_le_schattenAbsConst {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 2 ≤ m) :
    tangZhangConst p m ≤ schattenAbsConst p m :=
  (tangZhangConst_le_schattenAbsRankOneConst hp hm).trans
    (schattenAbsRankOneConst_le_schattenAbsConst hp.le)

/-! ### Sharp Rank-One Schatten `p`-Norm Bound (`2 ≤ p < ∞`, `m ≥ 2`) and Symmetries -/

/-- Simultaneous unit-modulus phase change preserves `rankOneOuter u v`. -/
theorem rankOneOuter_smul_unit {ι : Type*} {θ : ℂ} (hθ : ‖θ‖ = 1)
    (u v : EuclideanSpace ℂ ι) : rankOneOuter (θ • u) (θ • v) = rankOneOuter u v := by
  have hθ_mul : θ * star θ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]; norm_num
  ext i j; simp only [rankOneOuter_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul]
  linear_combination (u.ofLp i * star (v.ofLp j)) * hθ_mul

attribute [local instance] Classical.decEq in
private lemma rankOne_gram_setup {ι : Type*} [Fintype ι] {m : ℕ} [Nonempty (Fin m)]
    {A : Fin m → Matrix ι ι ℂ} (hA : A ≠ 0) {r : Fin m → ℝ} (hr : ∀ k, 0 ≤ r k)
    {u v : Fin m → EuclideanSpace ℂ ι} (huv : ∀ k, 0 < r k → ‖u k‖ = 1 ∧ ‖v k‖ = 1)
    (hAk : ∀ k, A k = (r k : ℂ) • rankOneOuter (u k) (v k)) :
    let R := ∑ k : Fin m, r k; let U := colWeightedMatrix r u; let V := colWeightedMatrix r v
    let L := Uᴴ * U; let G := Vᴴ * V
    0 < R ∧ ∑ k, A k = U * Vᴴ ∧ ∑ k, CFC.abs (A k) = V * Vᴴ ∧
      L.PosSemidef ∧ G.PosSemidef ∧ Complex.re L.trace = R ∧ Complex.re G.trace = R ∧
      R ≤ (m : ℝ) *
        (posSemidef_conjTranspose_colWeightedMatrix_mul_self r v).isHermitian.maxEigenvalue ∧
      0 < (posSemidef_conjTranspose_colWeightedMatrix_mul_self r
        v).isHermitian.maxEigenvalue := by
  intro R U V L G; have hm_pos : (0 : ℝ) < m := by simpa using Fintype.card_pos (α := Fin m)
  have hR_pos : 0 < R := lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ hr k) fun h0 ↦ hA
    (funext fun k ↦ by simp [hAk k,
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hr j).mp h0.symm k (Finset.mem_univ k)])
  have hG_psd := posSemidef_conjTranspose_colWeightedMatrix_mul_self r v
  have hG_tr : Complex.re G.trace = R := by simpa only [RCLike.re_to_complex] using
    trace_conjTranspose_colWeightedMatrix_mul_self hr (fun k hk ↦ (huv k hk).2)
  have hR_le : R ≤ (m : ℝ) * hG_psd.isHermitian.maxEigenvalue := by
    rw [← hG_tr]; simpa only [RCLike.re_to_complex, Fintype.card_fin] using
      re_trace_le_card_mul_maxEigenvalue (𝕜 := ℂ) hG_psd.isHermitian
  exact ⟨hR_pos, (Finset.sum_congr rfl fun k _ ↦ hAk k).trans
      (sum_smul_rankOneOuter_eq_mul_conjTranspose hr _ _),
    (Finset.sum_congr rfl fun k _ ↦ congrArg CFC.abs (hAk k)).trans
      (sum_abs_smul_rankOneOuter_eq_mul_conjTranspose hr huv),
    posSemidef_conjTranspose_colWeightedMatrix_mul_self r u, hG_psd,
    by simpa only [RCLike.re_to_complex] using
      trace_conjTranspose_colWeightedMatrix_mul_self hr (fun k hk ↦ (huv k hk).1),
    hG_tr, hR_le, lt_of_lt_of_le (div_pos hR_pos hm_pos) ((div_le_iff₀' hm_pos).mpr hR_le)⟩

private lemma rankOne_equiangular_reconstruct {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    {r : Fin m → ℝ} (hr : ∀ k, 0 ≤ r k) {u v : Fin m → EuclideanSpace ℂ ι}
    (huv : ∀ k, 0 < r k → ‖u k‖ = 1 ∧ ‖v k‖ = 1) {A : Fin m → Matrix ι ι ℂ}
    (hAk : ∀ k, A k = (r k : ℂ) • rankOneOuter (u k) (v k)) {β lam s : ℝ} (hβ : 0 < β)
    (hR_pos : 0 < ∑ k : Fin m, r k) (hR_decomp : ∑ k : Fin m, r k = (lam - β) + (m : ℝ) * β)
    (hlam_s : lam - β = (∑ k : Fin m, r k) * s) {w : EuclideanSpace ℂ (Fin m)}
    (hL_eq : (colWeightedMatrix r u)ᴴ * colWeightedMatrix r u =
      ((∑ k : Fin m, r k : ℝ) : ℂ) • rankOneOuter w w)
    (hG_eq : (colWeightedMatrix r v)ᴴ * colWeightedMatrix r v = (β : ℂ) •
      (1 : Matrix (Fin m) (Fin m) ℂ) + ((lam - β : ℝ) : ℂ) • rankOneOuter w w) :
    ∃ (r₀ : ℝ) (u₀ : EuclideanSpace ℂ ι) (v' : Fin m → EuclideanSpace ℂ ι), 0 < r₀ ∧ ‖u₀‖ = 1 ∧
      (∀ k, ‖v' k‖ = 1) ∧ (∀ j k, j ≠ k → ⟪v' j, v' k⟫_ℂ = (s : ℂ)) ∧
      ∀ k, A k = (r₀ : ℂ) • rankOneOuter u₀ (v' k) := by
  set R := ∑ k : Fin m, r k; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLk (k : Fin m) : ((colWeightedMatrix r u)ᴴ * colWeightedMatrix r u) k k = (r k : ℂ) := by
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      conjTranspose_colWeightedMatrix_mul_self_diag hr (fun j hj ↦ (huv j hj).1) k
  have hLk' (k : Fin m) : ((colWeightedMatrix r u)ᴴ * colWeightedMatrix r u) k k =
      ((R * ‖w.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hL_eq, Matrix.smul_apply, smul_eq_mul, rankOneOuter_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hw_sq (k : Fin m) : ‖w.ofLp k‖ ^ 2 = 1 / (m : ℝ) := by
    have hre := Complex.ofReal_injective <| (hLk' k).symm.trans <| (hLk k).trans <|
      (by simpa only [RCLike.ofReal_eq_complex_ofReal] using
        conjTranspose_colWeightedMatrix_mul_self_diag hr (fun j hj ↦ (huv j hj).2) k :
        ((colWeightedMatrix r v)ᴴ * colWeightedMatrix r v) k k = (r k : ℂ)).symm.trans (by
          rw [hG_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
            smul_eq_mul, Matrix.one_apply_eq, mul_one, rankOneOuter_apply, Complex.star_def,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast)
    rw [hR_decomp] at hre; exact eq_one_div_of_mul_eq_one_right
      (mul_left_cancel₀ hβ.ne' (show β * ((m : ℝ) * ‖w.ofLp k‖ ^ 2) = β * 1 by linarith))
  have hr_const (k : Fin m) : r k = R / (m : ℝ) := by
    rw [Complex.ofReal_injective ((hLk k).symm.trans (hLk' k)), hw_sq k]; ring
  let r₀ := R / (m : ℝ); have hr₀_pos : 0 < r₀ := div_pos hR_pos hm_pos
  have hRm : (m : ℝ) * r₀ = R := by dsimp only [r₀]; rw [mul_div_cancel₀ _ hm_pos.ne']
  let θ : Fin m → ℂ := fun k ↦ (√(m : ℝ) : ℂ) * w.ofLp k
  have hθ_norm (k : Fin m) : ‖θ k‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    dsimp only [θ]; rw [norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hm_pos.le, hw_sq k]; field_simp [hm_pos.ne']
  have hmw_mul (k : Fin m) : (m : ℂ) * (w.ofLp k * star (w.ofLp k)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_sq k]
    push_cast; field_simp [hm_pos.ne']
  have halign (x : Fin m → EuclideanSpace ℂ ι) (c : ℂ) {j k : Fin m}
      (hM : ((colWeightedMatrix r x)ᴴ * colWeightedMatrix r x) j k =
        (r₀ : ℂ) * (c * ((m : ℂ) * (w.ofLp j * star (w.ofLp k))))) :
      ⟪θ j • x j, θ k • x k⟫_ℂ = c := by
    have hx_jk : ⟪x j, x k⟫_ℂ = c * ((m : ℂ) * (w.ofLp j * star (w.ofLp k))) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne') <| (by
        rw [conjTranspose_colWeightedMatrix_mul_self_apply hr x j k, hr_const j, hr_const k,
          Real.sqrt_mul_self hr₀_pos.le, RCLike.ofReal_eq_complex_ofReal] :
        ((colWeightedMatrix r x)ᴴ * colWeightedMatrix r x) j k =
          (r₀ : ℂ) * ⟪x j, x k⟫_ℂ).symm.trans hM
    have hsqrt_m : (√(m : ℝ) : ℂ) * (√(m : ℝ) : ℂ) = (m : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le, Complex.ofReal_natCast]
    simp only [inner_smul_left, inner_smul_right, θ, map_mul, Complex.conj_ofReal, hx_jk]
    simp only [← Complex.star_def]
    linear_combination c * (w.ofLp j * star (w.ofLp j)) * (w.ofLp k * star (w.ofLp k)) *
      (m : ℂ) * hsqrt_m + c * ((m : ℂ) * (w.ofLp j * star (w.ofLp j))) * hmw_mul k + c * hmw_mul j
  let u' : Fin m → EuclideanSpace ℂ ι := fun k ↦ θ k • u k
  have hu'_norm (k : Fin m) : ‖u' k‖ = 1 := by
    rw [norm_smul, hθ_norm k, one_mul, (huv k (hr_const k ▸ hr₀_pos)).1]
  have hu'_eq (k : Fin m) : u' k = u' ⟨0, hm⟩ := sub_eq_zero.mp <| norm_eq_zero.mp <|
    sq_eq_zero_iff.mp (by rw [norm_sub_sq (𝕜 := ℂ), hu'_norm k, hu'_norm ⟨0, hm⟩, halign u 1 (by
      rw [hL_eq, ← hRm, Matrix.smul_apply, smul_eq_mul, rankOneOuter_apply]
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast]; ring)]; norm_num)
  exact ⟨r₀, u' ⟨0, hm⟩, fun k ↦ θ k • v k, hr₀_pos, hu'_norm ⟨0, hm⟩,
    fun k ↦ by rw [norm_smul, hθ_norm k, one_mul, (huv k (hr_const k ▸ hr₀_pos)).2],
    fun j k hjk ↦ halign v s (by
      rw [hG_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.one_apply_ne hjk, mul_zero, zero_add, rankOneOuter_apply, hlam_s, ← hRm]
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast]; ring),
    fun k ↦ by rw [hAk k, hr_const k, ← hu'_eq k, rankOneOuter_smul_unit (hθ_norm k)]⟩

private lemma schattenNorm_rankOne_bound_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) {A : Fin m → Matrix ι ι ℂ} (hA : A ≠ 0)
    (hrk : ∀ k, (A k).rank ≤ 1) :
    schattenNorm p (∑ k, A k) ≤ tangZhangConst p m * schattenNorm p (∑ k, CFC.abs (A k)) ∧
      (schattenNorm p (∑ k, A k) = tangZhangConst p m * schattenNorm p (∑ k, CFC.abs (A k)) →
        ∃ (r : ℝ) (u : EuclideanSpace ℂ ι) (v : Fin m → EuclideanSpace ℂ ι),
          0 < r ∧ ‖u‖ = 1 ∧ (∀ k, ‖v k‖ = 1) ∧
            (∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = (tangZhangInner p m : ℂ)) ∧
            ∀ k, A k = (r : ℂ) • rankOneOuter u (v k)) := by
  have hp1 : 1 < p := lt_of_lt_of_le one_lt_two hp; have hp0 : 0 < p := zero_lt_one.trans hp1
  have hm1 : 1 ≤ m := Nat.one_le_of_lt hm; have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hm)
  choose r u v hr huv hAk using fun k ↦ (rank_le_one_iff_exists_rankOneOuter (A k)).mp (hrk k)
  let R := ∑ k : Fin m, r k; let U := colWeightedMatrix r u; let V := colWeightedMatrix r v
  let L := Uᴴ * U; let G := Vᴴ * V; let S := CFC.sqrt L; let K := S * G * S
  obtain ⟨hR_pos, hUV, hVV, hL_psd, hG_psd, hL_tr, hG_tr, hR_le_mlam, hlam_pos⟩ :=
    rankOne_gram_setup hA hr huv hAk
  let lam := hG_psd.isHermitian.maxEigenvalue
  have hL_tr' : Complex.re L.trace = R := hL_tr; have hG_tr' : Complex.re G.trace = R := hG_tr
  have hS : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian.eq
  have hK_psd : K.PosSemidef := (show (V * S)ᴴ * (V * S) = K by simp only [conjTranspose_mul,
    hS, Matrix.mul_assoc, K, G]) ▸ posSemidef_conjTranspose_mul_self (V * S)
  have hK_tr : Complex.re K.trace = Complex.re (L * G).trace := by
    simpa only [RCLike.re_to_complex] using re_trace_sqrt_mul_mul_sqrt_eq_re_trace_mul hL_psd G
  have hK_tr_nonneg : 0 ≤ Complex.re K.trace := (Complex.nonneg_iff.mp hK_psd.trace_nonneg).1
  have hnum_le_K : schattenNorm p (∑ k : Fin m, A k) ≤ √(Complex.re K.trace) := by
    refine (Real.rpow_le_rpow_iff (schattenNorm_nonneg p _) (Real.sqrt_nonneg _) hp0).mp ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hK_tr_nonneg, one_div_mul_eq_div, hUV,
      (by
        simpa only [RCLike.re_to_complex] using schattenNorm_rankOneSum_rpow hp0 U V :
        schattenNorm p (U * Vᴴ) ^ p = Complex.re ((K ^ (p / 2)).trace))]
    simpa only [RCLike.re_to_complex] using re_trace_rpow_le_rpow_re_trace hK_psd (by linarith)
  have hK_le_Rlam : √(Complex.re K.trace) ≤ √(R * lam) := Real.sqrt_le_sqrt <| by
    rw [hK_tr, mul_comm R lam, ← hL_tr']
    simpa only [RCLike.re_to_complex] using
      re_trace_mul_le_maxEigenvalue_mul_re_trace hL_psd hG_psd.isHermitian
  let i₀ : Fin (Fintype.card (Fin m)) := ⟨0, Fintype.card_pos⟩; let s_rest := Finset.univ.erase i₀
  have hs_rest_ne : s_rest.Nonempty :=
    ⟨⟨1, (Fintype.card_fin m).symm ▸ hm⟩, by simp [s_rest, i₀, Fin.ext_iff]⟩
  have hs_rest_card : (s_rest.card : ℝ) = (m : ℝ) - 1 := by
    simp [s_rest, Finset.card_erase_of_mem (Finset.mem_univ i₀), Nat.cast_sub hm1]
  have hG_sum_eig : ∑ i, hG_psd.isHermitian.eigenvalues₀ i = R := by
    rw [← hG_tr', hG_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum,
      ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re, hG_psd.isHermitian.eigenvalues_apply_equivOfCardEq i]
  have hlam_eig0 : hG_psd.isHermitian.eigenvalues₀ i₀ = lam :=
    hG_psd.isHermitian.maxEigenvalue_def.symm
  have hrest_sum : ∑ i ∈ s_rest, hG_psd.isHermitian.eigenvalues₀ i = R - lam := by
    have hs := Finset.add_sum_erase Finset.univ hG_psd.isHermitian.eigenvalues₀
      (Finset.mem_univ i₀); linarith
  have hden_rpow : schattenNorm p (∑ k, CFC.abs (A k)) ^ p =
      lam ^ p + ∑ i ∈ s_rest, (hG_psd.isHermitian.eigenvalues₀ i) ^ p := by
    rw [hVV, schattenNorm_absRankOneSum_rpow hp0 V hG_psd.isHermitian,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hlam_eig0]
  have hden_conv : (R - lam) ^ p / ((m : ℝ) - 1) ^ (p - 1) ≤
      ∑ i ∈ s_rest, (hG_psd.isHermitian.eigenvalues₀ i) ^ p := by
    simpa [hrest_sum, hs_rest_card] using
      rpow_sum_div_le_sum_rpow hs_rest_ne hp1 (fun i _ ↦ hG_psd.eigenvalues₀_nonneg i)
  have h_strict_of_eqR (heqR : lam = R) : schattenNorm p (∑ k, A k) <
      tangZhangConst p m * schattenNorm p (∑ k, CFC.abs (A k)) := by
    have hR_le_den : R ≤ schattenNorm p (∑ k, CFC.abs (A k)) :=
      (Real.rpow_le_rpow_iff hR_pos.le (schattenNorm_nonneg p _) hp0).mp (by
        rw [hden_rpow, heqR]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
          Real.rpow_nonneg (hG_psd.eigenvalues₀_nonneg i) p))
    exact (((hnum_le_K.trans hK_le_Rlam).trans (by rw [heqR, Real.sqrt_mul_self hR_pos.le])).trans
      hR_le_den).trans_lt (lt_mul_of_one_lt_left (schattenNorm_sum_abs_pos hp0 hA)
        (one_lt_tangZhangConst hp1 hm))
  rcases eq_or_lt_of_le (sub_nonneg.mp (hrest_sum ▸
      Finset.sum_nonneg fun i _ ↦ hG_psd.eigenvalues₀_nonneg i)) with heqR | hlam_lt_R
  · exact ⟨(h_strict_of_eqR heqR).le, fun heq ↦ absurd heq (h_strict_of_eqR heqR).ne⟩
  · let β := (R - lam) / ((m : ℝ) - 1); let y := lam / β
    have hβ_pos : 0 < β := div_pos (sub_pos.mpr hlam_lt_R) hm1_pos
    have hy1 : 1 ≤ y := by
      rw [le_div_iff₀ hβ_pos]; dsimp only [β]; rw [one_mul, div_le_iff₀ hm1_pos]; linarith
    have hR_lam_sub : R - lam = ((m : ℝ) - 1) * β := (mul_div_cancel₀ _ hm1_pos.ne').symm
    have hlam_by : lam = β * y := (mul_div_cancel₀ _ hβ_pos.ne').symm
    have hR_eq : R = β * (y + (m : ℝ) - 1) := by linarith
    have hRlam_eq : √(R * lam) = β * √(y * (y + (m : ℝ) - 1)) := by
      rw [hR_eq, hlam_by, show β * (y + (m : ℝ) - 1) * (β * y) = β ^ 2 * (y * (y + (m : ℝ) - 1))
        by ring, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ_pos.le]
    have hD_base_pos : 0 < y ^ p + (m : ℝ) - 1 := by
      linarith [Real.rpow_pos_of_pos (zero_lt_one.trans_le hy1) p]
    let D := β * (y ^ p + (m : ℝ) - 1) ^ (1 / p)
    have hD_pos : 0 < D := mul_pos hβ_pos (Real.rpow_pos_of_pos hD_base_pos _)
    have hDp_eq : D ^ p = lam ^ p + (R - lam) ^ p / ((m : ℝ) - 1) ^ (p - 1) := by
      have hrp1 : ((m : ℝ) - 1) ^ p = ((m : ℝ) - 1) * ((m : ℝ) - 1) ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hm1_pos 1 _, Real.rpow_one]
      dsimp only [D]; rw [Real.mul_rpow hβ_pos.le (Real.rpow_nonneg hD_base_pos.le _),
        ← Real.rpow_mul hD_base_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one, hR_lam_sub,
        hlam_by, Real.mul_rpow hβ_pos.le (by linarith), Real.mul_rpow hm1_pos.le hβ_pos.le, hrp1]
      field_simp [(Real.rpow_pos_of_pos hm1_pos _).ne']; ring
    have hD_le_den : D ≤ schattenNorm p (∑ k, CFC.abs (A k)) :=
      (Real.rpow_le_rpow_iff hD_pos.le (schattenNorm_nonneg p _) hp0).mp (by
        rw [hDp_eq, hden_rpow]; exact add_le_add le_rfl hden_conv)
    have hprofile_mul : β * √(y * (y + (m : ℝ) - 1)) = rankOneProfile p m y * D := by
      rw [rankOneProfile_apply]; dsimp only [D]
      field_simp [(Real.rpow_pos_of_pos hD_base_pos (1 / p)).ne']
    have htz_pos := tangZhangConst_pos hp1 hm1
    have hnum_le_prof : schattenNorm p (∑ k : Fin m, A k) ≤ rankOneProfile p m y * D :=
      (hnum_le_K.trans hK_le_Rlam).trans (hRlam_eq.trans hprofile_mul).le
    have hle1 := mul_le_mul_of_nonneg_right (rankOneProfile_le_tangZhangConst hp hm hy1) hD_pos.le
    have hle2 := mul_le_mul_of_nonneg_left hD_le_den htz_pos.le
    refine ⟨hnum_le_prof.trans (hle1.trans hle2), fun heq ↦ ?_⟩
    have hprof_eq : rankOneProfile p m y = tangZhangConst p m :=
      mul_right_cancel₀ hD_pos.ne' (by linarith)
    have hy_eq : y = tangZhangRoot p m :=
      (rankOneProfile_eq_tangZhangConst_iff hp hm hy1).mp hprof_eq
    have hD_eq : D = schattenNorm p (∑ k : Fin m, CFC.abs (A k)) :=
      mul_left_cancel₀ htz_pos.ne' (by linarith)
    have hsqrt_eq : √(Complex.re K.trace) = √(R * lam) := by
      linarith [hnum_le_K, hK_le_Rlam, hRlam_eq.trans hprofile_mul,
        congrArg₂ (· * ·) hprof_eq hD_eq]
    have heig_rest (i : Fin (Fintype.card (Fin m))) (hi : i ≠ i₀) :
        hG_psd.isHermitian.eigenvalues₀ i = β := by
      have hp_eq := congrArg (· ^ p) hD_eq; rw [hDp_eq, hden_rpow] at hp_eq
      simpa [hrest_sum, hs_rest_card] using (rpow_sum_div_eq_sum_rpow_iff hs_rest_ne hp1
        fun j _ ↦ hG_psd.eigenvalues₀_nonneg j).mp (by rw [hrest_sum, hs_rest_card]; linarith) i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hlam_xβ : lam = tangZhangRoot p m * β := by
      dsimp only [y] at hy_eq; rw [← hy_eq, div_mul_cancel₀ _ hβ_pos.ne']
    have hgap (i : Fin (Fintype.card (Fin m))) (hi : i ≠ i₀) :
        hG_psd.isHermitian.eigenvalues₀ i < lam := (heig_rest i hi).symm ▸ hlam_xβ ▸
      lt_mul_of_one_lt_left hβ_pos (one_lt_tangZhangRoot hp1 hm1)
    have hGL : G * L = (lam : ℂ) • L :=
      (re_trace_mul_eq_maxEigenvalue_mul_re_trace_iff hL_psd hG_psd.isHermitian).mp <| by
        have hK_eq := (Real.sqrt_inj hK_tr_nonneg (mul_nonneg hR_pos.le hlam_pos.le)).mp hsqrt_eq
        simpa only [RCLike.re_to_complex] using (show Complex.re (L * G).trace =
          lam * Complex.re L.trace by rw [← hK_tr, hK_eq, hL_tr', mul_comm])
    obtain ⟨w, hw_norm, hw_eig⟩ := exists_unit_maxEigenvector (𝕜 := ℂ) hG_psd.isHermitian
    have hL_eq : L = (R : ℂ) • rankOneOuter w w := by
      have h := eq_smul_rankOneOuter_of_posSemidef_of_mul_eq_smul hL_psd hG_psd.isHermitian
        hlam_eig0 hgap hGL hw_norm hw_eig
      rwa [RCLike.re_to_complex, hL_tr'] at h
    have hlam_s : lam - β = R * tangZhangInner p m := by
      have hx := one_lt_tangZhangRoot hp1 hm1
      rw [hlam_xβ, show R = (tangZhangRoot p m + (m : ℝ) - 1) * β by linarith [hR_eq, hy_eq],
        tangZhangInner_def]; field_simp [(by linarith : tangZhangRoot p m + (m : ℝ) - 1 ≠ 0)]
    exact rankOne_equiangular_reconstruct hm1 hr huv hAk hβ_pos hR_pos (by linarith) hlam_s hL_eq
      (eq_smul_one_add_rankOneOuter_of_eigenvalues₀ hG_psd.isHermitian hlam_eig0 heig_rest
        hw_norm hw_eig)

/-- **Sharp rank-one Schatten `p`-norm bound** (`2 ≤ p < ∞`, `m ≥ 2`). -/
theorem schattenNorm_rankOne_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} {m : ℕ}
    (hp : 2 ≤ p) (hm : 2 ≤ m) {A : Fin m → Matrix ι ι ℂ} (hrk : ∀ k, (A k).rank ≤ 1) :
    schattenNorm p (∑ k, A k) ≤ tangZhangConst p m * schattenNorm p (∑ k, CFC.abs (A k)) := by
  by_cases hA : A = 0; · subst hA; simp [schattenNorm_zero (by linarith : (0 : ℝ) < p)]
  · exact (schattenNorm_rankOne_bound_and_eq hp hm hA hrk).1

/-- Ratio form of the sharp rank-one Schatten `p`-norm bound (`2 ≤ p < ∞`, `m ≥ 2`). -/
theorem schattenNorm_rankOne_sum_div_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} {m : ℕ}
    (hp : 2 ≤ p) (hm : 2 ≤ m) {A : Fin m → Matrix ι ι ℂ} (hA : A ≠ 0)
    (hrk : ∀ k, (A k).rank ≤ 1) :
    schattenNorm p (∑ k, A k) / schattenNorm p (∑ k, CFC.abs (A k)) ≤ tangZhangConst p m :=
  (div_le_iff₀ (schattenNorm_sum_abs_pos (by linarith) hA)).mpr
    (schattenNorm_rankOne_sum_le hp hm hrk)

/-- Fixed-dimension constant `schattenAbsRankOneConstFixed p m n = tangZhangConst p m`. -/
theorem schattenAbsRankOneConstFixed_eq_tangZhangConst {p : ℝ} {m n : ℕ} (hp : 2 ≤ p)
    (hm : 2 ≤ m) (hmn : m ≤ n) : schattenAbsRankOneConstFixed p m n = tangZhangConst p m :=
  le_antisymm ((schattenAbsRankOneConstFixed_le_iff (by linarith) (by omega) (by omega)).mpr
    fun _ hA hrk ↦ schattenNorm_rankOne_sum_div_le hp hm hA hrk)
    (tangZhangConst_le_schattenAbsRankOneConstFixed (by linarith) hm hmn)

/-- Dimension-free rank-one constant `schattenAbsRankOneConst p m = tangZhangConst p m`. -/
theorem schattenAbsRankOneConst_eq_tangZhangConst {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) :
    schattenAbsRankOneConst p m = tangZhangConst p m :=
  le_antisymm ((schattenAbsRankOneConst_le_iff (by linarith)).mpr fun _ hn ↦
    (schattenAbsRankOneConstFixed_le_iff (by linarith) (by omega) hn).mpr
      fun _ hA hrk ↦ schattenNorm_rankOne_sum_div_le hp hm hA hrk)
    (tangZhangConst_le_schattenAbsRankOneConst (by linarith) hm)

/-- Unitary invariance of matrix modulus: `CFC.abs (W₁ * A * W₂) = W₂ᴴ * CFC.abs A * W₂`. -/
theorem abs_unitary_mul_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W₁ W₂ : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    CFC.abs ((W₁ : Matrix ι ι ℂ) * A * (W₂ : Matrix ι ι ℂ)) =
      (W₂ : Matrix ι ι ℂ)ᴴ * CFC.abs A * (W₂ : Matrix ι ι ℂ) := by
  let P := (W₂ : Matrix ι ι ℂ)ᴴ * CFC.abs A * (W₂ : Matrix ι ι ℂ)
  have hsq : ((W₁ : Matrix ι ι ℂ) * A * (W₂ : Matrix ι ι ℂ))ᴴ *
      ((W₁ : Matrix ι ι ℂ) * A * (W₂ : Matrix ι ι ℂ)) = P * P := by
    simp only [conjTranspose_mul, P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W₁ : Matrix ι ι ℂ)ᴴ, (by
        simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W₁.2 :
        (W₁ : Matrix ι ι ℂ)ᴴ * _ = 1), Matrix.one_mul, ← Matrix.mul_assoc Aᴴ A,
      ← Matrix.abs_mul_self, Matrix.mul_assoc (CFC.abs A), ← Matrix.mul_assoc (W₂ : Matrix ι ι ℂ),
      (by simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp W₂.2 :
        (W₂ : Matrix ι ι ℂ) * _ = 1), Matrix.one_mul]
  rw [CFC.abs, star_eq_conjTranspose, hsq]
  exact CFC.sqrt_mul_self P ((posSemidef_abs A).conjTranspose_mul_mul_same _).nonneg

/-- Multiplication on both sides by unitary matrices preserves matrix rank. -/
theorem rank_unitary_mul_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W₁ W₂ : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ((W₁ : Matrix ι ι ℂ) * A * (W₂ : Matrix ι ι ℂ)).rank = A.rank := by
  have hdet (W : unitaryGroup ι ℂ) : IsUnit (W : Matrix ι ι ℂ).det :=
    isUnit_iff_exists_inv'.mpr ⟨(W : Matrix ι ι ℂ)ᴴ.det, by rw [← det_mul, (by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W.2 :
      (W : Matrix ι ι ℂ)ᴴ * _ = 1), det_one]⟩
  rw [rank_mul_eq_left_of_isUnit_det _ _ (hdet W₂), rank_mul_eq_right_of_isUnit_det _ _ (hdet W₁)]

private lemma sum_abs_unitary_conj {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (W₁ W₂ : unitaryGroup ι ℂ) (A : α → Matrix ι ι ℂ) :
    ∑ k : α, CFC.abs ((W₁ : Matrix ι ι ℂ) * A k * (W₂ : Matrix ι ι ℂ)) =
      ((star W₂ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) * (∑ k : α, CFC.abs (A k)) *
        (W₂ : Matrix ι ι ℂ) := by
  simp_rw [abs_unitary_mul_mul_unitary W₁ W₂, Unitary.coe_star, star_eq_conjTranspose,
    Finset.mul_sum, Finset.sum_mul]

/-- Common left and right unitary multiplication preserves `schattenNorm p (∑ k, A k)`. -/
theorem schattenNorm_rankOne_unitary_conj {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ℝ) (W₁ W₂ : unitaryGroup ι ℂ) (A : α → Matrix ι ι ℂ) :
    schattenNorm p (∑ k : α, (W₁ : Matrix ι ι ℂ) * A k * (W₂ : Matrix ι ι ℂ)) =
      schattenNorm p (∑ k : α, A k) := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, schattenNorm_mul_unitary, schattenNorm_unitary_mul]

/-- Unitary multiplication preserves `schattenNorm p (∑ k, CFC.abs (A k))`. -/
theorem schattenNorm_abs_rankOne_unitary_conj {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (p : ℝ) (W₁ W₂ : unitaryGroup ι ℂ) (A : α → Matrix ι ι ℂ) :
    schattenNorm p (∑ k : α, CFC.abs ((W₁ : Matrix ι ι ℂ) * A k * (W₂ : Matrix ι ι ℂ))) =
      schattenNorm p (∑ k : α, CFC.abs (A k)) := by
  rw [sum_abs_unitary_conj, schattenNorm_mul_unitary, schattenNorm_unitary_mul]

/-- Common positive scaling scales `schattenNorm p (∑ k, A k)` and `∑ k, CFC.abs (A k)` by `c`. -/
theorem schattenNorm_rankOne_smul_pos {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {p c : ℝ} (hp : 0 < p) (hc : 0 < c) (A : α → Matrix ι ι ℂ) :
    schattenNorm p (∑ k : α, (c : ℂ) • A k) = c * schattenNorm p (∑ k : α, A k) ∧
      schattenNorm p (∑ k : α, CFC.abs ((c : ℂ) • A k)) =
        c * schattenNorm p (∑ k : α, CFC.abs (A k)) :=
  ⟨by rw [← Finset.smul_sum, schattenNorm_smul hp, Complex.norm_of_nonneg hc.le], by
    simp_rw [Complex.coe_smul, CFC.abs_smul, Real.norm_of_nonneg hc.le, ← Finset.smul_sum,
      ← Complex.coe_smul]
    rw [schattenNorm_smul hp, Complex.norm_of_nonneg hc.le]⟩

/-- **Equality classification for the sharp rank-one Schatten `p`-norm bound**. -/
theorem schattenNorm_rankOne_sum_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} {m : ℕ}
    (hp : 2 ≤ p) (hm : 2 ≤ m) {A : Fin m → Matrix ι ι ℂ} (hA : A ≠ 0)
    (hrk : ∀ k, (A k).rank ≤ 1) :
    schattenNorm p (∑ k, A k) = tangZhangConst p m * schattenNorm p (∑ k, CFC.abs (A k)) ↔
      ∃ (r : ℝ) (u : EuclideanSpace ℂ ι) (v : Fin m → EuclideanSpace ℂ ι),
        0 < r ∧ ‖u‖ = 1 ∧ (∀ k, ‖v k‖ = 1) ∧
          (∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = (tangZhangInner p m : ℂ)) ∧
          ∀ k, A k = (r : ℂ) • rankOneOuter u (v k) :=
  ⟨(schattenNorm_rankOne_bound_and_eq hp hm hA hrk).2, fun ⟨_, _, _, hr, hu, hv, hi, hAk⟩ ↦
    (funext hAk).symm ▸
      (schattenNorm_rankOne_equiangular_ratio (by linarith) hm hr hu hv hi).2.2.1⟩

/-- **Equality classification up to unitary, scale, and phase symmetries (`2 ≤ p < ∞`, `m ≥ 2`)**:
equality holds in `thm:rank-one` if and only if `A` arises from a canonical equiangular rank-one
family via common input/output unitaries `W₁, W₂`, a positive scale `c > 0`, and unit-modulus
phases `θ k`. -/
theorem schattenNorm_rankOne_sum_eq_iff_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) {A : Fin m → Matrix ι ι ℂ} (hA : A ≠ 0)
    (hrk : ∀ k, (A k).rank ≤ 1) :
    schattenNorm p (∑ k, A k) = tangZhangConst p m * schattenNorm p (∑ k, CFC.abs (A k)) ↔
      ∃ (W₁ W₂ : unitaryGroup ι ℂ) (c r : ℝ) (θ : Fin m → ℂ)
        (u : EuclideanSpace ℂ ι) (v : Fin m → EuclideanSpace ℂ ι),
        0 < c ∧ 0 < r ∧ (∀ k, ‖θ k‖ = 1) ∧ ‖u‖ = 1 ∧ (∀ k, ‖v k‖ = 1) ∧
          (∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = (tangZhangInner p m : ℂ)) ∧
          ∀ k, A k = (c : ℂ) • ((W₁ : Matrix ι ι ℂ) *
            ((r : ℂ) • rankOneOuter (θ k • u) (θ k • v k)) * (W₂ : Matrix ι ι ℂ)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨W₁, W₂, c, r, θ, u, v, hc, hr, hθ, hu, hv, hi, hAk⟩ ↦ ?_⟩
  · obtain ⟨r, u, v, hr, hu, hv, hi, hAk⟩ := (schattenNorm_rankOne_sum_eq_iff hp hm hA hrk).mp heq
    exact ⟨1, 1, 1, r, fun _ ↦ 1, u, v, zero_lt_one, hr, fun _ ↦ norm_one, hu, hv, hi,
      fun k ↦ by simp [hAk k]⟩
  · let A₀ : Fin m → Matrix ι ι ℂ := fun k ↦ (r : ℂ) • rankOneOuter u (v k)
    have hA_eq : A = fun k ↦ (c : ℂ) • ((W₁ : Matrix ι ι ℂ) * A₀ k * (W₂ : Matrix ι ι ℂ)) :=
      funext fun k ↦ by rw [hAk k, rankOneOuter_smul_unit (hθ k)]
    have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ hA <| by rw [hA_eq, h0]; ext k i j; simp
    have hA₀_rk : ∀ k, (A₀ k).rank ≤ 1 := fun k ↦ by
      rw [rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))]
      exact rank_rankOneOuter_le_one u (v k)
    have heq₀ := (schattenNorm_rankOne_sum_eq_iff hp hm hA₀_ne hA₀_rk).mpr
      ⟨r, u, v, hr, hu, hv, hi, fun _ ↦ rfl⟩
    rw [hA_eq, (schattenNorm_rankOne_smul_pos (by linarith : (0 : ℝ) < p) hc _).1,
      (schattenNorm_rankOne_smul_pos (by linarith : (0 : ℝ) < p) hc _).2,
      schattenNorm_rankOne_unitary_conj, schattenNorm_abs_rankOne_unitary_conj, heq₀]
    ring

/-- **Dimension necessity** for equality in the sharp rank-one Schatten `p`-norm bound. -/
theorem card_le_of_schattenNorm_rankOne_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) {A : Fin m → Matrix ι ι ℂ}
    (hA : A ≠ 0) (hrk : ∀ k, (A k).rank ≤ 1)
    (heq : schattenNorm p (∑ k, A k) = tangZhangConst p m * schattenNorm p (∑ k, CFC.abs (A k))) :
    m ≤ Fintype.card ι := by
  obtain ⟨r, -, v, hr, -, hv, hinner, -⟩ := (schattenNorm_rankOne_sum_eq_iff hp hm hA hrk).mp heq
  have hp1 : 1 < p := one_lt_two.trans_le hp; have hm1 : 1 ≤ m := Nat.one_le_of_lt hm
  have hm_cast : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  let s := tangZhangInner p m; let β := r * (1 - s); let lam := r * (1 + ((m : ℝ) - 1) * s)
  have hβ_pos : 0 < β := mul_pos hr (sub_pos.mpr (tangZhangInner_lt_one hp1 hm))
  have hlam_pos : 0 < lam := mul_pos hr (by nlinarith [tangZhangInner_pos hp1 hm1])
  obtain ⟨hw_norm, hVV_eq⟩ := equiangular_gram_eq hm1 hr rfl rfl hv hinner
  exact Fintype.card_fin m ▸ card_le_of_posDef_conjTranspose_mul_self
    (hVV_eq ▸ posDef_smul_one_add_rankOneOuter hlam_pos hβ_pos hw_norm)

/-! ### Operator-Norm Endpoint (`p = ∞`) -/

private lemma l2_opNorm_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) : ‖(W : Matrix ι ι ℂ) * M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (W : Matrix ι ι ℂ)ᴴ, (by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W.2 :
      (W : Matrix ι ι ℂ)ᴴ * _ = 1), Matrix.one_mul]

private lemma l2_opNorm_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (W : unitaryGroup ι ℂ) : ‖M * (W : Matrix ι ι ℂ)‖ = ‖M‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, conjTranspose_mul, (by simp [Unitary.coe_star,
      star_eq_conjTranspose] : (W : Matrix ι ι ℂ)ᴴ = ((star W : unitaryGroup ι ℂ) : _)),
    l2_opNorm_unitary_mul, Matrix.l2_opNorm_conjTranspose]

private lemma l2_opNorm_rankOne_bound_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 1 ≤ m) {A : Fin m → Matrix ι ι ℂ} (hA : A ≠ 0) (hrk : ∀ k, (A k).rank ≤ 1) :
    ‖∑ k, A k‖ ≤ √(m : ℝ) * ‖∑ k, CFC.abs (A k)‖ ∧
      (‖∑ k, A k‖ = √(m : ℝ) * ‖∑ k, CFC.abs (A k)‖ →
        ∃ (r : ℝ) (u : EuclideanSpace ℂ ι) (v : Fin m → EuclideanSpace ℂ ι),
          0 < r ∧ ‖u‖ = 1 ∧ Orthonormal ℂ v ∧ ∀ k, A k = (r : ℂ) • rankOneOuter u (v k)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  choose r u v hr huv hAk using fun k ↦ (rank_le_one_iff_exists_rankOneOuter (A k)).mp (hrk k)
  let R := ∑ k : Fin m, r k; let U := colWeightedMatrix r u; let V := colWeightedMatrix r v
  let L := Uᴴ * U; let G := Vᴴ * V
  obtain ⟨hR_pos, hUV, hVV, hL_psd, hG_psd, hL_tr, hG_tr, hR_le_mlam, hlam_pos⟩ :=
    rankOne_gram_setup hA hr huv hAk
  let lam := hG_psd.isHermitian.maxEigenvalue
  have hL_le_R : ‖L‖ ≤ R := by
    simpa only [RCLike.re_to_complex, hL_tr] using posSemidef_l2_opNorm_le_re_trace hL_psd
  have h1 : ‖∑ k : Fin m, A k‖ ≤ √‖L‖ * √lam := (hUV ▸ Matrix.l2_opNorm_mul U Vᴴ).trans <| by
    rw [← Real.sqrt_sq (norm_nonneg U), sq, ← Matrix.l2_opNorm_conjTranspose_mul_self U,
      Matrix.l2_opNorm_conjTranspose, ← Real.sqrt_sq (norm_nonneg V), sq,
      ← Matrix.l2_opNorm_conjTranspose_mul_self V, hG_psd.l2_opNorm_eq_maxEigenvalue]
  have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hL_le_R) (Real.sqrt_nonneg lam)
  have h3 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hR_le_mlam) (Real.sqrt_nonneg lam)
  have h4 : √((m : ℝ) * lam) * √lam = √(m : ℝ) * ‖∑ k : Fin m, CFC.abs (A k)‖ := by
    rw [Real.sqrt_mul hm_pos.le, mul_assoc, Real.mul_self_sqrt hlam_pos.le, hVV,
      l2_opNorm_mul_conjTranspose_self_eq, hG_psd.l2_opNorm_eq_maxEigenvalue]
  refine ⟨(h1.trans (h2.trans h3)).trans h4.le, fun heq ↦ ?_⟩
  have hsqrt_lam_pos : 0 < √lam := Real.sqrt_pos.mpr hlam_pos
  have hL_eq_R : ‖L‖ = R := (Real.sqrt_inj (norm_nonneg L) hR_pos.le).mp
    (mul_right_cancel₀ hsqrt_lam_pos.ne' (by linarith))
  have hR_eq_mlam : R = (m : ℝ) * lam := (Real.sqrt_inj hR_pos.le (by positivity)).mp
    (mul_right_cancel₀ hsqrt_lam_pos.ne' (by linarith))
  obtain ⟨w, -, hw_L⟩ := posSemidef_eq_re_trace_smul_rankOneOuter_of_l2_opNorm_eq hL_psd
    (by rw [RCLike.re_to_complex, hL_eq_R]; exact hL_tr.symm)
  obtain ⟨r₀, u₀, v', hr₀, hu₀, hv'_norm, hv'_inner, hAk'⟩ :=
    rankOne_equiangular_reconstruct hm hr huv hAk hlam_pos hR_pos (by linarith [hR_eq_mlam])
      (by ring : lam - lam = R * 0) (by rwa [RCLike.re_to_complex, hL_tr] at hw_L) (by
        change G = (lam : ℂ) • 1 + ((lam - lam : ℝ) : ℂ) • rankOneOuter w w
        simpa [sub_self] using eq_maxEigenvalue_smul_one_of_re_trace_eq hG_psd.isHermitian
          (by rw [RCLike.re_to_complex, hG_tr, Fintype.card_fin]; exact hR_eq_mlam))
  exact ⟨r₀, u₀, v', hr₀, hu₀, ⟨hv'_norm, fun {j k} hjk ↦ by simpa using hv'_inner j k hjk⟩, hAk'⟩

/-- **Sharp rank-one operator-norm (`p = ∞`) bound**: `‖∑ k, A k‖ ≤ √m * ‖∑ k, CFC.abs (A k)‖`. -/
theorem l2_opNorm_rankOne_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {A : Fin m → Matrix ι ι ℂ} (hrk : ∀ k, (A k).rank ≤ 1) :
    ‖∑ k, A k‖ ≤ √(m : ℝ) * ‖∑ k, CFC.abs (A k)‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  exact if hA : A = 0 then by subst hA; simp else (l2_opNorm_rankOne_bound_and_eq hm hA hrk).1

/-- Ratio form of the sharp rank-one operator-norm bound. -/
theorem l2_opNorm_rankOne_sum_div_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {A : Fin m → Matrix ι ι ℂ} (hA : A ≠ 0) (hrk : ∀ k, (A k).rank ≤ 1) :
    ‖∑ k, A k‖ / ‖∑ k, CFC.abs (A k)‖ ≤ √(m : ℝ) :=
  (div_le_iff₀ (l2_opNorm_sum_abs_pos hA)).mpr (l2_opNorm_rankOne_sum_le hrk)

/-- Exact operator-norm (`p = ∞`) equality for an orthonormal rank-one family. -/
theorem l2_opNorm_rankOne_orthonormal_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1)
    {v : Fin m → EuclideanSpace ℂ ι} (hv : Orthonormal ℂ v) :
    let A : Fin m → Matrix ι ι ℂ := fun k ↦ (r : ℂ) • rankOneOuter u (v k)
    A ≠ 0 ∧ (∀ k, (A k).rank = 1) ∧ ‖∑ k, A k‖ = √(m : ℝ) * ‖∑ k, CFC.abs (A k)‖ ∧
      ‖∑ k, A k‖ / ‖∑ k, CFC.abs (A k)‖ = √(m : ℝ) := by
  intro A; have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨hA_ne, hrk, hsum_A, habs_V⟩ := rankOne_const_family_ids hm hr hu hv.1
  have hsq : ‖∑ k : Fin m, v k‖ ^ 2 = (m : ℝ) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, sum_inner]
    simp [Finset.sum_congr rfl fun j _ ↦ (by
      rw [inner_sum, Finset.sum_eq_single j (fun _ _ h ↦ hv.2 h.symm) (by simp)]
      simp [inner_self_eq_norm_sq_to_K, hv.1 j] : ⟪v j, ∑ k : Fin m, v k⟫_ℂ = 1)]
  have hnum : ‖∑ k : Fin m, A k‖ = r * √(m : ℝ) := by
    rw [hsum_A, norm_smul, Complex.norm_of_nonneg hr.le, l2_opNorm_rankOneOuter, hu, one_mul,
      ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg m) (norm_nonneg _)).mpr hsq.symm).symm]
  have hVV : (colWeightedMatrix (fun _ : Fin m ↦ r) v)ᴴ * colWeightedMatrix (fun _ ↦ r) v =
      (r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext j k; rw [conjTranspose_colWeightedMatrix_mul_self_apply (fun _ ↦ hr.le) v j k,
      Real.sqrt_mul_self hr.le, Matrix.smul_apply, smul_eq_mul]
    by_cases hjk : j = k; · subst hjk; simp [inner_self_eq_norm_sq_to_K, hv.1 j]
    · simp [hjk, hv.2 hjk]
  have hden : ‖∑ k : Fin m, CFC.abs (A k)‖ = r := by
    rw [habs_V, l2_opNorm_mul_conjTranspose_self_eq, hVV, norm_smul, Complex.norm_of_nonneg hr.le,
      norm_one, mul_one]
  have heq : ‖∑ k, A k‖ = √(m : ℝ) * ‖∑ k, CFC.abs (A k)‖ := by rw [hnum, hden, mul_comm]
  exact ⟨hA_ne, hrk, heq, (div_eq_iff (l2_opNorm_sum_abs_pos hA_ne).ne').mpr heq⟩

/-- For `1 ≤ m ≤ n`, there exists a nonzero rank-one `m`-tuple attaining `√m`. -/
theorem exists_rankOne_opNorm_extremal {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ A : Fin m → Matrix (Fin n) (Fin n) ℂ,
      A ≠ 0 ∧ (∀ k, (A k).rank = 1) ∧ ‖∑ k, A k‖ / ‖∑ k, CFC.abs (A k)‖ = √(m : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  obtain ⟨hAne, hrk, -, hratio⟩ := l2_opNorm_rankOne_orthonormal_ratio hm one_pos
    (b.orthonormal.1 ⟨0, by omega⟩) (b.orthonormal.comp (fun k : Fin m ↦ ⟨k.1, k.2.trans_le hmn⟩)
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  exact ⟨_, hAne, hrk, hratio⟩

/-- Fixed-dimension rank-one operator-norm constant `opNormAbsRankOneConstFixed m n = √m`. -/
theorem opNormAbsRankOneConstFixed_eq_sqrt {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    opNormAbsRankOneConstFixed m n = √(m : ℝ) :=
  le_antisymm ((opNormAbsRankOneConstFixed_le_iff hm (by omega)).mpr
    fun _ hA hrk ↦ l2_opNorm_rankOne_sum_div_le hA hrk) (by
    obtain ⟨A, hA, hrk, hratio⟩ := exists_rankOne_opNorm_extremal hm hmn
    exact hratio ▸ div_le_opNormAbsRankOneConstFixed hA fun k ↦ (hrk k).le)

/-- Dimension-free rank-one operator-norm constant `opNormAbsRankOneConst m = √m` (`1 ≤ m`). -/
theorem opNormAbsRankOneConst_eq_sqrt {m : ℕ} (hm : 1 ≤ m) : opNormAbsRankOneConst m = √(m : ℝ) :=
  le_antisymm (opNormAbsRankOneConst_le_iff.mpr fun _ hn ↦
    (opNormAbsRankOneConstFixed_le_iff hm hn).mpr fun _ ↦ l2_opNorm_rankOne_sum_div_le)
    ((opNormAbsRankOneConstFixed_eq_sqrt hm le_rfl).symm.trans_le
      (opNormAbsRankOneConstFixed_le_opNormAbsRankOneConst hm))

/-- Common left and right unitary multiplication preserves `‖∑ k, A k‖`. -/
theorem l2_opNorm_rankOne_unitary_conj {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (W₁ W₂ : unitaryGroup ι ℂ) (A : α → Matrix ι ι ℂ) :
    ‖∑ k : α, (W₁ : Matrix ι ι ℂ) * A k * (W₂ : Matrix ι ι ℂ)‖ = ‖∑ k : α, A k‖ := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, l2_opNorm_mul_unitary, l2_opNorm_unitary_mul]

/-- Common left and right unitary multiplication preserves `‖∑ k, CFC.abs (A k)‖`. -/
theorem l2_opNorm_abs_rankOne_unitary_conj {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (W₁ W₂ : unitaryGroup ι ℂ) (A : α → Matrix ι ι ℂ) :
    ‖∑ k : α, CFC.abs ((W₁ : Matrix ι ι ℂ) * A k * (W₂ : Matrix ι ι ℂ))‖ =
      ‖∑ k : α, CFC.abs (A k)‖ := by
  rw [sum_abs_unitary_conj, l2_opNorm_mul_unitary, l2_opNorm_unitary_mul]

/-- Common positive scaling scales `‖∑ k, A k‖` and `‖∑ k, CFC.abs (A k)‖` by `c` (`0 < c`). -/
theorem l2_opNorm_rankOne_smul_pos {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {c : ℝ} (hc : 0 < c) (A : α → Matrix ι ι ℂ) :
    ‖∑ k : α, (c : ℂ) • A k‖ = c * ‖∑ k : α, A k‖ ∧
      ‖∑ k : α, CFC.abs ((c : ℂ) • A k)‖ = c * ‖∑ k : α, CFC.abs (A k)‖ :=
  ⟨by rw [← Finset.smul_sum, norm_smul, Complex.norm_of_nonneg hc.le], by
    simp_rw [Complex.coe_smul, CFC.abs_smul, Real.norm_of_nonneg hc.le, ← Finset.smul_sum,
      ← Complex.coe_smul]
    rw [norm_smul, Complex.norm_of_nonneg hc.le]⟩

/-- **Equality classification for the sharp rank-one operator-norm (`p = ∞`) bound**. -/
theorem l2_opNorm_rankOne_sum_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : 1 ≤ m) {A : Fin m → Matrix ι ι ℂ} (hA : A ≠ 0) (hrk : ∀ k, (A k).rank ≤ 1) :
    ‖∑ k, A k‖ = √(m : ℝ) * ‖∑ k, CFC.abs (A k)‖ ↔
      ∃ (r : ℝ) (u : EuclideanSpace ℂ ι) (v : Fin m → EuclideanSpace ℂ ι),
        0 < r ∧ ‖u‖ = 1 ∧ Orthonormal ℂ v ∧ ∀ k, A k = (r : ℂ) • rankOneOuter u (v k) :=
  ⟨(l2_opNorm_rankOne_bound_and_eq hm hA hrk).2, fun ⟨_, _, _, hr, hu, hv, hAk⟩ ↦
    (funext hAk).symm ▸ (l2_opNorm_rankOne_orthonormal_ratio hm hr hu hv).2.2.1⟩

/-- **Equality classification up to unitary, scale, and phase symmetries (`p = ∞`)**:
equality holds in `cor:rank-one-infinity` if and only if `A` arises from a canonical orthonormal
rank-one family via common input/output unitaries `W₁, W₂`, a positive scale `c > 0`, and
unit-modulus phases `θ k`. -/
theorem l2_opNorm_rankOne_sum_eq_iff_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : 1 ≤ m) {A : Fin m → Matrix ι ι ℂ} (hA : A ≠ 0) (hrk : ∀ k, (A k).rank ≤ 1) :
    ‖∑ k, A k‖ = √(m : ℝ) * ‖∑ k, CFC.abs (A k)‖ ↔
      ∃ (W₁ W₂ : unitaryGroup ι ℂ) (c r : ℝ) (θ : Fin m → ℂ)
        (u : EuclideanSpace ℂ ι) (v : Fin m → EuclideanSpace ℂ ι),
        0 < c ∧ 0 < r ∧ (∀ k, ‖θ k‖ = 1) ∧ ‖u‖ = 1 ∧ Orthonormal ℂ v ∧
          ∀ k, A k = (c : ℂ) • ((W₁ : Matrix ι ι ℂ) *
            ((r : ℂ) • rankOneOuter (θ k • u) (θ k • v k)) * (W₂ : Matrix ι ι ℂ)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨W₁, W₂, c, r, θ, u, v, hc, hr, hθ, hu, hv, hAk⟩ ↦ ?_⟩
  · obtain ⟨r, u, v, hr, hu, hv, hAk⟩ := (l2_opNorm_rankOne_sum_eq_iff hm hA hrk).mp heq
    exact ⟨1, 1, 1, r, fun _ ↦ 1, u, v, zero_lt_one, hr, fun _ ↦ norm_one, hu, hv,
      fun k ↦ by simp [hAk k]⟩
  · let A₀ : Fin m → Matrix ι ι ℂ := fun k ↦ (r : ℂ) • rankOneOuter u (v k)
    have hA_eq : A = fun k ↦ (c : ℂ) • ((W₁ : Matrix ι ι ℂ) * A₀ k * (W₂ : Matrix ι ι ℂ)) :=
      funext fun k ↦ by rw [hAk k, rankOneOuter_smul_unit (hθ k)]
    have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ hA <| by rw [hA_eq, h0]; ext k i j; simp
    have hA₀_rk : ∀ k, (A₀ k).rank ≤ 1 := fun k ↦ by
      rw [rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))]
      exact rank_rankOneOuter_le_one u (v k)
    have heq₀ := (l2_opNorm_rankOne_sum_eq_iff hm hA₀_ne hA₀_rk).mpr
      ⟨r, u, v, hr, hu, hv, fun _ ↦ rfl⟩
    rw [hA_eq, (l2_opNorm_rankOne_smul_pos hc _).1, (l2_opNorm_rankOne_smul_pos hc _).2,
      l2_opNorm_rankOne_unitary_conj, l2_opNorm_abs_rankOne_unitary_conj, heq₀]
    ring

/-- **Dimension necessity** for equality in the sharp rank-one operator-norm (`p = ∞`) bound. -/
theorem card_le_of_l2_opNorm_rankOne_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : 1 ≤ m) {A : Fin m → Matrix ι ι ℂ} (hA : A ≠ 0) (hrk : ∀ k, (A k).rank ≤ 1)
    (heq : ‖∑ k, A k‖ = √(m : ℝ) * ‖∑ k, CFC.abs (A k)‖) : m ≤ Fintype.card ι := by
  obtain ⟨-, -, v, -, -, hv, -⟩ := (l2_opNorm_rankOne_sum_eq_iff hm hA hrk).mp heq
  simpa only [Fintype.card_fin, finrank_euclideanSpace] using
    hv.linearIndependent.fintype_card_le_finrank

end Papers.arxiv_2608_15558
