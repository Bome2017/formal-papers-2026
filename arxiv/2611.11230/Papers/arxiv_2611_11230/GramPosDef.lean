module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitra C. Antonopoulou, Andreas
   Chatziafratis, Spyridon Kamvissis, "An elementary observation on the Robin problem for NLS",
   arXiv:2611.11230 (v1), https://arxiv.org/abs/2611.11230. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2611_11230/README.md.
-/

public import Papers.arxiv_2611_11230.Defs
public import PaperLib.LinearAlgebra.Matrix.CauchyMatrix.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Positive Definiteness of Cauchy–Gram Soliton Matrices and the $N = 1$ Soliton Formula

Formalizes the positive definiteness of the Cauchy kernel matrix, the soliton Gram matrix
$i M(x, t)$, and the arbitrary-phase wall Gram matrix $i M_{\mathrm{phase}}(\eta, c, z)$
(hence nonvanishing determinant and invertibility), together with the explicit $N = 1$ soliton
formula, its Robin-compatible specialization, and a Case 1 disproof and repair of the sign and
shift typos in the $N = 1$ formula printed in `ACKrobinaddress.tex:221`.

## Main declarations

- `Papers.arxiv_2611_11230.cauchy_posDef`: positive definiteness of the canonical Cauchy
  matrix `Matrix.cauchy η η` for positive pairwise-distinct parameters $\eta_j$.
- `Papers.arxiv_2611_11230.complexCauchy_posDef`: complexification of `cauchy_posDef`.
- `Papers.arxiv_2611_11230.i_smul_solitonMatrix_posDef`,
  `Papers.arxiv_2611_11230.solitonMatrix_det_ne_zero`,
  `Papers.arxiv_2611_11230.solitonMatrix_isUnit`: positive definiteness of
  $i M(x,t)$ and invertibility of $M(x,t)$ for all $x, t \in \mathbb{R}$.
- `Papers.arxiv_2611_11230.i_smul_phaseSolitonMatrix_posDef`,
  `Papers.arxiv_2611_11230.phaseSolitonMatrix_det_ne_zero`,
  `Papers.arxiv_2611_11230.phaseSolitonMatrix_isUnit`: positive definiteness of
  $i M_{\mathrm{phase}}(\eta, c, z)$ and invertibility of $M_{\mathrm{phase}}(\eta, c, z)$
  for arbitrary nonzero phases $z_j$.
- `Papers.arxiv_2611_11230.nSoliton_one_eq`,
  `Papers.arxiv_2611_11230.robinOneSoliton_eq_nSoliton`: exact $N = 1$ soliton identity and
  identification with `robinOneSoliton`.
- `Papers.arxiv_2611_11230.literalOneSolitonEq221`,
  `Papers.arxiv_2611_11230.literal_oneSoliton_eq221_false`: Case 1 counterexample and
  correction for the $N = 1$ formula in `ACKrobinaddress.tex:221`.

## Source correspondence

- `\label{sec:nsol}`, line 226: `cauchy_posDef`, `complexCauchy_posDef`,
  `i_smul_solitonMatrix_posDef`, `solitonMatrix_det_ne_zero`, `solitonMatrix_isUnit`.
- Section 1.2, line 242: `i_smul_phaseSolitonMatrix_posDef`, `phaseSolitonMatrix_det_ne_zero`,
  `phaseSolitonMatrix_isUnit`.
- Section 1.1, line 221 & Section 1.2, lines 234–235: `nSoliton_one_eq`,
  `robinOneSoliton_eq_nSoliton`, `tanh_log_abs_robinSolitonCoeff`, `sign_robinSolitonCoeff`.
- Section 1.1, line 221 (Case 1 erratum): `literalOneSolitonEq221`,
  `literal_oneSoliton_eq221_false`, `literalOneSolitonEq221_robin_bc_false`,
  `literalOneSolitonEq221_neg_robin_bc`.
-/

namespace Matrix
export PaperLib.Matrix (cauchy cauchy_apply cauchy_isHermitian)
end Matrix

public section
noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ComplexOrder Topology

namespace Papers.arxiv_2611_11230

/-! ### Positive definiteness of the Cauchy kernel matrix -/

private lemma cauchy_quadForm_eq_integral {N : ℕ} {η : Fin N → ℝ}
    (hη_pos : ∀ j, 0 < η j) (w : Fin N → ℝ) :
    star w ⬝ᵥ (Matrix.cauchy η η *ᵥ w) =
      ∫ s in Ioi (0 : ℝ), (∑ j : Fin N, w j * Real.exp (-η j * s)) ^ 2 := by
  have hint : ∀ j k : Fin N,
      IntegrableOn (fun s : ℝ ↦ (w j * Real.exp (-η j * s)) * (w k * Real.exp (-η k * s)))
        (Ioi 0) := by
    intro j k
    have hneg : -(η j + η k) < 0 := by linarith [hη_pos j, hη_pos k]
    have hEq : (fun s : ℝ ↦ (w j * Real.exp (-η j * s)) * (w k * Real.exp (-η k * s))) =
        fun s : ℝ ↦ (w j * w k) * Real.exp (-(η j + η k) * s) := by
      ext s
      rw [show -(η j + η k) * s = -η j * s + -η k * s by ring, Real.exp_add]
      ring
    rw [hEq]
    exact (integrableOn_exp_mul_Ioi hneg 0).const_mul (w j * w k)
  have hterm : ∀ j k : Fin N,
      w j * (η j + η k)⁻¹ * w k =
        ∫ s in Ioi (0 : ℝ), (w j * Real.exp (-η j * s)) * (w k * Real.exp (-η k * s)) := by
    intro j k
    have hneg : -(η j + η k) < 0 := by linarith [hη_pos j, hη_pos k]
    have hEq : (fun s : ℝ ↦ (w j * Real.exp (-η j * s)) * (w k * Real.exp (-η k * s))) =
        fun s : ℝ ↦ (w j * w k) * Real.exp (-(η j + η k) * s) := by
      ext s
      rw [show -(η j + η k) * s = -η j * s + -η k * s by ring, Real.exp_add]
      ring
    rw [hEq, integral_const_mul, integral_exp_mul_Ioi hneg 0]
    simp only [mul_zero, Real.exp_zero]
    have hne : η j + η k ≠ 0 := ne_of_gt (add_pos (hη_pos j) (hη_pos k))
    field_simp [hne]
  have hdot : star w ⬝ᵥ (Matrix.cauchy η η *ᵥ w) =
      ∑ j : Fin N, ∑ k : Fin N, w j * (η j + η k)⁻¹ * w k := by
    simp only [dotProduct, Matrix.mulVec, Matrix.cauchy_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hdot]
  simp_rw [hterm]
  have hsum_k : ∀ j : Fin N,
      (∑ k : Fin N,
        ∫ s in Ioi (0 : ℝ), (w j * Real.exp (-η j * s)) * (w k * Real.exp (-η k * s))) =
        ∫ s in Ioi (0 : ℝ),
          ∑ k : Fin N, (w j * Real.exp (-η j * s)) * (w k * Real.exp (-η k * s)) := by
    intro j
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint j k]
  simp_rw [hsum_k]
  have hint_j : ∀ j : Fin N,
      IntegrableOn
        (fun s : ℝ ↦ ∑ k : Fin N, (w j * Real.exp (-η j * s)) * (w k * Real.exp (-η k * s)))
        (Ioi 0) :=
    fun j ↦ integrable_finsetSum Finset.univ fun k _ ↦ hint j k
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [pow_two, Finset.sum_mul_sum]

private lemma sum_exp_neg_eq_zero_imp_eq_zero {N : ℕ} {η : Fin N → ℝ}
    (hη_inj : Function.Injective η) {w : Fin N → ℝ}
    (hzero : ∀ s ∈ Ioi (0 : ℝ), (∑ j : Fin N, w j * Real.exp (-η j * s)) = 0) :
    w = 0 := by
  by_contra hw
  let S : Finset (Fin N) := Finset.univ.filter fun j ↦ w j ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := S.exists_min_image η hS_ne
  have hw_j₀ : w j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hS_sum : ∀ s : ℝ,
      Real.exp (η j₀ * s) * (∑ j : Fin N, w j * Real.exp (-η j * s)) =
        w j₀ + ∑ j ∈ S.erase j₀, w j * Real.exp ((η j₀ - η j) * s) := by
    intro s
    have hsplit : (∑ j : Fin N, w j * Real.exp (-η j * s)) =
        ∑ j ∈ S, w j * Real.exp (-η j * s) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
      have hjw : w j = 0 := by
        by_contra hne
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [hjw]
    rw [hsplit, Finset.mul_sum]
    have hmul : ∀ j : Fin N,
        Real.exp (η j₀ * s) * (w j * Real.exp (-η j * s)) =
          w j * Real.exp ((η j₀ - η j) * s) := by
      intro j
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    simp_rw [hmul, ← Finset.add_sum_erase S _ hj₀_mem]
    simp
  have h_tendsto_zero :
      Tendsto (fun s : ℝ ↦ w j₀ + ∑ j ∈ S.erase j₀, w j * Real.exp ((η j₀ - η j) * s))
        atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [← hS_sum s, hzero s hs, mul_zero]
  have h_tendsto_w :
      Tendsto (fun s : ℝ ↦ w j₀ + ∑ j ∈ S.erase j₀, w j * Real.exp ((η j₀ - η j) * s))
        atTop (𝓝 (w j₀)) := by
    have hterm : ∀ j ∈ S.erase j₀,
        Tendsto (fun s : ℝ ↦ w j * Real.exp ((η j₀ - η j) * s)) atTop (𝓝 0) := by
      intro j hj
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hj_mem : j ∈ S := (Finset.mem_erase.mp hj).2
      have hle : η j₀ ≤ η j := hj₀_min j hj_mem
      have hne : η j₀ ≠ η j := fun h ↦ hj_ne (hη_inj h).symm
      have hneg : η j₀ - η j < 0 := sub_lt_zero.mpr (lt_of_le_of_ne hle hne)
      have hexp : Tendsto (fun s : ℝ ↦ Real.exp ((η j₀ - η j) * s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
      simpa using tendsto_const_nhds.mul hexp
    have hsum : Tendsto
        (fun s : ℝ ↦ ∑ j ∈ S.erase j₀, w j * Real.exp ((η j₀ - η j) * s)) atTop (𝓝 0) := by
      have hind : ∀ T : Finset (Fin N),
          (∀ j ∈ T, Tendsto (fun s : ℝ ↦ w j * Real.exp ((η j₀ - η j) * s)) atTop (𝓝 0)) →
          Tendsto (fun s : ℝ ↦ ∑ j ∈ T, w j * Real.exp ((η j₀ - η j) * s)) atTop (𝓝 0) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty]
          exact tendsto_const_nhds
        | @insert a T ha ih =>
          intro hT
          simp only [Finset.sum_insert ha]
          simpa using (hT a (Finset.mem_insert_self a T)).add
            (ih fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))
      exact hind (S.erase j₀) hterm
    simpa using tendsto_const_nhds.add hsum
  exact hw_j₀ (tendsto_nhds_unique h_tendsto_w h_tendsto_zero)

/-- The symmetric Cauchy kernel matrix $K_{jk} = (\eta_j + \eta_k)^{-1}$ is positive definite
whenever $\eta$ is injective and strictly positive. -/
theorem cauchy_posDef {N : ℕ} {η : Fin N → ℝ}
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) :
    (Matrix.cauchy η η).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.cauchy_isHermitian η) fun w hw ↦ ?_
  rw [cauchy_quadForm_eq_integral hη_pos w]
  have hnonneg : 0 ≤ ∫ s in Ioi (0 : ℝ), (∑ j : Fin N, w j * Real.exp (-η j * s)) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hint_sq :
      IntegrableOn (fun s : ℝ ↦ (∑ j : Fin N, w j * Real.exp (-η j * s)) ^ 2) (Ioi 0) := by
    have hEq : (fun s : ℝ ↦ (∑ j : Fin N, w j * Real.exp (-η j * s)) ^ 2) =
        fun s : ℝ ↦ ∑ j : Fin N, ∑ k : Fin N,
          (w j * w k) * Real.exp (-(η j + η k) * s) := by
      ext s
      rw [pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show -(η j + η k) * s = -η j * s + -η k * s by ring, Real.exp_add]
      ring
    rw [hEq]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    have hneg : -(η j + η k) < 0 := by linarith [hη_pos j, hη_pos k]
    exact (integrableOn_exp_mul_Ioi hneg 0).const_mul (w j * w k)
  have hae :
      (fun s : ℝ ↦ (∑ j : Fin N, w j * Real.exp (-η j * s)) ^ 2) =ᵐ[volume.restrict (Ioi 0)]
        0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hzero.symm
  have hcont : Continuous (fun s : ℝ ↦ (∑ j : Fin N, w j * Real.exp (-η j * s)) ^ 2) := by
    fun_prop
  have hOn :
      EqOn (fun s : ℝ ↦ (∑ j : Fin N, w j * Real.exp (-η j * s)) ^ 2) 0 (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hcont.continuousOn continuousOn_const
  refine hw (sum_exp_neg_eq_zero_imp_eq_zero hη_inj fun s hs ↦ ?_)
  exact sq_eq_zero_iff.mp (hOn hs)

private lemma matrix_posDef_map_ofRealHom {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) : (A.map Complex.ofRealHom).PosDef := by
  have hsym : ∀ j k : Fin N, A k j = A j k := fun j k ↦ by
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M j k) hA.isHermitian.eq
    simpa [Matrix.conjTranspose_apply] using h
  have hHerm : (A.map Complex.ofRealHom).IsHermitian := by
    ext j k
    simp [Matrix.conjTranspose_apply, hsym j k]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun w hw ↦ ?_
  let u : Fin N → ℝ := fun j ↦ (w j).re
  let v : Fin N → ℝ := fun j ↦ (w j).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    funext j
    apply Complex.ext
    · simpa [u] using congrFun h.1 j
    · simpa [v] using congrFun h.2 j
  have hquad : star w ⬝ᵥ ((A.map Complex.ofRealHom) *ᵥ w) =
      ((u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) := by
    have hre_term : ∀ j k : Fin N,
        ((star w) j * (↑(A j k) * w k)).re = u j * A j k * u k + v j * A j k * v k := by
      intro j k
      simp [u, v, Complex.mul_re, Complex.mul_im]
      ring
    have him_term : ∀ j k : Fin N,
        ((star w) j * (↑(A j k) * w k)).im = u j * A j k * v k - v j * A j k * u k := by
      intro j k
      simp [u, v, Complex.mul_re, Complex.mul_im]
      ring
    have hre : (star w ⬝ᵥ ((A.map Complex.ofRealHom) *ᵥ w)).re =
        u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Finset.mul_sum, Complex.re_sum]
      simp_rw [hre_term]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      simp_rw [mul_assoc]
    have him : (star w ⬝ᵥ ((A.map Complex.ofRealHom) *ᵥ w)).im = 0 := by
      have hsym' : ∀ j k : Fin N, A j k = A k j := fun j k ↦ (hsym j k).symm
      have hcross : ∑ j : Fin N, ∑ k : Fin N, u j * A j k * v k =
          ∑ j : Fin N, ∑ k : Fin N, v j * A j k * u k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsym' j k]
        ring
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Finset.mul_sum, Complex.im_sum]
      simp_rw [him_term]
      have hsplit : (∑ j : Fin N, ∑ k : Fin N, (u j * A j k * v k - v j * A j k * u k)) =
          (∑ j : Fin N, ∑ k : Fin N, u j * A j k * v k) -
            (∑ j : Fin N, ∑ k : Fin N, v j * A j k * u k) := by
        simp_rw [Finset.sum_sub_distrib]
      rw [hsplit, hcross, sub_self]
    exact Complex.ext hre (by simp [him])
  rw [hquad, Complex.zero_lt_real]
  have hu_nonneg : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg u
  have hv_nonneg : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg v
  rcases huv_ne with hu | hv
  · exact add_pos_of_pos_of_nonneg (by simpa using hA.dotProduct_mulVec_pos hu) hv_nonneg
  · exact add_pos_of_nonneg_of_pos hu_nonneg (by simpa using hA.dotProduct_mulVec_pos hv)

/-- The complexified Cauchy kernel matrix is positive definite whenever $\eta$ is injective and
strictly positive. -/
theorem complexCauchy_posDef {N : ℕ} {η : Fin N → ℝ}
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) :
    ((Matrix.cauchy η η).map Complex.ofRealHom).PosDef :=
  matrix_posDef_map_ofRealHom (cauchy_posDef hη_inj hη_pos)

/-! ### Positive definiteness and invertibility of the soliton and phase matrices -/

private lemma diagonal_conjTranspose_mul_mul_diagonal {N : ℕ} (d : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (j k : Fin N) :
    ((Matrix.diagonal d)ᴴ * M * Matrix.diagonal d) j k = star (d j) * M j k * d k := by
  simp [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]

private lemma isUnit_diagonal_of_ne_zero {N : ℕ} {d : Fin N → ℂ} (hd : ∀ j, d j ≠ 0) :
    IsUnit (Matrix.diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd j)

private lemma i_smul_solitonMatrix_eq {N : ℕ} {η c : Fin N → ℝ}
    (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    Complex.I • solitonMatrix η c x t =
      (Matrix.diagonal (solitonVec1 η c x t))ᴴ *
          ((Matrix.cauchy η η).map Complex.ofRealHom) *
          Matrix.diagonal (solitonVec1 η c x t) +
        (Matrix.diagonal (solitonVec2 η x t))ᴴ *
          ((Matrix.cauchy η η).map Complex.ofRealHom) *
          Matrix.diagonal (solitonVec2 η x t) := by
  ext j k
  simp only [Matrix.smul_apply, smul_eq_mul, solitonMatrix_apply, Matrix.add_apply,
    diagonal_conjTranspose_mul_mul_diagonal, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Matrix.cauchy_apply, Complex.ofReal_inv]
  have hden :
      Complex.I * (η k : ℂ) - star (Complex.I * (η j : ℂ)) =
        Complex.I * ((η j + η k : ℝ) : ℂ) := by
    simp
    ring
  have hne : ((η j + η k : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (hη_pos j) (hη_pos k)))
  rw [hden]
  field_simp [Complex.I_ne_zero, hne]

/-- For injective positive parameters $\eta_j$, the Hermitian matrix $i M(x,t)$ is positive
definite for every $x, t \in \mathbb{R}$. -/
theorem i_smul_solitonMatrix_posDef {N : ℕ} {η c : Fin N → ℝ}
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    (Complex.I • solitonMatrix η c x t).PosDef := by
  rw [i_smul_solitonMatrix_eq hη_pos x t]
  have hK : ((Matrix.cauchy η η).map Complex.ofRealHom).PosDef :=
    complexCauchy_posDef hη_inj hη_pos
  have h1 : ((Matrix.diagonal (solitonVec1 η c x t))ᴴ *
      ((Matrix.cauchy η η).map Complex.ofRealHom) *
      Matrix.diagonal (solitonVec1 η c x t)).PosSemidef :=
    hK.posSemidef.conjTranspose_mul_mul_same _
  have hd2 : IsUnit (Matrix.diagonal (solitonVec2 η x t)) :=
    isUnit_diagonal_of_ne_zero fun j ↦ by
      rw [solitonVec2_apply]
      exact Complex.exp_ne_zero _
  have h2 : ((Matrix.diagonal (solitonVec2 η x t))ᴴ *
      ((Matrix.cauchy η η).map Complex.ofRealHom) *
      Matrix.diagonal (solitonVec2 η x t)).PosDef :=
    hK.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hd2)
  exact h2.posSemidef_add h1

/-- The soliton Gram matrix $M(x,t)$ has nonzero determinant for all $x, t \in \mathbb{R}$. -/
theorem solitonMatrix_det_ne_zero {N : ℕ} {η c : Fin N → ℝ}
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    (solitonMatrix η c x t).det ≠ 0 := by
  have hpos : (Complex.I • solitonMatrix η c x t).PosDef :=
    i_smul_solitonMatrix_posDef hη_inj hη_pos x t
  have hdet_ne : (Complex.I • solitonMatrix η c x t).det ≠ 0 := hpos.det_pos.ne'
  rw [Matrix.det_smul, Fintype.card_fin] at hdet_ne
  exact right_ne_zero_of_mul hdet_ne

/-- The soliton Gram matrix $M(x,t)$ is invertible for all $x, t \in \mathbb{R}$. -/
theorem solitonMatrix_isUnit {N : ℕ} {η c : Fin N → ℝ}
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    IsUnit (solitonMatrix η c x t) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (solitonMatrix_det_ne_zero hη_inj hη_pos x t))

private lemma i_smul_phaseSolitonMatrix_eq {N : ℕ} {η c : Fin N → ℝ}
    (hη_pos : ∀ j, 0 < η j) (z : Fin N → ℂ) :
    Complex.I • phaseSolitonMatrix η c z =
      (Matrix.diagonal (fun j ↦ (c j : ℂ) * z j))ᴴ *
          ((Matrix.cauchy η η).map Complex.ofRealHom) *
          Matrix.diagonal (fun j ↦ (c j : ℂ) * z j) +
        (Matrix.diagonal (fun j ↦ star (z j)))ᴴ *
          ((Matrix.cauchy η η).map Complex.ofRealHom) *
          Matrix.diagonal (fun j ↦ star (z j)) := by
  ext j k
  simp only [Matrix.smul_apply, smul_eq_mul, phaseSolitonMatrix_apply, Matrix.add_apply,
    diagonal_conjTranspose_mul_mul_diagonal, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Matrix.cauchy_apply, Complex.ofReal_inv, star_mul, star_star]
  have hstar_c : ∀ i : Fin N, star (c i : ℂ) = (c i : ℂ) := fun i ↦ by simp
  have hne : ((η j + η k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (hη_pos j) (hη_pos k)))
  rw [hstar_c j]
  field_simp [Complex.I_ne_zero, hne]

/-- For injective positive $\eta_j$ and arbitrary nonzero phases $z_j$, the Hermitian matrix
$i M_{\mathrm{phase}}(\eta, c, z)$ is positive definite. -/
theorem i_smul_phaseSolitonMatrix_posDef {N : ℕ} {η c : Fin N → ℝ}
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) {z : Fin N → ℂ}
    (hz : ∀ j, z j ≠ 0) :
    (Complex.I • phaseSolitonMatrix η c z).PosDef := by
  rw [i_smul_phaseSolitonMatrix_eq hη_pos z]
  have hK : ((Matrix.cauchy η η).map Complex.ofRealHom).PosDef :=
    complexCauchy_posDef hη_inj hη_pos
  have h1 : ((Matrix.diagonal (fun j ↦ (c j : ℂ) * z j))ᴴ *
      ((Matrix.cauchy η η).map Complex.ofRealHom) *
      Matrix.diagonal (fun j ↦ (c j : ℂ) * z j)).PosSemidef :=
    hK.posSemidef.conjTranspose_mul_mul_same _
  have hd2 : IsUnit (Matrix.diagonal (fun j ↦ star (z j))) :=
    isUnit_diagonal_of_ne_zero fun j ↦ star_ne_zero.mpr (hz j)
  have h2 : ((Matrix.diagonal (fun j ↦ star (z j)))ᴴ *
      ((Matrix.cauchy η η).map Complex.ofRealHom) *
      Matrix.diagonal (fun j ↦ star (z j))).PosDef :=
    hK.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hd2)
  exact h2.posSemidef_add h1

/-- The arbitrary-phase wall matrix $M_{\mathrm{phase}}(\eta, c, z)$ has nonzero determinant
for all nonzero phases $z_j$. -/
theorem phaseSolitonMatrix_det_ne_zero {N : ℕ} {η c : Fin N → ℝ}
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) {z : Fin N → ℂ}
    (hz : ∀ j, z j ≠ 0) :
    (phaseSolitonMatrix η c z).det ≠ 0 := by
  have hpos : (Complex.I • phaseSolitonMatrix η c z).PosDef :=
    i_smul_phaseSolitonMatrix_posDef hη_inj hη_pos hz
  have hdet_ne : (Complex.I • phaseSolitonMatrix η c z).det ≠ 0 := hpos.det_pos.ne'
  rw [Matrix.det_smul, Fintype.card_fin] at hdet_ne
  exact right_ne_zero_of_mul hdet_ne

/-- The arbitrary-phase wall matrix $M_{\mathrm{phase}}(\eta, c, z)$ is invertible for all
nonzero phases $z_j$. -/
theorem phaseSolitonMatrix_isUnit {N : ℕ} {η c : Fin N → ℝ}
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) {z : Fin N → ℂ}
    (hz : ∀ j, z j ≠ 0) :
    IsUnit (phaseSolitonMatrix η c z) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Ne.isUnit (phaseSolitonMatrix_det_ne_zero hη_inj hη_pos hz))

/-! ### Explicit $N = 1$ soliton formula and Robin specialization -/

private lemma real_sign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

private lemma complex_star_exp (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) := by
  simp

/-- Exact $N = 1$ reflectionless breather formula
$U(x,t) = -\mathrm{sgn}(c_0)\,(2\eta_0)\,\mathrm{sech}(2\eta_0 x + \log|c_0|)\,
e^{4 i \eta_0^2 t}$. -/
theorem nSoliton_one_eq {η c : Fin 1 → ℝ} (hη : 0 < η 0) (hc : c 0 ≠ 0) (x t : ℝ) :
    nSoliton η c x t =
      (((-Real.sign (c 0)) * (2 * η 0) *
        (Real.cosh (2 * η 0 * x + Real.log |c 0|))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (4 * η 0 ^ 2 * t : ℝ)) := by
  set η₀ : ℝ := η 0
  set c₀ : ℝ := c 0
  set θ : ℂ := solitonPhase η₀ x t
  have hθ_sum : star θ + θ = ((2 * η₀ * x : ℝ) : ℂ) := by
    simp only [θ, solitonPhase_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring
  have hθ_diff : θ - star θ = Complex.I * ((4 * η₀ ^ 2 * t : ℝ) : ℂ) := by
    simp only [θ, solitonPhase_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring
  have hden : Complex.I * (η₀ : ℂ) - star (Complex.I * (η₀ : ℂ)) = 2 * Complex.I * (η₀ : ℂ) := by
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hv1 : star (solitonVec1 η c x t 0) * solitonVec1 η c x t 0 =
      ((c₀ ^ 2 * Real.exp (2 * η₀ * x) : ℝ) : ℂ) := by
    rw [solitonVec1_apply, star_mul, complex_star_exp]
    have hstar_c : star (c₀ : ℂ) = (c₀ : ℂ) := by simp
    change Complex.exp (star θ) * star (c₀ : ℂ) * ((c₀ : ℂ) * Complex.exp θ) = _
    rw [hstar_c]
    calc
      Complex.exp (star θ) * (c₀ : ℂ) * ((c₀ : ℂ) * Complex.exp θ)
          = (c₀ : ℂ) ^ 2 * (Complex.exp (star θ) * Complex.exp θ) := by ring
      _ = (c₀ : ℂ) ^ 2 * Complex.exp (star θ + θ) := by rw [← Complex.exp_add]
      _ = ((c₀ ^ 2 : ℝ) : ℂ) * Complex.exp ((2 * η₀ * x : ℝ) : ℂ) := by rw [hθ_sum]; simp
      _ = ((c₀ ^ 2 * Real.exp (2 * η₀ * x) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_exp, Complex.ofReal_mul]
  have hv2 : star (solitonVec2 η x t 0) * solitonVec2 η x t 0 =
      ((Real.exp (-(2 * η₀ * x)) : ℝ) : ℂ) := by
    rw [solitonVec2_apply, complex_star_exp]
    change Complex.exp (star (-θ)) * Complex.exp (-θ) = _
    rw [← Complex.exp_add, star_neg, ← neg_add, hθ_sum, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp]
  set r : ℝ := c₀ ^ 2 * Real.exp (2 * η₀ * x) + Real.exp (-(2 * η₀ * x))
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _)
  have hM00 : solitonMatrix η c x t 0 0 = (r : ℂ) / (2 * Complex.I * (η₀ : ℂ)) := by
    rw [solitonMatrix_apply, hden, hv1, hv2, ← Complex.ofReal_add]
  have hM00_ne : solitonMatrix η c x t 0 0 ≠ 0 := by
    rw [hM00]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hη.ne'))
  have hMinv : (solitonMatrix η c x t)⁻¹ 0 0 = (2 * Complex.I * (η₀ : ℂ)) / (r : ℂ) := by
    have hdet_u : IsUnit (solitonMatrix η c x t).det := by
      simpa [Matrix.det_fin_one] using Ne.isUnit hM00_ne
    have hmul := Matrix.mul_nonsing_inv (solitonMatrix η c x t) hdet_u
    have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hmul
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hentry
    have hinv_eq : (solitonMatrix η c x t)⁻¹ 0 0 = (solitonMatrix η c x t 0 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right hentry
    rw [hinv_eq, hM00, inv_div]
  have hns : nSoliton η c x t =
      ((-4 * c₀ * η₀ / r : ℝ) : ℂ) * Complex.exp (Complex.I * (4 * η₀ ^ 2 * t : ℝ)) := by
    rw [nSoliton_apply, Fin.sum_univ_one, Fin.sum_univ_one, hMinv, solitonVec1_apply,
      solitonVec2_apply, complex_star_exp, star_neg]
    change 2 * Complex.I *
        ((c₀ : ℂ) * Complex.exp θ * (2 * Complex.I * (η₀ : ℂ) / (r : ℂ)) *
          Complex.exp (-star θ)) = _
    have hprod : Complex.exp θ * Complex.exp (-star θ) =
        Complex.exp (Complex.I * ((4 * η₀ ^ 2 * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← sub_eq_add_neg, hθ_diff]
    calc
      2 * Complex.I *
          ((c₀ : ℂ) * Complex.exp θ * (2 * Complex.I * (η₀ : ℂ) / (r : ℂ)) *
            Complex.exp (-star θ))
          = (4 * Complex.I ^ 2 * (c₀ : ℂ) * (η₀ : ℂ) / (r : ℂ)) *
              (Complex.exp θ * Complex.exp (-star θ)) := by ring
      _ = ((-4 * c₀ * η₀ / r : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((4 * η₀ ^ 2 * t : ℝ) : ℂ)) := by
            rw [Complex.I_sq, hprod]
            push_cast
            ring
  have habs_pos : 0 < |c₀| := abs_pos.mpr hc
  have hexp_log : Real.exp (Real.log |c₀|) = |c₀| := Real.exp_log habs_pos
  have hr_cosh : r = 2 * |c₀| * Real.cosh (2 * η₀ * x + Real.log |c₀|) := by
    have hcosh : 2 * Real.cosh (2 * η₀ * x + Real.log |c₀|) =
        Real.exp (2 * η₀ * x + Real.log |c₀|) + Real.exp (-(2 * η₀ * x + Real.log |c₀|)) := by
      rw [Real.cosh_eq]
      ring
    calc
      r = c₀ ^ 2 * Real.exp (2 * η₀ * x) + Real.exp (-(2 * η₀ * x)) := rfl
      _ = |c₀| ^ 2 * Real.exp (2 * η₀ * x) + Real.exp (-(2 * η₀ * x)) := by rw [sq_abs]
      _ = |c₀| * (|c₀| * Real.exp (2 * η₀ * x)) +
            |c₀| * (|c₀|⁻¹ * Real.exp (-(2 * η₀ * x))) := by
            rw [← mul_assoc, ← sq, ← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul]
      _ = |c₀| * (Real.exp (2 * η₀ * x + Real.log |c₀|) +
            Real.exp (-(2 * η₀ * x + Real.log |c₀|))) := by
            simp_rw [neg_add, Real.exp_add, Real.exp_neg, hexp_log]
            ring
      _ = 2 * |c₀| * Real.cosh (2 * η₀ * x + Real.log |c₀|) := by rw [← hcosh]; ring
  have hreal_eq : -4 * c₀ * η₀ / r =
      (-Real.sign c₀) * (2 * η₀) * (Real.cosh (2 * η₀ * x + Real.log |c₀|))⁻¹ := by
    rw [hr_cosh]
    nth_rw 1 [← real_sign_mul_abs c₀]
    have hcosh_ne : Real.cosh (2 * η₀ * x + Real.log |c₀|) ≠ 0 :=
      (Real.cosh_pos _).ne'
    field_simp [habs_pos.ne', hcosh_ne]
    ring
  rw [hns, hreal_eq]

/-- Identification of the $N = 1$ breather `nSoliton ![η₀] ![c₀]` with `robinOneSoliton`. -/
theorem robinOneSoliton_eq_nSoliton {η₀ c₀ : ℝ} (hη : 0 < η₀) (hc : c₀ ≠ 0) (x t : ℝ) :
    nSoliton ![η₀] ![c₀] x t =
      robinOneSoliton (2 * η₀) (Real.log |c₀|) (-Real.sign c₀) x t := by
  have hη' : 0 < (![η₀] : Fin 1 → ℝ) 0 := by simpa using hη
  have hc' : (![c₀] : Fin 1 → ℝ) 0 ≠ 0 := by simpa using hc
  rw [nSoliton_one_eq hη' hc' x t, robinOneSoliton_apply]
  simp [show (2 * η₀) ^ 2 * t = 4 * η₀ ^ 2 * t by ring]

/-- Nonvanishing of `robinSolitonCoeff 1 η₀ q s` for $|q| < 2\eta_0$ and $s \in \{\pm 1\}$. -/
theorem robinSolitonCoeff_ne_zero {η₀ q s : ℝ} (hq : |q| < 2 * η₀) (hs : s = 1 ∨ s = -1) :
    robinSolitonCoeff 1 η₀ q s ≠ 0 := by
  have hq_bounds := abs_lt.mp hq
  have hnum : 0 < 2 * η₀ + q := by linarith
  have hden : 0 < 2 * η₀ - q := by linarith
  have hr_pos : 0 < (2 * η₀ + q) / (2 * η₀ - q) := div_pos hnum hden
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [robinSolitonCoeff_apply]
  exact mul_ne_zero hs_ne (Real.rpow_pos_of_pos hr_pos _).ne'

/-- Sign of `robinSolitonCoeff 1 η₀ q s` for $|q| < 2\eta_0$ and $s \in \{\pm 1\}$. -/
theorem sign_robinSolitonCoeff {η₀ q s : ℝ} (hq : |q| < 2 * η₀) (hs : s = 1 ∨ s = -1) :
    Real.sign (robinSolitonCoeff 1 η₀ q s) = s := by
  have hq_bounds := abs_lt.mp hq
  have hnum : 0 < 2 * η₀ + q := by linarith
  have hden : 0 < 2 * η₀ - q := by linarith
  have hr_pos : 0 < ((2 * η₀ + q) / (2 * η₀ - q)) ^ (((-1 : ℝ) ^ (1 + 1)) / 2) :=
    Real.rpow_pos_of_pos (div_pos hnum hden) _
  rw [robinSolitonCoeff_apply]
  rcases hs with rfl | rfl
  · rw [one_mul]
    exact Real.sign_of_pos hr_pos
  · rw [neg_one_mul]
    exact Real.sign_of_neg (neg_lt_zero.mpr hr_pos)

/-- Hyperbolic tangent identity $\tanh(\log|c_0|) = q / (2\eta_0)$ for
$c_0 = \mathrm{robinSolitonCoeff}(1, \eta_0, q, s)$ when $|q| < 2\eta_0$ and $s \in \{\pm 1\}$. -/
theorem tanh_log_abs_robinSolitonCoeff {η₀ q s : ℝ} (hq : |q| < 2 * η₀)
    (hs : s = 1 ∨ s = -1) :
    Real.tanh (Real.log |robinSolitonCoeff 1 η₀ q s|) = q / (2 * η₀) := by
  have hq_bounds := abs_lt.mp hq
  have hη : 0 < η₀ := by linarith
  have hnum : 0 < 2 * η₀ + q := by linarith
  have hden : 0 < 2 * η₀ - q := by linarith
  set a : ℝ := (2 * η₀ + q) / (2 * η₀ - q)
  have ha_pos : 0 < a := div_pos hnum hden
  have hexp_eq : ((-1 : ℝ) ^ (1 + 1)) / 2 = (1 / 2 : ℝ) := by norm_num
  have hc_abs : |robinSolitonCoeff 1 η₀ q s| = Real.sqrt a := by
    rw [robinSolitonCoeff_apply, hexp_eq, abs_mul, Real.sqrt_eq_rpow]
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hs_abs, one_mul, abs_of_pos (Real.rpow_pos_of_pos ha_pos _)]
  have hsq : |robinSolitonCoeff 1 η₀ q s| ^ 2 = a := by
    rw [hc_abs, Real.sq_sqrt ha_pos.le]
  have hc_abs_pos : 0 < |robinSolitonCoeff 1 η₀ q s| := by
    rw [hc_abs]
    exact Real.sqrt_pos.mpr ha_pos
  set y : ℝ := Real.log |robinSolitonCoeff 1 η₀ q s|
  have hexp_y : Real.exp y = |robinSolitonCoeff 1 η₀ q s| := Real.exp_log hc_abs_pos
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hexp_y]
  have hrat :
      ((|robinSolitonCoeff 1 η₀ q s| - |robinSolitonCoeff 1 η₀ q s|⁻¹) / 2) /
          ((|robinSolitonCoeff 1 η₀ q s| + |robinSolitonCoeff 1 η₀ q s|⁻¹) / 2) =
        (a - 1) / (a + 1) := by
    rw [← hsq]
    field_simp [hc_abs_pos.ne']
  rw [hrat]
  dsimp [a]
  field_simp [hden.ne', hη.ne']
  ring

/-! ### Case 1 disproof and boundary verification for the literal line-221 formula -/

/-- The literal $N = 1$ expression
$2\,\mathrm{sgn}(c)\,\eta\,\mathrm{sech}(2\eta x - \log|c|)\,e^{4i\eta^2 t}$, which disagrees
with `nSoliton ![η] ![c] x t` in both its overall sign and the sign of the shift $\log|c|$. -/
def literalOneSolitonEq221 (η c x t : ℝ) : ℂ :=
  ((2 * Real.sign c * η * (Real.cosh (2 * η * x - Real.log |c|))⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (4 * η ^ 2 * t : ℝ))

/-- Definitional unfolding of `literalOneSolitonEq221`. -/
lemma literalOneSolitonEq221_def (η c : ℝ) :
    literalOneSolitonEq221 η c = fun x t ↦
      ((2 * Real.sign c * η * (Real.cosh (2 * η * x - Real.log |c|))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (4 * η ^ 2 * t : ℝ)) := by rfl

/-- Pointwise evaluation of `literalOneSolitonEq221`. -/
@[simp, grind =]
lemma literalOneSolitonEq221_apply (η c x t : ℝ) :
    literalOneSolitonEq221 η c x t =
      ((2 * Real.sign c * η * (Real.cosh (2 * η * x - Real.log |c|))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (4 * η ^ 2 * t : ℝ)) := by rfl

/-- Case 1 disproof: for every $\eta_0 > 0$ and $c_0 \neq 0$, the literal formula
`literalOneSolitonEq221` differs from `nSoliton ![η₀] ![c₀]` at $(x, t) = (0, 0)$. -/
theorem literal_oneSoliton_eq221_false {η₀ c₀ : ℝ} (hη : 0 < η₀) (hc : c₀ ≠ 0) :
    literalOneSolitonEq221 η₀ c₀ 0 0 ≠ nSoliton ![η₀] ![c₀] 0 0 := by
  have hη' : 0 < (![η₀] : Fin 1 → ℝ) 0 := by simpa using hη
  have hc' : (![c₀] : Fin 1 → ℝ) 0 ≠ 0 := by simpa using hc
  rw [literalOneSolitonEq221_apply, nSoliton_one_eq hη' hc' 0 0]
  simp only [Matrix.cons_val_zero, mul_zero, zero_sub, zero_add, Real.cosh_neg,
    Complex.ofReal_zero, Complex.exp_zero, mul_one]
  intro hEq
  have hreal := congrArg Complex.re hEq
  simp only [Complex.ofReal_re] at hreal
  have hpos_cosh : (Real.cosh (Real.log |c₀|))⁻¹ ≠ 0 := inv_ne_zero (Real.cosh_pos _).ne'
  have hsgn_ne : Real.sign c₀ ≠ 0 := mt Real.sign_eq_zero_iff.mp hc
  have hnz : 2 * Real.sign c₀ * η₀ * (Real.cosh (Real.log |c₀|))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hsgn_ne) hη.ne') hpos_cosh
  exact hnz (by linear_combination (1 / 2 : ℝ) * hreal)

private lemma deriv_cosh_inv_linear (A B x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (((Real.cosh (A * x + B))⁻¹ : ℝ) : ℂ))
      ((-A * Real.sinh (A * x₀ + B) * (Real.cosh (A * x₀ + B))⁻¹ ^ 2 : ℝ) : ℂ) x₀ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ A * x + B) A x₀ := by
    simpa using ((hasDerivAt_id x₀).const_mul A).add_const B
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.cosh (A * x + B)) (Real.sinh (A * x₀ + B) * A) x₀ :=
    (Real.hasDerivAt_cosh _).comp x₀ h1
  have h3 : HasDerivAt (fun x : ℝ ↦ (Real.cosh (A * x + B))⁻¹)
      (-(Real.sinh (A * x₀ + B) * A) / Real.cosh (A * x₀ + B) ^ 2) x₀ :=
    h2.inv (Real.cosh_pos _).ne'
  have h4 := h3.ofReal_comp
  convert h4 using 2
  ring

/-- The true $N = 1$ breather `nSoliton ![η₀] ![c₀]` with $c_0 = \mathrm{robinSolitonCoeff}(1,
\eta_0, q, s)$ satisfies the homogeneous Robin boundary condition $u_x(0, t) + q\,u(0, t) = 0$. -/
theorem nSoliton_one_robin_bc {η₀ q s : ℝ} (hq : |q| < 2 * η₀) (hs : s = 1 ∨ s = -1)
    (t : ℝ) :
    deriv (fun x ↦ nSoliton ![η₀] ![robinSolitonCoeff 1 η₀ q s] x t) 0 +
      (q : ℂ) * nSoliton ![η₀] ![robinSolitonCoeff 1 η₀ q s] 0 t = 0 := by
  have hq_bounds := abs_lt.mp hq
  have hη : 0 < η₀ := by linarith
  set c₀ : ℝ := robinSolitonCoeff 1 η₀ q s
  have hc : c₀ ≠ 0 := robinSolitonCoeff_ne_zero hq hs
  have hsgn : Real.sign c₀ = s := sign_robinSolitonCoeff hq hs
  have htanh : Real.tanh (Real.log |c₀|) = q / (2 * η₀) := tanh_log_abs_robinSolitonCoeff hq hs
  set K : ℂ := ((-s * (2 * η₀) : ℝ) : ℂ) * Complex.exp (Complex.I * (4 * η₀ ^ 2 * t : ℝ))
  have hpt : ∀ x : ℝ, nSoliton ![η₀] ![c₀] x t =
      K * (((Real.cosh (2 * η₀ * x + Real.log |c₀|))⁻¹ : ℝ) : ℂ) := by
    intro x
    rw [nSoliton_one_eq (by simpa using hη) (by simpa using hc) x t]
    simp only [Matrix.cons_val_zero, hsgn, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    dsimp [K]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [show (fun x : ℝ ↦ nSoliton ![η₀] ![c₀] x t) =
      fun x : ℝ ↦ K * (((Real.cosh (2 * η₀ * x + Real.log |c₀|))⁻¹ : ℝ) : ℂ) from funext hpt,
    hpt 0]
  have hd : HasDerivAt
      (fun x : ℝ ↦ K * (((Real.cosh (2 * η₀ * x + Real.log |c₀|))⁻¹ : ℝ) : ℂ))
      (K * ((-(2 * η₀) * Real.sinh (2 * η₀ * 0 + Real.log |c₀|) *
        (Real.cosh (2 * η₀ * 0 + Real.log |c₀|))⁻¹ ^ 2 : ℝ) : ℂ)) 0 :=
    (deriv_cosh_inv_linear (2 * η₀) (Real.log |c₀|) 0).const_mul K
  rw [hd.deriv]
  simp only [mul_zero, zero_add]
  have hsinh : Real.sinh (Real.log |c₀|) = (q / (2 * η₀)) * Real.cosh (Real.log |c₀|) := by
    rw [← htanh, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos _).ne']
  rw [hsinh]
  have hη_ne : (η₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hcosh_ne : (Real.cosh (Real.log |c₀|) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_pow, Complex.ofReal_inv]
  field_simp [hη_ne, hcosh_ne]
  ring

/-- The literal expression `literalOneSolitonEq221` satisfies the opposite-sign Robin boundary
condition $u_x(0, t) - q\,u(0, t) = 0$. -/
theorem literalOneSolitonEq221_neg_robin_bc {η₀ q s : ℝ} (hq : |q| < 2 * η₀)
    (hs : s = 1 ∨ s = -1) (t : ℝ) :
    deriv (fun x ↦ literalOneSolitonEq221 η₀ (robinSolitonCoeff 1 η₀ q s) x t) 0 -
      (q : ℂ) * literalOneSolitonEq221 η₀ (robinSolitonCoeff 1 η₀ q s) 0 t = 0 := by
  have hq_bounds := abs_lt.mp hq
  have hη : 0 < η₀ := by linarith
  set c₀ : ℝ := robinSolitonCoeff 1 η₀ q s
  have hsgn : Real.sign c₀ = s := sign_robinSolitonCoeff hq hs
  have htanh : Real.tanh (Real.log |c₀|) = q / (2 * η₀) := tanh_log_abs_robinSolitonCoeff hq hs
  set K : ℂ := ((2 * s * η₀ : ℝ) : ℂ) * Complex.exp (Complex.I * (4 * η₀ ^ 2 * t : ℝ))
  have hpt : ∀ x : ℝ, literalOneSolitonEq221 η₀ c₀ x t =
      K * (((Real.cosh (2 * η₀ * x + (-Real.log |c₀|)))⁻¹ : ℝ) : ℂ) := by
    intro x
    rw [literalOneSolitonEq221_apply, hsgn, sub_eq_add_neg]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    dsimp [K]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [show (fun x : ℝ ↦ literalOneSolitonEq221 η₀ c₀ x t) =
      fun x : ℝ ↦ K * (((Real.cosh (2 * η₀ * x + (-Real.log |c₀|)))⁻¹ : ℝ) : ℂ) from funext hpt,
    hpt 0]
  have hd : HasDerivAt
      (fun x : ℝ ↦ K * (((Real.cosh (2 * η₀ * x + (-Real.log |c₀|)))⁻¹ : ℝ) : ℂ))
      (K * ((-(2 * η₀) * Real.sinh (2 * η₀ * 0 + (-Real.log |c₀|)) *
        (Real.cosh (2 * η₀ * 0 + (-Real.log |c₀|)))⁻¹ ^ 2 : ℝ) : ℂ)) 0 :=
    (deriv_cosh_inv_linear (2 * η₀) (-Real.log |c₀|) 0).const_mul K
  rw [hd.deriv]
  simp only [mul_zero, zero_add, Real.sinh_neg, Real.cosh_neg]
  have hsinh : Real.sinh (Real.log |c₀|) = (q / (2 * η₀)) * Real.cosh (Real.log |c₀|) := by
    rw [← htanh, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos _).ne']
  rw [hsinh]
  have hη_ne : (η₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hcosh_ne : (Real.cosh (Real.log |c₀|) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_pow, Complex.ofReal_inv]
  field_simp [hη_ne, hcosh_ne]
  ring

/-- When $q \neq 0$ and $|q| < 2\eta_0$, the literal formula `literalOneSolitonEq221` fails the
homogeneous Robin boundary condition $u_x(0, t) + q\,u(0, t) = 0$. -/
theorem literalOneSolitonEq221_robin_bc_false {η₀ q s : ℝ} (hq_ne : q ≠ 0) (hq : |q| < 2 * η₀)
    (hs : s = 1 ∨ s = -1) (t : ℝ) :
    deriv (fun x ↦ literalOneSolitonEq221 η₀ (robinSolitonCoeff 1 η₀ q s) x t) 0 +
      (q : ℂ) * literalOneSolitonEq221 η₀ (robinSolitonCoeff 1 η₀ q s) 0 t ≠ 0 := by
  intro hplus
  have hminus := literalOneSolitonEq221_neg_robin_bc hq hs t
  have hprod :
      (2 : ℂ) * (q : ℂ) * literalOneSolitonEq221 η₀ (robinSolitonCoeff 1 η₀ q s) 0 t = 0 := by
    linear_combination hplus - hminus
  have hq_bounds := abs_lt.mp hq
  have hη : 0 < η₀ := by linarith
  have hc : robinSolitonCoeff 1 η₀ q s ≠ 0 := robinSolitonCoeff_ne_zero hq hs
  have hsgn : Real.sign (robinSolitonCoeff 1 η₀ q s) ≠ 0 := mt Real.sign_eq_zero_iff.mp hc
  have hcosh : (Real.cosh (2 * η₀ * 0 - Real.log |robinSolitonCoeff 1 η₀ q s|))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.cosh_pos _).ne'
  have hval_ne : literalOneSolitonEq221 η₀ (robinSolitonCoeff 1 η₀ q s) 0 t ≠ 0 := by
    rw [literalOneSolitonEq221_apply]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hsgn) hη.ne') hcosh)
  rcases mul_eq_zero.mp hprod with h2q | hval
  · rcases mul_eq_zero.mp h2q with h2 | hq0
    · exact two_ne_zero h2
    · exact hq_ne (Complex.ofReal_eq_zero.mp hq0)
  · exact hval_ne hval

end Papers.arxiv_2611_11230
