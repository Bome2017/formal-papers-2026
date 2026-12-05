module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.DerivativeBounds
public import Papers.arxiv_2609_07281.HighGainScaling
public import Papers.arxiv_2609_07281.SmallGainScaling

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Main Structural Theorem for the Nested Parametric Lyapunov Equation (Theorem 1)

This module establishes the remaining items and complete statement of Theorem 1 (`\label{theoP}`)
together with the small-gain zero-limit $\lim_{\gamma \downarrow 0} P(\gamma) = 0$ from Section
III.A and Appendix B of Xie–Zhou (*Semi-Global Exact Prescribed-Time Stabilization of Linear
Systems by Bounded Linear Time-Varying Feedback*, `arXiv:2609.07281v1`):

1. **`theorem_one_item4`** (`\label{pli}`): proves the uniform two-sided parametric Lyapunov
   inequality
   $-k(\gamma - \phi(A)) P(\gamma) \le A^{\mathrm{T}} P(\gamma) + P(\gamma) A -
   P(\gamma) B B^{\mathrm{T}} P(\gamma) \le -\gamma P(\gamma)$ for all $\gamma > 0$,
   combining the high-gain Rayleigh bound ($\gamma \ge \Gamma_{\mathrm{big}}$), the complex
   Jordan-scaled small-gain estimate ($0 < \gamma \le \gamma_{\mathrm{small}}$), and
   compactness on $[\gamma_{\mathrm{small}}, \Gamma_{\mathrm{big}}]$.
2. **`theorem_one_item5_small`** (`\label{eigmaP}`): establishes the small-gain spectral scaling
   limit $\lim_{\gamma \downarrow 0} \lambda_{\max}(P(\gamma)) / \gamma = c_2 > 0$.
3. **`tendsto_nestedP_nhdsGT_zero`**: proves $\lim_{\gamma \downarrow 0} P(\gamma) = 0$.
4. **`theorem_one`** (`\label{theoP}`): combines Items 1–6 of Theorem 1 under
   `IsControllableClosedLHP A B`.

## Main declarations

- `theorem_one_item4`
- `theorem_one_item5_small`
- `tendsto_nestedP_nhdsGT_zero`
- `theorem_one`

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Section III.A, Theorem 1, `\label{theoP}` (lines 301–352): `theorem_one`.
- Section III.A, Theorem 1 Item 4, `\label{pli}` (lines 317–320) and Appendix B Proof of Item 4
  (lines 1056–1223): `theorem_one_item4`.
- Section III.A, Theorem 1 Item 5 small-gain limit, `\label{eigmaP}` (line 323) and Appendix B
  Proof of Item 5 (line 1230): `theorem_one_item5_small`.
- Section III.B, Proof of Theorem 2 (line 435): `tendsto_nestedP_nhdsGT_zero`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Quadratic-Form Bounds and Small-Gain Jordan Helpers -/

section Helpers

private lemma tendsto_finset_sum' {α β γ : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {f : α → γ → β} (s : Finset α) {x : Filter γ} {a : α → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) x (nhds (a i))) :
    Filter.Tendsto (fun c ↦ ∑ i ∈ s, f i c) x (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum' {α β γ : Type*} [TopologicalSpace γ] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {f : α → γ → β} (s : Finset α)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun c ↦ ∑ i ∈ s, f i c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_finset_sum' {α β γ : Type*} [TopologicalSpace γ] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {f : α → γ → β} {t : Set γ} (s : Finset α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun c ↦ ∑ i ∈ s, f i c) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma quadForm_le_lambdaMax_mul_inv_mul_quadForm {M P : Matrix n n ℝ}
    (hM : M.IsSymm) (hP : P.PosDef) (x : n → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ lambdaMax (M * P⁻¹) * (x ⬝ᵥ (P *ᵥ x)) := by
  set S : Matrix n n ℝ := CFC.sqrt P
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hS_symm : S.IsSymm := hS_psd.isHermitian.isSymm
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hS_det : S.det ≠ 0 := fun h0 ↦ by
    have hp := hP.det_pos
    rw [← hSS, Matrix.det_mul, h0, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_det
  have hmul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hPinv : P⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      P * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ := by simp only [← hSS, Matrix.mul_assoc]
      _ = 1 := by rw [hmul_inv, Matrix.mul_one, hmul_inv]
  set Q : Matrix n n ℝ := S⁻¹ * M * S⁻¹
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS_symm.inv.eq, hM.eq,
      ← Matrix.mul_assoc]
  have hQ_conj : S⁻¹ * (M * P⁻¹) * S = Q := by
    calc
      S⁻¹ * (M * P⁻¹) * S = S⁻¹ * M * S⁻¹ * (S⁻¹ * S) := by
        rw [hPinv]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [hinv_mul, Matrix.mul_one]
  have hQ_lmax : lambdaMax Q = lambdaMax (M * P⁻¹) := by
    rw [← hQ_conj, lambdaMax_conj_of_isUnit hS_unit]
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 (S *ᵥ x)
  have hy_norm : ‖y‖ ^ 2 = x ⬝ᵥ (P *ᵥ x) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : (∑ i : n, ‖y.ofLp i‖ ^ 2) = (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hdot]
    calc
      (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = (x ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ x) := by rw [Matrix.vecMul_transpose]
      _ = (x ᵥ* S) ⬝ᵥ (S *ᵥ x) := by rw [hS_symm.eq]
      _ = x ⬝ᵥ (S *ᵥ (S *ᵥ x)) := (Matrix.dotProduct_mulVec x S (S *ᵥ x)).symm
      _ = x ⬝ᵥ (P *ᵥ x) := by rw [Matrix.mulVec_mulVec, hSS]
  have hy_quad : y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) = x ⬝ᵥ (M *ᵥ x) := by
    have hQy : Q *ᵥ y.ofLp = S⁻¹ *ᵥ (M *ᵥ x) := by
      calc
        Q *ᵥ y.ofLp = (S⁻¹ * M * (S⁻¹ * S)) *ᵥ x := by
          simp only [Q, y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = S⁻¹ *ᵥ (M *ᵥ x) := by rw [hinv_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [hQy]
    calc
      (S *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (M *ᵥ x)) = ((S *ᵥ x) ᵥ* S⁻¹) ⬝ᵥ (M *ᵥ x) :=
        Matrix.dotProduct_mulVec (S *ᵥ x) S⁻¹ (M *ᵥ x)
      _ = ((x ᵥ* S) ᵥ* S⁻¹) ⬝ᵥ (M *ᵥ x) := by rw [← Matrix.vecMul_transpose, hS_symm.eq]
      _ = (x ᵥ* (S * S⁻¹)) ⬝ᵥ (M *ᵥ x) := by rw [Matrix.vecMul_vecMul]
      _ = x ⬝ᵥ (M *ᵥ x) := by rw [hmul_inv, Matrix.vecMul_one]
  have hray := quadForm_le_lambdaMax_mul_norm_sq hQ_symm y
  rwa [hy_quad, hQ_lmax, hy_norm] at hray

private lemma abs_re_dotProduct_mulVec_le {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (w : ι → ℂ) :
    |(star w ⬝ᵥ (M *ᵥ w)).re| ≤ (∑ i : ι, ∑ j : ι, ‖M i j‖) * ∑ k : ι, ‖w k‖ ^ 2 := by
  set S : ℝ := ∑ k : ι, ‖w k‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : star w ⬝ᵥ (M *ᵥ w) = ∑ i : ι, ∑ j : ι, star (w i) * (M i j * w j) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  have hnorm_le : ‖star w ⬝ᵥ (M *ᵥ w)‖ ≤ ∑ i : ι, ∑ j : ι, ‖M i j‖ * (‖w i‖ * ‖w j‖) := by
    rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_star]
    exact le_of_eq (by ring)
  have hpair : ∀ i j : ι, ‖w i‖ * ‖w j‖ ≤ S := fun i j ↦ by
    have h2 := two_mul_le_add_sq ‖w i‖ ‖w j‖
    have hi : ‖w i‖ ^ 2 ≤ S :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖w k‖) (Finset.mem_univ i)
    have hj : ‖w j‖ ^ 2 ≤ S :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖w k‖) (Finset.mem_univ j)
    linarith
  have hsum_le : (∑ i : ι, ∑ j : ι, ‖M i j‖ * (‖w i‖ * ‖w j‖)) ≤
      (∑ i : ι, ∑ j : ι, ‖M i j‖) * S := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hpair i j) (norm_nonneg _)
  exact (Complex.abs_re_le_norm _).trans (hnorm_le.trans hsum_le)

private lemma exists_pos_lower_bound_jordanSmallPhi
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (R : ClosedLHPJordanReduction A B) :
    ∃ c₀ > 0, ∀ v : JordanTotalIdx R.p₀ R.q R.p → ℂ,
      c₀ * ∑ k, ‖v k‖ ^ 2 ≤ (star v ⬝ᵥ (jordanSmallPhi R *ᵥ v)).re := by
  let ι := JordanTotalIdx R.p₀ R.q R.p
  have _ : Nonempty ι := R.nonempty_jordanTotalIdx
  let f : EuclideanSpace ℂ ι → ℝ :=
    fun v ↦ (star v.ofLp ⬝ᵥ (jordanSmallPhi R *ᵥ v.ofLp)).re
  have hf_cont : Continuous f := by
    have hsum : f = fun v : EuclideanSpace ℂ ι ↦
        (∑ i : ι, star (v.ofLp i) * ∑ j : ι, jordanSmallPhi R i j * v.ofLp j).re := by
      funext v
      simp only [f, dotProduct, Matrix.mulVec, Pi.star_apply]
      rfl
    rw [hsum]
    refine Complex.continuous_re.comp (continuous_finset_sum' Finset.univ fun i _ ↦ ?_)
    exact (continuous_star.comp (PiLp.continuous_apply 2 (fun _ ↦ ℂ) i)).mul
      (continuous_finset_sum' Finset.univ fun j _ ↦
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℂ) j))
  let v₀ : EuclideanSpace ℂ ι := PiLp.single 2 (Classical.arbitrary ι) (1 : ℂ)
  have hv₀_mem : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ ι) 1 := by
    simp [v₀, PiLp.norm_single]
  obtain ⟨v_min, hv_mem, hv_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).exists_isMinOn ⟨v₀, hv₀_mem⟩
      hf_cont.continuousOn
  have hv_norm : ‖v_min‖ = 1 := by simpa using hv_mem
  have hv_ne : v_min.ofLp ≠ 0 := fun h0 ↦ by
    have hzero : v_min = 0 := WithLp.ofLp_injective 2 h0
    rw [hzero, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hc₀_pos : 0 < f v_min :=
    (Complex.pos_iff.mp ((posDef_jordanSmallPhi R).dotProduct_mulVec_pos hv_ne)).1
  refine ⟨f v_min, hc₀_pos, fun v ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  · let u : EuclideanSpace ℂ ι := WithLp.toLp 2 v
    have hu_ne : u ≠ 0 := fun h0 ↦ hv0 (congrArg WithLp.ofLp h0)
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let w : EuclideanSpace ℂ ι := (‖u‖⁻¹ : ℝ) • u
    have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℂ ι) 1 := by
      simp [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm_pos.le),
        inv_mul_cancel₀ hu_norm_pos.ne']
    have hw_ofLp : w.ofLp = ((‖u‖⁻¹ : ℝ) : ℂ) • v := by
      ext k
      simp [w, u, Complex.real_smul]
    have hfw : f w = (‖u‖ ^ 2)⁻¹ * (star v ⬝ᵥ (jordanSmallPhi R *ᵥ v)).re := by
      have hquad : star w.ofLp ⬝ᵥ (jordanSmallPhi R *ᵥ w.ofLp) =
          (((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) * (star v ⬝ᵥ (jordanSmallPhi R *ᵥ v)) := by
        rw [hw_ofLp, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        push_cast
        ring
      dsimp only [f]
      rw [hquad, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hle : f v_min ≤ f w := hv_min hw_mem
    rw [hfw, EuclideanSpace.norm_sq_eq] at hle
    have hsum_pos : 0 < ∑ k : ι, ‖v k‖ ^ 2 := by
      simpa only [EuclideanSpace.norm_sq_eq] using pow_pos hu_norm_pos 2
    have hsum_eq : (∑ k : ι, ‖u.ofLp k‖ ^ 2) = ∑ k : ι, ‖v k‖ ^ 2 := rfl
    rw [hsum_eq, le_inv_mul_iff₀ hsum_pos] at hle
    rw [mul_comm] at hle
    exact hle

omit [Nonempty n] in
private lemma quadForm_jordan_scaling_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (R : ClosedLHPJordanReduction A B) {γ : ℝ} (hγ : 0 < γ)
    (M : Matrix n n ℝ)
    (L : Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ)
    (hL_ct : Lᴴ = L) (hL_inv : L⁻¹ * L = 1) (x : n → ℝ) :
    let xC : n → ℂ := fun i ↦ (x i : ℂ)
    let M_J : Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
      R.Tfwdᴴ * M.map (algebraMap ℝ ℂ) * R.Tfwd
    let M_sc : Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
      (γ⁻¹ : ℂ) • (L⁻¹ * M_J * L⁻¹)
    let u : JordanTotalIdx R.p₀ R.q R.p → ℂ := (L * R.Tinv) *ᵥ xC
    x ⬝ᵥ (M *ᵥ x) = γ * (star u ⬝ᵥ (M_sc *ᵥ u)).re := by
  intro xC M_J M_sc u
  let T : Matrix n (JordanTotalIdx R.p₀ R.q R.p) ℂ := R.Tfwd * L⁻¹
  have hTu : T *ᵥ u = xC := by
    calc
      T *ᵥ u = (R.Tfwd * (L⁻¹ * L) * R.Tinv) *ᵥ xC := by
        simp only [T, u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = xC := by rw [hL_inv, Matrix.mul_one, R.Tfwd_mul_Tinv, Matrix.one_mulVec]
  have hT_ct : Tᴴ = L⁻¹ * R.Tfwdᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hL_ct]
  have hM_sc : M_sc = (γ⁻¹ : ℂ) • (Tᴴ * M.map (algebraMap ℝ ℂ) * T) := by
    dsimp only [M_sc, M_J, T]
    rw [hT_ct]
    simp only [Matrix.mul_assoc]
  have hquad_C : star u ⬝ᵥ ((Tᴴ * M.map (algebraMap ℝ ℂ) * T) *ᵥ u) =
      ((x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
    calc
      star u ⬝ᵥ ((Tᴴ * M.map (algebraMap ℝ ℂ) * T) *ᵥ u)
          = star u ⬝ᵥ (Tᴴ *ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ (T *ᵥ u))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (star u ᵥ* Tᴴ) ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ xC) := by
        rw [hTu, Matrix.dotProduct_mulVec]
      _ = star (T *ᵥ u) ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ xC) := by
        have hstar : star u ᵥ* Tᴴ = star (T *ᵥ u) := (Matrix.star_mulVec T u).symm
        rw [hstar]
      _ = star xC ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ xC) := by rw [hTu]
      _ = ((x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, xC, Complex.star_def,
          Complex.conj_ofReal, Matrix.map_apply, Complex.coe_algebraMap, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.mul_sum]
  rw [hM_sc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_C]
  have hre : ((γ⁻¹ : ℂ) * ((x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ)).re = γ⁻¹ * (x ⬝ᵥ (M *ᵥ x)) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]

omit [Nonempty n] in
open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_sum_abs (M : Matrix n n ℝ) :
    ‖M‖ ≤ ∑ i : n, ∑ j : n, |M i j| := by
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) M
  have hTnorm : ‖M‖ = ‖T‖ := (Matrix.l2_opNorm_toEuclideanCLM M).symm
  rw [hTnorm]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun x ↦ ?_
  have hrow : ∀ i : n, ‖(T x).ofLp i‖ ≤ (∑ j : n, |M i j|) * ‖x‖ := by
    intro i
    have hi : (T x).ofLp i = ∑ j : n, M i j * x.ofLp j := by
      simp [T, Matrix.mulVec, dotProduct]
    rw [hi, Real.norm_eq_abs]
    calc
      |∑ j : n, M i j * x.ofLp j| ≤ ∑ j : n, |M i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, |M i j| * ‖x.ofLp j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ∑ j : n, |M i j| * ‖x‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j)
          (abs_nonneg _)
      _ = (∑ j : n, |M i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  have hsum_sq : (∑ i : n, (∑ j : n, |M i j|) ^ 2) ≤ (∑ i : n, ∑ j : n, |M i j|) ^ 2 := by
    have hterm : ∀ i : n, (∑ j : n, |M i j|) ^ 2 ≤
        (∑ j : n, |M i j|) * (∑ k : n, ∑ j : n, |M k j|) := fun i ↦ by
      have hrow_sum : (∑ j : n, |M i j|) ≤ ∑ k : n, ∑ j : n, |M k j| :=
        Finset.single_le_sum (f := fun k ↦ ∑ j : n, |M k j|)
          (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      rw [sq]
      exact mul_le_mul_of_nonneg_left hrow_sum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by rw [← Finset.sum_mul, sq])
  have hsq : ‖T x‖ ^ 2 ≤ ((∑ i : n, ∑ j : n, |M i j|) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : n, ‖(T x).ofLp i‖ ^ 2
          ≤ ∑ i : n, ((∑ j : n, |M i j|) * ‖x‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
      _ = (∑ i : n, (∑ j : n, |M i j|) ^ 2) * ‖x‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ (∑ i : n, ∑ j : n, |M i j|) ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
      _ = ((∑ i : n, ∑ j : n, |M i j|) * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm
  have hnonneg : 0 ≤ (∑ i : n, ∑ j : n, |M i j|) * ‖x‖ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (norm_nonneg _)
  exact le_of_sq_le_sq hsq hnonneg

end Helpers

/-! ### 2. Main Results (Theorem 1 and Small-Gain Limit) -/

section MainTheorems

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

private lemma theorem_one_item4_high_gain {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ∃ Γ_big ≥ (1 : ℝ), ∃ k_hi > 0, ∀ γ ≥ Γ_big, ∀ x : n → ℝ,
      γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x)) ≤
        (k_hi * (γ - minEigenvalueRe A)) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) := by
  obtain ⟨L_inf, hlim⟩ := exists_tendsto_lambdaMax_add_mul_nestedP_inv_atTop hAB
  obtain ⟨Γ₀, hΓ₀⟩ :=
    Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (lt_add_one L_inf)))
  refine ⟨max Γ₀ 1, le_max_right Γ₀ 1, max (L_inf + 1) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun γ hγ x ↦ ?_⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one ((le_max_right Γ₀ 1).trans hγ)
  have hγ_ge : Γ₀ ≤ γ := (le_max_left Γ₀ 1).trans hγ
  have hlam : lambdaMax ((nestedY A B γ + nestedX A B γ) * (nestedP A B γ)⁻¹) ≤ L_inf + 1 :=
    (hΓ₀ γ hγ_ge).le
  have hsymm : (nestedX A B γ + nestedY A B γ).IsSymm :=
    (isSymm_nestedX A B γ).add (isSymm_nestedY A B γ)
  have hpd := posDef_nestedP hAB hγ_pos
  have hq := quadForm_le_lambdaMax_mul_inv_mul_quadForm hsymm hpd x
  rw [add_comm (nestedY A B γ) (nestedX A B γ)] at hlam
  have hxP_nn : 0 ≤ x ⬝ᵥ (nestedP A B γ *ᵥ x) := hpd.posSemidef.dotProduct_mulVec_nonneg x
  have hq_hi : x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x) ≤
      max (L_inf + 1) 1 * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) :=
    hq.trans (mul_le_mul_of_nonneg_right (hlam.trans (le_max_left _ _)) hxP_nn)
  have hk_nn : 0 ≤ max (L_inf + 1) 1 := le_trans zero_le_one (le_max_right _ _)
  have hmin_le : γ ≤ γ - minEigenvalueRe A := by
    have hle := hAB.minEigenvalueRe_nonpos
    linarith
  calc
    γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x))
        ≤ γ * (max (L_inf + 1) 1 * (x ⬝ᵥ (nestedP A B γ *ᵥ x))) :=
      mul_le_mul_of_nonneg_left hq_hi hγ_pos.le
    _ = (max (L_inf + 1) 1 * γ) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) := by ring
    _ ≤ (max (L_inf + 1) 1 * (γ - minEigenvalueRe A)) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_le hk_nn) hxP_nn

private lemma theorem_one_item4_small_gain {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ∃ γ_small : ℝ, 0 < γ_small ∧ γ_small ≤ 1 ∧ ∃ k_lo > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ_small →
      ∀ x : n → ℝ, γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x)) ≤
        (k_lo * (γ - minEigenvalueRe A)) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) := by
  let R : ClosedLHPJordanReduction A B := hAB.jordanReduction
  let ι := JordanTotalIdx R.p₀ R.q R.p
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := exists_pos_lower_bound_jordanSmallPhi R
  let C₁ : ℝ := (∑ i : ι, ∑ j : ι, ‖(jordanSmallXi R + jordanSmallTheta R) i j‖) + 1
  have hC₁_pos : 0 < C₁ := by
    have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, ‖(jordanSmallXi R + jordanSmallTheta R) i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hP_lim := tendsto_smallGain_jordanNestedP R hAB
  have hXY_lim :=
    (tendsto_smallGain_jordanNestedX R hAB).add (tendsto_smallGain_jordanNestedY R hAB)
  have hP_sum_zero : Tendsto (fun γ ↦ ∑ i : ι, ∑ j : ι,
      ‖(jordanSmallPhi R - jordanScaledP R γ) i j‖) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hterm : ∀ i j : ι, Tendsto (fun γ ↦ ‖(jordanSmallPhi R - jordanScaledP R γ) i j‖)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := fun i j ↦ by
      have hij := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP_lim i) j)
      simpa only [Matrix.sub_apply, norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hij
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum' Finset.univ fun i _ ↦
        tendsto_finset_sum' Finset.univ fun j _ ↦ hterm i j
  have hXY_sum_lim : Tendsto (fun γ ↦ ∑ i : ι, ∑ j : ι,
      ‖(jordanScaledX R γ + jordanScaledY R γ) i j‖)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∑ i : ι, ∑ j : ι, ‖(jordanSmallXi R + jordanSmallTheta R) i j‖)) := by
    refine tendsto_finset_sum' Finset.univ fun i _ ↦
      tendsto_finset_sum' Finset.univ fun j _ ↦ ?_
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hXY_lim i) j).norm
  have hevP : ∀ᶠ γ in nhdsWithin 0 (Set.Ioi 0),
      ∑ i : ι, ∑ j : ι, ‖(jordanSmallPhi R - jordanScaledP R γ) i j‖ ≤ c₀ / 2 := by
    filter_upwards [hP_sum_zero.eventually (gt_mem_nhds (half_pos hc₀_pos))] with γ hγ
    exact hγ.le
  have hevXY : ∀ᶠ γ in nhdsWithin 0 (Set.Ioi 0),
      ∑ i : ι, ∑ j : ι, ‖(jordanScaledX R γ + jordanScaledY R γ) i j‖ ≤ C₁ := by
    filter_upwards [hXY_sum_lim.eventually (gt_mem_nhds (lt_add_one _))] with γ hγ
    exact hγ.le
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hevP.and hevXY)
  let γ_small : ℝ := min (δ / 2) 1
  have hγs_pos : 0 < γ_small := lt_min (half_pos hδ_pos) zero_lt_one
  have hγs_le_one : γ_small ≤ 1 := min_le_right _ _
  have hbounds : ∀ {γ : ℝ}, 0 < γ → γ ≤ γ_small →
      (∑ i : ι, ∑ j : ι, ‖(jordanSmallPhi R - jordanScaledP R γ) i j‖ ≤ c₀ / 2) ∧
        (∑ i : ι, ∑ j : ι, ‖(jordanScaledX R γ + jordanScaledY R γ) i j‖ ≤ C₁) := by
    intro γ hγ hγ_le
    have hdist : γ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ]
      exact hγ_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    exact hδ ⟨hdist, hγ⟩
  have hP_low : ∀ {γ : ℝ}, 0 < γ → γ ≤ γ_small → ∀ v : ι → ℂ,
      (c₀ / 2) * ∑ k : ι, ‖v k‖ ^ 2 ≤ (star v ⬝ᵥ (jordanScaledP R γ *ᵥ v)).re := by
    intro γ hγ hγ_le v
    have hdiff := abs_re_dotProduct_mulVec_le (jordanSmallPhi R - jordanScaledP R γ) v
    have hle1 : (star v ⬝ᵥ ((jordanSmallPhi R - jordanScaledP R γ) *ᵥ v)).re ≤
        (c₀ / 2) * ∑ k : ι, ‖v k‖ ^ 2 :=
      (le_abs_self _).trans (hdiff.trans
        (mul_le_mul_of_nonneg_right (hbounds hγ hγ_le).1
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hsplit : (star v ⬝ᵥ ((jordanSmallPhi R - jordanScaledP R γ) *ᵥ v)).re =
        (star v ⬝ᵥ (jordanSmallPhi R *ᵥ v)).re - (star v ⬝ᵥ (jordanScaledP R γ *ᵥ v)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    linarith [hc₀_bound v]
  have hXY_up : ∀ {γ : ℝ}, 0 < γ → γ ≤ γ_small → ∀ w : ι → ℂ,
      (star w ⬝ᵥ ((jordanScaledX R γ + jordanScaledY R γ) *ᵥ w)).re ≤
        C₁ * ∑ k : ι, ‖w k‖ ^ 2 := by
    intro γ hγ hγ_le w
    exact (le_abs_self _).trans ((abs_re_dotProduct_mulVec_le _ w).trans
      (mul_le_mul_of_nonneg_right (hbounds hγ hγ_le).2
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hquad_rel : ∀ {γ : ℝ}, 0 < γ → ∀ x : n → ℝ,
      let Ls := jordanScaleScr R.p₀ R.q R.p γ
      let Lc := jordanScaleCal R.p₀ R.q R.p γ
      let xC : n → ℂ := fun i ↦ (x i : ℂ)
      let v : ι → ℂ := (Ls * R.Tinv) *ᵥ xC
      let w : ι → ℂ := (Lc * R.Tinv) *ᵥ xC
      x ⬝ᵥ (nestedP A B γ *ᵥ x) = γ * (star v ⬝ᵥ (jordanScaledP R γ *ᵥ v)).re ∧
        x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x) =
          γ * (star w ⬝ᵥ ((jordanScaledX R γ + jordanScaledY R γ) *ᵥ w)).re := by
    intro γ hγ x Ls Lc xC v w
    have hLs_inv : Ls⁻¹ * Ls = 1 := posDef_inv_mul (posDef_jordanScaleScr R.q R.p hγ)
    have hLc_inv : Lc⁻¹ * Lc = 1 := posDef_inv_mul (posDef_jordanScaleCal R.q R.p hγ)
    refine ⟨?_, ?_⟩
    · simpa only [jordanScaledP_def, jordanNestedP_def] using
        quadForm_jordan_scaling_eq R hγ (nestedP A B γ) Ls
          (conjTranspose_jordanScaleScr R.q R.p γ) hLs_inv x
    · have hXY_eq : jordanScaledX R γ + jordanScaledY R γ = (γ⁻¹ : ℂ) •
          (Lc⁻¹ * (R.Tfwdᴴ * (nestedX A B γ + nestedY A B γ).map (algebraMap ℝ ℂ) * R.Tfwd) *
            Lc⁻¹) := by
        rw [jordanScaledX_def, jordanScaledY_def, jordanNestedX_def, jordanNestedY_def,
          map_ofReal_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
          smul_add]
      rw [hXY_eq]
      exact quadForm_jordan_scaling_eq R hγ (nestedX A B γ + nestedY A B γ) Lc
        (conjTranspose_jordanScaleCal R.q R.p γ) hLc_inv x
  by_cases hp₀ : R.p₀ = 0
  · refine ⟨γ_small, hγs_pos, hγs_le_one, 2 * C₁ / c₀, by positivity, fun γ hγ hγ_le x ↦ ?_⟩
    let Ls := jordanScaleScr R.p₀ R.q R.p γ
    let xC : n → ℂ := fun i ↦ (x i : ℂ)
    let v : ι → ℂ := (Ls * R.Tinv) *ᵥ xC
    obtain ⟨hP_eq, hXY_eq⟩ := hquad_rel hγ x
    rw [jordanScaleCal_eq_jordanScaleScr_of_p₀_eq_zero R.q R.p hp₀ γ] at hXY_eq
    have hP_pos : ((c₀ / 2) * ∑ k : ι, ‖v k‖ ^ 2) * γ ≤ x ⬝ᵥ (nestedP A B γ *ᵥ x) := by
      rw [hP_eq, mul_comm γ]
      exact mul_le_mul_of_nonneg_right (hP_low hγ hγ_le v) hγ.le
    have hXY_le : x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x) ≤
        γ * (C₁ * ∑ k : ι, ‖v k‖ ^ 2) := by
      rw [hXY_eq]
      exact mul_le_mul_of_nonneg_left (hXY_up hγ hγ_le v) hγ.le
    have hxP_nn : 0 ≤ x ⬝ᵥ (nestedP A B γ *ᵥ x) :=
      (posDef_nestedP hAB hγ).posSemidef.dotProduct_mulVec_nonneg x
    have hmin_le : γ ≤ γ - minEigenvalueRe A := by
      have hle := hAB.minEigenvalueRe_nonpos
      linarith
    have hdiv : γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x)) ≤
        ((2 * C₁ / c₀) * γ) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) := by
      have hmid : γ * (γ * (C₁ * ∑ k : ι, ‖v k‖ ^ 2)) =
          ((2 * C₁ / c₀) * γ) * (((c₀ / 2) * ∑ k : ι, ‖v k‖ ^ 2) * γ) := by
        field_simp [hc₀_pos.ne']
      calc
        γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x))
            ≤ γ * (γ * (C₁ * ∑ k : ι, ‖v k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hXY_le hγ.le
        _ = ((2 * C₁ / c₀) * γ) * (((c₀ / 2) * ∑ k : ι, ‖v k‖ ^ 2) * γ) := hmid
        _ ≤ ((2 * C₁ / c₀) * γ) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) :=
          mul_le_mul_of_nonneg_left hP_pos (by positivity)
    exact hdiv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmin_le (by positivity)) hxP_nn)
  · have hp₀_pos : 0 < R.p₀ := Nat.pos_of_ne_zero hp₀
    have hmin_lt : minEigenvalueRe A < 0 :=
      (ClosedLHPJordanReduction.p₀_pos_iff_minEigenvalueRe_lt_zero R).mp hp₀_pos
    let k_lo : ℝ := 2 * C₁ / ((-minEigenvalueRe A) * c₀)
    have hk_lo_pos : 0 < k_lo := by
      have hneg : 0 < -minEigenvalueRe A := neg_pos.mpr hmin_lt
      positivity
    refine ⟨γ_small, hγs_pos, hγs_le_one, k_lo, hk_lo_pos, fun γ hγ hγ_le x ↦ ?_⟩
    let Ls := jordanScaleScr R.p₀ R.q R.p γ
    let Lc := jordanScaleCal R.p₀ R.q R.p γ
    let xC : n → ℂ := fun i ↦ (x i : ℂ)
    let v : ι → ℂ := (Ls * R.Tinv) *ᵥ xC
    let w : ι → ℂ := (Lc * R.Tinv) *ᵥ xC
    obtain ⟨hP_eq, hXY_eq⟩ := hquad_rel hγ x
    let Mγ : Matrix ι ι ℂ :=
      Matrix.fromBlocks (1 : Matrix (Fin R.p₀) (Fin R.p₀) ℂ) 0 0 ((Real.sqrt γ : ℂ) • 1)
    have hw_rel : (Real.sqrt γ : ℂ) • w = Mγ *ᵥ v := by
      have hmat : ((Real.sqrt γ : ℂ) • (Lc * Ls⁻¹)) *ᵥ v = (Real.sqrt γ : ℂ) • w := by
        rw [Matrix.smul_mulVec]
        congr 1
        simp only [v, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Ls⁻¹ Ls R.Tinv, posDef_inv_mul (posDef_jordanScaleScr R.q R.p hγ),
          Matrix.one_mul]
      have hmul := congrArg (fun M ↦ M *ᵥ v)
        (sqrt_smul_jordanScaleCal_mul_inv_jordanScaleScr R.q R.p (p₀ := R.p₀) hγ)
      rw [← hmat]
      exact hmul
    have hMγ_v : Mγ *ᵥ v = Sum.elim (v ∘ Sum.inl) ((Real.sqrt γ : ℂ) • (v ∘ Sum.inr)) := by
      dsimp only [Mγ]
      rw [Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, add_zero, zero_add]
    have hnorm_w_le_v : γ * ∑ k : ι, ‖w k‖ ^ 2 ≤ ∑ k : ι, ‖v k‖ ^ 2 := by
      have hsum_eq : γ * ∑ k : ι, ‖w k‖ ^ 2 = ∑ k : ι, ‖((Real.sqrt γ : ℂ) • w) k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg γ), mul_pow, Real.sq_sqrt hγ.le]
      rw [hsum_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := congrFun hw_rel k
      rw [hk]
      rcases k with a | b
      · have hval : (Mγ *ᵥ v) (Sum.inl a) = v (Sum.inl a) := by rw [hMγ_v]; rfl
        rw [hval]
      · have hval : (Mγ *ᵥ v) (Sum.inr b) = (Real.sqrt γ : ℂ) * v (Sum.inr b) := by
          rw [hMγ_v]; rfl
        rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg γ), mul_pow,
          Real.sq_sqrt hγ.le]
        exact mul_le_of_le_one_left (sq_nonneg _) (hγ_le.trans hγs_le_one)
    have hP_pos : γ * ((c₀ / 2) * ∑ k : ι, ‖v k‖ ^ 2) ≤ x ⬝ᵥ (nestedP A B γ *ᵥ x) := by
      rw [hP_eq]
      exact mul_le_mul_of_nonneg_left (hP_low hγ hγ_le v) hγ.le
    have hXY_le : γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x)) ≤
        (2 * C₁ / c₀) * (γ * ((c₀ / 2) * ∑ k : ι, ‖v k‖ ^ 2)) := by
      calc
        γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x))
            = γ * (γ * (star w ⬝ᵥ ((jordanScaledX R γ + jordanScaledY R γ) *ᵥ w)).re) := by
          rw [hXY_eq]
        _ ≤ γ * (γ * (C₁ * ∑ k : ι, ‖w k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hXY_up hγ hγ_le w) hγ.le) hγ.le
        _ = (γ * C₁) * (γ * ∑ k : ι, ‖w k‖ ^ 2) := by ring
        _ ≤ (γ * C₁) * ∑ k : ι, ‖v k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_w_le_v (mul_nonneg hγ.le hC₁_pos.le)
        _ = (2 * C₁ / c₀) * (γ * ((c₀ / 2) * ∑ k : ι, ‖v k‖ ^ 2)) := by
          field_simp [hc₀_pos.ne']
    have hxP_nn : 0 ≤ x ⬝ᵥ (nestedP A B γ *ᵥ x) :=
      (posDef_nestedP hAB hγ).posSemidef.dotProduct_mulVec_nonneg x
    have hk_le : 2 * C₁ / c₀ ≤ k_lo * (γ - minEigenvalueRe A) := by
      have hratio : -minEigenvalueRe A ≤ γ - minEigenvalueRe A := by linarith
      calc
        2 * C₁ / c₀ = k_lo * (-minEigenvalueRe A) := by
          dsimp only [k_lo]; field_simp [hc₀_pos.ne', hmin_lt.ne]
        _ ≤ k_lo * (γ - minEigenvalueRe A) := mul_le_mul_of_nonneg_left hratio hk_lo_pos.le
    calc
      γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x))
          ≤ (2 * C₁ / c₀) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) :=
        hXY_le.trans (mul_le_mul_of_nonneg_left hP_pos (by positivity))
      _ ≤ (k_lo * (γ - minEigenvalueRe A)) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) :=
        mul_le_mul_of_nonneg_right hk_le hxP_nn

omit [DecidableEq n] in
private lemma exists_compact_quadForm_ratio_bound {γ_lo Γ_hi : ℝ} (hle : γ_lo ≤ Γ_hi)
    (F G : ℝ → Matrix n n ℝ)
    (hF_cont : ContinuousOn F (Set.Icc γ_lo Γ_hi))
    (hG_cont : ContinuousOn G (Set.Icc γ_lo Γ_hi))
    (hG_pos : ∀ γ ∈ Set.Icc γ_lo Γ_hi, ∀ u : n → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (G γ *ᵥ u)) :
    ∃ k_mid > 0, ∀ γ ∈ Set.Icc γ_lo Γ_hi, ∀ x : n → ℝ,
      x ⬝ᵥ (F γ *ᵥ x) ≤ k_mid * (x ⬝ᵥ (G γ *ᵥ x)) := by
  classical
  let K : Set (ℝ × EuclideanSpace ℝ n) := Set.Icc γ_lo Γ_hi ×ˢ Metric.sphere 0 1
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
  let u₀ : EuclideanSpace ℝ n := PiLp.single 2 (Classical.arbitrary n) (1 : ℝ)
  have hu₀_mem : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
    simp [u₀, PiLp.norm_single]
  have hK_ne : K.Nonempty := ⟨(γ_lo, u₀), ⟨left_mem_Icc.mpr hle, hu₀_mem⟩⟩
  let num : ℝ × EuclideanSpace ℝ n → ℝ := fun p ↦ p.2.ofLp ⬝ᵥ (F p.1 *ᵥ p.2.ofLp)
  let den : ℝ × EuclideanSpace ℝ n → ℝ := fun p ↦ p.2.ofLp ⬝ᵥ (G p.1 *ᵥ p.2.ofLp)
  have hmat_cont : ∀ {M : ℝ → Matrix n n ℝ}, ContinuousOn M (Set.Icc γ_lo Γ_hi) →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ p.2.ofLp ⬝ᵥ (M p.1 *ᵥ p.2.ofLp)) K := by
    intro M hM
    have hq_eq : (fun p : ℝ × EuclideanSpace ℝ n ↦ p.2.ofLp ⬝ᵥ (M p.1 *ᵥ p.2.ofLp)) =
        fun p ↦ ∑ i : n, p.2.ofLp i * ∑ j : n, M p.1 i j * p.2.ofLp j := by
      ext p; simp only [dotProduct, Matrix.mulVec]
    rw [hq_eq]
    refine continuousOn_finset_sum' Finset.univ fun i _ ↦ ?_
    have hu_cont : ∀ k : n, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ p.2.ofLp k) K :=
      fun k ↦ ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).comp continuous_snd).continuousOn
    refine (hu_cont i).mul (continuousOn_finset_sum' Finset.univ fun j _ ↦ ?_)
    have hMij : ContinuousOn (fun t : ℝ ↦ M t i j) (Set.Icc γ_lo Γ_hi) :=
      continuousOn_pi.mp ((continuousOn_pi.mp hM) i) j
    have hMij' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ M p.1 i j) K :=
      hMij.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    exact hMij'.mul (hu_cont j)
  have hnum_cont : ContinuousOn num K := hmat_cont hF_cont
  have hden_cont : ContinuousOn den K := hmat_cont hG_cont
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hK_compact.exists_isMinOn hK_ne hden_cont
  obtain ⟨p_max, _, hp_max⟩ := hK_compact.exists_isMaxOn hK_ne hnum_cont
  have hm_pos : 0 < den p_min := by
    have hu_norm : ‖p_min.2‖ = 1 := by simpa using hp_min_mem.2
    have hu_ne : p_min.2.ofLp ≠ 0 := fun h0 ↦ by
      have hz : p_min.2 = 0 := WithLp.ofLp_injective 2 h0
      rw [hz, norm_zero] at hu_norm
      exact zero_ne_one hu_norm
    exact hG_pos p_min.1 hp_min_mem.1 p_min.2.ofLp hu_ne
  let k_mid : ℝ := max (num p_max / den p_min) 1
  have hk_mid_pos : 0 < k_mid := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨k_mid, hk_mid_pos, fun γ hγ x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp
  · let ux : EuclideanSpace ℝ n := WithLp.toLp 2 x
    have hux_ne : ux ≠ 0 := fun h0 ↦ hx0 (congrArg WithLp.ofLp h0)
    have hux_pos : 0 < ‖ux‖ := norm_pos_iff.mpr hux_ne
    let u : EuclideanSpace ℝ n := (‖ux‖⁻¹ : ℝ) • ux
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hux_pos.le),
        inv_mul_cancel₀ hux_pos.ne']
    have hpu_mem : (γ, u) ∈ K := ⟨hγ, hu_mem⟩
    have hnum_le : num (γ, u) ≤ k_mid * den (γ, u) := by
      have h1 : num (γ, u) ≤ num p_max := hp_max hpu_mem
      have h2 : den p_min ≤ den (γ, u) := hp_min hpu_mem
      calc
        num (γ, u) ≤ num p_max := h1
        _ = (num p_max / den p_min) * den p_min := by field_simp [hm_pos.ne']
        _ ≤ k_mid * den p_min := mul_le_mul_of_nonneg_right (le_max_left _ _) hm_pos.le
        _ ≤ k_mid * den (γ, u) := mul_le_mul_of_nonneg_left h2 hk_mid_pos.le
    have hu_ofLp : u.ofLp = ‖ux‖⁻¹ • x := by ext i; simp [u, ux]
    have hquad_scale : ∀ M : Matrix n n ℝ,
        u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = (‖ux‖ ^ 2)⁻¹ * (x ⬝ᵥ (M *ᵥ x)) := fun M ↦ by
      rw [hu_ofLp, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hnum_scale : num (γ, u) = (‖ux‖ ^ 2)⁻¹ * (x ⬝ᵥ (F γ *ᵥ x)) := hquad_scale (F γ)
    have hden_scale : den (γ, u) = (‖ux‖ ^ 2)⁻¹ * (x ⬝ᵥ (G γ *ᵥ x)) := hquad_scale (G γ)
    rw [hnum_scale, hden_scale, mul_left_comm k_mid (‖ux‖ ^ 2)⁻¹] at hnum_le
    exact le_of_mul_le_mul_left hnum_le (inv_pos.mpr (pow_pos hux_pos 2))

private lemma theorem_one_item4_compact {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ_lo Γ_hi : ℝ} (hγ_lo_pos : 0 < γ_lo)
    (hle : γ_lo ≤ Γ_hi) :
    ∃ k_mid > 0, ∀ γ ∈ Set.Icc γ_lo Γ_hi, ∀ x : n → ℝ,
      γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x)) ≤
        (k_mid * (γ - minEigenvalueRe A)) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) := by
  have hsub : Set.Icc γ_lo Γ_hi ⊆ Set.Ioi (0 : ℝ) := fun γ hγ ↦ hγ_lo_pos.trans_le hγ.1
  let F : ℝ → Matrix n n ℝ := fun γ ↦ γ • (nestedX A B γ + nestedY A B γ)
  let G : ℝ → Matrix n n ℝ := fun γ ↦ (γ - minEigenvalueRe A) • nestedP A B γ
  have hF_cont : ContinuousOn F (Set.Icc γ_lo Γ_hi) :=
    continuousOn_id.smul (((continuousOn_nestedX hAB).add (continuousOn_nestedY hAB)).mono hsub)
  have hG_cont : ContinuousOn G (Set.Icc γ_lo Γ_hi) :=
    (continuousOn_id.sub continuousOn_const).smul ((continuousOn_nestedP hAB).mono hsub)
  have hG_pos : ∀ γ ∈ Set.Icc γ_lo Γ_hi, ∀ u : n → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (G γ *ᵥ u) := by
    intro γ hγ u hu
    have hγ_pos : 0 < γ := hγ_lo_pos.trans_le hγ.1
    have hdiff_pos : 0 < γ - minEigenvalueRe A := by
      have hle0 := hAB.minEigenvalueRe_nonpos
      linarith
    have hG_quad : u ⬝ᵥ (G γ *ᵥ u) = (γ - minEigenvalueRe A) * (u ⬝ᵥ (nestedP A B γ *ᵥ u)) := by
      dsimp only [G]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hG_quad]
    exact mul_pos hdiff_pos ((posDef_nestedP hAB hγ_pos).dotProduct_mulVec_pos hu)
  obtain ⟨k_mid, hk_mid_pos, hk_bound⟩ :=
    exists_compact_quadForm_ratio_bound hle F G hF_cont hG_cont hG_pos
  refine ⟨k_mid, hk_mid_pos, fun γ hγ x ↦ ?_⟩
  have hF_quad : x ⬝ᵥ (F γ *ᵥ x) = γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x)) := by
    dsimp only [F]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hG_quad : x ⬝ᵥ (G γ *ᵥ x) = (γ - minEigenvalueRe A) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) := by
    dsimp only [G]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hle_x := hk_bound γ hγ x
  rwa [hF_quad, hG_quad, ← mul_assoc] at hle_x

/-- **Theorem 1, Item 4 (`\label{pli}`)**: uniform two-sided Lyapunov inequality for
`nestedP A B γ`: there exists `k > 0` such that for every `γ > 0`,
$-k (\gamma - \phi(A)) P(\gamma) \le A^{\mathrm{T}} P(\gamma) + P(\gamma) A -
P(\gamma) B B^{\mathrm{T}} P(\gamma) \le -\gamma P(\gamma)$. -/
theorem theorem_one_item4 {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ∃ k > 0, ∀ γ > 0,
      ((Aᵀ * nestedP A B γ + nestedP A B γ * A -
          nestedP A B γ * B * Bᵀ * nestedP A B γ) -
        (-(k * (γ - minEigenvalueRe A))) • nestedP A B γ).PosSemidef ∧
      (-(γ • nestedP A B γ) -
        (Aᵀ * nestedP A B γ + nestedP A B γ * A -
          nestedP A B γ * B * Bᵀ * nestedP A B γ)).PosSemidef := by
  obtain ⟨Γ_big, hΓ_big_ge, k_hi, hk_hi_pos, h_hi⟩ := theorem_one_item4_high_gain hAB
  obtain ⟨γ_small, hγs_pos, hγs_le_one, k_lo, hk_lo_pos, h_lo⟩ :=
    theorem_one_item4_small_gain hAB
  obtain ⟨k_mid, hk_mid_pos, h_mid⟩ :=
    theorem_one_item4_compact hAB hγs_pos (hγs_le_one.trans hΓ_big_ge)
  let k : ℝ := max k_hi (max k_lo k_mid)
  have hk_pos : 0 < k := lt_of_lt_of_le hk_hi_pos (le_max_left _ _)
  refine ⟨k, hk_pos, fun γ hγ ↦ ⟨?_, posSemidef_neg_smul_nestedP_sub_riccati hAB hγ⟩⟩
  rw [nestedP_riccati hAB hγ, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hSymm : (-(γ • (nestedX A B γ + nestedY A B γ)) -
      (-(k * (γ - minEigenvalueRe A))) • nestedP A B γ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_add, (isSymm_nestedX A B γ).eq,
      (isSymm_nestedY A B γ).eq, (isSymm_nestedP A B γ).eq]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hSymm, fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul, neg_mul, sub_neg_eq_add]
  have hmin_nn : 0 ≤ γ - minEigenvalueRe A := by
    have hle := hAB.minEigenvalueRe_nonpos
    linarith
  have hxP_nn : 0 ≤ x ⬝ᵥ (nestedP A B γ *ᵥ x) :=
    (posDef_nestedP hAB hγ).posSemidef.dotProduct_mulVec_nonneg x
  have hbound : γ * (x ⬝ᵥ ((nestedX A B γ + nestedY A B γ) *ᵥ x)) ≤
      (k * (γ - minEigenvalueRe A)) * (x ⬝ᵥ (nestedP A B γ *ᵥ x)) := by
    by_cases h1 : γ ≤ γ_small
    · exact (h_lo γ hγ h1 x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hmin_nn) hxP_nn)
    · push Not at h1
      by_cases h2 : γ ≤ Γ_big
      · exact (h_mid γ ⟨h1.le, h2⟩ x).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hmin_nn)
          hxP_nn)
      · push Not at h2
        exact (h_hi γ h2.le x).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hmin_nn) hxP_nn)
  linarith

/-- **Theorem 1, Item 5 small-gain limit (`\label{eigmaP}`)**: there exists `c₂ > 0` such that
$\lim_{\gamma \downarrow 0} \lambda_{\max}(P(\gamma)) / \gamma = c_2$. -/
theorem theorem_one_item5_small {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ∃ c₂ > 0,
      Filter.Tendsto (fun γ : ℝ ↦ lambdaMax (nestedP A B γ) / γ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds c₂) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨P₀, hP₀_psd, hP₀_ne, hlim⟩ :=
    exists_posSemidef_ne_zero_tendsto_nestedP_div_nhdsGT_zero hAB
  have hc₂_pos : 0 < lambdaMax P₀ := by
    rw [lambdaMax_eq_l2_opNorm_of_posSemidef hP₀_psd]
    exact norm_pos_iff.mpr hP₀_ne
  refine ⟨lambdaMax P₀, hc₂_pos, ?_⟩
  have hsum_zero : Tendsto (fun γ : ℝ ↦ ∑ i : n, ∑ j : n, |(γ⁻¹ • nestedP A B γ) i j - P₀ i j|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hterm : ∀ i j : n, Tendsto (fun γ : ℝ ↦ |(γ⁻¹ • nestedP A B γ) i j - P₀ i j|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun i j ↦ by
      have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j
      simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hij
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum' Finset.univ fun i _ ↦
        tendsto_finset_sum' Finset.univ fun j _ ↦ hterm i j
  have hdiff : Tendsto (fun γ : ℝ ↦ lambdaMax (γ⁻¹ • nestedP A B γ) - lambdaMax P₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' ?_ hsum_zero
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hsymm_γ : (γ⁻¹ • nestedP A B γ).IsSymm := (isSymm_nestedP A B γ).smul γ⁻¹
    rw [Real.norm_eq_abs]
    refine (abs_lambdaMax_sub_le_norm hsymm_γ hP₀_psd.isHermitian.isSymm).trans ?_
    simpa only [Matrix.sub_apply] using l2_opNorm_le_sum_abs (γ⁻¹ • nestedP A B γ - P₀)
  have hlim_lmax : Tendsto (fun γ : ℝ ↦ lambdaMax (γ⁻¹ • nestedP A B γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lambdaMax P₀)) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const (lambdaMax P₀)
  refine hlim_lmax.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγ_pos : 0 < γ := hγ
  have hpsd_γ : (γ⁻¹ • nestedP A B γ).PosSemidef :=
    (posDef_nestedP hAB hγ_pos).posSemidef.smul (inv_pos.mpr hγ_pos).le
  rw [lambdaMax_eq_l2_opNorm_of_posSemidef hpsd_γ,
    lambdaMax_eq_l2_opNorm_of_posSemidef (posDef_nestedP hAB hγ_pos).posSemidef, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hγ_pos).le, inv_mul_eq_div]

/-- **Small-gain zero limit of `nestedP`**: under `IsControllableClosedLHP A B`,
$\lim_{\gamma \downarrow 0} P(\gamma) = 0$. -/
theorem tendsto_nestedP_nhdsGT_zero {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    Filter.Tendsto (nestedP A B) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨P₀, _, _, hlim⟩ := exists_posSemidef_ne_zero_tendsto_nestedP_div_nhdsGT_zero hAB
  have hγ0 : Tendsto (fun γ : ℝ ↦ γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hsmul : Tendsto (fun γ : ℝ ↦ γ • (γ⁻¹ • nestedP A B γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) • P₀)) := hγ0.smul hlim
  rw [zero_smul] at hsmul
  refine hsmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγ_pos : 0 < γ := hγ
  rw [smul_smul, mul_inv_cancel₀ hγ_pos.ne', one_smul]

/-- **Theorem 1 (`\label{theoP}`)**: complete structural theorem for the nested parametric
Lyapunov equations under `IsControllableClosedLHP A B`, combining existence and uniqueness,
rationality, closed-loop eigenvalue reflection, positive definiteness, trace identity, two-sided
Lyapunov inequality, small- and high-gain spectral asymptotics, and two-sided Loewner derivative
bounds. -/
theorem theorem_one {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ((∀ γ > 0,
        (∃! X, IsFirstNestedPLESolution A B γ X) ∧
        (∃! Y, IsSecondNestedPLESolution A B γ (nestedX A B γ) Y)) ∧
      IsRationalMatrixOn (nestedP A B) (Set.Ioi 0) ∧
      ∀ γ > 0,
        eigenvalueMultiset (A - B * Bᵀ * nestedP A B γ) =
          (eigenvalueMultiset A).map (fun μ ↦ μ - (2 * γ : ℂ))) ∧
    (∀ γ > 0, (nestedP A B γ).PosDef) ∧
    (∀ γ > 0, (Bᵀ * nestedP A B γ * B).trace = 2 * (Fintype.card n : ℝ) * γ) ∧
    (∃ k > 0, ∀ γ > 0,
      ((Aᵀ * nestedP A B γ + nestedP A B γ * A -
          nestedP A B γ * B * Bᵀ * nestedP A B γ) -
        (-(k * (γ - minEigenvalueRe A))) • nestedP A B γ).PosSemidef ∧
      (-(γ • nestedP A B γ) -
        (Aᵀ * nestedP A B γ + nestedP A B γ * A -
          nestedP A B γ * B * Bᵀ * nestedP A B γ)).PosSemidef) ∧
    ((∃ c₁ > 0,
        Filter.Tendsto
          (fun γ : ℝ ↦ lambdaMax (nestedP A B γ) / γ ^ (2 * controllabilityIndex A B - 1))
          Filter.atTop (nhds c₁)) ∧
      (∃ c₂ > 0,
        Filter.Tendsto (fun γ : ℝ ↦ lambdaMax (nestedP A B γ) / γ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds c₂))) ∧
    (0 < nestedPDeltaC A B ∧
      ∀ γ > 0,
        0 < nestedPFactor A B γ ∧
          (nestedPDeriv A B γ - (2 * (Fintype.card n : ℝ) * γ)⁻¹ • nestedP A B γ).PosDef ∧
          ((nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
            nestedPDeriv A B γ).PosSemidef ∧
          ((nestedPDeltaC A B / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
            (nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) •
              nestedP A B γ).PosSemidef) :=
  ⟨⟨fun _ hγ ↦
      ⟨existsUnique_isFirstNestedPLESolution hAB hγ,
        existsUnique_isSecondNestedPLESolution hAB hγ⟩,
      isRationalMatrixOn_nestedP hAB,
      fun _ hγ ↦ eigenvalueMultiset_sub_mul_nestedP hAB hγ⟩,
    fun _ hγ ↦ posDef_nestedP hAB hγ,
    fun _ hγ ↦ trace_transpose_mul_nestedP_mul hAB hγ,
    theorem_one_item4 hAB,
    ⟨exists_pos_tendsto_lambdaMax_nestedP_div_pow_atTop hAB, theorem_one_item5_small hAB⟩,
    nestedPDeriv_bounds hAB⟩

end MainTheorems

end Papers.arxiv_2609_07281
