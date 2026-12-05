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

public import Papers.arxiv_2611_11230.SolitonDecay

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Half-Line Neumann Boundary Condition and Darboux Matrix Induction

Proves the homogeneous Neumann boundary condition for `c_j ∈ {±1}` and sets up the Darboux
dressing matrix `darbouxPhi` and its symmetry identity `darbouxPhi_symm`.
-/

namespace Matrix
export PaperLib.Matrix (cauchy cauchy_apply)
end Matrix

public section
noncomputable section

open Filter Matrix Set
open scoped ComplexOrder Topology

namespace Papers.arxiv_2611_11230

/-! ### Part 3: Half-line Neumann and Robin boundary conditions -/

lemma nSoliton_isHalfLineRobin_of_bc {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (q : ℝ)
    (hbc : ∀ t : ℝ, deriv (fun x ↦ nSoliton η c x t) 0 + (q : ℂ) * nSoliton η c 0 t = 0) :
    IsHalfLineRobinNLSSolution q 0 (fun x ↦ nSoliton η c x 0) (nSoliton η c) := by
  obtain ⟨hdt, hcx, hpde⟩ :=
    isFullLineFocusingNLSSolution_iff.mp (nSoliton_isFullLineFocusingNLSSolution c hη_inj hη_pos)
  refine isHalfLineRobinNLSSolution_iff.mpr
    ⟨fun x _ t _ ↦ hdt t x, fun t _ ↦ (hcx t).contDiffOn,
      fun t _ ↦ ((hcx t).differentiable (by simp)).differentiableAt,
      fun x _ t _ ↦ hpde t x, fun t _ ↦ hbc t, fun _ _ ↦ rfl⟩

private lemma nSoliton_even_x {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j)
    (hc : ∀ j, c j = 1 ∨ c j = -1) (x t : ℝ) :
    nSoliton η c (-x) t = nSoliton η c x t := by
  let C : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j ↦ (c j : ℂ))
  have hc2 : ∀ j, (c j : ℂ) ^ 2 = 1 := fun j ↦ by rcases hc j with h | h <;> rw [h] <;> norm_num
  have hCC : C * C = 1 := by
    ext j k; simp only [C, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hjk <;> simp [hjk]; simpa [sq] using hc2 k
  have ha_neg : sola η c (-x) t = C *ᵥ solb η x t := by
    ext j; simp [C, Matrix.mulVec_diagonal, sola_apply, solb_apply, mul_neg]
  have hb_neg : solb η (-x) t = C *ᵥ sola η c x t := by
    ext j; simp only [C, Matrix.mulVec_diagonal, solb_apply, sola_apply, mul_neg]
    rw [← mul_assoc, show (c j : ℂ) * (c j : ℂ) = 1 from by simpa [sq] using hc2 j, one_mul]
    congr 1; push_cast; ring
  have haStar_neg : solaStar η c (-x) t = C *ᵥ solbStar η x t := by
    ext j; have := congrArg star (congrFun ha_neg j)
    simpa [C, Matrix.mulVec_diagonal, solaStar_apply, solbStar_apply, star_mul'] using this
  have hbStar_neg : solbStar η (-x) t = C *ᵥ solaStar η c x t := by
    ext j; have := congrArg star (congrFun hb_neg j)
    simpa [C, Matrix.mulVec_diagonal, solaStar_apply, solbStar_apply, star_mul'] using this
  have hA_neg : solA η c (-x) t = C * (solA η c x t)ᵀ * C := by
    ext j k
    rw [solA_apply c hη_pos (-x) t j k, haStar_neg, ha_neg, hb_neg, hbStar_neg]
    simp only [C, Matrix.mulVec_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.transpose_apply, solA_apply c hη_pos x t k j, add_comm (η k)]
    ring
  have huA := solA_isUnit c hη_inj hη_pos x t
  have hB_neg : solB η c (-x) t = C * (solB η c x t)ᵀ * C := by
    rw [solB_def]
    refine Matrix.inv_eq_right_inv ?_
    calc solA η c (-x) t * (C * (solB η c x t)ᵀ * C)
        = C * ((solA η c x t)ᵀ * (C * C) * (solB η c x t)ᵀ) * C := by
          rw [hA_neg]; simp only [Matrix.mul_assoc]
      _ = C * ((solB η c x t * solA η c x t)ᵀ) * C := by
          rw [hCC, Matrix.mul_one, Matrix.transpose_mul]
      _ = C * C := by
          have hBA : solB η c x t * solA η c x t = 1 := by
            rw [solB_def]
            exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huA)
          rw [hBA, Matrix.transpose_one, Matrix.mul_one]
      _ = 1 := hCC
  have hf_neg : solf η c (-x) t = solf η c x t := by
    rw [solf_def, ha_neg, hb_neg, hB_neg]
    calc (C *ᵥ solb η x t) ⬝ᵥ ((C * (solB η c x t)ᵀ * C) *ᵥ (C *ᵥ sola η c x t))
        = (C *ᵥ solb η x t) ⬝ᵥ (C *ᵥ ((solB η c x t)ᵀ *ᵥ sola η c x t)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
            hCC, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      _ = solb η x t ⬝ᵥ ((solB η c x t)ᵀ *ᵥ sola η c x t) := by
          simp only [C, dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcj : (c j : ℂ) * (c j : ℂ) = 1 := by simpa [sq] using hc2 j
          calc (c j : ℂ) * solb η x t j * ((c j : ℂ) * ((solB η c x t)ᵀ *ᵥ sola η c x t) j)
              = ((c j : ℂ) * (c j : ℂ)) * (solb η x t j * ((solB η c x t)ᵀ *ᵥ sola η c x t) j) :=
                by ring
            _ = _ := by rw [hcj, one_mul]
      _ = sola η c x t ⬝ᵥ (solB η c x t *ᵥ solb η x t) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = solf η c x t := (solf_def η c x t).symm
  rw [nSoliton_eq_neg_two_mul_solf c hη_inj hη_pos (-x) t,
    nSoliton_eq_neg_two_mul_solf c hη_inj hη_pos x t, hf_neg]

/-- Homogeneous Neumann boundary condition $\partial_x U(0, t) = 0$ for `c_j ∈ {±1}`. -/
theorem nSoliton_neumann_bc {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j)
    (hc : ∀ j, c j = 1 ∨ c j = -1) (t : ℝ) :
    deriv (fun x ↦ nSoliton η c x t) 0 = 0 := by
  have hd : HasDerivAt (fun x ↦ nSoliton η c x t) (deriv (fun x ↦ nSoliton η c x t) 0) 0 :=
    (((nSoliton_contDiff c hη_inj hη_pos).comp
      (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable (by simp) 0).hasDerivAt
  have hd_neg : HasDerivAt (fun x ↦ nSoliton η c (-x) t)
      (-deriv (fun x ↦ nSoliton η c x t) 0) 0 := by
    have hcomp := hd.scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
    simpa [Function.comp_def] using hcomp
  have heq : (fun x ↦ nSoliton η c (-x) t) = fun x ↦ nSoliton η c x t :=
    funext fun x ↦ nSoliton_even_x c hη_inj hη_pos hc x t
  rw [heq] at hd_neg
  have hneg := hd_neg.unique hd
  have h2 : (2 : ℂ) * deriv (fun x ↦ nSoliton η c x t) 0 = 0 := by linear_combination -hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The $N$-breather with `c_j ∈ {±1}` solves the half-line focusing NLS with homogeneous
Neumann boundary condition ($q = 0$, $h = 0$). -/
theorem nSoliton_isHalfLineRobinNLSSolution_neumann {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j)
    (hc : ∀ j, c j = 1 ∨ c j = -1) :
    IsHalfLineRobinNLSSolution 0 0 (fun x ↦ nSoliton η c x 0) (nSoliton η c) :=
  nSoliton_isHalfLineRobin_of_bc c hη_inj hη_pos 0 fun t ↦ by
    rw [nSoliton_neumann_bc c hη_inj hη_pos hc t, Complex.ofReal_zero, zero_mul, add_zero]

/-! #### Darboux induction for the half-line Robin boundary condition -/

/-- Two-component Darboux row vector $[u_j, 1]$ at $x = 0$. -/
def darbouxW {N : ℕ} (u : Fin N → ℂ) (j : Fin N) : Fin 2 → ℂ := ![u j, 1]

/-- Reduced Hermitian Gram matrix $(\overline{u_j} u_k + 1)/(\eta_j + \eta_k)$ at $x = 0$. -/
def darbouxM {N : ℕ} (η : Fin N → ℝ) (u : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ (star (u j) * u k + 1) / ((η j + η k : ℝ) : ℂ)

lemma darbouxW_def {N : ℕ} (u : Fin N → ℂ) (j : Fin N) : darbouxW u j = ![u j, 1] := by rfl
lemma darbouxM_apply {N : ℕ} (η : Fin N → ℝ) (u : Fin N → ℂ) (j k : Fin N) :
    darbouxM η u j k = (star (u j) * u k + 1) / ((η j + η k : ℝ) : ℂ) := by rfl

private lemma darbouxM_posDef {N : ℕ} {η : Fin N → ℝ} (hη_inj : Function.Injective η)
    (hη_pos : ∀ j, 0 < η j) (u : Fin N → ℂ) : (darbouxM η u).PosDef := by
  have hK := complexCauchy_posDef hη_inj hη_pos
  have heq : darbouxM η u =
      (Matrix.cauchy η η).map Complex.ofRealHom +
        (Matrix.diagonal u)ᴴ * ((Matrix.cauchy η η).map Complex.ofRealHom) *
          Matrix.diagonal u := by
    ext j k
    have hne : ((η j + η k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (add_pos (hη_pos j) (hη_pos k)).ne'
    simp only [darbouxM, Matrix.of_apply, Matrix.add_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Matrix.cauchy_apply, Complex.ofReal_inv,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      apply_ite star, star_zero, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hne]; ring
  rw [heq]
  exact hK.add_posSemidef (hK.posSemidef.conjTranspose_mul_mul_same _)

lemma darbouxM_isUnit {N : ℕ} {η : Fin N → ℝ} (hη_inj : Function.Injective η)
    (hη_pos : ∀ j, 0 < η j) (u : Fin N → ℂ) : IsUnit (darbouxM η u) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (darbouxM_posDef hη_inj hη_pos u).det_pos.ne')

/-- Inverse of the reduced Hermitian Gram matrix `darbouxM η u`. -/
def darbouxB {N : ℕ} (η : Fin N → ℝ) (u : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (darbouxM η u)⁻¹

lemma darbouxB_def {N : ℕ} (η : Fin N → ℝ) (u : Fin N → ℂ) :
    darbouxB η u = (darbouxM η u)⁻¹ := by rfl

lemma darbouxB_isHermitian {N : ℕ} {η : Fin N → ℝ} (hη_inj : Function.Injective η)
    (hη_pos : ∀ j, 0 < η j) (u : Fin N → ℂ) : (darbouxB η u).IsHermitian := by
  rw [darbouxB, Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv,
    (darbouxM_posDef hη_inj hη_pos u).isHermitian.eq]

/-- $2 \times 2$ Darboux dressing matrix $\Phi(\mu)$ evaluated at real spectral parameter $\mu$. -/
def darbouxPhi {N : ℕ} (η : Fin N → ℝ) (u : Fin N → ℂ) (μ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  1 - Matrix.of fun a b ↦ ∑ j : Fin N, ∑ k : Fin N,
    darbouxW u j a * darbouxB η u j k * star (darbouxW u k b) / ((μ + η k : ℝ) : ℂ)

lemma darbouxPhi_apply {N : ℕ} (η : Fin N → ℝ) (u : Fin N → ℂ) (μ : ℝ) (a b : Fin 2) :
    darbouxPhi η u μ a b = (if a = b then 1 else 0) - ∑ j : Fin N, ∑ k : Fin N,
      darbouxW u j a * darbouxB η u j k * star (darbouxW u k b) / ((μ + η k : ℝ) : ℂ) := by
  simp [darbouxPhi, Matrix.one_apply]

/-- Diagonal $2 \times 2$ Robin symmetry matrix $\mathrm{diag}(2\mu - s, -(2\mu + s))$. -/
def robinH (μ s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((2 * μ - s : ℝ) : ℂ), ((-(2 * μ + s) : ℝ) : ℂ)]

lemma robinH_def (μ s : ℝ) :
    robinH μ s = Matrix.diagonal ![((2 * μ - s : ℝ) : ℂ), ((-(2 * μ + s) : ℝ) : ℂ)] := by rfl

private def darbouxChi (y : Fin 2 → ℂ) (η₀ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 - (((2 * η₀ : ℝ) : ℂ) / (((μ + η₀ : ℝ) : ℂ) * (star y ⬝ᵥ y))) • Matrix.vecMulVec y (star y)

private lemma darbouxChi_symm {y : Fin 2 → ℂ} {η₀ q : ℝ} (hy_ne : star y ⬝ᵥ y ≠ 0)
    (hy_H : star y ⬝ᵥ (robinH η₀ q *ᵥ y) = 0) (μ : ℝ) (hμ : 0 < μ) (hη₀ : 0 < η₀) :
    (darbouxChi y η₀ μ)ᴴ * robinH μ (-q) * darbouxChi y η₀ μ =
      ((((μ - η₀) / (μ + η₀) : ℝ) : ℂ)) • robinH μ q := by
  have hy_re : ((q : ℂ) * (star (y 0) * y 0 + star (y 1) * y 1)) =
      2 * (η₀ : ℂ) * (star (y 0) * y 0 - star (y 1) * y 1) := by
    have := hy_H
    simp only [dotProduct, Fin.sum_univ_two, robinH, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply] at this
    push_cast at this ⊢; linear_combination -this
  have hsum_ne : star (y 0) * y 0 + star (y 1) * y 1 ≠ 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hy_ne
  have hstar_sum : star (star (y 0) * y 0 + star (y 1) * y 1) =
      star (y 0) * y 0 + star (y 1) * y 1 := by
    simp [star_add, star_mul', mul_comm]
  have hs_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ by simp
  have hden : ((μ + η₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (add_pos hμ hη₀).ne'
  have hChiH : (darbouxChi y η₀ μ)ᴴ = darbouxChi y η₀ μ := by
    simp only [darbouxChi, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec, star_star, star_div₀, star_mul',
      hs_real]
    congr 2; congr 1
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
    rw [hstar_sum]
  rw [hChiH]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [darbouxChi, robinH, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Pi.star_apply, dotProduct, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
    push_cast <;> field_simp [hden, hsum_ne]
  · linear_combination 2 * (μ : ℂ) * ((μ : ℂ) * (star (y 0) * y 0 + star (y 1) * y 1) -
      (η₀ : ℂ) * (star (y 0) * y 0 - star (y 1) * y 1)) * hy_re
  · linear_combination -4 * (η₀ : ℂ) * (μ : ℂ) * y 0 * star (y 1) * hy_re
  · linear_combination -4 * (η₀ : ℂ) * (μ : ℂ) * y 1 * star (y 0) * hy_re
  · linear_combination 2 * (μ : ℂ) * ((μ : ℂ) * (star (y 0) * y 0 + star (y 1) * y 1) +
      (η₀ : ℂ) * (star (y 0) * y 0 - star (y 1) * y 1)) * hy_re

private lemma darbouxPhi_succ {N : ℕ} {η : Fin (N + 1) → ℝ} (u : Fin (N + 1) → ℂ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (μ : ℝ) (hμ : 0 < μ) :
    let η' : Fin N → ℝ := η ∘ Fin.castSucc
    let u' : Fin N → ℂ := u ∘ Fin.castSucc
    let ηN : ℝ := η (Fin.last N)
    let y : Fin 2 → ℂ := darbouxPhi η' u' ηN *ᵥ darbouxW u (Fin.last N)
    star y ⬝ᵥ y ≠ 0 ∧
      darbouxPhi η u μ = darbouxChi y ηN μ * darbouxPhi η' u' μ := by
  intro η' u' ηN y
  have hη'_inj : Function.Injective η' := hη_inj.comp (Fin.castSucc_injective N)
  have hη'_pos : ∀ j, 0 < η' j := fun j ↦ hη_pos (Fin.castSucc j)
  have hηN_pos : 0 < ηN := hη_pos (Fin.last N)
  set M := darbouxM η u
  set M' := darbouxM η' u'
  set B' := darbouxB η' u'
  have huM' := darbouxM_isUnit hη'_inj hη'_pos u'
  have hM'B' : M' * B' = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huM')
  have hB'H := darbouxB_isHermitian hη'_inj hη'_pos u'
  let v : Fin N → ℂ := fun j ↦ (star (u' j) * u (Fin.last N) + 1) / ((η' j + ηN : ℝ) : ℂ)
  let d : ℂ := (star (u (Fin.last N)) * u (Fin.last N) + 1) / ((2 * ηN : ℝ) : ℂ)
  let z : Fin N → ℂ := B' *ᵥ v
  let s : ℂ := d - star v ⬝ᵥ z
  have hMz : M' *ᵥ z = v := by dsimp only [z]; rw [Matrix.mulVec_mulVec, hM'B', Matrix.one_mulVec]
  have hstar_z : ∀ k, star (z k) = ∑ m : Fin N, star (v m) * B' m k := fun k ↦ by
    simp only [z, Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmk : star (B' k m) = B' m k := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ X m k) hB'H.eq
    rw [hmk, mul_comm]
  have hsr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ by simp
  have hs1 : star (1 : ℂ) = 1 := by simp
  have hrow_eq : ∀ k : Fin N, darbouxM η u (Fin.last N) (Fin.castSucc k) = star (v k) := fun k ↦ by
    simp only [darbouxM, Matrix.of_apply, v, η', u', ηN, Function.comp_apply,
      star_div₀, star_add, star_mul', star_star, hs1]
    rw [show star (((η (Fin.castSucc k) + η (Fin.last N) : ℝ) : ℂ)) =
        ((η (Fin.castSucc k) + η (Fin.last N) : ℝ) : ℂ) from hsr _,
      mul_comm (star (u (Fin.last N))) (u (Fin.castSucc k)), add_comm (η (Fin.last N))]
  have hs_ne : s ≠ 0 := by
    let w0 : Fin (N + 1) → ℂ := Fin.snoc (-z) 1
    have hw0_ne : w0 ≠ 0 := fun h ↦ by
      have := congrFun h (Fin.last N)
      simp [w0] at this
    have hMw0 : M *ᵥ w0 = Fin.snoc 0 s := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Fin.sum_univ_castSucc, Fin.snoc_last,
          s, sub_eq_add_neg]
        have hlast : M (Fin.last N) (Fin.last N) = d := by
          simp [M, darbouxM, d, ηN, two_mul]
        change (∑ x : Fin N, darbouxM η u (Fin.last N) (Fin.castSucc x) * w0 (Fin.castSucc x)) +
            M (Fin.last N) (Fin.last N) * w0 (Fin.last N) = _
        simp_rw [hrow_eq, hlast]
        simp only [w0, Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, mul_neg, mul_one,
          Finset.sum_neg_distrib]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Pi.zero_apply]
        have hblk : ∀ k : Fin N, M (Fin.castSucc j) (Fin.castSucc k) = M' j k := fun k ↦ rfl
        have hcol : M (Fin.castSucc j) (Fin.last N) = v j := rfl
        simp_rw [hblk, hcol, w0, Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, mul_one]
        have hMz_j := congrFun hMz j
        simp only [Matrix.mulVec, dotProduct] at hMz_j
        have hsum_neg : ∑ k : Fin N, M' j k * (-z k) = -∑ k : Fin N, M' j k * z k := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum_neg, hMz_j, neg_add_cancel]
    have hdot : star w0 ⬝ᵥ (M *ᵥ w0) = s := by
      rw [hMw0, dotProduct, Fin.sum_univ_castSucc]
      simp [w0]
    have hpos := (Complex.lt_def.mp ((darbouxM_posDef hη_inj hη_pos u).dotProduct_mulVec_pos
      hw0_ne)).1
    rw [hdot] at hpos
    exact fun hs0 ↦ by rw [hs0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  let X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases s⁻¹ (fun k ↦ -s⁻¹ * star (z k)) j)
      (fun a ↦ Fin.lastCases (-s⁻¹ * z a) (fun k ↦ B' a k + s⁻¹ * z a * star (z k)) j) i
  have hB_eq : darbouxB η u = X := by
    rw [darbouxB]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply]
    refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp only [X, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, ↓reduceIte]
      have h2 : darbouxM η u (Fin.last N) (Fin.last N) = d := by
        simp [darbouxM, d, ηN, two_mul]
      simp_rw [hrow_eq, h2]
      have hsum_v : ∑ k : Fin N, star (v k) * (-s⁻¹ * z k) = -(s⁻¹ * (star v ⬝ᵥ z)) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      calc (∑ k : Fin N, star (v k) * (-s⁻¹ * z k)) + d * s⁻¹
          = s⁻¹ * (d - star v ⬝ᵥ z) := by rw [hsum_v]; ring
        _ = 1 := inv_mul_cancel₀ hs_ne
    · simp only [X, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        (Fin.castSucc_ne_last b).symm, ↓reduceIte]
      have h2 : darbouxM η u (Fin.last N) (Fin.last N) = d := by
        simp [darbouxM, d, ηN, two_mul]
      simp_rw [hrow_eq, h2, mul_add, Finset.sum_add_distrib]
      rw [← hstar_z b]
      have hz_sum : ∑ k : Fin N, star (v k) * (s⁻¹ * z k * star (z b)) =
          (star v ⬝ᵥ z) * (s⁻¹ * star (z b)) := by
        simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hz_sum]
      calc star (z b) + (star v ⬝ᵥ z) * (s⁻¹ * star (z b)) + d * (-s⁻¹ * star (z b))
          = star (z b) * (1 - s⁻¹ * (d - star v ⬝ᵥ z)) := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hs_ne, sub_self, mul_zero]
    · simp only [X, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.castSucc_ne_last, ↓reduceIte]
      have h1 : ∀ k : Fin N, darbouxM η u (Fin.castSucc a) (Fin.castSucc k) = M' a k := fun k ↦ rfl
      have h2 : darbouxM η u (Fin.castSucc a) (Fin.last N) = v a := rfl
      simp_rw [h1, h2]
      have hMz_a := congrFun hMz a
      simp only [Matrix.mulVec, dotProduct] at hMz_a
      have hsum_m : ∑ k : Fin N, M' a k * (-s⁻¹ * z k) = -(s⁻¹ * ∑ k : Fin N, M' a k * z k) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      calc (∑ k : Fin N, M' a k * (-s⁻¹ * z k)) + v a * s⁻¹
          = s⁻¹ * (v a - ∑ k : Fin N, M' a k * z k) := by rw [hsum_m]; ring
        _ = 0 := by rw [hMz_a, sub_self, mul_zero]
    · simp only [X, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.castSucc_inj]
      have h1 : ∀ k : Fin N, darbouxM η u (Fin.castSucc a) (Fin.castSucc k) = M' a k := fun k ↦ rfl
      have h2 : darbouxM η u (Fin.castSucc a) (Fin.last N) = v a := rfl
      simp_rw [h1, h2, mul_add, Finset.sum_add_distrib]
      have hMB := congrFun (congrFun hM'B' a) b
      simp only [Matrix.mul_apply, Matrix.one_apply] at hMB
      have hMz_a := congrFun hMz a
      simp only [Matrix.mulVec, dotProduct] at hMz_a
      have hsum : ∑ k : Fin N, M' a k * (s⁻¹ * z k * star (z b)) =
          (∑ k : Fin N, M' a k * z k) * (s⁻¹ * star (z b)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hMB, hsum, hMz_a]
      ring
  have hw_cast : ∀ j : Fin N, ∀ a : Fin 2, darbouxW u (Fin.castSucc j) a = darbouxW u' j a :=
    fun j a ↦ by fin_cases a <;> rfl
  have hy_eq : ∀ a : Fin 2, y a = darbouxW u (Fin.last N) a - ∑ j : Fin N, darbouxW u' j a * z j :=
    fun a ↦ by
      simp only [y, Matrix.mulVec, dotProduct, darbouxPhi, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Finset.sum_sub_distrib, sub_mul]
      have hsum1 : ∑ b : Fin 2, (if a = b then (1 : ℂ) else 0) * darbouxW u (Fin.last N) b =
          darbouxW u (Fin.last N) a := by simp
      have hsum2 : ∑ b : Fin 2,
          (∑ j : Fin N, ∑ k : Fin N,
            darbouxW u' j a * B' j k * star (darbouxW u' k b) / ((ηN + η' k : ℝ) : ℂ)) *
            darbouxW u (Fin.last N) b =
          ∑ j : Fin N, darbouxW u' j a * z j := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [z, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hdot_w : ∑ b : Fin 2, star (darbouxW u' k b) * darbouxW u (Fin.last N) b =
            ((η' k + ηN : ℝ) : ℂ) * v k := by
          have hne : ((η' k + ηN : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (add_pos (hη'_pos k) hηN_pos).ne'
          simp only [Fin.sum_univ_two, darbouxW, Matrix.cons_val_zero,
            Matrix.cons_val_one, star_one, one_mul, v]
          rw [mul_div_cancel₀ _ hne]
        calc ∑ b : Fin 2,
              darbouxW u' j a * B' j k * star (darbouxW u' k b) / ((ηN + η' k : ℝ) : ℂ) *
                darbouxW u (Fin.last N) b
            = (darbouxW u' j a * B' j k / ((ηN + η' k : ℝ) : ℂ)) *
                ∑ b : Fin 2, star (darbouxW u' k b) * darbouxW u (Fin.last N) b := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = darbouxW u' j a * (B' j k * v k) := by
              rw [hdot_w, add_comm ηN (η' k)]
              have hne : ((η' k + ηN : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (add_pos (hη'_pos k) hηN_pos).ne'
              field_simp [hne]
      rw [hsum1, hsum2]
  have hyy_eq : star y ⬝ᵥ y = ((2 * ηN : ℝ) : ℂ) * s := by
    have hwN : ∑ a : Fin 2, star (darbouxW u (Fin.last N) a) * darbouxW u (Fin.last N) a =
        ((2 * ηN : ℝ) : ℂ) * d := by
      have hne : ((2 * ηN : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      simp only [Fin.sum_univ_two, darbouxW, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_one, one_mul, d]
      rw [mul_div_cancel₀ _ hne]
    have hcross1 : ∑ a : Fin 2,
        star (darbouxW u (Fin.last N) a) * (∑ j : Fin N, darbouxW u' j a * z j) =
        ∑ j : Fin N, ((ηN + η' j : ℝ) : ℂ) * star (v j) * z j := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : ((η' j + ηN : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (add_pos (hη'_pos j) hηN_pos).ne'
      simp only [Fin.sum_univ_two, darbouxW, Matrix.cons_val_zero,
        Matrix.cons_val_one, hs1, one_mul, v, star_div₀, star_add,
        star_mul', star_star]
      rw [show star (((η' j + ηN : ℝ) : ℂ)) = ((η' j + ηN : ℝ) : ℂ) from hsr _]
      push_cast at hne ⊢; field_simp [hne]; ring
    have hcross2 : ∑ a : Fin 2,
        (∑ j : Fin N, star (darbouxW u' j a) * star (z j)) * darbouxW u (Fin.last N) a =
        ∑ j : Fin N, ((ηN + η' j : ℝ) : ℂ) * v j * star (z j) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : ((η' j + ηN : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (add_pos (hη'_pos j) hηN_pos).ne'
      simp only [Fin.sum_univ_two, darbouxW, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_one, one_mul, v]
      push_cast at hne ⊢; field_simp [hne]; ring
    have hquad : ∑ a : Fin 2,
        (∑ j : Fin N, star (darbouxW u' j a) * star (z j)) *
          (∑ k : Fin N, darbouxW u' k a * z k) =
        ∑ k : Fin N, (η' k : ℂ) * v k * star (z k) +
          ∑ j : Fin N, (η' j : ℂ) * star (v j) * z j := by
      have hsum_in : ∑ a : Fin 2,
          (∑ j : Fin N, star (darbouxW u' j a) * star (z j)) *
            (∑ k : Fin N, darbouxW u' k a * z k) =
          ∑ j : Fin N, ∑ k : Fin N, ((η' j + η' k : ℝ) : ℂ) * M' j k * star (z j) * z k := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hne : ((η' j + η' k : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (add_pos (hη'_pos j) (hη'_pos k)).ne'
        simp only [Fin.sum_univ_two, darbouxW, Matrix.cons_val_zero,
          Matrix.cons_val_one, star_one, one_mul, M', darbouxM, Matrix.of_apply]
        field_simp [hne]
      rw [hsum_in]
      have hsplit : ∑ j : Fin N, ∑ k : Fin N, ((η' j + η' k : ℝ) : ℂ) * M' j k * star (z j) * z k =
          (∑ j : Fin N, (η' j : ℂ) * star (z j) * ∑ k : Fin N, M' j k * z k) +
            (∑ k : Fin N, (η' k : ℂ) * z k * ∑ j : Fin N, star (z j) * M' j k) := by
        have hA : ∑ j : Fin N, ∑ k : Fin N, (η' j : ℂ) * M' j k * star (z j) * z k =
            ∑ j : Fin N, (η' j : ℂ) * star (z j) * ∑ k : Fin N, M' j k * z k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hB : ∑ j : Fin N, ∑ k : Fin N, (η' k : ℂ) * M' j k * star (z j) * z k =
            ∑ k : Fin N, (η' k : ℂ) * z k * ∑ j : Fin N, star (z j) * M' j k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        calc _ = (∑ j : Fin N, ∑ k : Fin N, (η' j : ℂ) * M' j k * star (z j) * z k) +
              (∑ j : Fin N, ∑ k : Fin N, (η' k : ℂ) * M' j k * star (z j) * z k) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
          _ = _ := by rw [hA, hB]
      have hMz' : ∀ j, ∑ k : Fin N, M' j k * z k = v j := fun j ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrFun hMz j
      have hM'H : M'.IsHermitian := (darbouxM_posDef hη'_inj hη'_pos u').isHermitian
      have hstarM : ∀ k, ∑ j : Fin N, star (z j) * M' j k = star (v k) := fun k ↦ by
        have := congrArg star (hMz' k)
        simp only [star_sum, star_mul'] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjk : star (M' k j) = M' j k := by
          simpa [Matrix.conjTranspose_apply] using
            congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ X j k) hM'H.eq
        rw [hjk, mul_comm]
      rw [hsplit]
      simp_rw [hMz', hstarM]
      refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdot_symm : ∑ j : Fin N, v j * star (z j) = ∑ j : Fin N, star (v j) * z j := by
      have him := dot_hermitian_im_eq_zero hB'H v
      have hconj : star (star v ⬝ᵥ z) = star v ⬝ᵥ z :=
        Complex.ext (by simp) (by simp only [Complex.star_def, Complex.conj_im]; linarith)
      have h1 : star (star v ⬝ᵥ z) = ∑ j : Fin N, v j * star (z j) := by
        simp [dotProduct, star_sum, star_mul']
      rw [← h1, hconj]; rfl
    calc star y ⬝ᵥ y
        = ∑ a : Fin 2, star (darbouxW u (Fin.last N) a - ∑ j : Fin N, darbouxW u' j a * z j) *
            (darbouxW u (Fin.last N) a - ∑ j : Fin N, darbouxW u' j a * z j) := by
            simp only [dotProduct, Pi.star_apply, hy_eq]
      _ = (∑ a : Fin 2, star (darbouxW u (Fin.last N) a) * darbouxW u (Fin.last N) a) -
            (∑ a : Fin 2, star (darbouxW u (Fin.last N) a) *
              ∑ j : Fin N, darbouxW u' j a * z j) -
            (∑ a : Fin 2, (∑ j : Fin N, star (darbouxW u' j a) * star (z j)) *
              darbouxW u (Fin.last N) a) +
            (∑ a : Fin 2, (∑ j : Fin N, star (darbouxW u' j a) * star (z j)) *
              (∑ k : Fin N, darbouxW u' k a * z k)) := by
            simp_rw [star_sub, star_sum, star_mul', sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
      _ = ((2 * ηN : ℝ) : ℂ) * d -
            ∑ j : Fin N, ((ηN + η' j : ℝ) : ℂ) * star (v j) * z j -
            ∑ j : Fin N, ((ηN + η' j : ℝ) : ℂ) * v j * star (z j) +
            (∑ k : Fin N, (η' k : ℂ) * v k * star (z k) +
              ∑ j : Fin N, (η' j : ℂ) * star (v j) * z j) := by
            rw [hwN, hcross1, hcross2, hquad]
      _ = ((2 * ηN : ℝ) : ℂ) * d -
            (ηN : ℂ) * (∑ j : Fin N, star (v j) * z j) -
            (ηN : ℂ) * (∑ j : Fin N, v j * star (z j)) := by
            simp only [Complex.ofReal_add, add_mul, mul_assoc, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            ring
      _ = ((2 * ηN : ℝ) : ℂ) * s := by
            rw [hdot_symm]
            change _ = ((2 * ηN : ℝ) : ℂ) * (d - ∑ j : Fin N, star (v j) * z j)
            push_cast; ring
  have hyy_ne : star y ⬝ᵥ y ≠ 0 := by
    rw [hyy_eq]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hs_ne
  refine ⟨hyy_ne, ?_⟩
  ext a b
  set qN : ℂ := star (darbouxW u (Fin.last N) b) / ((μ + ηN : ℝ) : ℂ)
  set q' : Fin N → ℂ := fun k ↦ star (darbouxW u' k b) / ((μ + η' k : ℝ) : ℂ)
  have hLHS : darbouxPhi η u μ a b =
      darbouxPhi η' u' μ a b - s⁻¹ * y a * (qN - ∑ k : Fin N, star (z k) * q' k) := by
    have h1 : ∀ j k : Fin N, darbouxW u (Fin.castSucc j) a *
        (B' j k + s⁻¹ * z j * star (z k)) *
          star (darbouxW u (Fin.castSucc k) b) / ((μ + η (Fin.castSucc k) : ℝ) : ℂ) =
        darbouxW u' j a * B' j k * star (darbouxW u' k b) / ((μ + η' k : ℝ) : ℂ) +
          s⁻¹ * (darbouxW u' j a * z j) * (star (z k) * q' k) := fun j k ↦ by
      rw [hw_cast j a, hw_cast k b]; simp only [q', η', Function.comp_apply]; ring
    have h2 : ∀ j : Fin N, darbouxW u (Fin.castSucc j) a * (-s⁻¹ * z j) *
        star (darbouxW u (Fin.last N) b) / ((μ + η (Fin.last N) : ℝ) : ℂ) =
        -(s⁻¹ * (darbouxW u' j a * z j) * qN) := fun j ↦ by
      rw [hw_cast j a]; simp only [qN, ηN]; ring
    have h3 : ∀ k : Fin N, darbouxW u (Fin.last N) a * (-s⁻¹ * star (z k)) *
        star (darbouxW u (Fin.castSucc k) b) / ((μ + η (Fin.castSucc k) : ℝ) : ℂ) =
        -(s⁻¹ * darbouxW u (Fin.last N) a * (star (z k) * q' k)) := fun k ↦ by
      rw [hw_cast k b]; simp only [q', η', Function.comp_apply]; ring
    have h4 : darbouxW u (Fin.last N) a * s⁻¹ *
        star (darbouxW u (Fin.last N) b) / ((μ + η (Fin.last N) : ℝ) : ℂ) =
        s⁻¹ * darbouxW u (Fin.last N) a * qN := by simp only [qN, ηN]; ring
    have hsum_j : ∑ j : Fin N,
        ((∑ k : Fin N, darbouxW u (Fin.castSucc j) a * (B' j k + s⁻¹ * z j * star (z k)) *
            star (darbouxW u (Fin.castSucc k) b) / ((μ + η (Fin.castSucc k) : ℝ) : ℂ)) +
          darbouxW u (Fin.castSucc j) a * (-s⁻¹ * z j) *
            star (darbouxW u (Fin.last N) b) / ((μ + η (Fin.last N) : ℝ) : ℂ)) =
        (∑ j : Fin N, ∑ k : Fin N,
          darbouxW u' j a * B' j k * star (darbouxW u' k b) / ((μ + η' k : ℝ) : ℂ)) +
          s⁻¹ * (∑ j : Fin N, darbouxW u' j a * z j) * (∑ k : Fin N, star (z k) * q' k) -
          s⁻¹ * (∑ j : Fin N, darbouxW u' j a * z j) * qN := by
      simp only [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, sub_eq_add_neg, Finset.sum_neg_distrib]
    have hsum_last : (∑ k : Fin N, darbouxW u (Fin.last N) a * (-s⁻¹ * star (z k)) *
            star (darbouxW u (Fin.castSucc k) b) / ((μ + η (Fin.castSucc k) : ℝ) : ℂ)) +
          darbouxW u (Fin.last N) a * s⁻¹ *
            star (darbouxW u (Fin.last N) b) / ((μ + η (Fin.last N) : ℝ) : ℂ) =
        -(s⁻¹ * darbouxW u (Fin.last N) a * ∑ k : Fin N, star (z k) * q' k) +
          s⁻¹ * darbouxW u (Fin.last N) a * qN := by
      simp only [h3, h4, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hsub_sum : (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          darbouxW u j a * darbouxB η u j k * star (darbouxW u k b) / ((μ + η k : ℝ) : ℂ)) =
        (∑ j : Fin N, ∑ k : Fin N,
          darbouxW u' j a * B' j k * star (darbouxW u' k b) / ((μ + η' k : ℝ) : ℂ)) +
          s⁻¹ * y a * (qN - ∑ k : Fin N, star (z k) * q' k) := by
      simp only [Fin.sum_univ_castSucc, hB_eq, X, Matrix.of_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [hsum_j, hsum_last, hy_eq a]; ring
    simp only [darbouxPhi, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    change (if a = b then (1 : ℂ) else 0) - _ = (if a = b then (1 : ℂ) else 0) - _ - _
    rw [hsub_sum]; ring
  have hdot_yPhi : ∑ c : Fin 2, star (y c) * darbouxPhi η' u' μ c b =
      ((μ + ηN : ℝ) : ℂ) * (qN - ∑ k : Fin N, star (z k) * q' k) := by
    have h1 : ∑ c : Fin 2, star (darbouxW u (Fin.last N) c) * darbouxPhi η' u' μ c b =
        star (darbouxW u (Fin.last N) b) -
          ∑ j : Fin N, ∑ k : Fin N, ((ηN + η' j : ℝ) : ℂ) * star (v j) * B' j k * q' k := by
      simp only [darbouxPhi, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, mul_sub,
        Finset.sum_sub_distrib]
      have hd1 : ∑ c : Fin 2, star (darbouxW u (Fin.last N) c) * (if c = b then (1 : ℂ) else 0) =
          star (darbouxW u (Fin.last N) b) := by simp
      have hd2 : ∑ c : Fin 2, star (darbouxW u (Fin.last N) c) *
            ∑ j : Fin N, ∑ k : Fin N,
              darbouxW u' j c * darbouxB η' u' j k * star (darbouxW u' k b) / ((μ + η' k : ℝ) : ℂ) =
          ∑ j : Fin N, ∑ k : Fin N, ((ηN + η' j : ℝ) : ℂ) * star (v j) * B' j k * q' k := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hne : ((η' j + ηN : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (add_pos (hη'_pos j) hηN_pos).ne'
        simp only [Fin.sum_univ_two, darbouxW, Matrix.cons_val_zero,
          Matrix.cons_val_one, hs1, one_mul, v, B', q', star_div₀, star_add,
          star_mul', star_star]
        rw [show star (((η' j + ηN : ℝ) : ℂ)) = ((η' j + ηN : ℝ) : ℂ) from hsr _]
        push_cast at hne ⊢; field_simp [hne]; ring
      rw [hd1, hd2]
    have h2 : ∑ c : Fin 2, (∑ m : Fin N, star (darbouxW u' m c) * star (z m)) *
          darbouxPhi η' u' μ c b =
        (∑ m : Fin N, star (z m) * star (darbouxW u' m b)) -
          ∑ m : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            ((η' m + η' j : ℝ) : ℂ) * M' m j * star (z m) * B' j k * q' k := by
      simp only [darbouxPhi, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, mul_sub,
        Finset.sum_sub_distrib]
      have hd1 : ∑ c : Fin 2, (∑ m : Fin N, star (darbouxW u' m c) * star (z m)) *
            (if c = b then (1 : ℂ) else 0) =
          ∑ m : Fin N, star (z m) * star (darbouxW u' m b) := by simp [mul_comm]
      have hd2 : ∑ c : Fin 2, (∑ m : Fin N, star (darbouxW u' m c) * star (z m)) *
            ∑ j : Fin N, ∑ k : Fin N,
              darbouxW u' j c * darbouxB η' u' j k * star (darbouxW u' k b) / ((μ + η' k : ℝ) : ℂ) =
          ∑ m : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            ((η' m + η' j : ℝ) : ℂ) * M' m j * star (z m) * B' j k * q' k := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hne : ((η' m + η' j : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (add_pos (hη'_pos m) (hη'_pos j)).ne'
        simp only [Fin.sum_univ_two, darbouxW, Matrix.cons_val_zero,
          Matrix.cons_val_one, star_one, one_mul, M', darbouxM, Matrix.of_apply,
          B', q']
        field_simp [hne]
      rw [hd1, hd2]
    have hM'B'_sum : ∑ m : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          ((η' m + η' j : ℝ) : ℂ) * M' m j * star (z m) * B' j k * q' k =
        (∑ m : Fin N, (η' m : ℂ) * star (z m) * q' m) +
          (∑ j : Fin N, ∑ k : Fin N, (η' j : ℂ) * star (v j) * B' j k * q' k) := by
      have hM'H : M'.IsHermitian := (darbouxM_posDef hη'_inj hη'_pos u').isHermitian
      have hMz' : ∀ j, ∑ m : Fin N, star (z m) * M' m j = star (v j) := fun j ↦ by
        have := congrArg star (congrFun hMz j)
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul'] at this
        rw [← this]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hmj : star (M' j m) = M' m j := by
          simpa [Matrix.conjTranspose_apply] using
            congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ X m j) hM'H.eq
        rw [hmj, mul_comm]
      have hB'M' : ∀ m k, ∑ j : Fin N, M' m j * B' j k = if m = k then 1 else 0 := fun m k ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hM'B' m) k
      have hsplit : ∑ m : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            ((η' m + η' j : ℝ) : ℂ) * M' m j * star (z m) * B' j k * q' k =
          (∑ m : Fin N, ∑ k : Fin N, (η' m : ℂ) * star (z m) * q' k *
              (∑ j : Fin N, M' m j * B' j k)) +
            (∑ j : Fin N, ∑ k : Fin N, (η' j : ℂ) * (∑ m : Fin N, star (z m) * M' m j) *
              B' j k * q' k) := by
        have hA : ∑ m : Fin N, ∑ j : Fin N, ∑ k : Fin N,
              (η' m : ℂ) * M' m j * star (z m) * B' j k * q' k =
            ∑ m : Fin N, ∑ k : Fin N, (η' m : ℂ) * star (z m) * q' k *
              (∑ j : Fin N, M' m j * B' j k) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hB : ∑ m : Fin N, ∑ j : Fin N, ∑ k : Fin N,
              (η' j : ℂ) * M' m j * star (z m) * B' j k * q' k =
            ∑ j : Fin N, ∑ k : Fin N, (η' j : ℂ) * (∑ m : Fin N, star (z m) * M' m j) *
              B' j k * q' k := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        calc _ = (∑ m : Fin N, ∑ j : Fin N, ∑ k : Fin N,
                (η' m : ℂ) * M' m j * star (z m) * B' j k * q' k) +
              (∑ m : Fin N, ∑ j : Fin N, ∑ k : Fin N,
                (η' j : ℂ) * M' m j * star (z m) * B' j k * q' k) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by
                push_cast; ring
          _ = _ := by rw [hA, hB]
      rw [hsplit]
      simp_rw [hB'M', hMz', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
      simp
    have h1' : ∑ j : Fin N, ∑ k : Fin N, ((ηN + η' j : ℝ) : ℂ) * star (v j) * B' j k * q' k =
        (ηN : ℂ) * (∑ k : Fin N, star (z k) * q' k) +
          (∑ j : Fin N, ∑ k : Fin N, (η' j : ℂ) * star (v j) * B' j k * q' k) := by
      have ha : ∑ j : Fin N, ∑ k : Fin N, (ηN : ℂ) * star (v j) * B' j k * q' k =
          (ηN : ℂ) * ∑ k : Fin N, star (z k) * q' k := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hstar_z k]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      calc _ = (∑ j : Fin N, ∑ k : Fin N, (ηN : ℂ) * star (v j) * B' j k * q' k) +
            (∑ j : Fin N, ∑ k : Fin N, (η' j : ℂ) * star (v j) * B' j k * q' k) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by
              push_cast; ring
        _ = _ := by rw [ha]
    have hqN_def : star (darbouxW u (Fin.last N) b) = ((μ + ηN : ℝ) : ℂ) * qN := by
      have hne : ((μ + ηN : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (add_pos hμ hηN_pos).ne'
      simp only [qN]; rw [mul_div_cancel₀ _ hne]
    have hq'_def : ∀ k : Fin N, star (darbouxW u' k b) = ((μ + η' k : ℝ) : ℂ) * q' k := fun k ↦ by
      have hne : ((μ + η' k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (add_pos hμ (hη'_pos k)).ne'
      simp only [q']; rw [mul_div_cancel₀ _ hne]
    calc ∑ c : Fin 2, star (y c) * darbouxPhi η' u' μ c b
        = (∑ c : Fin 2, star (darbouxW u (Fin.last N) c) * darbouxPhi η' u' μ c b) -
            (∑ c : Fin 2, (∑ m : Fin N, star (darbouxW u' m c) * star (z m)) *
              darbouxPhi η' u' μ c b) := by
            simp_rw [hy_eq, star_sub, star_sum, star_mul', sub_mul, Finset.sum_sub_distrib]
      _ = (star (darbouxW u (Fin.last N) b) -
            ((ηN : ℂ) * (∑ k : Fin N, star (z k) * q' k) +
              ∑ j : Fin N, ∑ k : Fin N, (η' j : ℂ) * star (v j) * B' j k * q' k)) -
            ((∑ m : Fin N, star (z m) * star (darbouxW u' m b)) -
              ((∑ m : Fin N, (η' m : ℂ) * star (z m) * q' m) +
                ∑ j : Fin N, ∑ k : Fin N, (η' j : ℂ) * star (v j) * B' j k * q' k)) := by
            rw [h1, h1', h2, hM'B'_sum]
      _ = ((μ + ηN : ℝ) : ℂ) * qN - (ηN : ℂ) * (∑ k : Fin N, star (z k) * q' k) -
            ((∑ m : Fin N, star (z m) * (((μ + η' m : ℝ) : ℂ) * q' m)) -
              ∑ m : Fin N, (η' m : ℂ) * star (z m) * q' m) := by
            rw [hqN_def]; simp_rw [hq'_def]; ring
      _ = ((μ + ηN : ℝ) : ℂ) * (qN - ∑ k : Fin N, star (z k) * q' k) := by
            have hdiff : (∑ m : Fin N, star (z m) * (((μ + η' m : ℝ) : ℂ) * q' m)) -
                ∑ m : Fin N, (η' m : ℂ) * star (z m) * q' m =
                (μ : ℂ) * ∑ m : Fin N, star (z m) * q' m := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
            rw [hdiff]; push_cast; ring
  rw [hLHS]
  simp only [darbouxChi, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib]
  have hsum_y : ∑ x : Fin 2,
      ((2 * ηN : ℝ) : ℂ) / (((μ + ηN : ℝ) : ℂ) * (star y ⬝ᵥ y)) * (y a * star y x) *
        darbouxPhi η' u' μ x b =
      (((2 * ηN : ℝ) : ℂ) / (((μ + ηN : ℝ) : ℂ) * (star y ⬝ᵥ y))) *
        (y a * ∑ c : Fin 2, star (y c) * darbouxPhi η' u' μ c b) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by simp only [Pi.star_apply]; ring
  rw [hsum_y, hdot_yPhi, hyy_eq]
  have h2η : ((2 * ηN : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hμN : ((μ + ηN : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (add_pos hμ hηN_pos).ne'
  have hfac : ((2 * ηN : ℝ) : ℂ) / (((μ + ηN : ℝ) : ℂ) * (((2 * ηN : ℝ) : ℂ) * s)) *
      (y a * (((μ + ηN : ℝ) : ℂ) * (qN - ∑ k : Fin N, star (z k) * q' k))) =
      s⁻¹ * y a * (qN - ∑ k : Fin N, star (z k) * q' k) := by
    field_simp [h2η, hμN, hs_ne]
  rw [hfac]

lemma darbouxPhi_symm (N : ℕ) : ∀ (η : Fin N → ℝ) (u : Fin N → ℂ) (q : ℝ),
    Function.Injective η → (∀ j, 0 < η j) →
    (∀ j, ((2 * η j - (-1 : ℝ) ^ (N + 1) * q : ℝ) : ℂ) * (star (u j) * u j) =
      ((2 * η j + (-1 : ℝ) ^ (N + 1) * q : ℝ) : ℂ)) →
    ∀ μ : ℝ, 0 < μ →
      (darbouxPhi η u μ)ᴴ * robinH μ (-q) * darbouxPhi η u μ =
        ((∏ j : Fin N, ((μ - η j) / (μ + η j) : ℝ) : ℝ) : ℂ) •
          robinH μ ((-1 : ℝ) ^ (N + 1) * q) := by
  induction N with
  | zero =>
    intro η u q _ _ _ μ _
    have hPhi : darbouxPhi η u μ = 1 := by ext a b; simp [darbouxPhi]
    rw [hPhi]; simp [pow_one]
  | succ N ih =>
    intro η u q hη_inj hη_pos hu μ hμ
    let η' : Fin N → ℝ := η ∘ Fin.castSucc
    let u' : Fin N → ℂ := u ∘ Fin.castSucc
    let ηN : ℝ := η (Fin.last N)
    let y : Fin 2 → ℂ := darbouxPhi η' u' ηN *ᵥ darbouxW u (Fin.last N)
    have hη'_inj : Function.Injective η' := hη_inj.comp (Fin.castSucc_injective N)
    have hη'_pos : ∀ j, 0 < η' j := fun j ↦ hη_pos (Fin.castSucc j)
    have hηN_pos : 0 < ηN := hη_pos (Fin.last N)
    have hu' : ∀ j : Fin N,
        ((2 * η' j - (-1 : ℝ) ^ (N + 1) * (-q) : ℝ) : ℂ) * (star (u' j) * u' j) =
          ((2 * η' j + (-1 : ℝ) ^ (N + 1) * (-q) : ℝ) : ℂ) := fun j ↦ by
      have hj := hu (Fin.castSucc j)
      simpa [η', u', pow_succ, mul_assoc] using hj
    have ih_μ := ih η' u' (-q) hη'_inj hη'_pos hu' μ hμ
    have ih_ηN := ih η' u' (-q) hη'_inj hη'_pos hu' ηN hηN_pos
    rw [neg_neg] at ih_μ ih_ηN
    have hy_H : star y ⬝ᵥ (robinH ηN q *ᵥ y) = 0 := by
      have hdot : star y ⬝ᵥ (robinH ηN q *ᵥ y) =
          star (darbouxW u (Fin.last N)) ⬝ᵥ
            (((darbouxPhi η' u' ηN)ᴴ * robinH ηN q * darbouxPhi η' u' ηN) *ᵥ
              darbouxW u (Fin.last N)) := by
        simp only [y, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Pi.star_apply, star_add, star_mul']
        ring
      rw [hdot, ih_ηN, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hwN : star (darbouxW u (Fin.last N)) ⬝ᵥ
          (robinH ηN ((-1 : ℝ) ^ (N + 1) * (-q)) *ᵥ darbouxW u (Fin.last N)) = 0 := by
        have hlast := hu (Fin.last N)
        simp only [dotProduct, Fin.sum_univ_two, darbouxW, robinH, Matrix.mulVec_diagonal,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_one,
          one_mul, mul_one]
        have hexp : (-1 : ℝ) ^ (N + 1) * (-q) = (-1 : ℝ) ^ (N + 1 + 1) * q := by
          rw [pow_succ]; ring
        rw [hexp]; push_cast at hlast ⊢; linear_combination hlast
      rw [hwN, mul_zero]
    obtain ⟨hy_ne, hPhi_eq⟩ := darbouxPhi_succ u hη_inj hη_pos μ hμ
    have hChi := darbouxChi_symm hy_ne hy_H μ hμ hηN_pos
    calc (darbouxPhi η u μ)ᴴ * robinH μ (-q) * darbouxPhi η u μ
        = (darbouxPhi η' u' μ)ᴴ *
            ((darbouxChi y ηN μ)ᴴ * robinH μ (-q) * darbouxChi y ηN μ) *
            darbouxPhi η' u' μ := by
            rw [hPhi_eq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]; rfl
      _ = ((((μ - ηN) / (μ + ηN) : ℝ) : ℂ)) •
            ((darbouxPhi η' u' μ)ᴴ * robinH μ q * darbouxPhi η' u' μ) := by
            rw [hChi, Matrix.mul_smul, Matrix.smul_mul]
      _ = ((∏ j : Fin (N + 1), ((μ - η j) / (μ + η j) : ℝ) : ℝ) : ℂ) •
            robinH μ ((-1 : ℝ) ^ (N + 1 + 1) * q) := by
            rw [ih_μ, smul_smul, ← Complex.ofReal_mul, Fin.prod_univ_castSucc, mul_comm _ (_ / _)]
            have hexp : (-1 : ℝ) ^ (N + 1) * (-q) = (-1 : ℝ) ^ (N + 1 + 1) * q := by
              rw [pow_succ]; ring
            rw [hexp]; rfl

end Papers.arxiv_2611_11230
