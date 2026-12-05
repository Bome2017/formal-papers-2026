module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "Collapsing Fifty
   Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$",
   arXiv:2608.23792 (v1), https://arxiv.org/abs/2608.23792. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23792.BlockRecombination

/-!
# Branch-Cut Hyperbola Residual and Lower-Half-Plane Failure for the Block Identity

This module establishes the sharp domain boundaries of the seven-block complex dilogarithm
identity $A(u) + B(u) + J(u) + C(u) + H(u) + D(u) = K(u)$ under the principal complex branch
$\arg \in (-\pi, \pi]$ in Lean under standard Lean axioms:
* along the 1-dimensional branch-cut hyperbola $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$
  inside `blockDomain`, the sum $J(u) + C(u)$ differs from `recombLogJC u` by
  $-i\pi\log\bigl(\mathrm{Re}\,u + \frac{1}{2}\bigr)$, giving the exact residual formula
  `block_identity_residual_on_cut`;
* at $u = 1 + i\sqrt{2} \in \mathrm{blockDomain}$, this residual evaluates to
  $-i\pi\log(3/2) \neq 0$ (`block_identity_counterexample_on_cut`);
* in the lower half-plane $\mathrm{Im}\,u < 0$, the identity fails at $u = 2 - i$ because
  conjugation flips the relative sign between `radR` and `radIR` in the middle term of `blockB`
  (`exists_lower_half_plane_block_identity_ne`).

## Main declarations

* `Papers.arxiv_2608_23792.block_identity_residual_on_cut`
* `Papers.arxiv_2608_23792.block_identity_counterexample_on_cut`
* `Papers.arxiv_2608_23792.exists_lower_half_plane_block_identity_ne`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.23792`), Section
, Subsection :
* Proposition  (branch-cut hyperbola boundary analysis):
  `block_identity_residual_on_cut`, `block_identity_counterexample_on_cut`
* Remark  (failure for $\mathrm{Im}\,u < 0$):
  `exists_lower_half_plane_block_identity_ne`

## Formalization notes

In `arXiv:2608.23792v1`, Proposition  asserts that `\eqref{eq:blockid}`
holds for every $u \in \{z \in \mathbb{C} : \mathrm{Im}\,z > 0,\ \mathrm{Re}\,z \ge 0\}$ under
the standing principal branch $\arg \in (-\pi, \pi]$ and $\sqrt{z} = \exp(\frac{1}{2}\log z)$.
Along the branch-cut hyperbola $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$ inside that domain
(such as $u = 1 + i\sqrt{2}$), the two arguments $-4 / (-i\sqrt{3u^2 - 4} + u + 2)$ in $J$ and
$(i\sqrt{3u^2 - 4} - u + 2) / 4$ in $C$ both lie on the negative real axis $(-\infty, 0)$, where
the half-open branch $\arg \in (-\pi, \pi]$ assigns $+\pi$ to both rather than opposite boundary
values $\pm\pi$; the resulting residual is $-i\pi\log(\mathrm{Re}\,u + \frac{1}{2}) \neq 0$
(`block_identity_residual_on_cut`, `block_identity_counterexample_on_cut`).
-/

public section

namespace Papers.arxiv_2608_23792

open Complex TauCeti.Polylog
open scoped Real

/-! ### Exact Residual and Counterexample Along the Branch-Cut Hyperbola -/

/-- Explicit branch-cut residual on the hyperbola $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$
inside `blockDomain`:
$A(u) + B(u) + J(u) + C(u) + H(u) + D(u) - K(u) = -i\pi\log\bigl(\mathrm{Re}\,u +
\frac{1}{2}\bigr)$. -/
theorem block_identity_residual_on_cut {u : ℂ} (hu : u ∈ blockDomain)
    (hcut : 3 * u.re ^ 2 - u.im ^ 2 = 1) :
    blockA u + blockB u + blockJ u + blockC u + blockH u + blockD u - blockK u =
      -Complex.I * (Real.pi : ℂ) * Complex.log ((u.re + 1 / 2 : ℝ) : ℂ) := by
  obtain ⟨hu_im, hu_re⟩ := mem_blockDomain_iff.mp hu
  obtain ⟨h1, h2⟩ := radR_add_u_im_rel u
  have hr_pos := radR_re_pos hu_im.ne'
  have hr_eq : (radR u).re = 3 * u.re := by
    rw [hcut, sub_self, mul_zero] at h2
    have hpos1 : 0 < (radR u).re + 3 * u.re := by linarith [hu_re]
    have hpos2 : 0 < (radR u).re ^ 2 + u.im ^ 2 := by positivity
    have hmul : ((radR u).re - 3 * u.re) * ((radR u).re + 3 * u.re) *
        ((radR u).re ^ 2 + u.im ^ 2) = 0 := h2
    rcases mul_eq_zero.mp hmul with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · linarith
      · linarith
    · linarith
  have him0 : (radR u + u).im = 0 := by
    rw [hr_eq, sub_self, mul_zero] at h1
    rcases mul_eq_zero.mp h1 with hre_z | him_z
    · exact absurd hre_z (by linarith)
    · exact him_z
  obtain ⟨_, _, hre_half, hru_eq⟩ := radR_add_u_cut_props hu him0
  have hvp_im : 0 < ((-radR u + u + 2) / 4).im := by
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.neg_im]
    norm_num; linarith [hu_im, radR_im_nonpos hu]
  have hnvm_im : 0 < ((-radR u + u - 2) / 4).im := by
    simp only [Complex.div_ofNat_im, Complex.sub_im, Complex.add_im, Complex.neg_im]
    norm_num; linarith [hu_im, radR_im_nonpos hu]
  let wp := (radR u + u + 2) / 4
  let nwm := (radR u + u - 2) / 4
  let vp := (-radR u + u + 2) / 4
  let nvm := (-radR u + u - 2) / 4
  have hvp_ne : vp ≠ 0 := fun h ↦ hvp_im.ne' (by simp [vp, h])
  have hnvm_ne : nvm ≠ 0 := fun h ↦ hnvm_im.ne' (by simp [nvm, h])
  have hwp_val : wp = ((u.re + 1 / 2 : ℝ) : ℂ) := by
    dsimp [wp]; rw [hru_eq]; push_cast; ring
  have hnwm_val : nwm = ((u.re - 1 / 2 : ℝ) : ℂ) := by
    dsimp [nwm]; rw [hru_eq]; push_cast; ring
  have hj2 : Complex.log (-4 / (-radR u + u + 2)) =
      -Complex.log vp + (Real.pi : ℂ) * Complex.I := by
    rw [show (-4 : ℂ) / (-radR u + u + 2) = (-1) / vp by dsimp [vp]; field_simp [hvp_ne],
      log_neg_inv_of_im_pos hvp_im]
  have hj3 : Complex.log (-4 / (radR u - u + 2)) = -Complex.log nvm := by
    have hd1 : radR u - u + 2 ≠ 0 := fun h ↦
      hnvm_ne (by dsimp [nvm]; linear_combination -h / 4)
    have hd2 : -radR u + u - 2 ≠ 0 := fun h ↦
      hnvm_ne (by dsimp [nvm]; linear_combination h / 4)
    rw [show (-4 : ℂ) / (radR u - u + 2) = nvm⁻¹ by
        dsimp [nvm]; rw [inv_div, div_eq_div_iff hd1 hd2]; ring,
      Complex.log_inv nvm (Complex.slitPlane_arg_ne_pi (Or.inr hnvm_im.ne'))]
  have hj4 : Complex.log (-4 / (-radR u - u + 2)) = -Complex.log nwm := by
    have hpos : 0 < u.re - 1 / 2 := by linarith
    have heq' : (-4 : ℂ) / (-radR u - u + 2) = 1 / ((u.re - 1 / 2 : ℝ) : ℂ) := by
      rw [show -radR u - u + 2 = -(radR u + u) + 2 by ring, hru_eq]
      rw [div_eq_div_iff (by exact_mod_cast (by linarith : -(4 * u.re) + 2 ≠ 0))
        (by exact_mod_cast hpos.ne')]
      push_cast; ring
    rw [heq', ← Complex.ofReal_one, ← Complex.ofReal_div, one_div, hnwm_val,
      ← Complex.ofReal_log (inv_nonneg.mpr hpos.le), Real.log_inv,
      Complex.ofReal_neg, Complex.ofReal_log hpos.le]
  have hc2 : Complex.log ((radR u - u + 2) / 4) =
      Complex.log nvm - (Real.pi : ℂ) * Complex.I := by
    rw [show (radR u - u + 2) / 4 = -nvm by dsimp [nvm]; ring, log_neg_of_im_pos hnvm_im]
  have hj1 : Complex.log (-4 / (radR u + u + 2)) =
      -Complex.log wp + (Real.pi : ℂ) * Complex.I := by
    have hpos : 0 < u.re + 1 / 2 := by linarith
    have heq : (-4 : ℂ) / (radR u + u + 2) = (((u.re + 1 / 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) := by
      have heq1 : (-4 : ℂ) / (radR u + u + 2) = (-1 : ℂ) / ((u.re + 1 / 2 : ℝ) : ℂ) := by
        rw [hru_eq]
        rw [div_eq_div_iff (by exact_mod_cast (by linarith : 4 * u.re + 2 ≠ 0))
          (by exact_mod_cast hpos.ne')]
        push_cast; ring
      rw [heq1, show (-1 : ℂ) / ((u.re + 1 / 2 : ℝ) : ℂ) =
        (((u.re + 1 / 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring]
    rw [heq, Complex.log_ofReal_mul (inv_pos.mpr hpos) (by norm_num), Complex.log_neg_one,
      hwp_val, ← Complex.ofReal_log hpos.le, Real.log_inv, Complex.ofReal_neg]
  have hc1 : Complex.log ((-radR u - u + 2) / 4) =
      Complex.log nwm + (Real.pi : ℂ) * Complex.I := by
    have hpos : 0 < u.re - 1 / 2 := by linarith
    have heq : (-radR u - u + 2) / 4 = ((u.re - 1 / 2 : ℝ) : ℂ) * (-1 : ℂ) := by
      rw [show -radR u - u + 2 = -(radR u + u) + 2 by ring, hru_eq]; push_cast; ring
    rw [heq, Complex.log_ofReal_mul hpos (by norm_num), Complex.log_neg_one, hnwm_val,
      Complex.ofReal_log hpos.le]
  have hJC_cut : blockJ u + blockC u =
      recombLogJC u - Complex.I * (Real.pi : ℂ) * Complex.log ((u.re + 1 / 2 : ℝ) : ℂ) := by
    have hpi2 : (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 = -((Real.pi : ℂ) ^ 2) := by
      rw [Complex.I_sq]; ring
    rw [recombLogJC_def, blockJ_def, blockC_def, radIR_eq_neg_radR hu, neg_neg, hj1, hj2, hj3,
      hj4, hc1, hc2]
    dsimp only [wp, nwm, vp, nvm] at hwp_val ⊢
    rw [hwp_val]; linear_combination (1 / 2 : ℂ) * hpi2
  have hAB := blockA_add_blockB_eq_blockM hu
  have hHD := recombLogHD_eq_blockH_add_blockD hu
  have hRes := blockM_add_recombLogJC_add_recombLogHD_eq_blockK hu
  linear_combination hAB + hJC_cut - hHD + hRes

/-- Concrete counterexample on the branch-cut hyperbola inside `blockDomain`: at
$u = 1 + i\sqrt{2}$, $u \in \mathrm{blockDomain}$ and $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 =
1$, while $A(u) + B(u) + J(u) + C(u) + H(u) + D(u) \neq K(u)$. -/
theorem block_identity_counterexample_on_cut :
    let u : ℂ := 1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)
    u ∈ blockDomain ∧ 3 * u.re ^ 2 - u.im ^ 2 = 1 ∧
      blockA u + blockB u + blockJ u + blockC u + blockH u + blockD u ≠ blockK u := by
  intro u
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu_re : u.re = 1 := by simp [u]
  have hu_im : u.im = Real.sqrt 2 := by simp [u]
  have hu_mem : u ∈ blockDomain :=
    mem_blockDomain_iff.mpr ⟨by rw [hu_im]; exact hs2_pos, by rw [hu_re]; norm_num⟩
  have hcut : 3 * u.re ^ 2 - u.im ^ 2 = 1 := by
    rw [hu_re, hu_im, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨hu_mem, hcut, fun heq ↦ ?_⟩
  have hres := block_identity_residual_on_cut hu_mem hcut
  rw [heq, sub_self, hu_re, show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num,
    ← Complex.ofReal_log (by norm_num)] at hres
  have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hne : -Complex.I * (Real.pi : ℂ) * ((Real.log (3 / 2) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hlog_pos.ne')
  exact hne hres.symm

/-! ### Failure of the Block Identity in the Lower Half-Plane -/

private lemma radicals_at_two_pm_I :
    radR (2 + Complex.I) = 2 - 3 * Complex.I ∧
      radIR (2 + Complex.I) = -2 + 3 * Complex.I ∧
      radR (2 - Complex.I) = 2 + 3 * Complex.I ∧
      radIR (2 - Complex.I) = 2 + 3 * Complex.I := by
  let u0 : ℂ := 2 + Complex.I
  let u : ℂ := 2 - Complex.I
  have hu0_mem : u0 ∈ blockDomain := mem_blockDomain_iff.mpr ⟨by simp [u0], by simp [u0]⟩
  have hr0 : radR u0 = 2 - 3 * Complex.I := by
    have hsq : radR u0 ^ 2 = (2 - 3 * Complex.I) ^ 2 := by
      rw [radR_sq]
      norm_num [u0, sq, Complex.ext_iff]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      have hre := radR_re_pos (u := u0) (by simp [u0])
      rw [h] at hre; simp at hre; linarith
  have hrir0 : radIR u0 = -2 + 3 * Complex.I := by
    rw [radIR_eq_neg_radR hu0_mem, hr0]; ring
  have hr_u : radR u = 2 + 3 * Complex.I := by
    have hsq : radR u ^ 2 = (2 + 3 * Complex.I) ^ 2 := by
      rw [radR_sq]
      norm_num [u, sq, Complex.ext_iff]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      have hre := radR_re_pos (u := u) (by simp [u])
      rw [h] at hre; simp at hre; linarith
  have hrir_u : radIR u = 2 + 3 * Complex.I := by
    have hw_eq : 3 * u ^ 2 - 4 = 5 - 12 * Complex.I := by
      norm_num [u, sq, Complex.ext_iff]
    have hw_slit : (5 - 12 * Complex.I : ℂ) ∈ Complex.slitPlane := Or.inr (by simp)
    have hw0 : (5 - 12 * Complex.I : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hw_slit
    have hre_pos : 0 < ((5 - 12 * Complex.I : ℂ) ^ (1 / 2 : ℂ)).re := by
      rw [cpow_half_eq_exp_half_log hw0, Complex.exp_re]
      have him : ((1 / 2 : ℂ) * Complex.log (5 - 12 * Complex.I)).im =
          Complex.arg (5 - 12 * Complex.I) / 2 := by
        simp [Complex.mul_im, Complex.log_im]; ring
      rw [him]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
      · linarith [Complex.neg_pi_lt_arg (5 - 12 * Complex.I)]
      · have hlt := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hw_slit)
        linarith
    have hsq : ((5 - 12 * Complex.I : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (3 - 2 * Complex.I) ^ 2 := by
      rw [cpow_half_sq]
      norm_num [sq, Complex.ext_iff]
    have hroot : (5 - 12 * Complex.I : ℂ) ^ (1 / 2 : ℂ) = 3 - 2 * Complex.I := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · exfalso; rw [h] at hre_pos; simp at hre_pos; linarith
    rw [radIR_def, hw_eq, hroot]
    norm_num [Complex.ext_iff]
  exact ⟨hr0, hrir0, hr_u, hrir_u⟩

private lemma blocks_AKHD_conj_at_two_pm_I :
    let u0 : ℂ := 2 + Complex.I;
    let u : ℂ := 2 - Complex.I;
    blockA u = starRingEnd ℂ (blockA u0) ∧
      blockK u = starRingEnd ℂ (blockK u0) ∧
      blockH u + blockD u = starRingEnd ℂ (blockH u0 + blockD u0) := by
  dsimp only
  let u0 : ℂ := 2 + Complex.I
  let u : ℂ := 2 - Complex.I
  obtain ⟨hr0, _, hr_u, _⟩ := radicals_at_two_pm_I
  have hu0_mem : u0 ∈ blockDomain := mem_blockDomain_iff.mpr ⟨by simp [u0], by simp [u0]⟩
  have hu_conj : u = starRingEnd ℂ u0 := by apply Complex.ext <;> simp [u, u0]
  have hconj_r : radR u = starRingEnd ℂ (radR u0) := by
    rw [hr_u, hr0]; apply Complex.ext <;> simp
  have conj_li2 : ∀ {z : ℂ}, (1 - z).im ≠ 0 →
      polylog 2 (starRingEnd ℂ z) = starRingEnd ℂ (polylog 2 z) :=
    fun hz ↦ polylog_two_conj (Or.inl (Or.inr hz))
  have conj_log : ∀ {z : ℂ}, z.im ≠ 0 →
      Complex.log (starRingEnd ℂ z) = starRingEnd ℂ (Complex.log z) :=
    fun {z} hz ↦ Complex.log_conj z (Complex.slitPlane_arg_ne_pi (Or.inr hz))
  have hA : blockA u = starRingEnd ℂ (blockA u0) := by
    have a1 : (radR u0 + u0 ^ 2 - 2) / (u0 * (u0 + 1)) =
        (2 / 5 : ℂ) + (-1 / 5 : ℂ) * Complex.I := by
      rw [hr0, div_eq_iff (by norm_num [u0, Complex.ext_iff])]
      norm_num [u0, sq, Complex.ext_iff]
    have a2 : (radR u0 + u0 ^ 2 - 2) / ((u0 - 1) * u0) =
        (3 / 5 : ℂ) + (-4 / 5 : ℂ) * Complex.I := by
      rw [hr0, div_eq_iff (by norm_num [u0, Complex.ext_iff])]
      norm_num [u0, sq, Complex.ext_iff]
    have c1 : (radR u + u ^ 2 - 2) / (u * (u + 1)) =
        starRingEnd ℂ ((radR u0 + u0 ^ 2 - 2) / (u0 * (u0 + 1))) := by
      rw [hconj_r, hu_conj]
      simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
    have c2 : (radR u + u ^ 2 - 2) / ((u - 1) * u) =
        starRingEnd ℂ ((radR u0 + u0 ^ 2 - 2) / ((u0 - 1) * u0)) := by
      rw [hconj_r, hu_conj]
      simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
    rw [blockA_def, blockA_def, c1, c2,
      conj_li2 (by rw [a1]; simp), conj_li2 (by rw [a2]; simp), map_sub]
  have hK : blockK u = starRingEnd ℂ (blockK u0) := by
    obtain ⟨_, _, _, _, _, hk1, hk2, hk3, hk4, hk5, hk6⟩ := blockDomain_slit_basic hu0_mem
    rw [blockK_def, blockK_def, hconj_r, hu_conj]
    have e1 : 2 / (-starRingEnd ℂ (radR u0) + starRingEnd ℂ u0) =
        starRingEnd ℂ (2 / (-radR u0 + u0)) := by
      simp only [map_div₀, map_add, map_neg, map_ofNat]
    have e2 : 2 / (starRingEnd ℂ (radR u0) - starRingEnd ℂ u0) =
        starRingEnd ℂ (2 / (radR u0 - u0)) := by
      simp only [map_div₀, map_sub, map_ofNat]
    have e3 : -2 / (starRingEnd ℂ (radR u0) + starRingEnd ℂ u0) =
        starRingEnd ℂ (-2 / (radR u0 + u0)) := by
      simp only [map_div₀, map_add, map_neg, map_ofNat]
    have e4 : 2 / (starRingEnd ℂ (radR u0) + starRingEnd ℂ u0) =
        starRingEnd ℂ (2 / (radR u0 + u0)) := by
      simp only [map_div₀, map_add, map_ofNat]
    have e5 : -1 / starRingEnd ℂ u0 = starRingEnd ℂ (-1 / u0) := by
      simp only [map_div₀, map_neg, map_one]
    have e6 : 1 / starRingEnd ℂ u0 = starRingEnd ℂ (1 / u0) := by
      simp only [map_div₀, map_one]
    rw [e1, e2, e3, e4, e5, e6, polylog_two_conj (Or.inl hk1), polylog_two_conj (Or.inl hk2),
      polylog_two_conj (Or.inl hk3), polylog_two_conj (Or.inl hk4),
      polylog_two_conj (Or.inl hk5), polylog_two_conj (Or.inl hk6)]
    simp only [map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat]
  have hHD : blockH u + blockD u = starRingEnd ℂ (blockH u0 + blockD u0) := by
    have hd_comb : ∀ z : ℂ, blockH z + blockD z =
        polylog 2 ((1 - z) / 2) + (1 / 4 : ℂ) * Complex.log (2 / (z - 1)) ^ 2 -
          (1 / 4 : ℂ) * Complex.log (-2 / (z + 1)) ^ 2 +
          (1 / 2 : ℂ) * Complex.log ((1 - z) / 2) * Complex.log ((z + 1) / 2) +
          (Real.log 2 : ℂ) * Complex.log ((z - 1) / (z + 1)) +
          (Real.log 2 : ℂ) * Complex.log ((z + 1) / (z - 1)) -
          ((Real.pi ^ 2 / 12 : ℝ) : ℂ) := by
      intro z; rw [blockH_def, blockD_def]; push_cast; ring
    rw [hd_comb u, hd_comb u0, hu_conj]
    have i1 : (1 - (1 - u0) / 2).im ≠ 0 := by simp [u0, Complex.div_ofNat_im]
    have i2 : (2 / (u0 - 1)).im ≠ 0 := by
      have : (2 : ℂ) / (u0 - 1) = 1 - Complex.I := by
        rw [div_eq_iff (by norm_num [u0, Complex.ext_iff])]
        norm_num [u0, Complex.ext_iff]
      rw [this]; simp
    have i3 : (-2 / (u0 + 1)).im ≠ 0 := by
      have : (-2 : ℂ) / (u0 + 1) = (-3 / 5 : ℂ) + (1 / 5 : ℂ) * Complex.I := by
        rw [div_eq_iff (by norm_num [u0, Complex.ext_iff])]
        norm_num [u0, Complex.ext_iff]
      rw [this]; simp
    have i4 : ((1 - u0) / 2).im ≠ 0 := by simp [u0, Complex.div_ofNat_im]
    have i5 : ((u0 + 1) / 2).im ≠ 0 := by simp [u0, Complex.div_ofNat_im]
    have i6 : ((u0 - 1) / (u0 + 1)).im ≠ 0 := by
      have : (u0 - 1) / (u0 + 1) = (2 / 5 : ℂ) + (1 / 5 : ℂ) * Complex.I := by
        rw [div_eq_iff (by norm_num [u0, Complex.ext_iff])]
        norm_num [u0, Complex.ext_iff]
      rw [this]; simp
    have i7 : ((u0 + 1) / (u0 - 1)).im ≠ 0 := by
      have : (u0 + 1) / (u0 - 1) = 2 - Complex.I := by
        rw [div_eq_iff (by norm_num [u0, Complex.ext_iff])]
        norm_num [u0, Complex.ext_iff]
      rw [this]; simp
    have f1 : (1 - starRingEnd ℂ u0) / 2 = starRingEnd ℂ ((1 - u0) / 2) := by
      simp only [map_div₀, map_sub, map_one, map_ofNat]
    have f2 : 2 / (starRingEnd ℂ u0 - 1) = starRingEnd ℂ (2 / (u0 - 1)) := by
      simp only [map_div₀, map_sub, map_one, map_ofNat]
    have f3 : -2 / (starRingEnd ℂ u0 + 1) = starRingEnd ℂ (-2 / (u0 + 1)) := by
      simp only [map_div₀, map_add, map_neg, map_one, map_ofNat]
    have f4 : (starRingEnd ℂ u0 + 1) / 2 = starRingEnd ℂ ((u0 + 1) / 2) := by
      simp only [map_div₀, map_add, map_one, map_ofNat]
    have f5 : (starRingEnd ℂ u0 - 1) / (starRingEnd ℂ u0 + 1) =
        starRingEnd ℂ ((u0 - 1) / (u0 + 1)) := by
      simp only [map_div₀, map_add, map_sub, map_one]
    have f6 : (starRingEnd ℂ u0 + 1) / (starRingEnd ℂ u0 - 1) =
        starRingEnd ℂ ((u0 + 1) / (u0 - 1)) := by
      simp only [map_div₀, map_add, map_sub, map_one]
    rw [f1, f2, f3, f4, f5, f6, conj_li2 i1, conj_log i2, conj_log i3, conj_log i4, conj_log i5,
      conj_log i6, conj_log i7]
    simp only [map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal, map_div₀, map_one,
      map_ofNat]
  exact ⟨hA, hK, hHD⟩

/-- The complex block identity fails in the lower half-plane $\mathrm{Im}\,u < 0$. -/
theorem exists_lower_half_plane_block_identity_ne :
    ∃ u : ℂ, u.im < 0 ∧
      blockA u + blockB u + blockJ u + blockC u + blockH u + blockD u ≠ blockK u := by
  let u0 : ℂ := 2 + Complex.I
  let u : ℂ := 2 - Complex.I
  refine ⟨u, by simp [u], fun heq ↦ ?_⟩
  have hu0_mem : u0 ∈ blockDomain := mem_blockDomain_iff.mpr ⟨by simp [u0], by simp [u0]⟩
  have hu0_cut : 3 * u0.re ^ 2 - u0.im ^ 2 ≠ 1 := by norm_num [u0]
  have hid0 := block_identity hu0_mem hu0_cut
  obtain ⟨_, hrir0, _, hrir_u⟩ := radicals_at_two_pm_I
  obtain ⟨hA, hK, hHD⟩ := blocks_AKHD_conj_at_two_pm_I
  have hu_conj : u = starRingEnd ℂ u0 := by apply Complex.ext <;> simp [u, u0]
  have hrir_anti : radIR u = -starRingEnd ℂ (radIR u0) := by
    rw [hrir_u, hrir0]; apply Complex.ext <;> simp
  have conj_log : ∀ {z : ℂ}, z.im ≠ 0 →
      Complex.log (starRingEnd ℂ z) = starRingEnd ℂ (Complex.log z) :=
    fun {z} hz ↦ Complex.log_conj z (Complex.slitPlane_arg_ne_pi (Or.inr hz))
  have hj1_im : (-4 / (-radIR u0 + u0 + 2)).im ≠ 0 := by
    have : (-4 : ℂ) / (-radIR u0 + u0 + 2) = (-3 / 5 : ℂ) + (-1 / 5 : ℂ) * Complex.I := by
      dsimp [u0]
      rw [hrir0, div_eq_iff (by norm_num [Complex.ext_iff])]
      norm_num [Complex.ext_iff]
    rw [this]; simp
  have hj2_im : (-4 / (radIR u0 + u0 + 2)).im ≠ 0 := by
    have : (-4 : ℂ) / (radIR u0 + u0 + 2) = (-2 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I := by
      dsimp [u0]
      rw [hrir0, div_eq_iff (by norm_num [Complex.ext_iff])]
      norm_num [Complex.ext_iff]
    rw [this]; simp
  have hj3_im : (-4 / (-radIR u0 - u0 + 2)).im ≠ 0 := by
    have : (-4 : ℂ) / (-radIR u0 - u0 + 2) = (-2 / 5 : ℂ) + (-4 / 5 : ℂ) * Complex.I := by
      dsimp [u0]
      rw [hrir0, div_eq_iff (by norm_num [Complex.ext_iff])]
      norm_num [Complex.ext_iff]
    rw [this]; simp
  have hj4_im : (-4 / (radIR u0 - u0 + 2)).im ≠ 0 := by
    have : (-4 : ℂ) / (radIR u0 - u0 + 2) = 1 + Complex.I := by
      dsimp [u0]
      rw [hrir0, div_eq_iff (by norm_num [Complex.ext_iff])]
      norm_num [Complex.ext_iff]
    rw [this]; simp
  have hc1_im : ((-radIR u0 + u0 + 2) / 4).im ≠ 0 := by
    dsimp [u0]; rw [hrir0]; norm_num [Complex.div_ofNat_im]
  have hc2_im : ((radIR u0 - u0 + 2) / 4).im ≠ 0 := by
    dsimp [u0]; rw [hrir0]; norm_num [Complex.div_ofNat_im]
  have hc3_im : ((radIR u0 + u0 + 2) / 4).im ≠ 0 := by
    dsimp [u0]; rw [hrir0]; norm_num [Complex.div_ofNat_im]
  have hc4_im : ((-radIR u0 - u0 + 2) / 4).im ≠ 0 := by
    dsimp [u0]; rw [hrir0]; norm_num [Complex.div_ofNat_im]
  have hJ : blockJ u = starRingEnd ℂ (blockJ u0) := by
    rw [blockJ_def, blockJ_def, hrir_anti, hu_conj, neg_neg]
    have e1 : -4 / (starRingEnd ℂ (radIR u0) + starRingEnd ℂ u0 + 2) =
        starRingEnd ℂ (-4 / (radIR u0 + u0 + 2)) := by
      simp only [map_div₀, map_add, map_neg, map_ofNat]
    have e2 : -4 / (-starRingEnd ℂ (radIR u0) + starRingEnd ℂ u0 + 2) =
        starRingEnd ℂ (-4 / (-radIR u0 + u0 + 2)) := by
      simp only [map_div₀, map_add, map_neg, map_ofNat]
    have e3 : -4 / (starRingEnd ℂ (radIR u0) - starRingEnd ℂ u0 + 2) =
        starRingEnd ℂ (-4 / (radIR u0 - u0 + 2)) := by
      simp only [map_div₀, map_add, map_sub, map_neg, map_ofNat]
    have e4 : -4 / (-starRingEnd ℂ (radIR u0) - starRingEnd ℂ u0 + 2) =
        starRingEnd ℂ (-4 / (-radIR u0 - u0 + 2)) := by
      simp only [map_div₀, map_add, map_sub, map_neg, map_ofNat]
    rw [e1, e2, e3, e4, conj_log hj2_im, conj_log hj1_im, conj_log hj4_im, conj_log hj3_im]
    simp only [map_sub, map_add, map_mul, map_pow, map_div₀, map_one, map_ofNat]
    ring
  have hC : blockC u = starRingEnd ℂ (blockC u0) := by
    have hpi : (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
    rw [blockC_def, blockC_def, hpi, hrir_anti, hu_conj, neg_neg]
    have e1 : (-starRingEnd ℂ (radIR u0) - starRingEnd ℂ u0 + 2) / 4 =
        starRingEnd ℂ ((-radIR u0 - u0 + 2) / 4) := by
      simp only [map_div₀, map_add, map_sub, map_neg, map_ofNat]
    have e2 : (starRingEnd ℂ (radIR u0) - starRingEnd ℂ u0 + 2) / 4 =
        starRingEnd ℂ ((radIR u0 - u0 + 2) / 4) := by
      simp only [map_div₀, map_add, map_sub, map_ofNat]
    have e3 : (starRingEnd ℂ (radIR u0) + starRingEnd ℂ u0 + 2) / 4 =
        starRingEnd ℂ ((radIR u0 + u0 + 2) / 4) := by
      simp only [map_div₀, map_add, map_ofNat]
    have e4 : (-starRingEnd ℂ (radIR u0) + starRingEnd ℂ u0 + 2) / 4 =
        starRingEnd ℂ ((-radIR u0 + u0 + 2) / 4) := by
      simp only [map_div₀, map_add, map_neg, map_ofNat]
    rw [e1, e2, e3, e4, conj_log hc4_im, conj_log hc2_im, conj_log hc3_im, conj_log hc1_im]
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, map_div₀, map_one, map_ofNat,
      map_neg]
    ring
  let w_u : ℂ := (-2 / 5 : ℂ) + (-1 / 5 : ℂ) * Complex.I
  let w_0 : ℂ := (-3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
  have hB_diff : blockB u - starRingEnd ℂ (blockB u0) =
      -(1 / 2 : ℂ) * Complex.log w_u ^ 2 + (1 / 2 : ℂ) * Complex.log w_0 ^ 2 := by
    have hpi : (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
    have hb0_mid : (-radIR u0 - u0 ^ 2 + 2) / (u0 * (u0 + 1)) = starRingEnd ℂ w_0 := by
      dsimp [u0, w_0]
      rw [hrir0, div_eq_iff (by norm_num [Complex.ext_iff])]
      simp only [map_add, map_mul, map_div₀, map_neg, map_ofNat, Complex.conj_I]
      norm_num [sq, Complex.ext_iff]
    have hbu_mid : (-radIR u - u ^ 2 + 2) / (u * (u + 1)) = w_u := by
      dsimp [u, w_u]
      rw [hrir_u, div_eq_iff (by norm_num [Complex.ext_iff])]
      norm_num [sq, Complex.ext_iff]
    have hw0_im : w_0.im ≠ 0 := by simp [w_0]
    have hc1_map : (-starRingEnd ℂ (radIR u0) + starRingEnd ℂ u0 + 2) / 4 =
        starRingEnd ℂ ((-radIR u0 + u0 + 2) / 4) := by
      simp only [map_div₀, map_add, map_neg, map_ofNat]
    have hc3_map : (starRingEnd ℂ (radIR u0) + starRingEnd ℂ u0 + 2) / 4 =
        starRingEnd ℂ ((radIR u0 + u0 + 2) / 4) := by
      simp only [map_div₀, map_add, map_ofNat]
    have hconj_w0_sq : (starRingEnd ℂ (Complex.log (starRingEnd ℂ w_0))) ^ 2 =
        Complex.log w_0 ^ 2 := by
      rw [conj_log hw0_im, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [blockB_def, blockB_def, hpi, hbu_mid, hb0_mid, hrir_anti, hu_conj, neg_neg,
      hc1_map, hc3_map, conj_log hc3_im, conj_log hc1_im]
    simp only [map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal, map_div₀, map_one,
      map_ofNat]
    rw [hconj_w0_sq]
    ring
  have hzero_diff : blockB u - starRingEnd ℂ (blockB u0) = 0 := by
    have hconj0 := congrArg (starRingEnd ℂ) hid0
    simp only [map_add] at hconj0
    have hHD' : blockH u + blockD u = starRingEnd ℂ (blockH u0) + starRingEnd ℂ (blockD u0) := by
      simpa [map_add] using hHD
    linear_combination heq - hconj0 - hA - hJ - hC - hHD' + hK
  rw [hB_diff] at hzero_diff
  have hsq_eq : Complex.log w_u ^ 2 = Complex.log w_0 ^ 2 := by
    linear_combination -2 * hzero_diff
  have hw0_re : (Complex.log w_0).re = 0 := by
    rw [Complex.log_re]
    have hns : Complex.normSq w_0 = 1 := by
      dsimp [w_0]; simp [Complex.normSq_apply]; norm_num
    rw [Complex.norm_def, hns, Real.sqrt_one, Real.log_one]
  have hwu_re : (Complex.log w_u).re ≠ 0 := by
    rw [Complex.log_re]
    have hns : Complex.normSq w_u = 1 / 5 := by
      dsimp [w_u]; simp [Complex.normSq_apply]; norm_num
    rw [Complex.norm_def, hns]
    exact Real.log_ne_zero_of_pos_of_ne_one (Real.sqrt_pos.mpr (by norm_num)) fun h1 ↦ by
      have := congrArg (· ^ 2) h1; rw [Real.sq_sqrt (by norm_num)] at this; norm_num at this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
  · exact hwu_re (by rw [h, hw0_re])
  · exact hwu_re (by rw [h, Complex.neg_re, hw0_re, neg_zero])

end Papers.arxiv_2608_23792
