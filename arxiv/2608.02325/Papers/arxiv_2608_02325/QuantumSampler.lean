module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbiao Wang, Yuxuan Du, Dacheng Tao,
   "Learnable yet not simulable: a quantum resource theory of learning models",
   arXiv:2608.02325, https://arxiv.org/abs/2608.02325. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02325.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Mode Sampler and Amplitude Amplification (`arXiv:2608.02325`)

This module constructs the coherent quantum mode-sampling subroutine from Section 2.2 (L302–304)
and Theorem 2 (`mt:thm:prediction_error_bound`) of `arXiv:2608.02325` and proves its exact
output amplitudes, success probability, and amplitude-amplified expected runtime.

## Main definitions

* `Papers.arxiv_2608_02325.householderUnitary`: complex Householder state-preparation unitary
  mapping basis state $|i_0\rangle$ to any prescribed unit vector $|\psi\rangle$.
* `Papers.arxiv_2608_02325.PauliDecomposition`: explicit $q$-sparse Pauli expansion
  $O = \sum_{l=1}^q a_l P_l$ with $\ell_1$-norm $\|\bm a\|_1$.
* `Papers.arxiv_2608_02325.freqTransform4`, `freqTransformD`: exact $4$-point real orthogonal
  trigonometric transform on $2$ qubits (and its $d$-fold tensor product on $2d$ frequency qubits).
* `Papers.arxiv_2608_02325.modeSamplerUnitary`: coherent quantum unitary combining frequency
  superposition, LCU for $O$, controlled $U(\bx)$ / $U(\bx)^\dagger$, and $T_4^{\otimes d}$.
* `Papers.arxiv_2608_02325.ampAmpIterate`: Brassard–Høyer–Mosca–Tapp amplitude-amplification
  iterate $Q = -\mathcal{A} S_0 \mathcal{A}^\dagger S_{\mathrm{good}}$.

## Main results

* `modeSampler_good_amplitude`: exact post-selected amplitude
  $\|\bm a\|_1^{-1} 2^{-\|\bomega\|_0 / 2} c_{\bomega}$ on valid frequency modes and $0$ on
  unused frequency states.
* `modeSampler_successProb`: exact post-selection probability $\nu_f / \|\bm a\|_1^2$.
* `modeSampler_normalized_state`: exact preparation of
  $|\psi_{\mathsf q}\rangle = \sum_{\bomega \in \Lambda} s_{\bomega} \sqrt{p(\bomega)}
  |\bomega\rangle$ with $s_{\bomega} \in \{-1, +1\}$.
* `exists_ampAmp_rounds`: exact 2D invariant-subspace rotation boosting success probability to
  $\ge 1/2$ in $r \le \frac{\pi}{4\sqrt{p_{\mathrm{succ}}}}$ iterations, yielding expected gate
  cost $\le (2 + \pi)(qN + G) m_f \|\bm a\|_1 / \sqrt{\nu_f}$.
-/

public section

namespace Papers.arxiv_2608_02325

open Matrix Finset
open scoped BigOperators

/-! ### 1. Complex Householder state-preparation unitary -/

/-- Complex Householder state-preparation unitary mapping basis vector $|i_0\rangle$ to an
arbitrary unit vector `ψ : ι → ℂ`. -/
noncomputable def householderUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (ψ : ι → ℂ) (hψ : ∑ j : ι, ‖ψ j‖ ^ 2 = 1) :
    Matrix.unitaryGroup ι ℂ :=
  let α : ℂ := if ψ i₀ = 0 then 1 else -(star (ψ i₀) / (‖ψ i₀‖ : ℂ))
  let u : ι → ℂ := fun j => (if j = i₀ then 1 else 0) - α * ψ j
  let denom : ℝ := 2 * (1 + ‖ψ i₀‖)
  have hα_mul : α * star α = 1 := by
    dsimp only [α]
    by_cases h0 : ψ i₀ = 0
    · simp [h0]
    · have hn : (‖ψ i₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      simp only [h0, ↓reduceIte, star_neg, star_div₀, Complex.star_def,
        Complex.conj_ofReal, neg_mul_neg]
      rw [div_mul_div_comm, Complex.conj_conj, Complex.conj_mul', sq]
      field_simp [hn]
  have hα_psi : α * ψ i₀ = -(‖ψ i₀‖ : ℂ) := by
    dsimp only [α]
    by_cases h0 : ψ i₀ = 0
    · simp [h0]
    · have hn : (‖ψ i₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      simp only [h0, ↓reduceIte, neg_mul]
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
      field_simp [hn]
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]; linarith [norm_nonneg (ψ i₀)]
  have hdenom_ne : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
  have hu_norm : ∑ k : ι, star (u k) * u k = (denom : ℂ) := by
    have hsplit : ∑ k : ι, star (u k) * u k =
        star (u i₀) * u i₀ + ∑ k ∈ Finset.univ.erase i₀, star (u k) * u k :=
      (Finset.add_sum_erase Finset.univ (fun k => star (u k) * u k) (Finset.mem_univ i₀)).symm
    have hi0 : star (u i₀) * u i₀ = ((1 + ‖ψ i₀‖) ^ 2 : ℂ) := by
      have hu0 : u i₀ = (1 + ‖ψ i₀‖ : ℂ) := by
        dsimp only [u]; simp [hα_psi]
      rw [hu0, Complex.star_def]
      have hre : (starRingEnd ℂ) ((1 + ‖ψ i₀‖ : ℝ) : ℂ) = ((1 + ‖ψ i₀‖ : ℝ) : ℂ) :=
        Complex.conj_ofReal _
      have hcast : (1 + (‖ψ i₀‖ : ℂ)) = ((1 + ‖ψ i₀‖ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hre, sq]
    have hrest : ∑ k ∈ Finset.univ.erase i₀, star (u k) * u k =
        ∑ k ∈ Finset.univ.erase i₀, ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkne : k ≠ i₀ := Finset.ne_of_mem_erase hk
      dsimp only [u]
      simp only [hkne, ↓reduceIte, zero_sub, star_neg, neg_mul_neg, star_mul']
      calc
        star α * star (ψ k) * (α * ψ k) = (α * star α) * (star (ψ k) * ψ k) := by ring
        _ = 1 * (star (ψ k) * ψ k) := by rw [hα_mul]
        _ = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
          rw [one_mul, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hsum_all : ((‖ψ i₀‖ ^ 2 : ℝ) : ℂ) +
        ∑ k ∈ Finset.univ.erase i₀, ((‖ψ k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun k => ((‖ψ k‖ ^ 2 : ℝ) : ℂ))
        (Finset.mem_univ i₀)
      rw [h1, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
    rw [hsplit, hi0, hrest]
    dsimp only [denom]
    push_cast at hsum_all ⊢
    linear_combination hsum_all
  let R : Matrix ι ι ℂ := Matrix.of fun y x =>
    (if y = x then 1 else 0) - (2 / (denom : ℂ)) * u y * star (u x)
  have hR_herm : Rᴴ = R := by
    ext y x
    simp only [Matrix.conjTranspose_apply, R, Matrix.of_apply, star_sub, star_mul', star_div₀,
      Complex.star_def, map_ofNat, Complex.conj_ofReal]
    by_cases hyx : y = x
    · subst hyx; simp; ring
    · have hxy : x ≠ y := Ne.symm hyx
      simp [hyx, hxy]; ring
  have hR_unitary : R * Rᴴ = 1 := by
    rw [hR_herm]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hexpand : ∀ k : ι, R y k * R k x =
        (if y = k then (if k = x then 1 else 0) else 0) -
        (if y = k then (2 / (denom : ℂ)) * u k * star (u x) else 0) -
        (if k = x then (2 / (denom : ℂ)) * u y * star (u k) else 0) +
        ((2 / (denom : ℂ)) ^ 2 * u y * star (u x)) * (star (u k) * u k) := fun k => by
      simp only [R, Matrix.of_apply]
      by_cases hyk : y = k
      · subst hyk; by_cases hkx : y = x <;> simp [hkx] <;> ring
      · by_cases hkx : k = x
        · subst hkx; simp [hyk]; ring
        · simp [hyk, hkx]; ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_norm]
    have hs1 : ∑ k : ι, (if y = k then (if k = x then (1 : ℂ) else 0) else 0) =
        if y = x then 1 else 0 := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro k _ hky; simp [Ne.symm hky]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    have hs2 : ∑ k : ι, (if y = k then (2 / (denom : ℂ)) * u k * star (u x) else 0) =
        (2 / (denom : ℂ)) * u y * star (u x) := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro k _ hky; simp [Ne.symm hky]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    have hs3 : ∑ k : ι, (if k = x then (2 / (denom : ℂ)) * u y * star (u k) else 0) =
        (2 / (denom : ℂ)) * u y * star (u x) := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro k _ hkx; simp [hkx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hs1, hs2, hs3]
    field_simp [hdenom_ne]
    ring
  ⟨(star α) • R, by
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, star_star, hR_unitary]
    rw [hα_mul, one_smul]⟩

theorem householderUnitary_apply_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (ψ : ι → ℂ) (hψ : ∑ j : ι, ‖ψ j‖ ^ 2 = 1) (j : ι) :
    (householderUnitary i₀ ψ hψ : Matrix ι ι ℂ) j i₀ = ψ j := by
  let α : ℂ := if ψ i₀ = 0 then 1 else -(star (ψ i₀) / (‖ψ i₀‖ : ℂ))
  let denom : ℝ := 2 * (1 + ‖ψ i₀‖)
  have hα_mul : star α * α = 1 := by
    dsimp only [α]
    by_cases h0 : ψ i₀ = 0
    · simp [h0]
    · have hn : (‖ψ i₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      simp only [h0, ↓reduceIte, star_neg, star_div₀, Complex.star_def,
        Complex.conj_ofReal, neg_mul_neg]
      rw [div_mul_div_comm, Complex.conj_conj, Complex.mul_conj', sq]
      field_simp [hn]
  have hα_psi : α * ψ i₀ = -(‖ψ i₀‖ : ℂ) := by
    dsimp only [α]
    by_cases h0 : ψ i₀ = 0
    · simp [h0]
    · have hn : (‖ψ i₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      simp only [h0, ↓reduceIte, neg_mul]
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
      field_simp [hn]
  have h1p_ne : (1 + (‖ψ i₀‖ : ℂ)) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + ‖ψ i₀‖ := by linarith [norm_nonneg (ψ i₀)]
    exact_mod_cast hpos.ne'
  have hstar_u0 : star ((1 : ℂ) - α * ψ i₀) = ((1 + ‖ψ i₀‖ : ℝ) : ℂ) := by
    rw [hα_psi, sub_neg_eq_add]
    have hcast : (1 : ℂ) + (‖ψ i₀‖ : ℂ) = ((1 + ‖ψ i₀‖ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.star_def, Complex.conj_ofReal]
  have hcancel : (2 / (denom : ℂ)) * star ((1 : ℂ) - α * ψ i₀) = 1 := by
    rw [hstar_u0]
    dsimp only [denom]
    push_cast
    field_simp [h1p_ne]
  dsimp only [householderUnitary]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte]
  calc
    star α * ((if j = i₀ then (1 : ℂ) else 0) -
        (2 / (denom : ℂ)) * ((if j = i₀ then 1 else 0) - α * ψ j) * star ((1 : ℂ) - α * ψ i₀))
      = star α * ((if j = i₀ then (1 : ℂ) else 0) -
          ((if j = i₀ then 1 else 0) - α * ψ j) *
            ((2 / (denom : ℂ)) * star ((1 : ℂ) - α * ψ i₀))) := by
        ring
    _ = star α * (α * ψ j) := by rw [hcancel, mul_one]; ring
    _ = (star α * α) * ψ j := by ring
    _ = ψ j := by rw [hα_mul, one_mul]

/-! ### 2. Four-point orthogonal frequency transform $T_4$ and $d$-fold tensor $T_4^{\otimes d}$ -/

/-- Evaluation grid angles $\theta_k = k \pi / 2$ ($k \in \{0, 1, 2, 3\}$) used to extract
$\{1, \cos, \sin\}$ coherently via a $2$-qubit orthogonal transform. -/
noncomputable def freqAngle : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => Real.pi / 2
  | ⟨2, _⟩ => Real.pi
  | ⟨3, _⟩ => 3 * Real.pi / 2

/-- Embed the three trigonometric modes `FreqMode` into the $2$-qubit index `Fin 4`. -/
def freqModeToFin4 : FreqMode → Fin 4
  | .zero => 0
  | .cos => 1
  | .sin => 2

theorem freqModeToFin4_injective : Function.Injective freqModeToFin4 := by
  intro a b h
  cases a <;> cases b <;> simp [freqModeToFin4] at h ⊢

/-- Embed a $d$-mode frequency vector $\bomega \in \Lambda$ into `Fin d → Fin 4`. -/
def embedFreqVec {d : ℕ} (ω : FreqVec d) : Fin d → Fin 4 :=
  fun j => freqModeToFin4 (ω j)

theorem embedFreqVec_injective (d : ℕ) : Function.Injective (@embedFreqVec d) := by
  intro ω₁ ω₂ h
  funext j
  exact freqModeToFin4_injective (congrFun h j)

/-- Exact $4 \times 4$ real orthogonal unitary $T_4 \in \mathbb{U}(4)$ mapping uniform evaluation
on $\{0, \pi/2, \pi, 3\pi/2\}$ to the normalized trigonometric basis modes $\{1, \cos, \sin\}$. -/
noncomputable def freqTransform4 : Matrix.unitaryGroup (Fin 4) ℂ :=
  let s2 : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun r k =>
    match r.1, k.1 with
    | 0, _ => 1 / 2
    | 1, 0 => s2
    | 1, 2 => -s2
    | 2, 1 => s2
    | 2, 3 => -s2
    | 3, 0 => 1 / 2
    | 3, 1 => -(1 / 2)
    | 3, 2 => 1 / 2
    | 3, 3 => -(1 / 2)
    | _, _ => 0
  ⟨M, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs2_star : star s2 = s2 := by dsimp only [s2]; simp
    have hs2_sq : s2 * s2 = 1 / 2 := by
      dsimp only [s2]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
    fin_cases r₁ <;> fin_cases r₂ <;>
      simp [M, Matrix.star_apply, hs2_star, hs2_sq] <;> ring_nf⟩

theorem freqTransform4_row0 (k : Fin 4) :
    (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) 0 k = 1 / 2 := by
  fin_cases k <;> rfl

private theorem cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

private theorem sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_two]

/-- Exact 1D orthogonality of `freqTransform4` against `trigFactor` on the $4$-point grid:
every mode maps to its normalized frequency slot with zero amplitude on the garbage row `3`. -/
theorem freqTransform4_mul_trigFactor (r : Fin 4) (m : FreqMode) :
    ∑ k : Fin 4, (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) r k *
        ((2 : ℂ)⁻¹ * (trigFactor m (freqAngle k) : ℂ)) =
      if r = freqModeToFin4 m then
        (if m = .zero then 1 else ((Real.sqrt 2)⁻¹ : ℂ))
      else 0 := by
  rw [Fin.sum_univ_four]
  cases m <;> fin_cases r <;>
    simp [freqTransform4, freqAngle, freqModeToFin4,
      Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, cos_three_pi_div_two,
      Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi, sin_three_pi_div_two] <;>
    ring

/-- $d$-fold tensor product $T_4^{\otimes d} \in \mathbb{U}(4^d)$ on the $2d$-qubit frequency
register `Fin d → Fin 4`. -/
noncomputable def freqTransformD (d : ℕ) : Matrix.unitaryGroup (Fin d → Fin 4) ℂ :=
  ⟨Matrix.of fun r k => ∏ j : Fin d, (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) (r j) (k j), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) *
        (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp freqTransform4.2
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum (fun (j : Fin d) (k : Fin 4) =>
      (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) (r₁ j) k *
        star ((freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) (r₂ j) k))).symm]
    have hfac : ∀ j : Fin d,
        ∑ k : Fin 4, (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) (r₁ j) k *
          star ((freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) (r₂ j) k) =
        if r₁ j = r₂ j then 1 else 0 := fun j => by
      have h := congrFun (congrFun hU (r₁ j)) (r₂ j)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    simp_rw [hfac]
    by_cases h : r₁ = r₂
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
      have hex : ∃ j : Fin d, r₁ j ≠ r₂ j := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])⟩

theorem freqTransformD_apply {d : ℕ} (r k : Fin d → Fin 4) :
    (freqTransformD d : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k =
      ∏ j : Fin d, (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) (r j) (k j) := by rfl

theorem freqTransformD_conjTranspose_col0 {d : ℕ} (k : Fin d → Fin 4) :
    ((freqTransformD d : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ)ᴴ) k (fun _ => 0) =
      ((2 : ℂ)⁻¹) ^ d := by
  rw [Matrix.conjTranspose_apply, freqTransformD_apply]
  have hprod : ∏ j : Fin d, (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) 0 (k j) =
      ∏ _j : Fin d, ((1 : ℂ) / 2) :=
    Finset.prod_congr rfl fun j _ => freqTransform4_row0 (k j)
  rw [hprod, Finset.prod_const, Finset.card_fin]
  simp [one_div]

/-! ### 3. Explicit $q$-sparse Pauli decomposition and coherent mode-sampling unitary -/

/-- Explicit $q$-sparse Pauli decomposition $O = \sum_{l=1}^q a_l P_l$ with real coefficients
(Section 2.2, L302). -/
@[ext]
structure PauliDecomposition (N q : ℕ) where
  /-- Real LCU coefficients $a_l \in \mathbb{R}$. -/
  coeffs : Fin q → ℝ
  /-- Pauli strings $P_l \in \{I, X, Y, Z\}^{\otimes N}$. -/
  paulis : Fin q → PauliString N

namespace PauliDecomposition

/-- The Hermitian observable $O = \sum_{l=1}^q a_l P_l$. -/
noncomputable def observable {N q : ℕ} (D : PauliDecomposition N q) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ∑ l : Fin q, (D.coeffs l : ℂ) • pauliStringMatrix N (D.paulis l)

theorem observable_eq {N q : ℕ} (D : PauliDecomposition N q) :
    D.observable = ∑ l : Fin q, (D.coeffs l : ℂ) • pauliStringMatrix N (D.paulis l) := by rfl

theorem observable_isHermitian {N q : ℕ} (D : PauliDecomposition N q) :
    D.observable.IsHermitian := by
  unfold observable
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (pauliStringMatrix_isHermitian N (D.paulis l)).eq]

/-- $\ell_1$-norm $\|\bm a\|_1 = \sum_{l=1}^q |a_l|$ of the Pauli decomposition. -/
noncomputable def l1Norm {N q : ℕ} (D : PauliDecomposition N q) : ℝ :=
  ∑ l : Fin q, |D.coeffs l|

theorem l1Norm_eq {N q : ℕ} (D : PauliDecomposition N q) :
    D.l1Norm = ∑ l : Fin q, |D.coeffs l| := by rfl

theorem l1Norm_nonneg {N q : ℕ} (D : PauliDecomposition N q) : 0 ≤ D.l1Norm :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

end PauliDecomposition

/-- Tensor product of three unitary matrices on a product index type `α × β × γ`. -/
noncomputable def kron3Unitary {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U₁ : Matrix.unitaryGroup α ℂ) (U₂ : Matrix.unitaryGroup β ℂ)
    (U₃ : Matrix.unitaryGroup γ ℂ) : Matrix.unitaryGroup (α × β × γ) ℂ :=
  ⟨Matrix.of fun y x =>
      (U₁ : Matrix α α ℂ) y.1 x.1 * (U₂ : Matrix β β ℂ) y.2.1 x.2.1 *
        (U₃ : Matrix γ γ ℂ) y.2.2 x.2.2, by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 : (U₁ : Matrix α α ℂ) * (U₁ : Matrix α α ℂ)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₁.2
    have h2 : (U₂ : Matrix β β ℂ) * (U₂ : Matrix β β ℂ)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₂.2
    have h3 : (U₃ : Matrix γ γ ℂ) * (U₃ : Matrix γ γ ℂ)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₃.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, star_mul']
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hrearr :
        (∑ a : α, ∑ b : β, ∑ c : γ,
          (U₁ : Matrix α α ℂ) y.1 a * (U₂ : Matrix β β ℂ) y.2.1 b *
            (U₃ : Matrix γ γ ℂ) y.2.2 c *
          (star ((U₁ : Matrix α α ℂ) x.1 a) * star ((U₂ : Matrix β β ℂ) x.2.1 b) *
            star ((U₃ : Matrix γ γ ℂ) x.2.2 c))) =
        (∑ a : α, (U₁ : Matrix α α ℂ) y.1 a * star ((U₁ : Matrix α α ℂ) x.1 a)) *
        (∑ b : β, (U₂ : Matrix β β ℂ) y.2.1 b * star ((U₂ : Matrix β β ℂ) x.2.1 b)) *
        (∑ c : γ, (U₃ : Matrix γ γ ℂ) y.2.2 c * star ((U₃ : Matrix γ γ ℂ) x.2.2 c)) := by
      symm
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hmid :
          ((U₁ : Matrix α α ℂ) y.1 a * star ((U₁ : Matrix α α ℂ) x.1 a) *
              ∑ b : β, (U₂ : Matrix β β ℂ) y.2.1 b * star ((U₂ : Matrix β β ℂ) x.2.1 b)) *
            ∑ c : γ, (U₃ : Matrix γ γ ℂ) y.2.2 c * star ((U₃ : Matrix γ γ ℂ) x.2.2 c) =
          (∑ b : β, ((U₁ : Matrix α α ℂ) y.1 a * star ((U₁ : Matrix α α ℂ) x.1 a)) *
              ((U₂ : Matrix β β ℂ) y.2.1 b * star ((U₂ : Matrix β β ℂ) x.2.1 b))) *
            ∑ c : γ, (U₃ : Matrix γ γ ℂ) y.2.2 c * star ((U₃ : Matrix γ γ ℂ) x.2.2 c) := by
        congr 1; rw [Finset.mul_sum]
      rw [hmid, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hrearr]
    have e1 := congrFun (congrFun h1 y.1) x.1
    have e2 := congrFun (congrFun h2 y.2.1) x.2.1
    have e3 := congrFun (congrFun h3 y.2.2) x.2.2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at e1 e2 e3
    rw [e1, e2, e3]
    rcases y with ⟨y1, y2, y3⟩; rcases x with ⟨x1, x2, x3⟩
    by_cases h1' : y1 = x1 <;> by_cases h2' : y2 = x2 <;> by_cases h3' : y3 = x3 <;>
      simp [h1', h2', h3']⟩

/-- Block-diagonal controlled unitary acting on the system register `γ` controlled by `(α, β)`. -/
noncomputable def blockCtrlUnitary {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (W : α → β → Matrix.unitaryGroup γ ℂ) : Matrix.unitaryGroup (α × β × γ) ℂ :=
  ⟨Matrix.of fun y x =>
      if y.1 = x.1 ∧ y.2.1 = x.2.1 then (W y.1 y.2.1 : Matrix γ γ ℂ) y.2.2 x.2.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rcases y with ⟨y1, y2, y3⟩; rcases x with ⟨x1, x2, x3⟩
    by_cases h12 : y1 = x1 ∧ y2 = x2
    · rcases h12 with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single y1]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single y2]
        · have hW : (W y1 y2 : Matrix γ γ ℂ) * (W y1 y2 : Matrix γ γ ℂ)ᴴ = 1 := by
            simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (W y1 y2).2
          have eW := congrFun (congrFun hW y3) x3
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using eW
        · intro b _ hby; refine Finset.sum_eq_zero fun c _ => by simp [Ne.symm hby]
        · intro hy2; exact absurd (Finset.mem_univ y2) hy2
      · intro a _ hay
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [Ne.symm hay]
      · intro hy1; exact absurd (Finset.mem_univ y1) hy1
    · have hne : (y1, y2, y3) ≠ (x1, x2, x3) := by
        intro heq; apply h12; exact ⟨congrArg Prod.fst heq, congrArg (Prod.fst ∘ Prod.snd) heq⟩
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hya : y1 = a ∧ y2 = b
      · have hxa : ¬(x1 = a ∧ x2 = b) :=
          fun h => h12 ⟨hya.1.trans h.1.symm, hya.2.trans h.2.symm⟩
        simp [hya, hxa]
      · simp [hya]⟩

/-- Index type of the quantum mode sampler register: $2d$ frequency qubits (`Fin d → Fin 4`),
LCU ancilla (`Fin q`), and $N$ system qubits (`Fin N → Bool`). -/
abbrev SamplerIdx (N d q : ℕ) : Type := (Fin d → Fin 4) × Fin q × (Fin N → Bool)

/-- Initial computational basis state
$|0_{\mathrm{freq}}, 0_{\mathrm{lcu}}, 0_{\mathrm{sys}}\rangle$ for `q > 0`. -/
def samplerZero {N d q : ℕ} [NeZero q] : SamplerIdx N d q :=
  (fun _ => 0, 0, fun _ => false)

private theorem coe_unitary_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix.unitaryGroup ι ℂ) :
    ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = (W : Matrix ι ι ℂ)ᴴ := by
  have h1 : (W : Matrix ι ι ℂ) * ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
  have h2 : (W : Matrix ι ι ℂ)ᴴ * (W : Matrix ι ι ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W.2
  calc
    ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)
      = 1 * ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) := (Matrix.one_mul _).symm
    _ = ((W : Matrix ι ι ℂ)ᴴ * (W : Matrix ι ι ℂ)) *
          ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) := by rw [h2]
    _ = (W : Matrix ι ι ℂ)ᴴ *
          ((W : Matrix ι ι ℂ) * ((W⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) :=
        Matrix.mul_assoc _ _ _
    _ = (W : Matrix ι ι ℂ)ᴴ := by rw [h1, Matrix.mul_one]

/-- Pure-state density matrix $\rho_0 = |\psi_0\rangle\langle\psi_0|$. -/
def pureDensity {N : ℕ} (ψ₀ : (Fin N → Bool) → ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x => ψ₀ y * star (ψ₀ x)

theorem trace_pureDensity_mul {N : ℕ} (ψ₀ : (Fin N → Bool) → ℂ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (pureDensity ψ₀ * A).trace =
      ∑ y : Fin N → Bool, ∑ x : Fin N → Bool, star (ψ₀ y) * A y x * ψ₀ x := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, pureDensity, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- Single-term signed Pauli unitary $\mathrm{sgn}(a_l) P_l \in \mathbb{U}(2^N)$. -/
noncomputable def signedPauliUnitary {N : ℕ} (a : ℝ) (P : PauliString N) :
    Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  let s : ℂ := if a < 0 then -1 else 1
  ⟨s • pauliStringMatrix N P, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hP := pauliStringMatrix_mul_self N P
    have hPh := (pauliStringMatrix_isHermitian N P).eq
    have hs : s * star s = 1 := by dsimp only [s]; split_ifs <;> simp
    simp only [star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hPh, hP]
    rw [mul_comm (star s) s, hs, one_smul]⟩

/-- Coherent quantum mode-sampling unitary $\mathcal{A}$ (Section 2.2, L302–304):
$$\mathcal{A} = (T_4^{\otimes d} \otimes W_{\mathrm{LCU}}^\dagger \otimes W_{\mathrm{sys}}^\dagger)
  \cdot \mathrm{c}\text{-}U^\dagger \cdot \mathrm{SELECT}_O \cdot \mathrm{c}\text{-}U \cdot
  ((T_4^{\otimes d})^\dagger \otimes W_{\mathrm{LCU}} \otimes W_{\mathrm{sys}}).$$ -/
noncomputable def modeSamplerUnitary {N d q : ℕ} [NeZero q]
    (U : ParamCircuit N d) (D : PauliDecomposition N q) (hl1 : 0 < D.l1Norm)
    (ψ₀ : (Fin N → Bool) → ℂ) (hψ₀ : ∑ x : Fin N → Bool, ‖ψ₀ x‖ ^ 2 = 1) :
    Matrix.unitaryGroup (SamplerIdx N d q) ℂ :=
  let lcuVec : Fin q → ℂ := fun l => (Real.sqrt (|D.coeffs l| / D.l1Norm) : ℂ)
  have hlcu : ∑ l : Fin q, ‖lcuVec l‖ ^ 2 = 1 := by
    have hterm : ∀ l : Fin q, ‖lcuVec l‖ ^ 2 = |D.coeffs l| / D.l1Norm := fun l => by
      dsimp only [lcuVec]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (abs_nonneg _) hl1.le)]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hl1.ne'
  let Wlcu := householderUnitary (0 : Fin q) lcuVec hlcu
  let Wsys := householderUnitary (fun _ : Fin N => false) ψ₀ hψ₀
  let Td := freqTransformD d
  let Uinit := kron3Unitary Td⁻¹ Wlcu Wsys
  let Uctrl := blockCtrlUnitary (fun (k : Fin d → Fin 4) (_l : Fin q) =>
    U.eval (fun j => freqAngle (k j)))
  let Uselect := blockCtrlUnitary (fun (_k : Fin d → Fin 4) (l : Fin q) =>
    signedPauliUnitary (D.coeffs l) (D.paulis l))
  let Ufinal := kron3Unitary Td Wlcu⁻¹ Wsys⁻¹
  Ufinal * Uctrl⁻¹ * Uselect * Uctrl * Uinit

private theorem real_mul_sgn_eq (a : ℝ) :
    |a| * (if a < 0 then (-1 : ℝ) else 1) = a := by
  by_cases h : a < 0
  · rw [ite_eq_left_iff.mpr fun hn => absurd h hn, abs_of_neg h]; ring
  · rw [ite_eq_right_iff.mpr fun hn => absurd hn h, abs_of_nonneg (not_lt.mp h), mul_one]

/-- Exact post-selected amplitude of `modeSamplerUnitary` on the good subspace
`(r, 0, 0)`: equals $\|\bm a\|_1^{-1} 2^{-\|\bomega\|_0 / 2} c_{\bomega}$ when
`r = embedFreqVec ω`, and `0` on every garbage frequency index `r`. -/
theorem modeSampler_good_amplitude {N d q : ℕ} [NeZero q]
    (U : ParamCircuit N d) (D : PauliDecomposition N q) (hl1 : 0 < D.l1Norm)
    (ψ₀ : (Fin N → Bool) → ℂ) (hψ₀ : ∑ x : Fin N → Bool, ‖ψ₀ x‖ ^ 2 = 1)
    (r : Fin d → Fin 4) :
    (modeSamplerUnitary U D hl1 ψ₀ hψ₀ : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ)
        (r, 0, fun _ => false) samplerZero =
      if h : ∃ ω : FreqVec d, r = embedFreqVec ω then
        ((D.l1Norm⁻¹ * ((Real.sqrt 2)⁻¹ ^ hammingWeight h.choose) *
          modeCoeff U (pureDensity ψ₀) D.observable h.choose : ℝ) : ℂ)
      else 0 := by
  let lcuVec : Fin q → ℂ := fun l => (Real.sqrt (|D.coeffs l| / D.l1Norm) : ℂ)
  have hlcu : ∑ l : Fin q, ‖lcuVec l‖ ^ 2 = 1 := by
    have hterm : ∀ l : Fin q, ‖lcuVec l‖ ^ 2 = |D.coeffs l| / D.l1Norm := fun l => by
      dsimp only [lcuVec]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (abs_nonneg _) hl1.le)]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hl1.ne'
  let Wlcu := householderUnitary (0 : Fin q) lcuVec hlcu
  let Wsys := householderUnitary (fun _ : Fin N => false) ψ₀ hψ₀
  let Td := freqTransformD d
  let Uinit := kron3Unitary Td⁻¹ Wlcu Wsys
  let Uctrl := blockCtrlUnitary (fun (k : Fin d → Fin 4) (_l : Fin q) =>
    U.eval (fun j => freqAngle (k j)))
  let Uselect := blockCtrlUnitary (fun (_k : Fin d → Fin 4) (l : Fin q) =>
    signedPauliUnitary (D.coeffs l) (D.paulis l))
  let Ufinal := kron3Unitary Td Wlcu⁻¹ Wsys⁻¹
  have hmid :
      ∀ (a b : SamplerIdx N d q),
        ((Uctrl⁻¹ * Uselect * Uctrl : Matrix.unitaryGroup (SamplerIdx N d q) ℂ) :
            Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) a b =
          if a.1 = b.1 ∧ a.2.1 = b.2.1 then
            ((U.eval (fun j => freqAngle (a.1 j)) :
                Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
              (signedPauliUnitary (D.coeffs a.2.1) (D.paulis a.2.1) :
                Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
              (U.eval (fun j => freqAngle (a.1 j)) :
                Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) a.2.2 b.2.2
          else 0 := by
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    simp only [Submonoid.coe_mul, coe_unitary_inv, Matrix.mul_apply]
    by_cases h12 : a1 = b1 ∧ a2 = b2
    · rcases h12 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
        · refine Finset.sum_congr rfl fun c _ => ?_
          congr 1
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
              · refine Finset.sum_congr rfl fun d' _ => ?_
                simp [Uctrl, Uselect, blockCtrlUnitary, Matrix.conjTranspose_apply]
              · intro l' _ hl'
                refine Finset.sum_eq_zero fun d' _ => ?_
                simp [Uctrl, Uselect, blockCtrlUnitary, Matrix.conjTranspose_apply, hl']
              · intro ha2; exact absurd (Finset.mem_univ a2) ha2
            · intro k' _ hk'
              rw [Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun d' _ => ?_
              simp [Uctrl, Uselect, blockCtrlUnitary, Matrix.conjTranspose_apply, hk']
            · intro ha1; exact absurd (Finset.mem_univ a1) ha1
          · simp [Uctrl, blockCtrlUnitary]
        · intro l' _ hl'
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [Uctrl, blockCtrlUnitary, hl']
        · intro ha2; exact absurd (Finset.mem_univ a2) ha2
      · intro k' _ hk'
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun c _ => ?_
        simp [Uctrl, blockCtrlUnitary, hk']
      · intro ha1; exact absurd (Finset.mem_univ a1) ha1
    · rw [ite_eq_right_iff.mpr fun h => absurd h h12]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun k' _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hkb : k' = b1 ∧ l' = b2
      · rcases hkb with ⟨rfl, rfl⟩
        have hzero : ∑ j : SamplerIdx N d q,
            (Uctrl : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ)ᴴ (a1, a2, a3) j *
              (Uselect : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) j (k', l', c) = 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun k'' _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun l'' _ => Finset.sum_eq_zero fun d' _ => ?_
          by_cases hka : k'' = a1 ∧ l'' = a2
          · have hneq : ¬(k'' = k' ∧ l'' = l') :=
              fun h => h12 ⟨hka.1.symm.trans h.1, hka.2.symm.trans h.2⟩
            simp [Uselect, blockCtrlUnitary, hneq]
          · simp [Uctrl, blockCtrlUnitary, Matrix.conjTranspose_apply, hka]
        rw [hzero, zero_mul]
      · simp [Uctrl, blockCtrlUnitary, hkb]
  have hcol_init : ∀ (k : Fin d → Fin 4) (l : Fin q) (x : Fin N → Bool),
      (Uinit : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) (k, l, x) samplerZero =
        ((2 : ℂ)⁻¹) ^ d * lcuVec l * ψ₀ x := fun k l x => by
    simp only [Uinit, kron3Unitary, Matrix.of_apply, samplerZero, coe_unitary_inv,
      Td, Wlcu, Wsys, freqTransformD_conjTranspose_col0, householderUnitary_apply_col]
  have hrow_final : ∀ (k : Fin d → Fin 4) (l : Fin q) (y : Fin N → Bool),
      (Ufinal : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ)
        (r, (0 : Fin q), fun _ => false) (k, l, y) =
        (Td : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k * lcuVec l * star (ψ₀ y) :=
    fun k l y => by
      have hlcu_star : star (lcuVec l) = lcuVec l := by dsimp only [lcuVec]; simp
      simp only [Ufinal, kron3Unitary, Matrix.of_apply, coe_unitary_inv,
        Matrix.conjTranspose_apply, Wlcu, Wsys, householderUnitary_apply_col, hlcu_star]
  have hamp :
      (modeSamplerUnitary U D hl1 ψ₀ hψ₀ : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ)
          (r, (0 : Fin q), fun _ => false) samplerZero =
        ((D.l1Norm : ℂ)⁻¹) * ∑ k : Fin d → Fin 4,
          (Td : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k * ((2 : ℂ)⁻¹ ^ d) *
            (targetFn U (pureDensity ψ₀) D.observable (fun j => freqAngle (k j)) : ℂ) := by
    have hprod_eq :
        (modeSamplerUnitary U D hl1 ψ₀ hψ₀ : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) =
          (Ufinal : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) *
            ((Uctrl⁻¹ * Uselect * Uctrl : Matrix.unitaryGroup (SamplerIdx N d q) ℂ) :
              Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) *
            (Uinit : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) := by
      simp only [modeSamplerUnitary, Ufinal, Uctrl, Uselect, Uinit, Wlcu, Wsys, Td, lcuVec,
        Submonoid.coe_mul, Matrix.mul_assoc]
    rw [hprod_eq, Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner_sum : ∀ (k : Fin d → Fin 4) (l : Fin q) (x : Fin N → Bool),
        ((Ufinal : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) *
          ((Uctrl⁻¹ * Uselect * Uctrl : Matrix.unitaryGroup (SamplerIdx N d q) ℂ) :
            Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ))
          (r, (0 : Fin q), fun _ => false) (k, l, x) =
        (Td : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k * lcuVec l *
          ∑ y : Fin N → Bool, star (ψ₀ y) *
            ((U.eval (fun j => freqAngle (k j)) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
              (signedPauliUnitary (D.coeffs l) (D.paulis l) :
                Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
              (U.eval (fun j => freqAngle (k j)) :
                Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x := fun k l x => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hrow_final, hmid]
          simp only [and_self, ↓reduceIte]; ring
        · intro l' _ hl'
          refine Finset.sum_eq_zero fun y _ => ?_
          rw [hmid]; simp [hl']
        · intro hl; exact absurd (Finset.mem_univ l) hl
      · intro k' _ hk'
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun y _ => ?_
        rw [hmid]; simp [hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [Fintype.sum_prod_type, hinner_sum, hcol_init]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlcu_sq : ∀ l : Fin q,
        lcuVec l * lcuVec l * (if D.coeffs l < 0 then (-1 : ℂ) else 1) =
          (D.l1Norm : ℂ)⁻¹ * (D.coeffs l : ℂ) := fun l => by
      dsimp only [lcuVec]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (abs_nonneg _) hl1.le)]
      have hsgn : (if D.coeffs l < 0 then (-1 : ℂ) else 1) =
          ((if D.coeffs l < 0 then (-1 : ℝ) else 1 : ℝ) : ℂ) := by split_ifs <;> simp
      rw [hsgn, ← Complex.ofReal_mul, div_mul_eq_mul_div, real_mul_sgn_eq, div_eq_inv_mul,
        Complex.ofReal_mul, Complex.ofReal_inv]
    have htr_obs :
        ∑ l : Fin q, ∑ x : Fin N → Bool,
          (Td : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k * lcuVec l *
            (∑ y : Fin N → Bool, star (ψ₀ y) *
              ((U.eval (fun j => freqAngle (k j)) :
                  Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
                (signedPauliUnitary (D.coeffs l) (D.paulis l) :
                  Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
                (U.eval (fun j => freqAngle (k j)) :
                  Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x) *
            (((2 : ℂ)⁻¹) ^ d * lcuVec l * ψ₀ x) =
        (D.l1Norm : ℂ)⁻¹ *
          ((Td : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k * ((2 : ℂ)⁻¹ ^ d) *
          (pureDensity ψ₀ * heisenbergObs U D.observable (fun j => freqAngle (k j))).trace) := by
      have hterm_l : ∀ l : Fin q,
          (∑ x : Fin N → Bool,
            (Td : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k * lcuVec l *
              (∑ y : Fin N → Bool, star (ψ₀ y) *
                ((U.eval (fun j => freqAngle (k j)) :
                    Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
                  (signedPauliUnitary (D.coeffs l) (D.paulis l) :
                    Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
                  (U.eval (fun j => freqAngle (k j)) :
                    Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x) *
              (((2 : ℂ)⁻¹) ^ d * lcuVec l * ψ₀ x)) =
          (D.l1Norm : ℂ)⁻¹ *
            ((Td : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k * ((2 : ℂ)⁻¹ ^ d)) *
            ((D.coeffs l : ℂ) *
              (pureDensity ψ₀ *
                ((U.eval (fun j => freqAngle (k j)) :
                    Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
                  pauliStringMatrix N (D.paulis l) *
                  (U.eval (fun j => freqAngle (k j)) :
                    Matrix (Fin N → Bool) (Fin N → Bool) ℂ))).trace) := fun l => by
        rw [trace_pureDensity_mul, Finset.sum_comm]
        have hsgn_mat :
            (signedPauliUnitary (D.coeffs l) (D.paulis l) :
              Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
            (if D.coeffs l < 0 then (-1 : ℂ) else 1) • pauliStringMatrix N (D.paulis l) := rfl
        simp_rw [hsgn_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hl := hlcu_sq l
        linear_combination
          ((Td : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k * ((2 : ℂ)⁻¹ ^ d) *
          star (ψ₀ y) *
          ((U.eval (fun j => freqAngle (k j)) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
            pauliStringMatrix N (D.paulis l) *
            (U.eval (fun j => freqAngle (k j)) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x *
          ψ₀ x) * hl
      simp_rw [hterm_l, ← Finset.mul_sum]
      have htrace_lin :
          (pureDensity ψ₀ * heisenbergObs U D.observable (fun j => freqAngle (k j))).trace =
          ∑ l : Fin q, (D.coeffs l : ℂ) *
            (pureDensity ψ₀ *
              ((U.eval (fun j => freqAngle (k j)) :
                  Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
                pauliStringMatrix N (D.paulis l) *
                (U.eval (fun j => freqAngle (k j)) :
                  Matrix (Fin N → Bool) (Fin N → Bool) ℂ))).trace := by
        rw [heisenbergObs_eq, PauliDecomposition.observable]
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      rw [htrace_lin]
      ring
    rw [htr_obs]
    have hρ_herm : (pureDensity ψ₀).IsHermitian := by
      ext y x; simp [pureDensity, Matrix.conjTranspose_apply, mul_comm]
    rw [trace_targetFn_eq_ofReal U hρ_herm D.observable_isHermitian]
  rw [hamp]
  simp_rw [targetFn_eq_sum_modeCoeff, Complex.ofReal_sum, Complex.ofReal_mul]
  have hswap :
      ∑ k : Fin d → Fin 4,
        (Td : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k * (2 : ℂ)⁻¹ ^ d *
        ∑ ω : FreqVec d, (modeCoeff U (pureDensity ψ₀) D.observable ω : ℂ) *
          (trigBasis ω (fun j => freqAngle (k j)) : ℂ) =
      ∑ ω : FreqVec d, (modeCoeff U (pureDensity ψ₀) D.observable ω : ℂ) *
        ∏ j : Fin d, ∑ kj : Fin 4, (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) (r j) kj *
          ((2 : ℂ)⁻¹ * (trigFactor (ω j) (freqAngle kj) : ℂ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (Td : Matrix (Fin d → Fin 4) (Fin d → Fin 4) ℂ) r k =
        ∏ j : Fin d, (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) (r j) (k j) from
      freqTransformD_apply r k]
    have h2d : ((2 : ℂ)⁻¹ ^ d) = ∏ _j : Fin d, (2 : ℂ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_fin]
    have htb : (trigBasis ω (fun j => freqAngle (k j)) : ℂ) =
        ∏ j : Fin d, (trigFactor (ω j) (freqAngle (k j)) : ℂ) := by
      rw [trigBasis_eq, Complex.ofReal_prod]
    rw [h2d, htb, ← Finset.prod_mul_distrib, mul_left_comm, ← Finset.prod_mul_distrib]
    have hprod_eq :
        ∏ j : Fin d, (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) (r j) (k j) * (2 : ℂ)⁻¹ *
          (trigFactor (ω j) (freqAngle (k j)) : ℂ) =
        ∏ j : Fin d, (freqTransform4 : Matrix (Fin 4) (Fin 4) ℂ) (r j) (k j) *
          ((2 : ℂ)⁻¹ * (trigFactor (ω j) (freqAngle (k j)) : ℂ)) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hprod_eq]
  rw [hswap]
  simp_rw [freqTransform4_mul_trigFactor]
  have hprod_eval : ∀ ω : FreqVec d,
      (∏ j : Fin d, if r j = freqModeToFin4 (ω j) then
          (if ω j = .zero then (1 : ℂ) else ((Real.sqrt 2)⁻¹ : ℂ))
        else 0) =
      if r = embedFreqVec ω then (((Real.sqrt 2)⁻¹ : ℂ) ^ hammingWeight ω) else 0 := fun ω => by
    by_cases hr : r = embedFreqVec ω
    · rw [ite_eq_left_iff.mpr fun hc => absurd hr hc]
      have heach : ∀ j : Fin d,
          (if r j = freqModeToFin4 (ω j) then
            (if ω j = .zero then (1 : ℂ) else ((Real.sqrt 2)⁻¹ : ℂ))
          else 0) = if ω j ≠ .zero then ((Real.sqrt 2)⁻¹ : ℂ) else 1 := fun j => by
        have hrj : r j = freqModeToFin4 (ω j) := congrFun hr j
        by_cases h0 : ω j = .zero <;> simp [hrj, h0]
      simp_rw [heach, ← Finset.prod_filter, Finset.prod_const, ← hammingWeight_eq]
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc hr]
      have hex : ∃ j : Fin d, r j ≠ freqModeToFin4 (ω j) := by
        by_contra hall; push Not at hall; exact hr (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  simp_rw [hprod_eval]
  by_cases hex : ∃ ω : FreqVec d, r = embedFreqVec ω
  · simp only [hex, ↓reduceDIte]
    have hω := hex.choose_spec
    rw [Finset.sum_eq_single hex.choose]
    · rw [ite_eq_left_iff.mpr fun hc => absurd hω hc]
      push_cast; ring
    · intro ω' _ hne
      have hne' : r ≠ embedFreqVec ω' := fun h =>
        hne (embedFreqVec_injective d (h.symm.trans hω))
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hex, ↓reduceDIte]
    have hzero : ∑ ω : FreqVec d,
        (modeCoeff U (pureDensity ψ₀) D.observable ω : ℂ) *
          (if r = embedFreqVec ω then ((Real.sqrt 2)⁻¹ : ℂ) ^ hammingWeight ω else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hne : r ≠ embedFreqVec ω := fun h => hex ⟨ω, h⟩
      simp [hne]
    rw [hzero, mul_zero]

/-- Exact post-selection success probability of `modeSamplerUnitary`:
$$p_{\mathrm{succ}} = \sum_r |\langle r, 0, 0 | \mathcal{A} | 0, 0, 0 \rangle|^2
  = \frac{\nu_f}{\|\bm a\|_1^2}.$$ -/
theorem modeSampler_successProb {N d q : ℕ} [NeZero q]
    (U : ParamCircuit N d) (D : PauliDecomposition N q) (hl1 : 0 < D.l1Norm)
    (ψ₀ : (Fin N → Bool) → ℂ) (hψ₀ : ∑ x : Fin N → Bool, ‖ψ₀ x‖ ^ 2 = 1) :
    ∑ r : Fin d → Fin 4,
      ‖(modeSamplerUnitary U D hl1 ψ₀ hψ₀ : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ)
        (r, 0, fun _ => false) samplerZero‖ ^ 2 =
      secondMoment (targetFn U (pureDensity ψ₀) D.observable) / D.l1Norm ^ 2 := by
  simp_rw [modeSampler_good_amplitude]
  let emb : FreqVec d ↪ (Fin d → Fin 4) := ⟨embedFreqVec, embedFreqVec_injective d⟩
  have hsub :
      ∑ r : Fin d → Fin 4,
        ‖if h : ∃ ω : FreqVec d, r = embedFreqVec ω then
          ((D.l1Norm⁻¹ * ((Real.sqrt 2)⁻¹ ^ hammingWeight h.choose) *
            modeCoeff U (pureDensity ψ₀) D.observable h.choose : ℝ) : ℂ)
        else 0‖ ^ 2 =
      ∑ r ∈ Finset.univ.map emb,
        ‖if h : ∃ ω : FreqVec d, r = embedFreqVec ω then
          ((D.l1Norm⁻¹ * ((Real.sqrt 2)⁻¹ ^ hammingWeight h.choose) *
            modeCoeff U (pureDensity ψ₀) D.observable h.choose : ℝ) : ℂ)
        else 0‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
    have hnot : ¬∃ ω : FreqVec d, r = embedFreqVec ω := by
      rintro ⟨ω, rfl⟩; exact hr (Finset.mem_map.mpr ⟨ω, Finset.mem_univ ω, rfl⟩)
    simp [hnot]
  rw [hsub, Finset.sum_map, secondMoment_targetFn, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hex : ∃ ω' : FreqVec d, emb ω = embedFreqVec ω' := ⟨ω, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : hex.choose = ω := embedFreqVec_injective d hex.choose_spec.symm
  rw [hch, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, inv_pow,
    ← pow_mul, mul_comm (hammingWeight ω) 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Normalized post-selected state prepared by `modeSamplerUnitary` equals
$|\psi_{\mathsf q}\rangle = \sum_{\bomega \in \Lambda} s_{\bomega} \sqrt{p(\bomega)}
|\bomega\rangle$ with $s_{\bomega} \in \{-1, +1\}$ (Section 2.2, L303–304). -/
theorem modeSampler_normalized_state {N d q : ℕ} [NeZero q]
    (U : ParamCircuit N d) (D : PauliDecomposition N q) (hl1 : 0 < D.l1Norm)
    (ψ₀ : (Fin N → Bool) → ℂ) (hψ₀ : ∑ x : Fin N → Bool, ‖ψ₀ x‖ ^ 2 = 1)
    (hν : 0 < secondMoment (targetFn U (pureDensity ψ₀) D.observable)) (ω : FreqVec d) :
    let pSucc := secondMoment (targetFn U (pureDensity ψ₀) D.observable) / D.l1Norm ^ 2
    let sgn : ℝ := if modeCoeff U (pureDensity ψ₀) D.observable ω < 0 then -1 else 1
    ((Real.sqrt pSucc : ℂ)⁻¹) *
      (modeSamplerUnitary U D hl1 ψ₀ hψ₀ : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ)
        (embedFreqVec ω, 0, fun _ => false) samplerZero =
      ((sgn * Real.sqrt
        (modeProb (unifBoxMeasure d) U (pureDensity ψ₀) D.observable ω) : ℝ) : ℂ) := by
  dsimp only
  rw [modeSampler_good_amplitude]
  have hex : ∃ ω' : FreqVec d, embedFreqVec ω = embedFreqVec ω' := ⟨ω, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : hex.choose = ω := embedFreqVec_injective d hex.choose_spec.symm
  rw [hch, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have hsum_eq :
      ∑ ω' : FreqVec d, modeWeight (unifBoxMeasure d) U (pureDensity ψ₀) D.observable ω' =
        secondMoment (targetFn U (pureDensity ψ₀) D.observable) :=
    sum_modeWeight_unif U (pureDensity ψ₀) D.observable
  have hmp : modeProb (unifBoxMeasure d) U (pureDensity ψ₀) D.observable ω =
      (2 : ℝ)⁻¹ ^ hammingWeight ω * modeCoeff U (pureDensity ψ₀) D.observable ω ^ 2 /
        secondMoment (targetFn U (pureDensity ψ₀) D.observable) := by
    rw [modeProb_eq, hsum_eq, ite_eq_right_iff.mpr fun h => absurd h hν.not_ge, modeWeight_unif]
  rw [hmp]
  have hp_sqrt :
      Real.sqrt (secondMoment (targetFn U (pureDensity ψ₀) D.observable) / D.l1Norm ^ 2) =
        Real.sqrt (secondMoment (targetFn U (pureDensity ψ₀) D.observable)) / D.l1Norm := by
    rw [Real.sqrt_div hν.le, Real.sqrt_sq hl1.le]
  have hsqrt_pow_inv : Real.sqrt ((2 : ℝ)⁻¹ ^ hammingWeight ω) =
      (Real.sqrt 2)⁻¹ ^ hammingWeight ω := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, ← pow_mul,
      mul_comm (hammingWeight ω) 2, pow_mul, inv_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num)]
  have hmode_sqrt :
      Real.sqrt ((2 : ℝ)⁻¹ ^ hammingWeight ω *
        modeCoeff U (pureDensity ψ₀) D.observable ω ^ 2 /
        secondMoment (targetFn U (pureDensity ψ₀) D.observable)) =
      ((Real.sqrt 2)⁻¹ ^ hammingWeight ω) * |modeCoeff U (pureDensity ψ₀) D.observable ω| /
        Real.sqrt (secondMoment (targetFn U (pureDensity ψ₀) D.observable)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
      hsqrt_pow_inv]
  rw [hp_sqrt, hmode_sqrt, inv_div]
  have hν_sqrt_ne : Real.sqrt (secondMoment (targetFn U (pureDensity ψ₀) D.observable)) ≠ 0 :=
    (Real.sqrt_pos.mpr hν).ne'
  have hsgn_eq : (if modeCoeff U (pureDensity ψ₀) D.observable ω < 0 then (-1 : ℝ) else 1) *
      |modeCoeff U (pureDensity ψ₀) D.observable ω| =
      modeCoeff U (pureDensity ψ₀) D.observable ω := by
    rw [mul_comm]; exact real_mul_sgn_eq _
  have hl1_ne : D.l1Norm ≠ 0 := hl1.ne'
  field_simp [hl1_ne, hν_sqrt_ne]
  linarith [hsgn_eq]

/-! ### 4. Amplitude amplification (2D invariant-subspace rotation and expected query bound) -/

/-- Phase-flip reflection $S_P = I - 2 \Pi_P$ on a decidable predicate `P : ι → Prop`. -/
noncomputable def phaseFlipUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun i => if P i then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y]
      · by_cases hP : P y <;> simp [hP]
      · intro k _ hky; simp [Ne.symm hky]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · rw [ite_eq_right_iff.mpr fun h => absurd h hyx]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hyk : y = k
      · subst hyk; simp [Ne.symm hyx]
      · simp [hyk]⟩

/-- Amplitude-amplification iterate $Q = -\mathcal{A} S_0 \mathcal{A}^\dagger S_{\mathrm{good}}$
(Brassard–Høyer–Mosca–Tapp). -/
noncomputable def ampAmpIterate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (i₀ : ι) (good : ι → Prop) [DecidablePred good] :
    Matrix.unitaryGroup ι ℂ :=
  let negOne : Matrix.unitaryGroup ι ℂ :=
    ⟨(-1 : ℂ) • (1 : Matrix ι ι ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      simp⟩
  negOne * A * phaseFlipUnitary (fun i => i = i₀) * A⁻¹ * phaseFlipUnitary good

private theorem ampAmpIterate_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (i₀ : ι) (good : ι → Prop) [DecidablePred good]
    (v : ι → ℂ) :
    let ψ : ι → ℂ := fun i => (A : Matrix ι ι ℂ) i i₀
    let sv : ι → ℂ := fun i => if good i then -v i else v i
    (ampAmpIterate A i₀ good : Matrix ι ι ℂ) *ᵥ v =
      fun i => (2 * ∑ j : ι, star (ψ j) * sv j) * ψ i - sv i := by
  dsimp only
  let ψ : ι → ℂ := fun i => (A : Matrix ι ι ℂ) i i₀
  let sv : ι → ℂ := fun i => if good i then -v i else v i
  have hSgood : (phaseFlipUnitary good : Matrix ι ι ℂ) *ᵥ v = sv := by
    funext i
    simp only [Matrix.mulVec, dotProduct, phaseFlipUnitary, Matrix.diagonal_apply, sv]
    rw [Finset.sum_eq_single i]
    · by_cases hg : good i <;> simp [hg]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hAA : (A : Matrix ι ι ℂ) * (A : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp A.2
  have hS0 :
      (((-1 : ℂ) • (1 : Matrix ι ι ℂ)) * (A : Matrix ι ι ℂ) *
        (phaseFlipUnitary (fun i => i = i₀) : Matrix ι ι ℂ) * (A : Matrix ι ι ℂ)ᴴ) =
      Matrix.of (fun y x => 2 * ψ y * star (ψ x)) - 1 := by
    ext y x
    have hdiag : (phaseFlipUnitary (fun i => i = i₀) : Matrix ι ι ℂ) =
        1 - Matrix.of (fun a b => if a = i₀ ∧ b = i₀ then (2 : ℂ) else 0) := by
      ext a b
      simp only [phaseFlipUnitary, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply]
      by_cases hab : a = b
      · subst hab; by_cases ha : a = i₀ <;> simp [ha]; norm_num
      · have hnot : ¬(a = i₀ ∧ b = i₀) := fun h => hab (h.1.trans h.2.symm)
        simp [hab, hnot]
    have hA_rank1 :
        (A : Matrix ι ι ℂ) * Matrix.of (fun a b => if a = i₀ ∧ b = i₀ then (2 : ℂ) else 0) *
          (A : Matrix ι ι ℂ)ᴴ =
        Matrix.of fun y x => 2 * ψ y * star (ψ x) := by
      ext y' x'
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, ψ]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · simp only [and_self, ↓reduceIte]; ring
        · intro a _ ha; simp [ha]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · intro b _ hb
        have hz : ∑ a : ι, (A : Matrix ι ι ℂ) y' a * (if a = i₀ ∧ b = i₀ then (2 : ℂ) else 0) =
            0 := Finset.sum_eq_zero fun a _ => by simp [hb]
        rw [hz, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hcalc :
        ((-1 : ℂ) • (1 : Matrix ι ι ℂ)) * (A : Matrix ι ι ℂ) *
          (phaseFlipUnitary (fun i => i = i₀) : Matrix ι ι ℂ) * (A : Matrix ι ι ℂ)ᴴ =
        Matrix.of (fun y x => 2 * ψ y * star (ψ x)) - 1 := by
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      simp only [Matrix.one_mul, neg_one_smul, Matrix.neg_mul]
      rw [hAA, hA_rank1]
      ext a b; simp; ring
    exact congrFun (congrFun hcalc y) x
  have hQ : (ampAmpIterate A i₀ good : Matrix ι ι ℂ) =
      (Matrix.of (fun y x => 2 * ψ y * star (ψ x)) - 1) *
        (phaseFlipUnitary good : Matrix ι ι ℂ) := by
    have heq : (ampAmpIterate A i₀ good : Matrix ι ι ℂ) =
        (((-1 : ℂ) • (1 : Matrix ι ι ℂ)) * (A : Matrix ι ι ℂ) *
          (phaseFlipUnitary (fun i => i = i₀) : Matrix ι ι ℂ) * (A : Matrix ι ι ℂ)ᴴ) *
        (phaseFlipUnitary good : Matrix ι ι ℂ) := by
      simp [ampAmpIterate, Submonoid.coe_mul, star_eq_conjTranspose, Matrix.mul_assoc]
    rw [heq, hS0]
  rw [hQ, ← Matrix.mulVec_mulVec, hSgood, Matrix.sub_mulVec, Matrix.one_mulVec]
  funext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact 2D rotation formula for $r$ rounds of amplitude amplification:
for $p = \sum_{i \in \mathrm{good}} |\psi_i|^2 \in (0, 1]$ and $\theta = \arcsin(\sqrt{p})$,
the good component of $Q^r |\psi\rangle$ is scaled by $\sin((2r+1)\theta)/\sqrt{p}$, so its
success probability is $\sin^2((2r+1)\theta)$ and the conditional distribution over good
outcomes is unchanged. -/
theorem ampAmp_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (i₀ : ι) (good : ι → Prop) [DecidablePred good]
    {p : ℝ} (hp_eq : p = ∑ i : ι, if good i then ‖(A : Matrix ι ι ℂ) i i₀‖ ^ 2 else 0)
    (hp_pos : 0 < p) (hp_lt : p < 1) :
    let θ := Real.arcsin (Real.sqrt p)
    ∀ r : ℕ, ∀ i : ι,
      (((ampAmpIterate A i₀ good ^ r * A : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) i i₀) =
        if good i then
          ((Real.sin ((2 * r + 1 : ℝ) * θ) / Real.sqrt p : ℝ) : ℂ) * (A : Matrix ι ι ℂ) i i₀
        else
          ((Real.cos ((2 * r + 1 : ℝ) * θ) / Real.sqrt (1 - p) : ℝ) : ℂ) *
            (A : Matrix ι ι ℂ) i i₀ := by
  intro θ
  let ψ : ι → ℂ := fun i => (A : Matrix ι ι ℂ) i i₀
  have hψ_norm : ∑ i : ι, ‖ψ i‖ ^ 2 = 1 := by
    have hAA' : (A : Matrix ι ι ℂ)ᴴ * (A : Matrix ι ι ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp A.2
    have h := congrFun (congrFun hAA' i₀) i₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have hre := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsb_pos : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1mp_pos
  have hsp_le : Real.sqrt p ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hp_lt.le
  have hsin_θ : Real.sin θ = Real.sqrt p :=
    Real.sin_arcsin (by linarith [hsp_pos]) hsp_le
  have hcos_θ : Real.cos θ = Real.sqrt (1 - p) := by
    rw [Real.cos_arcsin, Real.sq_sqrt hp_pos.le]
  have hgood_sum : ∑ j : ι, (if good j then star (ψ j) * ψ j else 0) = (p : ℂ) := by
    rw [hp_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hg : good j
    · simp only [hg, ↓reduceIte, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rfl
    · simp [hg]
  have hbad_sum : ∑ j : ι, (if good j then 0 else star (ψ j) * ψ j) = ((1 - p : ℝ) : ℂ) := by
    have hall : ∑ j : ι, star (ψ j) * ψ j = 1 := by
      have hterm : ∀ j : ι, star (ψ j) * ψ j = ((‖ψ j‖ ^ 2 : ℝ) : ℂ) := fun j => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      simp_rw [hterm, ← Complex.ofReal_sum, hψ_norm, Complex.ofReal_one]
    have hsplit : ∑ j : ι, star (ψ j) * ψ j =
        (∑ j : ι, if good j then star (ψ j) * ψ j else 0) +
        (∑ j : ι, if good j then 0 else star (ψ j) * ψ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by by_cases hg : good j <;> simp [hg]
    rw [hall, hgood_sum] at hsplit
    push_cast
    linear_combination -hsplit
  intro r
  induction r with
  | zero =>
    intro i
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add, one_mul,
      hsin_θ, hcos_θ, div_self hsp_pos.ne', div_self hsb_pos.ne', Complex.ofReal_one, one_mul]
    by_cases hg : good i <;> simp [hg]
  | succ r ih =>
    let v : ι → ℂ := fun i =>
      (((ampAmpIterate A i₀ good ^ r * A : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) i i₀)
    have hstep : ∀ i : ι,
        (((ampAmpIterate A i₀ good ^ (r + 1) * A : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) i i₀) =
          ((ampAmpIterate A i₀ good : Matrix ι ι ℂ) *ᵥ v) i := fun i => by
      have hpow : ampAmpIterate A i₀ good ^ (r + 1) * A =
          ampAmpIterate A i₀ good * (ampAmpIterate A i₀ good ^ r * A) := by
        rw [pow_succ', mul_assoc]
      rw [hpow, Submonoid.coe_mul, Matrix.mul_apply]
      rfl
    intro i
    rw [hstep i, ampAmpIterate_mulVec]
    set φ : ℝ := (2 * (r : ℝ) + 1) * θ
    have hdot :
        ∑ j : ι, star (ψ j) * (if good j then -v j else v j) =
          ((Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ : ℝ) : ℂ) := by
      have hterm : ∀ j : ι,
          star (ψ j) * (if good j then -v j else v j) =
            -((Real.sin φ / Real.sqrt p : ℝ) : ℂ) *
              (if good j then star (ψ j) * ψ j else 0) +
            ((Real.cos φ / Real.sqrt (1 - p) : ℝ) : ℂ) *
              (if good j then 0 else star (ψ j) * ψ j) := fun j => by
        have hvj := ih j
        by_cases hg : good j
        · simp only [hg, ↓reduceIte, mul_zero, add_zero] at hvj ⊢
          dsimp only [v]; rw [hvj]; ring
        · simp only [hg, ↓reduceIte, mul_zero, zero_add] at hvj ⊢
          dsimp only [v]; rw [hvj]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hgood_sum, hbad_sum]
      rw [hsin_θ, hcos_θ]
      have h1 : (Real.sin φ / Real.sqrt p) * p = Real.sin φ * Real.sqrt p := by
        have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
        field_simp [hsp_pos.ne']; rw [hsq]
      have h2 : (Real.cos φ / Real.sqrt (1 - p)) * (1 - p) = Real.cos φ * Real.sqrt (1 - p) := by
        have hsq : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt h1mp_pos.le
        field_simp [hsb_pos.ne']; rw [hsq]
      have hcast :
          -(((Real.sin φ / Real.sqrt p : ℝ) : ℂ)) * (p : ℂ) +
            (((Real.cos φ / Real.sqrt (1 - p) : ℝ) : ℂ)) * ((1 - p : ℝ) : ℂ) =
          ((-(Real.sin φ / Real.sqrt p * p) +
            Real.cos φ / Real.sqrt (1 - p) * (1 - p) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, h1, h2]
      congr 1; ring
    rw [hdot]
    have hφ_next : (2 * ((r + 1 : ℕ) : ℝ) + 1) * θ = φ + 2 * θ := by
      dsimp only [φ]; push_cast; ring
    rw [hφ_next]
    have hv_i := ih i
    by_cases hg : good i
    · simp only [hg, ↓reduceIte] at hv_i ⊢
      dsimp only [v]; rw [hv_i]
      have htrig :
          2 * (Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ) + Real.sin φ / Real.sqrt p =
            Real.sin (φ + 2 * θ) / Real.sqrt p := by
        rw [← hsin_θ, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
        have hcs := Real.sin_sq_add_cos_sq θ
        have hsne : Real.sin θ ≠ 0 := by rw [hsin_θ]; exact hsp_pos.ne'
        field_simp [hsne]
        linear_combination -(2 * Real.sin φ) * hcs
      have hcast :
          (2 * ((Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ : ℝ) : ℂ)) * ψ i -
            -(((Real.sin φ / Real.sqrt p : ℝ) : ℂ) * ψ i) =
          (((2 * (Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ) +
            Real.sin φ / Real.sqrt p : ℝ) : ℂ)) * ψ i := by
        push_cast; ring
      rw [hcast, htrig]
    · simp only [hg, ↓reduceIte] at hv_i ⊢
      dsimp only [v]; rw [hv_i]
      have htrig :
          2 * (Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ) -
            Real.cos φ / Real.sqrt (1 - p) =
            Real.cos (φ + 2 * θ) / Real.sqrt (1 - p) := by
        rw [← hcos_θ, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul']
        have hcs := Real.sin_sq_add_cos_sq θ
        have hcne : Real.cos θ ≠ 0 := by rw [hcos_θ]; exact hsb_pos.ne'
        field_simp [hcne]
        linear_combination Real.cos φ * hcs
      have hcast :
          (2 * ((Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ : ℝ) : ℂ)) * ψ i -
            (((Real.cos φ / Real.sqrt (1 - p) : ℝ) : ℂ) * ψ i) =
          (((2 * (Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ) -
            Real.cos φ / Real.sqrt (1 - p) : ℝ) : ℂ)) * ψ i := by
        push_cast; ring
      rw [hcast, htrig]

/-- Amplitude amplification boosts any positive success probability $p \in (0, 1]$ to at least
$1/2$ in $r \le \frac{\pi}{4\sqrt{p}}$ rounds, preserving the exact conditional distribution on
good outcomes and giving expected query cost $\le (2 + \pi) / \sqrt{p}$ per draw. -/
theorem exists_ampAmp_rounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (i₀ : ι) (good : ι → Prop) [DecidablePred good]
    {p : ℝ} (hp_eq : p = ∑ i : ι, if good i then ‖(A : Matrix ι ι ℂ) i i₀‖ ^ 2 else 0)
    (hp_pos : 0 < p) (hp_le1 : p ≤ 1) :
    ∃ r : ℕ,
      (r : ℝ) ≤ Real.pi / (4 * Real.sqrt p) ∧
      (1 / 2 : ℝ) ≤
        (∑ i : ι, if good i then
          ‖(((ampAmpIterate A i₀ good ^ r * A : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) i i₀)‖ ^ 2
        else 0) ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ i : ι, good i →
        (((ampAmpIterate A i₀ good ^ r * A : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) i i₀) =
          (c : ℂ) * (A : Matrix ι ι ℂ) i i₀ := by
  by_cases hp_half : 1 / 2 ≤ p
  · refine ⟨0, ?_, ?_, 1, one_ne_zero, ?_⟩
    · simp only [Nat.cast_zero]; positivity
    · simpa [pow_zero, one_mul, ← hp_eq] using hp_half
    · intro i _; simp
  · push Not at hp_half
    have hp_lt1 : p < 1 := by linarith
    let θ := Real.arcsin (Real.sqrt p)
    have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hsp_lt : Real.sqrt p < Real.sqrt (1 / 2) :=
      Real.sqrt_lt_sqrt hp_pos.le hp_half
    have hsqrt_half : Real.sqrt (1 / 2) = Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]; exact (Real.sq_sqrt (by norm_num)).symm
    have hθ_pos : 0 < θ := by
      rw [show θ = Real.arcsin (Real.sqrt p) from rfl, Real.arcsin_pos]
      exact hsp_pos
    have hθ_lt : θ < Real.pi / 4 := by
      have h1 : Real.arcsin (Real.sqrt p) < Real.arcsin (Real.sin (Real.pi / 4)) :=
        Real.arcsin_lt_arcsin (by linarith [hsp_pos]) (by linarith [hsp_lt, hsqrt_half])
          (by rw [← hsqrt_half, Real.sqrt_le_one]; norm_num)
      rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
    let r : ℕ := Nat.floor (Real.pi / (4 * θ))
    have hr_le : (r : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
    have hr_gt : Real.pi / (4 * θ) - 1 < (r : ℝ) := by
      have h := Nat.lt_floor_add_one (Real.pi / (4 * θ))
      linarith
    have hsin_le_θ : Real.sqrt p ≤ θ := by
      have hsin_eq : Real.sin θ = Real.sqrt p :=
        Real.sin_arcsin (by linarith [hsp_pos]) (by rw [Real.sqrt_le_one]; exact hp_le1)
      rw [← hsin_eq]
      exact Real.sin_le hθ_pos.le
    have hr_bound : (r : ℝ) ≤ Real.pi / (4 * Real.sqrt p) := by
      refine hr_le.trans ?_
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    set α : ℝ := (2 * (r : ℝ) + 1) * θ
    have hα_ge : Real.pi / 4 ≤ α := by
      have h1 : 2 * (Real.pi / (4 * θ) - 1) * θ + θ < α := by
        dsimp only [α]; nlinarith
      have h2 : 2 * (Real.pi / (4 * θ) - 1) * θ + θ = Real.pi / 2 - θ := by
        field_simp [hθ_pos.ne']; ring
      linarith
    have hα_le : α ≤ 3 * Real.pi / 4 := by
      have h1 : α ≤ 2 * (Real.pi / (4 * θ)) * θ + θ := by
        dsimp only [α]; nlinarith
      have h2 : 2 * (Real.pi / (4 * θ)) * θ + θ = Real.pi / 2 + θ := by
        field_simp [hθ_pos.ne']; ring
      linarith
    have hsin_α_ge : Real.sqrt (1 / 2) ≤ Real.sin α := by
      rw [hsqrt_half]
      by_cases hmid : α ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hα_ge
      · push Not at hmid
        rw [← Real.sin_pi_sub α]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith)
    have hsin_sq_ge : 1 / 2 ≤ Real.sin α ^ 2 := by
      have hsq : Real.sqrt (1 / 2) ^ 2 ≤ Real.sin α ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsin_α_ge 2
      rwa [Real.sq_sqrt (by norm_num)] at hsq
    have hsin_ne : Real.sin α ≠ 0 := by
      have hpos : 0 < Real.sin α := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hsin_α_ge
      exact hpos.ne'
    have happly := ampAmp_pow_apply A i₀ good hp_eq hp_pos hp_lt1 r
    refine ⟨r, hr_bound, ?_, Real.sin α / Real.sqrt p, div_ne_zero hsin_ne hsp_pos.ne', ?_⟩
    · have hsum_amp :
          (∑ i : ι, if good i then
            ‖(((ampAmpIterate A i₀ good ^ r * A : Matrix.unitaryGroup ι ℂ) :
              Matrix ι ι ℂ) i i₀)‖ ^ 2
          else 0) = (Real.sin α / Real.sqrt p) ^ 2 * p := by
        rw [hp_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hg : good i
        · simp only [hg, ↓reduceIte]
          rw [happly i, ite_eq_left_iff.mpr fun hc => absurd hg hc, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, ← hp_eq]
        · simp [hg]
      rw [hsum_amp, div_pow, Real.sq_sqrt hp_pos.le, div_mul_cancel₀ _ hp_pos.ne']
      exact hsin_sq_ge
    · intro i hg
      rw [happly i, ite_eq_left_iff.mpr fun hc => absurd hg hc]

/-- Complete quantum mode-sampler theorem (Section 2.2, L302–304 & Theorem 2):
for any circuit $U \in \mathsf{Arc}(N, d)$, $q$-sparse Pauli observable $O = \sum_{l=1}^q a_l P_l$,
and pure initial state $\rho_0 = |\psi_0\rangle\langle\psi_0|$ with $\nu_f > 0$, there is an
amplitude-amplified unitary using $r \le \frac{\pi \|\bm a\|_1}{4\sqrt{\nu_f}}$ iterates
(each of gate cost $c_{\mathrm{step}} = qN + G$) whose measurement post-selected on
$(0_{\mathrm{lcu}}, 0_{\mathrm{sys}})$ succeeds with probability $p_{\mathrm{amp}} \ge 1/2$,
produces exact mode probabilities $p(\bomega)$, and achieves expected total gate cost
$\le (2 + \pi)(qN + G) m_f \|\bm a\|_1 / \sqrt{\nu_f}$ for $m_f$ independent draws. -/
theorem quantum_mode_sampler_complexity {N d q : ℕ} [NeZero q]
    (U : ParamCircuit N d) (D : PauliDecomposition N q) (hl1 : 0 < D.l1Norm)
    (ψ₀ : (Fin N → Bool) → ℂ) (hψ₀ : ∑ x : Fin N → Bool, ‖ψ₀ x‖ ^ 2 = 1)
    (hν : 0 < secondMoment (targetFn U (pureDensity ψ₀) D.observable))
    (hν_le : secondMoment (targetFn U (pureDensity ψ₀) D.observable) ≤ D.l1Norm ^ 2)
    (G m_f : ℕ) :
    let good : SamplerIdx N d q → Prop := fun s => s.2.1 = 0 ∧ s.2.2 = (fun _ => false)
    let A := modeSamplerUnitary U D hl1 ψ₀ hψ₀
    ∃ r : ℕ,
      let Aamp := ampAmpIterate A samplerZero good ^ r * A
      let pAmp := ∑ s : SamplerIdx N d q,
        if good s then
          ‖(Aamp : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) s samplerZero‖ ^ 2
        else 0
      (1 / 2 : ℝ) ≤ pAmp ∧
      (∀ ω : FreqVec d,
        ‖(Aamp : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ)
          (embedFreqVec ω, (0 : Fin q), fun _ => false) samplerZero‖ ^ 2 / pAmp =
          modeProb (unifBoxMeasure d) U (pureDensity ψ₀) D.observable ω) ∧
      ((m_f : ℝ) * (1 / pAmp) * ((2 * r + 1 : ℝ) * ((q * N + G : ℕ) : ℝ)) ≤
        (2 + Real.pi) * ((q * N + G : ℕ) : ℝ) * (m_f : ℝ) *
          D.l1Norm / Real.sqrt (secondMoment (targetFn U (pureDensity ψ₀) D.observable))) := by
  intro good A
  set ν := secondMoment (targetFn U (pureDensity ψ₀) D.observable)
  let pSucc : ℝ := ν / D.l1Norm ^ 2
  have hp_pos : 0 < pSucc := div_pos hν (sq_pos_of_pos hl1)
  have hp_le1 : pSucc ≤ 1 := (div_le_one (sq_pos_of_pos hl1)).mpr hν_le
  have hp_eq : pSucc = ∑ s : SamplerIdx N d q,
      if good s then
        ‖(A : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) s samplerZero‖ ^ 2
      else 0 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ r : Fin d → Fin 4,
        (∑ p2 : Fin q × (Fin N → Bool),
          if good (r, p2) then
            ‖(A : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) (r, p2) samplerZero‖ ^ 2
          else 0) =
        ‖(A : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ)
          (r, (0 : Fin q), fun _ => false) samplerZero‖ ^ 2 := fun r => by
      rw [Finset.sum_eq_single ((0 : Fin q), fun _ => false)]
      · simp [good]
      · intro p2 _ hp2
        have hnot : ¬good (r, p2) := by
          rintro ⟨h1, h2⟩; exact hp2 (Prod.ext h1 h2)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    exact (modeSampler_successProb U D hl1 ψ₀ hψ₀).symm
  obtain ⟨r, hr_bound, hpAmp_ge, c, hc_ne, hscale⟩ :=
    exists_ampAmp_rounds A samplerZero good hp_eq hp_pos hp_le1
  refine ⟨r, hpAmp_ge, ?_, ?_⟩
  · intro ω
    have hpAmp_eq :
        (∑ s : SamplerIdx N d q,
          if good s then
            ‖((ampAmpIterate A samplerZero good ^ r * A :
                Matrix.unitaryGroup (SamplerIdx N d q) ℂ) :
              Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) s samplerZero‖ ^ 2
          else 0) = c ^ 2 * pSucc := by
      rw [hp_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hg : good s
      · simp only [hg, ↓reduceIte]
        rw [hscale s hg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp [hg]
    have hgood_ω : good (embedFreqVec ω, (0 : Fin q), fun _ => false) := ⟨rfl, rfl⟩
    rw [hscale _ hgood_ω, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      hpAmp_eq, mul_div_mul_left _ _ (pow_ne_zero 2 hc_ne)]
    have hnorm_st := modeSampler_normalized_state U D hl1 ψ₀ hψ₀ hν ω
    have hnsq := congrArg (fun z : ℂ => ‖z‖ ^ 2) hnorm_st
    simp only [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnsq
    have hsgn_sq : (if modeCoeff U (pureDensity ψ₀) D.observable ω < 0 then (-1 : ℝ) else 1) ^ 2 =
        1 := by split_ifs <;> norm_num
    have hmp_nn : 0 ≤ modeProb (unifBoxMeasure d) U (pureDensity ψ₀) D.observable ω := by
      rw [modeProb_eq, sum_modeWeight_unif, ite_eq_right_iff.mpr fun h => absurd h hν.not_ge]
      exact div_nonneg (modeWeight_nonneg _ _ _ _ _) hν.le
    rw [inv_pow, sq_abs, Real.sq_sqrt (div_nonneg hν.le (sq_nonneg _)), hsgn_sq, one_mul,
      Real.sq_sqrt hmp_nn, inv_mul_eq_div] at hnsq
    exact hnsq
  · set pAmp := ∑ s : SamplerIdx N d q,
      if good s then
        ‖((ampAmpIterate A samplerZero good ^ r * A :
            Matrix.unitaryGroup (SamplerIdx N d q) ℂ) :
          Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) s samplerZero‖ ^ 2
      else 0
    have hpAmp_pos : 0 < pAmp := by linarith
    have hinv_le : 1 / pAmp ≤ 2 := by
      rw [div_le_iff₀ hpAmp_pos]; linarith
    have hsp_eq : Real.sqrt pSucc = Real.sqrt ν / D.l1Norm := by
      dsimp only [pSucc]; rw [Real.sqrt_div hν.le, Real.sqrt_sq hl1.le]
    have hinv_sp : 1 / Real.sqrt pSucc = D.l1Norm / Real.sqrt ν := by
      rw [hsp_eq, one_div_div]
    have h1_le_inv_sp : 1 ≤ D.l1Norm / Real.sqrt ν := by
      rw [one_le_div (Real.sqrt_pos.mpr hν)]
      have := Real.sqrt_le_sqrt hν_le
      rwa [Real.sqrt_sq hl1.le] at this
    have h2r1 : (2 * (r : ℝ) + 1) ≤ (1 + Real.pi / 2) * (D.l1Norm / Real.sqrt ν) := by
      have hr2 : (r : ℝ) ≤ (Real.pi / 4) * (D.l1Norm / Real.sqrt ν) := by
        calc
          (r : ℝ) ≤ Real.pi / (4 * Real.sqrt pSucc) := hr_bound
          _ = (Real.pi / 4) * (1 / Real.sqrt pSucc) := by ring
          _ = (Real.pi / 4) * (D.l1Norm / Real.sqrt ν) := by rw [hinv_sp]
      linarith
    have hcost_nn : 0 ≤ ((q * N + G : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmf_nn : 0 ≤ (m_f : ℝ) := Nat.cast_nonneg _
    calc
      (m_f : ℝ) * (1 / pAmp) * ((2 * (r : ℝ) + 1) * ((q * N + G : ℕ) : ℝ))
        ≤ (m_f : ℝ) * 2 * (((1 + Real.pi / 2) * (D.l1Norm / Real.sqrt ν)) *
            ((q * N + G : ℕ) : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hmf_nn)
            (mul_le_mul_of_nonneg_right h2r1 hcost_nn) (by positivity) (by positivity)
      _ = (2 + Real.pi) * ((q * N + G : ℕ) : ℝ) * (m_f : ℝ) * D.l1Norm / Real.sqrt ν := by ring

end Papers.arxiv_2608_02325
