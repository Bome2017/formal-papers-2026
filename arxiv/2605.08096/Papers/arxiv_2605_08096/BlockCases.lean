module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Srdjan Stefanović, "Additive
   preservers of mutual strong Birkhoff-James orthogonality on finite-dimensional
   $C^\ast$-algebras", arXiv:2605.08096, https://arxiv.org/abs/2605.08096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma and Srdjan Stefanović,
"Additive preservers of mutual strong Birkhoff-James orthogonality on finite-dimensional
C*-algebras", arXiv:2605.08096 (v1), https://arxiv.org/abs/2605.08096.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2605_08096/README.md.
-/

public import Papers.arxiv_2605_08096.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Rat

/-!
# Low-Dimensional and Two-Block Cases of Mutual Strong BJ Preservers

This module formalizes the low-dimensional abelian and two-block structural lemmas for additive
preservers of mutual strong Birkhoff--James orthogonality on finite-dimensional complex
$C^*$-algebras (`arXiv:2605.08096v1`, Subsections 3.1--3.3):

* **Additive circle-isometry characterization**: any additive map $\varphi \colon \mathbb{C} \to
  \mathbb{C}$ bounded by $|\varphi(1)|$ on the closed unit disk and having constant modulus
  $|\varphi(1)|$ on the unit circle is either $z \mapsto \varphi(1) z$ or
  $z \mapsto \varphi(1) \overline{z}$.
* **Abelian multi-block case $\mathbb{C}^k$ ($k \ge 3$)**: any surjective coordinatewise additive
  preserver $\Phi = (\varphi_1, \dots, \varphi_k)$ of mutual strong Birkhoff--James orthogonality
  on $\mathbb{C}^k$ (and equivalently on $\prod_{i=1}^k M_{n_i}(\mathbb{C})$ with $n_i = 1$) has
  the form $\Phi(x) = \gamma u x^\dagger$ for some $\gamma > 0$, unitary $u$, and coordinatewise
  conjugation selector $J$.
* **Mixed scalar-matrix block case $\mathbb{C} \times M_m(\mathbb{C})$ ($m \ge 2$)**: if
  $(z, A) \mapsto (\varphi_1(z), A Q)$ preserves mutual strong Birkhoff--James orthogonality for
  an additive map $\varphi_1$ and invertible $Q \in M_m(\mathbb{C})$, then $Q$ is a positive real
  multiple of a unitary matrix, $\varphi_1$ is either $z \mapsto \varphi_1(1) z$ or
  $z \mapsto \varphi_1(1) \overline{z}$, and $\|Q\| = |\varphi_1(1)|$.
* **Matrix-matrix two-block case $M_{m_1}(\mathbb{C}) \times M_{m_2}(\mathbb{C})$
  ($m_1, m_2 \ge 2$)**: if $(A_1, A_2) \mapsto (A_1 Q_1, A_2 Q_2)$ preserves mutual strong
  Birkhoff--James orthogonality for invertible $Q_1, Q_2$, then both $Q_1$ and $Q_2$ are positive
  real multiples of unitary matrices and $\|Q_1\| = \|Q_2\|$.

## Main declarations

* `apply_eq_mul_or_mul_star_of_norm_le_and_norm_eq`: an additive map on $\mathbb{C}$
  bounded by $\|\varphi(1)\|$ on the unit disk and attaining $\|\varphi(1)\|$ on the unit circle is
  $z \mapsto \varphi(1) z$ or $z \mapsto \varphi(1) \overline{z}$.
* `exists_smul_unitary_conj_of_coord_preservesMutualStrongBJ`: classification of
  surjective coordinatewise additive mutual strong Birkhoff--James preservers on $\mathbb{C}^k$
  for $k \ge 3$.
* `exists_smul_unitary_blockDagger_of_coord_preservesMutualStrongBJ`: $1 \times 1$
  matrix-block corollary on $\prod_{i : \mathrm{Fin}\,k} M_{n_i}(\mathbb{C})$ with $k \ge 3$ and
  $n_i = 1$.
* `exists_smul_unitary_and_apply_eq_of_preservesMutualStrongBJ_prod_complex_matrix`:
  two-block preserver lemma on $\mathbb{C} \times M_m(\mathbb{C})$ for $m \ge 2$.
* `exists_smul_unitary_and_norm_eq_of_preservesMutualStrongBJ_prod_matrix`: two-block
  preserver lemma on $M_{m_1}(\mathbb{C}) \times M_{m_2}(\mathbb{C})$ for $m_1, m_2 \ge 2$.

## Source correspondence

* Source: Bojan Kuzma and Srdjan Stefanović, *Additive preservers of mutual strong Birkhoff-James
  orthogonality on finite-dimensional $C^*$-algebras*, `arXiv:2605.08096v1`.
* Subsection 3.1, Lemma 3.6:
  `apply_eq_mul_or_mul_star_of_norm_le_and_norm_eq`,
  `exists_smul_unitary_conj_of_coord_preservesMutualStrongBJ`,
  `exists_smul_unitary_blockDagger_of_coord_preservesMutualStrongBJ`.
* Subsection 3.2, Lemma 3.7:
  `exists_smul_unitary_and_apply_eq_of_preservesMutualStrongBJ_prod_complex_matrix`.
* Subsection 3.3, Lemma 3.8:
  `exists_smul_unitary_and_norm_eq_of_preservesMutualStrongBJ_prod_matrix`.
-/

@[expose] public section

namespace Papers.arxiv_2605_08096

open CStarAlgebra Matrix

/-! ### Additive Circle-Isometry Helper -/

section AdditiveCircle

private lemma continuous_of_norm_le_apply_one {φ : ℂ →+ ℂ}
    (hle : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖φ z‖ ≤ ‖φ 1‖) : Continuous φ := by
  rw [Metric.continuous_iff]
  intro b ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (‖φ 1‖ / ε)
  let n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdiv_lt : ‖φ 1‖ / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : ‖φ 1‖ / ε < (n : ℝ) := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    rwa [div_lt_iff₀ hε, mul_comm] at h1
  refine ⟨1 / (n : ℝ), by positivity, fun a hab ↦ ?_⟩
  rw [dist_eq_norm] at hab ⊢
  have hnorm_le : ‖n • (a - b)‖ ≤ 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
    have hlt : (n : ℝ) * ‖a - b‖ < (n : ℝ) * (1 / (n : ℝ)) :=
      mul_lt_mul_of_pos_left hab hn_pos
    rw [mul_one_div_cancel hn_pos.ne'] at hlt
    exact hlt.le
  have hφ_le : ‖φ (n • (a - b))‖ ≤ ‖φ 1‖ := hle _ hnorm_le
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, map_sub] at hφ_le
  have hdist_le : ‖φ a - φ b‖ ≤ ‖φ 1‖ / (n : ℝ) := by
    rwa [le_div_iff₀ hn_pos, mul_comm]
  exact hdist_le.trans_lt hdiv_lt

private lemma apply_ofReal_mul_of_continuous {φ : ℂ →+ ℂ} (hcont : Continuous φ)
    (z₀ : ℂ) (r : ℝ) : φ ((r : ℂ) * z₀) = (r : ℂ) * φ z₀ := by
  have hint : ∀ k : ℤ, φ ((k : ℂ) * z₀) = (k : ℂ) * φ z₀ := fun k ↦ by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  have hrat : ∀ q : ℚ, φ ((q : ℂ) * z₀) = (q : ℂ) * φ z₀ := fun q ↦ by
    have hden_ne : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    apply mul_left_cancel₀ hden_ne
    have h1 : (q.den : ℂ) * φ ((q : ℂ) * z₀) = φ ((q.num : ℂ) * z₀) := by
      rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, ← mul_assoc]
      congr 1
      have hq : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
        exact_mod_cast Rat.den_mul_eq_num q
      rw [hq]
    have h2 : (q.den : ℂ) * ((q : ℂ) * φ z₀) = (q.num : ℂ) * φ z₀ := by
      rw [← mul_assoc]
      congr 1
      exact_mod_cast Rat.den_mul_eq_num q
    rw [h1, h2, hint q.num]
  let f : ℝ → ℂ := fun t ↦ φ ((t : ℂ) * z₀)
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) * φ z₀
  have hf : Continuous f := hcont.comp (Complex.continuous_ofReal.mul continuous_const)
  have hg : Continuous g := Complex.continuous_ofReal.mul continuous_const
  have heq : f = g :=
    Rat.denseRange_cast.equalizer hf hg (funext fun q ↦ by
      change φ (((q : ℝ) : ℂ) * z₀) = ((q : ℝ) : ℂ) * φ z₀
      simpa using hrat q)
  exact congrFun heq r

private lemma apply_re_add_im_of_continuous {φ : ℂ →+ ℂ} (hcont : Continuous φ) (z : ℂ) :
    φ z = (z.re : ℂ) * φ 1 + (z.im : ℂ) * φ Complex.I := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [map_add, apply_ofReal_mul_of_continuous hcont Complex.I z.im]
  have hre : φ (z.re : ℂ) = (z.re : ℂ) * φ 1 := by
    simpa using apply_ofReal_mul_of_continuous hcont 1 z.re
  rw [hre]

/-- If an additive map `φ : ℂ →+ ℂ` satisfies `‖φ z‖ ≤ ‖φ 1‖` on the closed unit disk and
`‖φ z‖ = ‖φ 1‖` on the unit circle, then `φ` is either multiplication by `φ 1` or complex
conjugation followed by multiplication by `φ 1`. -/
theorem apply_eq_mul_or_mul_star_of_norm_le_and_norm_eq {φ : ℂ →+ ℂ}
    (hle : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖φ z‖ ≤ ‖φ 1‖)
    (heq : ∀ z : ℂ, ‖z‖ = 1 → ‖φ z‖ = ‖φ 1‖) :
    (∀ z : ℂ, φ z = φ 1 * z) ∨ (∀ z : ℂ, φ z = φ 1 * star z) := by
  have hcont : Continuous φ := continuous_of_norm_le_apply_one hle
  have hexp : ∀ z : ℂ, φ z = (z.re : ℂ) * φ 1 + (z.im : ℂ) * φ Complex.I :=
    apply_re_add_im_of_continuous hcont
  by_cases h0 : φ 1 = 0
  · left
    have hI0 : φ Complex.I = 0 := by
      have hnorm : ‖φ Complex.I‖ = 0 := by
        rw [heq Complex.I Complex.norm_I, h0, norm_zero]
      exact norm_eq_zero.mp hnorm
    intro z
    rw [hexp z, h0, hI0]
    ring
  · have hnorm1_pos : 0 < ‖φ 1‖ := norm_pos_iff.mpr h0
    let w : ℂ := φ Complex.I / φ 1
    have hw_mul : φ Complex.I = φ 1 * w := by
      dsimp [w]
      rw [mul_div_cancel₀ _ h0]
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_div, heq Complex.I Complex.norm_I, div_self hnorm1_pos.ne']
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have hnsq : Complex.normSq w = 1 := by
        rw [Complex.normSq_eq_norm_sq, hw_norm, one_pow]
      rw [Complex.normSq_apply] at hnsq
      nlinarith
    let c : ℝ := 1 / Real.sqrt 2
    have hc_pos : 0 < c := by positivity
    let u : ℂ := (c : ℂ) + (c : ℂ) * Complex.I
    have hu_norm : ‖u‖ = 1 := by
      have hnsq : Complex.normSq u = 1 := by
        have hre : u.re = c := by simp [u]
        have him : u.im = c := by simp [u]
        rw [Complex.normSq_apply, hre, him]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        dsimp [c]
        field_simp
        linarith
      rw [Complex.norm_def, hnsq, Real.sqrt_one]
    have hφu : φ u = (c : ℂ) * φ 1 * (1 + w) := by
      have hre : u.re = c := by simp [u]
      have him : u.im = c := by simp [u]
      rw [hexp u, hre, him, hw_mul]
      ring
    have h1w_norm : ‖1 + w‖ = Real.sqrt 2 := by
      have hnorm_eq : ‖φ u‖ = ‖φ 1‖ := heq u hu_norm
      rw [hφu, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at hnorm_eq
      have hc1w : c * ‖1 + w‖ = 1 := by
        apply mul_left_cancel₀ hnorm1_pos.ne'
        linarith
      dsimp [c] at hc1w
      have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp at hc1w
      linarith
    have h1w_sq : (1 + w.re) ^ 2 + w.im ^ 2 = 2 := by
      have hnsq : Complex.normSq (1 + w) = 2 := by
        rw [Complex.normSq_eq_norm_sq, h1w_norm, Real.sq_sqrt zero_le_two]
      rw [Complex.normSq_apply] at hnsq
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at hnsq
      nlinarith
    have hw_re : w.re = 0 := by nlinarith
    have hw_im_sq : w.im ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hw_im_sq with hw_im | hw_im
    · left
      have hwI : w = Complex.I := by
        apply Complex.ext <;> simp [hw_re, hw_im]
      intro z
      rw [hexp z, hw_mul, hwI]
      calc
        (z.re : ℂ) * φ 1 + (z.im : ℂ) * (φ 1 * Complex.I) =
            φ 1 * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by ring
        _ = φ 1 * z := by rw [Complex.re_add_im]
    · right
      have hwI : w = -Complex.I := by
        apply Complex.ext <;> simp [hw_re, hw_im]
      intro z
      rw [hexp z, hw_mul, hwI]
      have hstar : (z.re : ℂ) - (z.im : ℂ) * Complex.I = star z := by
        apply Complex.ext <;> simp
      calc
        (z.re : ℂ) * φ 1 + (z.im : ℂ) * (φ 1 * -Complex.I) =
            φ 1 * ((z.re : ℂ) - (z.im : ℂ) * Complex.I) := by ring
        _ = φ 1 * star z := by rw [hstar]

end AdditiveCircle

/-! ### Subsection 3.1: Abelian Multi-Block Case $\mathbb{C}^k$ ($k \ge 3$) -/

section CaseComplexPi

private lemma norm_coord_apply_le_of_ne {k : ℕ} (hk : 3 ≤ k) (φ : Fin k → ℂ →+ ℂ)
    (hΦ : PreservesMutualStrongBJ (fun (x : Fin k → ℂ) i ↦ φ i (x i)))
    (z : ℂ) {i j l : Fin k} (hij : i ≠ j) (hli : l ≠ i) :
    ‖φ l z‖ ≤ ‖φ j z‖ := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let Φ : (Fin k → ℂ) → (Fin k → ℂ) := fun x m ↦ φ m (x m)
  let a : Fin k → ℂ := fun m ↦ if m = i then 0 else z
  let b : Fin k → ℂ := fun m ↦ if m = j then 0 else z
  have ha_norm : ‖a‖ = ‖z‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun m ↦ ?_
      by_cases hm : m = i <;> simp [a, hm]
    · simpa [a, hij.symm] using norm_le_pi_norm a j
  have hb_norm : ‖b‖ = ‖z‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun m ↦ ?_
      by_cases hm : m = j <;> simp [b, hm]
    · simpa [b, hij] using norm_le_pi_norm b i
  have hab : IsMutualStrongBirkhoffOrthogonal a b := by
    rw [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_pi_iff,
      isStrongBirkhoffOrthogonal_pi_iff]
    refine ⟨⟨j, ?_, ?_⟩, ⟨i, ?_, ?_⟩⟩
    · simp [a, hij.symm, ha_norm]
    · simp [b]
    · simp [b, hij, hb_norm]
    · simp [a]
  have hΦab : IsStrongBirkhoffOrthogonal (Φ a) (Φ b) :=
    ((preservesMutualStrongBJ_iff.mp hΦ) hab).1
  obtain ⟨m, hm_norm, hm_orth⟩ := isStrongBirkhoffOrthogonal_pi_iff.mp hΦab
  have hmax_le : ‖Φ a‖ ≤ ‖φ j z‖ := by
    rw [← hm_norm]
    rcases isStrongBirkhoffOrthogonal_complex_iff.mp hm_orth with hm0 | hm0
    · simp [hm0]
    · by_cases hmj : m = j
      · subst hmj
        simp [Φ, a, hij.symm]
      · have hφm0 : φ m z = 0 := by simpa [Φ, b, hmj] using hm0
        by_cases hmi : m = i
        · subst hmi
          simp [Φ, a]
        · simp [Φ, a, hmi, hφm0]
  calc
    ‖φ l z‖ = ‖Φ a l‖ := by simp [Φ, a, hli]
    _ ≤ ‖Φ a‖ := norm_le_pi_norm (Φ a) l
    _ ≤ ‖φ j z‖ := hmax_le

private lemma norm_coord_apply_eq {k : ℕ} (hk : 3 ≤ k) (φ : Fin k → ℂ →+ ℂ)
    (hΦ : PreservesMutualStrongBJ (fun (x : Fin k → ℂ) i ↦ φ i (x i)))
    (z : ℂ) (j₁ j₂ : Fin k) :
    ‖φ j₁ z‖ = ‖φ j₂ z‖ := by
  by_cases hj : j₁ = j₂
  · subst hj
    rfl
  · have hcard_lt : ({j₁, j₂} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      have hle : ({j₁, j₂} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, -, hi_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_notMem
    exact le_antisymm
      (norm_coord_apply_le_of_ne hk φ hΦ z hi_notMem.2 (Ne.symm hi_notMem.1))
      (norm_coord_apply_le_of_ne hk φ hΦ z hi_notMem.1 (Ne.symm hi_notMem.2))

private lemma norm_coord_apply_le_of_norm_le {k : ℕ} (hk : 3 ≤ k) (φ : Fin k → ℂ →+ ℂ)
    (hΦ : PreservesMutualStrongBJ (fun (x : Fin k → ℂ) i ↦ φ i (x i)))
    {z w : ℂ} (hwz : ‖w‖ ≤ ‖z‖) (i j : Fin k) :
    ‖φ i w‖ ≤ ‖φ j z‖ := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let Φ : (Fin k → ℂ) → (Fin k → ℂ) := fun x m ↦ φ m (x m)
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  have h02 : i₀ ≠ i₂ := by intro h; have hv := congrArg Fin.val h; simp [i₀, i₂] at hv
  have h12 : i₁ ≠ i₂ := by intro h; have hv := congrArg Fin.val h; simp [i₁, i₂] at hv
  let a : Fin k → ℂ := fun m ↦ if m = i₀ then z else if m = i₁ then w else 0
  let b : Fin k → ℂ := fun m ↦ if m = i₀ then 0 else w
  have ha_norm : ‖a‖ = ‖z‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun m ↦ ?_
      by_cases hm0 : m = i₀
      · simp [a, hm0]
      · by_cases hm1 : m = i₁
        · subst hm1
          simp [a, h01.symm, hwz]
        · simp [a, hm0, hm1]
    · simpa [a] using norm_le_pi_norm a i₀
  have hb_norm : ‖b‖ = ‖w‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun m ↦ ?_
      by_cases hm0 : m = i₀ <;> simp [b, hm0]
    · simpa [b, h02.symm] using norm_le_pi_norm b i₂
  have hab : IsMutualStrongBirkhoffOrthogonal a b := by
    rw [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_pi_iff,
      isStrongBirkhoffOrthogonal_pi_iff]
    refine ⟨⟨i₀, ?_, ?_⟩, ⟨i₂, ?_, ?_⟩⟩
    · simp [a, ha_norm]
    · simp [b]
    · simp [b, h02.symm, hb_norm]
    · simp [a, h02.symm, h12.symm]
  have hΦab : IsStrongBirkhoffOrthogonal (Φ a) (Φ b) :=
    ((preservesMutualStrongBJ_iff.mp hΦ) hab).1
  obtain ⟨m, hm_norm, hm_orth⟩ := isStrongBirkhoffOrthogonal_pi_iff.mp hΦab
  have hmax_le : ‖Φ a‖ ≤ ‖φ i₀ z‖ := by
    rw [← hm_norm]
    rcases isStrongBirkhoffOrthogonal_complex_iff.mp hm_orth with hm0 | hm0
    · simp [hm0]
    · by_cases hm_i₀ : m = i₀
      · subst hm_i₀
        simp [Φ, a]
      · by_cases hm_i₁ : m = i₁
        · subst hm_i₁
          have hφw0 : φ i₁ w = 0 := by simpa [Φ, b, h01.symm] using hm0
          simp [Φ, a, h01.symm, hφw0]
        · simp [Φ, a, hm_i₀, hm_i₁]
  have h10 : ‖φ i₁ w‖ ≤ ‖φ i₀ z‖ := by
    calc
      ‖φ i₁ w‖ = ‖Φ a i₁‖ := by simp [Φ, a, h01.symm]
      _ ≤ ‖Φ a‖ := norm_le_pi_norm (Φ a) i₁
      _ ≤ ‖φ i₀ z‖ := hmax_le
  rw [norm_coord_apply_eq hk φ hΦ w i i₁, norm_coord_apply_eq hk φ hΦ z j i₀]
  exact h10

private lemma exists_smul_unitary_conj_of_exists_ne_zero {k : ℕ} (hk : 3 ≤ k)
    (φ : Fin k → ℂ →+ ℂ)
    (hne : ∃ x : Fin k → ℂ, (fun i ↦ φ i (x i)) ≠ 0)
    (hΦ : PreservesMutualStrongBJ (fun (x : Fin k → ℂ) i ↦ φ i (x i))) :
    ∃ (γ : ℝ) (u : unitary (Fin k → ℂ)) (J : Finset (Fin k)),
      0 < γ ∧ ∀ (x : Fin k → ℂ) (i : Fin k),
        φ i (x i) = γ • ((u : Fin k → ℂ) i * if i ∈ J then x i else star (x i)) := by
  classical
  have hdichot : ∀ i : Fin k,
      (∀ z : ℂ, φ i z = φ i 1 * z) ∨ (∀ z : ℂ, φ i z = φ i 1 * star z) := fun i ↦ by
    refine apply_eq_mul_or_mul_star_of_norm_le_and_norm_eq
      (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · exact norm_coord_apply_le_of_norm_le hk φ hΦ (by simpa using hz) i i
    · exact le_antisymm
        (norm_coord_apply_le_of_norm_le hk φ hΦ (by simp [hz]) i i)
        (norm_coord_apply_le_of_norm_le hk φ hΦ (by simp [hz]) i i)
  let i₀ : Fin k := ⟨0, by omega⟩
  let γ : ℝ := ‖φ i₀ 1‖
  have hnorm_eq : ∀ i : Fin k, ‖φ i 1‖ = γ := fun i ↦ norm_coord_apply_eq hk φ hΦ 1 i i₀
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro h0
    obtain ⟨x, hx⟩ := hne
    apply hx
    ext i
    have hφ1 : φ i 1 = 0 := norm_eq_zero.mp ((hnorm_eq i).trans h0.symm)
    rcases hdichot i with hi | hi <;> simp [hi (x i), hφ1]
  let u_val : Fin k → ℂ := fun i ↦ (γ⁻¹ : ℝ) • φ i 1
  have hu_mem : u_val ∈ unitary (Fin k → ℂ) := by
    rw [Unitary.mem_iff]
    have hunit_coord : ∀ i : Fin k, star (u_val i) * u_val i = 1 := fun i ↦ by
      have hnorm_one : ‖u_val i‖ = 1 := by
        change ‖(γ⁻¹ : ℝ) • φ i 1‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), hnorm_eq i,
          inv_mul_cancel₀ hγ_pos.ne']
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_one,
        one_pow, Complex.ofReal_one]
    refine ⟨?_, ?_⟩
    · ext i
      exact hunit_coord i
    · ext i
      simpa [mul_comm] using hunit_coord i
  let u : unitary (Fin k → ℂ) := ⟨u_val, hu_mem⟩
  let J : Finset (Fin k) := Finset.univ.filter fun i ↦ ∀ z : ℂ, φ i z = φ i 1 * z
  refine ⟨γ, u, J, hγ_pos, fun x i ↦ ?_⟩
  have hγu : γ • (u : Fin k → ℂ) i = φ i 1 := by
    change γ • ((γ⁻¹ : ℝ) • φ i 1) = φ i 1
    rw [smul_smul, mul_inv_cancel₀ hγ_pos.ne', one_smul]
  rw [← smul_mul_assoc, hγu]
  by_cases hi : i ∈ J
  · simp only [hi, ↓reduceIte]
    exact (Finset.mem_filter.mp hi).2 (x i)
  · simp only [hi, ↓reduceIte]
    have hnot : ¬ ∀ z : ℂ, φ i z = φ i 1 * z := fun hall ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall⟩)
    exact (hdichot i).resolve_left hnot (x i)

/-- If `3 ≤ k` and a coordinatewise additive surjection `fun x i ↦ φ i (x i)` on `Fin k → ℂ`
preserves mutual strong Birkhoff--James orthogonality, then there exist `γ > 0`, a unitary
`u : unitary (Fin k → ℂ)`, and a finite set `J : Finset (Fin k)` such that
`φ i (x i) = γ • (u i * if i ∈ J then x i else star (x i))` for all `x` and `i`. -/
theorem exists_smul_unitary_conj_of_coord_preservesMutualStrongBJ {k : ℕ} (hk : 3 ≤ k)
    (φ : Fin k → ℂ →+ ℂ)
    (hsurj : Function.Surjective (fun (x : Fin k → ℂ) i ↦ φ i (x i)))
    (hΦ : PreservesMutualStrongBJ (fun (x : Fin k → ℂ) i ↦ φ i (x i))) :
    ∃ (γ : ℝ) (u : unitary (Fin k → ℂ)) (J : Finset (Fin k)),
      0 < γ ∧ ∀ (x : Fin k → ℂ) (i : Fin k),
        φ i (x i) = γ • ((u : Fin k → ℂ) i * if i ∈ J then x i else star (x i)) := by
  obtain ⟨x, hx⟩ := hsurj 1
  have hne : ∃ y : Fin k → ℂ, (fun i ↦ φ i (y i)) ≠ 0 := by
    refine ⟨x, ?_⟩
    change (fun i ↦ φ i (x i)) = 1 at hx
    rw [hx]
    intro h10
    have h0 := congrFun h10 ⟨0, by omega⟩
    simp at h0
  exact exists_smul_unitary_conj_of_exists_ne_zero hk φ hne hΦ

end CaseComplexPi

open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

/-! ### $1 \times 1$ Matrix-Block Corollary -/

section CaseMatrixOnePi

private lemma fin_eq_zero_of_eq_one {m : ℕ} (hm : m = 1) (r : Fin m) :
    r = ⟨0, hm ▸ Nat.zero_lt_one⟩ := by
  ext
  have := r.2
  omega

private lemma finset_univ_eq_singleton_of_eq_one {m : ℕ} (hm : m = 1) :
    (Finset.univ : Finset (Fin m)) = {⟨0, hm ▸ Nat.zero_lt_one⟩} := by
  ext t
  simp [fin_eq_zero_of_eq_one hm t]

private def piComplexStarAlgEquivMatrixOfEqOne {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ i : Fin k, n i = 1) :
    (Fin k → ℂ) ≃⋆ₐ[ℂ] ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ where
  toFun x i := Matrix.of fun _ _ ↦ x i
  invFun A i := A i ⟨0, hn i ▸ Nat.zero_lt_one⟩ ⟨0, hn i ▸ Nat.zero_lt_one⟩
  left_inv _ := rfl
  right_inv A := by
    funext i
    ext r s
    rw [fin_eq_zero_of_eq_one (hn i) r, fin_eq_zero_of_eq_one (hn i) s]
    rfl
  map_mul' x y := by
    funext i
    ext r s
    simp [Matrix.mul_apply, finset_univ_eq_singleton_of_eq_one (hn i)]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' x := by
    funext i
    ext r s
    simp

/-- Coordinatewise $1 \times 1$ matrix-block form of the abelian multi-block lemma: if `3 ≤ k`,
`n i = 1` for every `i : Fin k`, and `fun A i ↦ Ψ i (A i)` is a surjective coordinatewise additive
preserver of mutual strong Birkhoff--James orthogonality on
`∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ`, then it has the form
`fun A ↦ γ • ((u : _) * blockDagger J A)` for some `γ > 0`, unitary `u`, and `J : Set (Fin k)`. -/
theorem exists_smul_unitary_blockDagger_of_coord_preservesMutualStrongBJ {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ i : Fin k, n i = 1)
    (Ψ : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ →+ Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (hsurj : Function.Surjective
      (fun (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ) i ↦ Ψ i (A i)))
    (hΨ : PreservesMutualStrongBJ
      (fun (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ) i ↦ Ψ i (A i))) :
    ∃ (γ : ℝ) (u : unitary (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)) (J : Set (Fin k)),
      0 < γ ∧ ∀ A, (fun i ↦ Ψ i (A i)) = γ • ((u : _) * blockDagger J A) := by
  let e := piComplexStarAlgEquivMatrixOfEqOne hn
  let r₀ : ∀ i : Fin k, Fin (n i) := fun i ↦ ⟨0, hn i ▸ Nat.zero_lt_one⟩
  let toMat : ∀ i : Fin k, ℂ →+ Matrix (Fin (n i)) (Fin (n i)) ℂ := fun i ↦
    AddMonoidHom.mk' (fun z ↦ Matrix.of fun _ _ ↦ z) (fun _ _ ↦ rfl)
  let fromMat : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ →+ ℂ := fun i ↦
    AddMonoidHom.mk' (fun M ↦ M (r₀ i) (r₀ i)) (fun _ _ ↦ rfl)
  let φ : Fin k → ℂ →+ ℂ := fun i ↦ (fromMat i).comp ((Ψ i).comp (toMat i))
  have hconj : (fun (x : Fin k → ℂ) i ↦ φ i (x i)) =
      e.symm ∘ (fun (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ) i ↦ Ψ i (A i)) ∘ e := rfl
  have hφ_surj : Function.Surjective (fun (x : Fin k → ℂ) i ↦ φ i (x i)) := by
    rw [hconj]
    exact e.symm.surjective.comp (hsurj.comp e.surjective)
  have hφ_pres : PreservesMutualStrongBJ (fun (x : Fin k → ℂ) i ↦ φ i (x i)) := by
    rw [hconj]
    exact (preservesMutualStrongBJ_starAlgEquiv_conj_iff e).mpr hΨ
  obtain ⟨γ, u₀, J, hγ, hform⟩ :=
    exists_smul_unitary_conj_of_coord_preservesMutualStrongBJ hk φ hφ_surj hφ_pres
  have hu_mem : e (u₀ : Fin k → ℂ) ∈ unitary (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) := by
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩
    · rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem u₀.2, map_one]
    · rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem u₀.2, map_one]
  refine ⟨γ, ⟨e (u₀ : Fin k → ℂ), hu_mem⟩, (J : Set (Fin k)), hγ, fun A ↦ ?_⟩
  have hA_eq : e (e.symm A) = A := e.apply_symm_apply A
  have hΨA : (fun i ↦ Ψ i (A i)) = e (fun i ↦ φ i (e.symm A i)) := by
    conv_lhs => rw [← hA_eq]
    exact (e.apply_symm_apply (fun i ↦ Ψ i (e (e.symm A) i))).symm
  rw [hΨA]
  funext i
  ext r s
  rw [fin_eq_zero_of_eq_one (hn i) r, fin_eq_zero_of_eq_one (hn i) s]
  change φ i (e.symm A i) =
    γ • (∑ t : Fin (n i), (u₀ : Fin k → ℂ) i * blockDagger (J : Set (Fin k)) A i t (r₀ i))
  rw [finset_univ_eq_singleton_of_eq_one (hn i), Finset.sum_singleton]
  have hspec := hform (e.symm A) i
  have he_symm : e.symm A i = A i (r₀ i) (r₀ i) := rfl
  rw [hspec, he_symm]
  change γ • ((u₀ : Fin k → ℂ) i * _) =
    γ • ((u₀ : Fin k → ℂ) i * blockDagger (J : Set (Fin k)) A i (r₀ i) (r₀ i))
  by_cases hi : i ∈ J
  · have hi_set : i ∈ (J : Set (Fin k)) := hi
    simp only [hi, ↓reduceIte, blockDagger_apply_of_mem A hi_set]
  · have hi_set : i ∉ (J : Set (Fin k)) := hi
    simp only [hi, ↓reduceIte, blockDagger_apply_of_notMem A hi_set]
    rfl

end CaseMatrixOnePi

/-! ### Shared Matrix Helpers for Two-Block Cases -/

section TwoBlockHelpers

private lemma exists_unit_orthogonal {m : ℕ} (hm : 2 ≤ m) (x : EuclideanSpace ℂ (Fin m)) :
    ∃ y : EuclideanSpace ℂ (Fin m), ‖y‖ = 1 ∧ star x.ofLp ⬝ᵥ y.ofLp = 0 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  have hsingle : ∀ i : Fin m, (EuclideanSpace.single i (1 : ℂ)).ofLp = Pi.single i 1 :=
    fun _ ↦ rfl
  by_cases hzero : x.ofLp i₀ = 0 ∧ x.ofLp i₁ = 0
  · refine ⟨EuclideanSpace.single i₀ 1, by simp, ?_⟩
    rw [hsingle i₀, dotProduct_single, mul_one, Pi.star_apply, hzero.1, star_zero]
  · push Not at hzero
    let v : EuclideanSpace ℂ (Fin m) :=
      (-star (x.ofLp i₁)) • EuclideanSpace.single i₀ 1 +
        star (x.ofLp i₀) • EuclideanSpace.single i₁ 1
    have hv_orth : star x.ofLp ⬝ᵥ v.ofLp = 0 := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, hsingle i₀, hsingle i₁,
        dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
      simp only [mul_one, Pi.star_apply, smul_eq_mul]
      ring
    have hv_ne : v ≠ 0 := by
      intro hv0
      by_cases hx0 : x.ofLp i₀ = 0
      · have hx1 : x.ofLp i₁ ≠ 0 := hzero hx0
        have hcoord := congrFun (congrArg WithLp.ofLp hv0) i₀
        simp [v, h01, hx1] at hcoord
      · have hcoord := congrFun (congrArg WithLp.ofLp hv0) i₁
        simp [v, h01.symm, hx0] at hcoord
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨(‖v‖⁻¹ : ℝ) • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    · rw [WithLp.ofLp_smul, dotProduct_smul, hv_orth, smul_zero]

private lemma norm_ketBra_self_mul {m : ℕ} {x : EuclideanSpace ℂ (Fin m)} (hx : ‖x‖ = 1)
    (Q : Matrix (Fin m) (Fin m) ℂ) :
    ‖ketBra x.ofLp x.ofLp * Q‖ = ‖toEuclideanLin Qᴴ x‖ := by
  rw [ketBra_mul]
  have hvec : Qᴴ *ᵥ x.ofLp = (toEuclideanLin Qᴴ x).ofLp := rfl
  rw [hvec, l2_opNorm_ketBra, hx, one_mul]

private lemma isMutualStrongBirkhoffOrthogonal_ketBra_self_of_dotProduct_eq_zero {m : ℕ}
    {x y : EuclideanSpace ℂ (Fin m)} (hxy : star x.ofLp ⬝ᵥ y.ofLp = 0) :
    CStarAlgebra.IsMutualStrongBirkhoffOrthogonal
      (ketBra x.ofLp x.ofLp) (ketBra y.ofLp y.ofLp) := by
  apply isMutualStrongBirkhoffOrthogonal_of_conjTranspose_mul_eq_zero
  rw [ketBra_conjTranspose, ketBra_mul_ketBra, hxy, zero_smul]

private lemma norm_eq_and_exists_smul_unitary_of_norm_conjTranspose_apply_eq {m : ℕ}
    (hm : 1 ≤ m) {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : IsUnit Q) {μ : ℝ}
    (hunit : ∀ x : EuclideanSpace ℂ (Fin m), ‖x‖ = 1 → ‖toEuclideanLin Qᴴ x‖ = μ) :
    ‖Q‖ = μ ∧
      ∃ (μ' : ℝ) (V : unitary (Matrix (Fin m) (Fin m) ℂ)),
        0 < μ' ∧ Q = μ' • (V : Matrix (Fin m) (Fin m) ℂ) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let x₀ : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
  have hμ_nonneg : 0 ≤ μ := by
    rw [← hunit x₀ hx₀]
    exact norm_nonneg _
  let T := toEuclideanCLM (n := Fin m) (𝕜 := ℂ) Qᴴ
  have hT_norm_apply : ∀ y : EuclideanSpace ℂ (Fin m), ‖T y‖ = μ * ‖y‖ := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let u : EuclideanSpace ℂ (Fin m) := (‖y‖⁻¹ : ℝ) • y
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hTu : ‖T u‖ = μ := hunit u hu_norm
      have hTu_eq : ‖T u‖ = ‖y‖⁻¹ * ‖T y‖ := by
        dsimp [u]
        rw [T.map_smul_of_tower, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)]
      rw [hTu_eq, inv_mul_eq_iff_eq_mul₀ hy_pos.ne', mul_comm] at hTu
      exact hTu
  have hQ_norm : ‖Q‖ = μ := by
    have hstar : ‖Q‖ = ‖Qᴴ‖ := by
      simpa [Matrix.star_eq_conjTranspose] using (norm_star Q).symm
    rw [hstar, ← l2_opNorm_toEuclideanCLM]
    refine le_antisymm ?_ ?_
    · exact T.opNorm_le_bound hμ_nonneg fun y ↦ (hT_norm_apply y).le
    · have hle := T.le_opNorm x₀
      rw [hT_norm_apply x₀, hx₀, mul_one, mul_one] at hle
      exact hle
  have hQ_ne : Q ≠ 0 := hQ.ne_zero
  have hμ_pos : 0 < μ := by
    rw [← hQ_norm]
    exact norm_pos_iff.mpr hQ_ne
  let W : Matrix (Fin m) (Fin m) ℂ := μ⁻¹ • Q
  have hW_conj : Wᴴ = μ⁻¹ • Qᴴ := by
    ext i j
    simp [W, Complex.real_smul]
  let TW := toEuclideanCLM (n := Fin m) (𝕜 := ℂ) Wᴴ
  have hTW_isom : ∀ y : EuclideanSpace ℂ (Fin m), ‖TW y‖ = ‖y‖ := by
    intro y
    have hsmul : TW y = μ⁻¹ • T y := by
      apply WithLp.ofLp_injective
      ext i
      simp [TW, T, ofLp_toEuclideanCLM, hW_conj, mulVec, dotProduct, Complex.real_smul,
        Finset.mul_sum, mul_assoc]
    rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le), hT_norm_apply y,
      inv_mul_cancel_left₀ hμ_pos.ne']
  let li : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m) :=
    { toLinearMap := TW.toLinearMap
      norm_map' := hTW_isom }
  have hWW : W * Wᴴ = 1 := by
    apply toEuclideanLin.injective
    ext1 x
    apply ext_inner_right ℂ
    intro y
    have hisom : ⟪TW x, TW y⟫_ℂ = ⟪x, y⟫_ℂ := li.inner_map_map x y
    rw [← ContinuousLinearMap.adjoint_inner_left] at hisom
    have hadj : ContinuousLinearMap.adjoint TW (TW x) =
        toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (W * Wᴴ) x := by
      change (star (toEuclideanCLM (n := Fin m) (𝕜 := ℂ) Wᴴ) *
        toEuclideanCLM (n := Fin m) (𝕜 := ℂ) Wᴴ) x = _
      rw [← map_star, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose, ← map_mul]
    rw [hadj] at hisom
    change ⟪toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (W * Wᴴ) x, y⟫_ℂ =
      ⟪toEuclideanCLM (n := Fin m) (𝕜 := ℂ) 1 x, y⟫_ℂ
    rw [map_one, one_apply_eq_self]
    exact hisom
  have hWW_left : Wᴴ * W = 1 := by
    rcases hQ with ⟨u, hu⟩
    let uW : (Matrix (Fin m) (Fin m) ℂ)ˣ :=
      { val := μ⁻¹ • (u : Matrix (Fin m) (Fin m) ℂ)
        inv := μ • (↑u⁻¹ : Matrix (Fin m) (Fin m) ℂ)
        val_inv := by
          rw [smul_mul_smul_comm, inv_mul_cancel₀ hμ_pos.ne', one_smul, Units.mul_inv]
        inv_val := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hμ_pos.ne', one_smul, Units.inv_mul] }
    have huW : (uW : Matrix (Fin m) (Fin m) ℂ) = W := by
      change μ⁻¹ • (u : Matrix (Fin m) (Fin m) ℂ) = μ⁻¹ • Q
      rw [hu]
    have hinv : Wᴴ = ↑uW⁻¹ := by
      calc
        Wᴴ = 1 * Wᴴ := (one_mul _).symm
        _ = (↑uW⁻¹ * (uW : Matrix (Fin m) (Fin m) ℂ)) * Wᴴ := by rw [Units.inv_mul]
        _ = ↑uW⁻¹ * (W * Wᴴ) := by rw [huW, mul_assoc]
        _ = ↑uW⁻¹ := by rw [hWW, mul_one]
    rw [hinv, ← huW, Units.inv_mul]
  have hW_mem : W ∈ unitary (Matrix (Fin m) (Fin m) ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    exact ⟨hWW_left, hWW⟩
  refine ⟨hQ_norm, μ, ⟨W, hW_mem⟩, hμ_pos, ?_⟩
  change Q = μ • (μ⁻¹ • Q)
  rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]

end TwoBlockHelpers

/-! ### Subsection 3.2: Mixed Scalar-Matrix Case $\mathbb{C} \times M_m(\mathbb{C})$ ($m \ge 2$) -/

section CaseComplexMatrix

/-- If `2 ≤ m`, `φ₁ : ℂ →+ ℂ`, `Q : Matrix (Fin m) (Fin m) ℂ` is invertible, and
`fun p ↦ (φ₁ p.1, p.2 * Q)` preserves mutual strong Birkhoff--James orthogonality on
`ℂ × Matrix (Fin m) (Fin m) ℂ`, then `Q` is a positive real scalar multiple of a unitary matrix,
`φ₁` is either `z ↦ φ₁ 1 * z` or `z ↦ φ₁ 1 * star z`, and `‖Q‖ = ‖φ₁ 1‖`. -/
theorem exists_smul_unitary_and_apply_eq_of_preservesMutualStrongBJ_prod_complex_matrix
    {m : ℕ} (hm : 2 ≤ m) {φ₁ : ℂ →+ ℂ} {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : IsUnit Q)
    (hΦ : PreservesMutualStrongBJ
      (fun p : ℂ × Matrix (Fin m) (Fin m) ℂ ↦ (φ₁ p.1, p.2 * Q))) :
    (∃ (μ : ℝ) (V : unitary (Matrix (Fin m) (Fin m) ℂ)),
      0 < μ ∧ Q = μ • (V : Matrix (Fin m) (Fin m) ℂ)) ∧
      ((∀ z : ℂ, φ₁ z = φ₁ 1 * z) ∨ (∀ z : ℂ, φ₁ z = φ₁ 1 * star z)) ∧
      ‖Q‖ = ‖φ₁ 1‖ := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hle_Q : ∀ (z : ℂ), ‖z‖ ≤ 1 → ∀ (x : EuclideanSpace ℂ (Fin m)), ‖x‖ = 1 →
      ‖φ₁ z‖ ≤ ‖toEuclideanLin Qᴴ x‖ := by
    intro z hz x hx
    obtain ⟨y, hy, hxy⟩ := exists_unit_orthogonal hm x
    have hkx : ‖ketBra x.ofLp x.ofLp‖ = 1 := by simp [hx]
    have hky : ‖ketBra y.ofLp y.ofLp‖ = 1 := by simp [hy]
    have hmut_xy := isMutualStrongBirkhoffOrthogonal_ketBra_self_of_dotProduct_eq_zero hxy
    have hab : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal
        (z, ketBra x.ofLp x.ofLp) (z, ketBra y.ofLp y.ofLp) := by
      rw [CStarAlgebra.isMutualStrongBirkhoffOrthogonal_def,
        CStarAlgebra.isStrongBirkhoffOrthogonal_prod_mk_iff,
        CStarAlgebra.isStrongBirkhoffOrthogonal_prod_mk_iff]
      exact ⟨Or.inr ⟨hkx ▸ hz, hmut_xy.1⟩, Or.inr ⟨hky ▸ hz, hmut_xy.2⟩⟩
    have hres := ((preservesMutualStrongBJ_iff.mp hΦ) hab).1
    rw [CStarAlgebra.isStrongBirkhoffOrthogonal_prod_mk_iff] at hres
    rw [← norm_ketBra_self_mul hx Q]
    rcases hres with ⟨_, hself⟩ | ⟨hle, _⟩
    · rw [CStarAlgebra.isStrongBirkhoffOrthogonal_self_iff] at hself
      simp [hself]
    · exact hle
  have hge_Q : ∀ (z : ℂ), ‖z‖ = 1 → ∀ (x : EuclideanSpace ℂ (Fin m)), ‖x‖ = 1 →
      ‖toEuclideanLin Qᴴ x‖ ≤ ‖φ₁ z‖ := by
    intro z hz x hx
    obtain ⟨y, hy, hxy⟩ := exists_unit_orthogonal hm x
    have hkx : ‖ketBra x.ofLp x.ofLp‖ = 1 := by simp [hx]
    have hone_orth : CStarAlgebra.IsStrongBirkhoffOrthogonal
        (1 : Matrix (Fin m) (Fin m) ℂ) (ketBra x.ofLp x.ofLp) := by
      rw [isStrongBirkhoffOrthogonal_iff_exists_unit_norm_eq_and_conjTranspose_mulVec_eq_zero]
      refine ⟨y, hy, ?_, ?_⟩
      · change ‖toEuclideanCLM (n := Fin m) (𝕜 := ℂ) 1 y‖ = ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖
        rw [map_one, one_apply_eq_self, hy, norm_one]
      · rw [ketBra_conjTranspose, one_mulVec, ketBra_mulVec, hxy, zero_smul]
    have hab : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal
        (z, ketBra x.ofLp x.ofLp) ((0 : ℂ), (1 : Matrix (Fin m) (Fin m) ℂ)) := by
      rw [CStarAlgebra.isMutualStrongBirkhoffOrthogonal_def,
        CStarAlgebra.isStrongBirkhoffOrthogonal_prod_mk_iff,
        CStarAlgebra.isStrongBirkhoffOrthogonal_prod_mk_iff]
      refine ⟨Or.inl ⟨by rw [hkx, hz], CStarAlgebra.isStrongBirkhoffOrthogonal_zero_right z⟩,
        Or.inr ⟨by simp, hone_orth⟩⟩
    have hres := ((preservesMutualStrongBJ_iff.mp hΦ) hab).1
    simp only [map_zero, one_mul] at hres
    rw [CStarAlgebra.isStrongBirkhoffOrthogonal_prod_mk_iff] at hres
    rw [← norm_ketBra_self_mul hx Q]
    rcases hres with ⟨hle, _⟩ | ⟨_, horthQ⟩
    · exact hle
    · have h0 := horthQ.eq_zero_of_isUnit hQ
      simp [h0]
  have heq_Q : ∀ (z : ℂ), ‖z‖ = 1 → ∀ (x : EuclideanSpace ℂ (Fin m)), ‖x‖ = 1 →
      ‖toEuclideanLin Qᴴ x‖ = ‖φ₁ z‖ :=
    fun z hz x hx ↦ le_antisymm (hge_Q z hz x hx) (hle_Q z hz.le x hx)
  let x₀ : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
  have hφ_eq : ∀ z : ℂ, ‖z‖ = 1 → ‖φ₁ z‖ = ‖φ₁ 1‖ := fun z hz ↦ by
    rw [← heq_Q z hz x₀ hx₀, heq_Q 1 norm_one x₀ hx₀]
  have hφ_le : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖φ₁ z‖ ≤ ‖φ₁ 1‖ := fun z hz ↦ by
    rw [← heq_Q 1 norm_one x₀ hx₀]
    exact hle_Q z hz x₀ hx₀
  have hφ_form := apply_eq_mul_or_mul_star_of_norm_le_and_norm_eq hφ_le hφ_eq
  obtain ⟨hQ_norm, hQ_unit⟩ := norm_eq_and_exists_smul_unitary_of_norm_conjTranspose_apply_eq
    (by omega) hQ (fun x hx ↦ heq_Q 1 norm_one x hx)
  exact ⟨hQ_unit, hφ_form, hQ_norm⟩

end CaseComplexMatrix

/-! ### Subsection 3.3: Matrix-Matrix Case $M_{m_1}(\mathbb{C}) \times M_{m_2}(\mathbb{C})$ -/

section CaseMatrixMatrix

private lemma norm_le_toEuclideanLin_conjTranspose_of_prod {m₁ m₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    {Q₁ : Matrix (Fin m₁) (Fin m₁) ℂ} {Q₂ : Matrix (Fin m₂) (Fin m₂) ℂ} (hQ₂ : IsUnit Q₂)
    (hΦ : PreservesMutualStrongBJ
      (fun p : Matrix (Fin m₁) (Fin m₁) ℂ × Matrix (Fin m₂) (Fin m₂) ℂ ↦
        (p.1 * Q₁, p.2 * Q₂)))
    {x : EuclideanSpace ℂ (Fin m₁)} (hx : ‖x‖ = 1) :
    ‖Q₂‖ ≤ ‖toEuclideanLin Q₁ᴴ x‖ := by
  have : Nonempty (Fin m₂) := ⟨⟨0, by omega⟩⟩
  obtain ⟨y, hy, hxy⟩ := exists_unit_orthogonal hm₁ x
  have hkx : ‖ketBra x.ofLp x.ofLp‖ = 1 := by simp [hx]
  have hky : ‖ketBra y.ofLp y.ofLp‖ = 1 := by simp [hy]
  have hone : ‖(1 : Matrix (Fin m₂) (Fin m₂) ℂ)‖ = 1 := norm_one
  have hmut_xy := isMutualStrongBirkhoffOrthogonal_ketBra_self_of_dotProduct_eq_zero hxy
  have hab : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal
      (ketBra x.ofLp x.ofLp, (1 : Matrix (Fin m₂) (Fin m₂) ℂ))
      (ketBra y.ofLp y.ofLp, (1 : Matrix (Fin m₂) (Fin m₂) ℂ)) := by
    rw [CStarAlgebra.isMutualStrongBirkhoffOrthogonal_def,
      CStarAlgebra.isStrongBirkhoffOrthogonal_prod_mk_iff,
      CStarAlgebra.isStrongBirkhoffOrthogonal_prod_mk_iff]
    exact ⟨Or.inl ⟨by rw [hone, hkx], hmut_xy.1⟩, Or.inl ⟨by rw [hone, hky], hmut_xy.2⟩⟩
  have hres := ((preservesMutualStrongBJ_iff.mp hΦ) hab).1
  simp only [one_mul] at hres
  rw [CStarAlgebra.isStrongBirkhoffOrthogonal_prod_mk_iff] at hres
  rw [← norm_ketBra_self_mul hx Q₁]
  rcases hres with ⟨hle, _⟩ | ⟨_, hself⟩
  · exact hle
  · rw [CStarAlgebra.isStrongBirkhoffOrthogonal_self_iff] at hself
    exact absurd hself hQ₂.ne_zero

/-- If `2 ≤ m₁`, `2 ≤ m₂`, `Q₁ : Matrix (Fin m₁) (Fin m₁) ℂ` and `Q₂ : Matrix (Fin m₂) (Fin m₂) ℂ`
are invertible, and `fun p ↦ (p.1 * Q₁, p.2 * Q₂)` preserves mutual strong Birkhoff--James
orthogonality on `Matrix (Fin m₁) (Fin m₁) ℂ × Matrix (Fin m₂) (Fin m₂) ℂ`, then both `Q₁` and `Q₂`
are positive real scalar multiples of unitary matrices and `‖Q₁‖ = ‖Q₂‖`. -/
theorem exists_smul_unitary_and_norm_eq_of_preservesMutualStrongBJ_prod_matrix
    {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    {Q₁ : Matrix (Fin m₁) (Fin m₁) ℂ} (hQ₁ : IsUnit Q₁)
    {Q₂ : Matrix (Fin m₂) (Fin m₂) ℂ} (hQ₂ : IsUnit Q₂)
    (hΦ : PreservesMutualStrongBJ
      (fun p : Matrix (Fin m₁) (Fin m₁) ℂ × Matrix (Fin m₂) (Fin m₂) ℂ ↦
        (p.1 * Q₁, p.2 * Q₂))) :
    (∃ (μ₁ : ℝ) (V₁ : unitary (Matrix (Fin m₁) (Fin m₁) ℂ)),
      0 < μ₁ ∧ Q₁ = μ₁ • (V₁ : Matrix (Fin m₁) (Fin m₁) ℂ)) ∧
      (∃ (μ₂ : ℝ) (V₂ : unitary (Matrix (Fin m₂) (Fin m₂) ℂ)),
        0 < μ₂ ∧ Q₂ = μ₂ • (V₂ : Matrix (Fin m₂) (Fin m₂) ℂ)) ∧
      ‖Q₁‖ = ‖Q₂‖ := by
  have hΦ_swap : PreservesMutualStrongBJ
      (fun p : Matrix (Fin m₂) (Fin m₂) ℂ × Matrix (Fin m₁) (Fin m₁) ℂ ↦
        (p.1 * Q₂, p.2 * Q₁)) := by
    rw [preservesMutualStrongBJ_iff]
    intro a b hab
    have hswap : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal (a.2, a.1) (b.2, b.1) := by
      rw [CStarAlgebra.isMutualStrongBirkhoffOrthogonal_prod_iff] at hab ⊢
      exact ⟨hab.1.symm, hab.2.symm⟩
    have hres := (preservesMutualStrongBJ_iff.mp hΦ) hswap
    rw [CStarAlgebra.isMutualStrongBirkhoffOrthogonal_prod_iff] at hres ⊢
    exact ⟨hres.1.symm, hres.2.symm⟩
  have hQ₂_le_apply : ∀ x : EuclideanSpace ℂ (Fin m₁), ‖x‖ = 1 →
      ‖Q₂‖ ≤ ‖toEuclideanLin Q₁ᴴ x‖ :=
    fun _ hx ↦ norm_le_toEuclideanLin_conjTranspose_of_prod hm₁ hm₂ hQ₂ hΦ hx
  have hQ₁_le_apply : ∀ z : EuclideanSpace ℂ (Fin m₂), ‖z‖ = 1 →
      ‖Q₁‖ ≤ ‖toEuclideanLin Q₂ᴴ z‖ :=
    fun _ hz ↦ norm_le_toEuclideanLin_conjTranspose_of_prod hm₂ hm₁ hQ₁ hΦ_swap hz
  have happly_le_Q₁ : ∀ x : EuclideanSpace ℂ (Fin m₁), ‖x‖ = 1 →
      ‖toEuclideanLin Q₁ᴴ x‖ ≤ ‖Q₁‖ := fun x hx ↦ by
    have h1 := (toEuclideanCLM (n := Fin m₁) (𝕜 := ℂ) Q₁ᴴ).le_opNorm x
    have hstar : ‖Q₁ᴴ‖ = ‖Q₁‖ := by
      simpa [Matrix.star_eq_conjTranspose] using norm_star Q₁
    rwa [hx, mul_one, l2_opNorm_toEuclideanCLM, hstar] at h1
  have happly_le_Q₂ : ∀ z : EuclideanSpace ℂ (Fin m₂), ‖z‖ = 1 →
      ‖toEuclideanLin Q₂ᴴ z‖ ≤ ‖Q₂‖ := fun z hz ↦ by
    have h1 := (toEuclideanCLM (n := Fin m₂) (𝕜 := ℂ) Q₂ᴴ).le_opNorm z
    have hstar : ‖Q₂ᴴ‖ = ‖Q₂‖ := by
      simpa [Matrix.star_eq_conjTranspose] using norm_star Q₂
    rwa [hz, mul_one, l2_opNorm_toEuclideanCLM, hstar] at h1
  let x₀ : EuclideanSpace ℂ (Fin m₁) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let z₀ : EuclideanSpace ℂ (Fin m₂) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hnorm_eq : ‖Q₁‖ = ‖Q₂‖ := le_antisymm
    ((hQ₁_le_apply z₀ (by simp [z₀])).trans (happly_le_Q₂ z₀ (by simp [z₀])))
    ((hQ₂_le_apply x₀ (by simp [x₀])).trans (happly_le_Q₁ x₀ (by simp [x₀])))
  obtain ⟨-, hQ₁_unit⟩ := norm_eq_and_exists_smul_unitary_of_norm_conjTranspose_apply_eq
    (by omega) hQ₁ (fun x hx ↦ le_antisymm (happly_le_Q₁ x hx)
      (hnorm_eq ▸ hQ₂_le_apply x hx))
  obtain ⟨-, hQ₂_unit⟩ := norm_eq_and_exists_smul_unitary_of_norm_conjTranspose_apply_eq
    (by omega) hQ₂ (fun z hz ↦ le_antisymm (happly_le_Q₂ z hz)
      (hnorm_eq.symm ▸ hQ₁_le_apply z hz))
  exact ⟨hQ₁_unit, hQ₂_unit, hnorm_eq⟩

end CaseMatrixMatrix

end Papers.arxiv_2605_08096
