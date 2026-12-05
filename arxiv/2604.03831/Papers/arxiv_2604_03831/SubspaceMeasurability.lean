module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2604_03831.Defs
public import Papers.arxiv_2604_03831.GaussianMatrixNorm

import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Almost-Sure Singular-Value Gap, Subspace Measurability, and Half-Split Conditioning

Establishes the measurability and stochastic-independence infrastructure required to condition on
the empirical SVD subspace `U^{(2)}` (respectively `U^{(1)}`) in Section 2 of *SVD Provably
Denoises Nearest Neighbor Data* (`arXiv:2604.03831`):

* **Almost-sure singular-value gap** (`ae_kthSingVal_lt`): for any deterministic `d × m` matrix `B`,
  any `1 ≤ k ≤ min d m`, and i.i.d. `N(0, σ²)` noise `C` (`σ > 0`), `s_{k+1}(B + C) < s_k(B + C)`
  almost surely (proved via the Gram-matrix determinant when `k = min d m`, the discriminant
  resultant `Polynomial.resultant charpoly charpoly'` when `k < min d m`, and
  `MvPolynomial.measure_pi_setOfPred_eval_eq_zero`).
* **Local continuity and Borel measurability** (`isOpen_kthSingVal_gap`,
  `continuousOn_topLeftProj_gap`, `measurable_topLeftProjMeas`): by Wedin's `sin Θ` perturbation
  theorem (`wedin_sinTheta_perturbation`), `topLeftProj · k hk` is continuous on the open gap locus
  `{X | s_{k+1}(X) < s_k(X)}` and agrees almost surely with the globally Borel-measurable projector
  `topLeftProjMeas`.
* **Half-split Fubini conditioning** (`prob_firstHalf_topLeftProj_le_of_fixed_subspace`,
  `prob_secondHalf_topLeftProj_le_of_fixed_subspace`): lifts any uniform fixed-`k`-subspace bound
  for `firstHalf C` (respectively `secondHalf C`) directly to the random SVD projector
  `topLeftProj (secondHalfData A) k hk` (respectively `topLeftProj (firstHalfData A) k hk`).
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory Matrix.OrderedSVD Real Set Filter
open scoped ENNReal NNReal Matrix Topology

/-! ### Section 1: Almost-Sure Strict Singular-Value Gap -/

section AlmostSureGap

private theorem gram_eq_conj_diagonal {d m : ℕ} (hmd : m ≤ d) (A : Matrix (Fin d) (Fin m) ℝ) :
    ∃ V : Matrix.unitaryGroup (Fin m) ℝ,
      Aᵀ * A = (V : Matrix (Fin m) (Fin m) ℝ) *
        Matrix.diagonal (fun i : Fin m ↦ singVal A ⟨i.1, by omega⟩ ^ 2) *
        (V : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  obtain ⟨U, V, hsvd⟩ := exists_svd_factorization A
  refine ⟨V, ?_⟩
  set D := rectDiag d m (singVal A)
  have hU : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    have h : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hA : A = (U : Matrix (Fin d) (Fin d) ℝ) * D * (V : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
    simpa [D, Matrix.conjTranspose_eq_transpose_of_trivial] using hsvd
  have hD : Dᵀ * D = Matrix.diagonal (fun i : Fin m ↦ singVal A ⟨i.1, by omega⟩ ^ 2) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin d)]
      · rw [Matrix.transpose_apply]
        dsimp only [D]
        rw [rectDiag_apply_of_eq d m (singVal A) (show (⟨i.1, by omega⟩ : Fin d).1 = i.1 from rfl),
          sq]
      · intro r _ hr
        have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
        rw [Matrix.transpose_apply]
        dsimp only [D]
        rw [rectDiag_apply_of_ne d m (singVal A) hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hri : r.1 = i.1
      · have hrj : r.1 ≠ j.1 := fun h ↦ hij (Fin.ext (hri.symm.trans h))
        rw [Matrix.transpose_apply]
        dsimp only [D]
        rw [rectDiag_apply_of_ne d m (singVal A) hrj, mul_zero]
      · rw [Matrix.transpose_apply]
        dsimp only [D]
        rw [rectDiag_apply_of_ne d m (singVal A) hri, zero_mul]
  calc Aᵀ * A
      = ((V : Matrix (Fin m) (Fin m) ℝ) * Dᵀ * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ) *
          ((U : Matrix (Fin d) (Fin d) ℝ) * D * (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) := by
        rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
    _ = (V : Matrix (Fin m) (Fin m) ℝ) * Dᵀ *
          ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U : Matrix (Fin d) (Fin d) ℝ)) * D *
          (V : Matrix (Fin m) (Fin m) ℝ)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (V : Matrix (Fin m) (Fin m) ℝ) * (Dᵀ * D) * (V : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hD]

private theorem gram_charpoly_eq_prod_singVal_sq {d m : ℕ} (hmd : m ≤ d)
    (A : Matrix (Fin d) (Fin m) ℝ) :
    (Aᵀ * A).charpoly =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (singVal A ⟨i.1, by omega⟩ ^ 2)) := by
  obtain ⟨V, hV⟩ := gram_eq_conj_diagonal hmd A
  have hVtV : (V : Matrix (Fin m) (Fin m) ℝ)ᵀ * (V : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    have h : (V : Matrix (Fin m) (Fin m) ℝ)ᴴ * (V : Matrix (Fin m) (Fin m) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V.2
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [hV, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
    Matrix.charpoly_diagonal]

private theorem kthSingVal_lt_of_det_ne_zero {d m : ℕ} (hmd : m ≤ d) (hm : 1 ≤ m)
    {A : Matrix (Fin d) (Fin m) ℝ} (hdet : (Aᵀ * A).det ≠ 0) :
    kthSingVal A (m + 1) < kthSingVal A m := by
  obtain ⟨V, hV⟩ := gram_eq_conj_diagonal hmd A
  have hVtV : (V : Matrix (Fin m) (Fin m) ℝ)ᵀ * (V : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    have h : (V : Matrix (Fin m) (Fin m) ℝ)ᴴ * (V : Matrix (Fin m) (Fin m) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V.2
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hdet_eq : (Aᵀ * A).det = ∏ i : Fin m, singVal A ⟨i.1, by omega⟩ ^ 2 := by
    rw [hV, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Matrix.det _), ← mul_assoc,
      ← Matrix.det_mul, hVtV, Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hne : singVal A ⟨m - 1, by omega⟩ ≠ 0 := by
    intro h0
    apply hdet
    rw [hdet_eq]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m)) (by simp [h0])
  have hpos : 0 < singVal A ⟨m - 1, by omega⟩ :=
    lt_of_le_of_ne (singVal_nonneg A _) hne.symm
  have h1 : kthSingVal A (m + 1) = 0 := kthSingVal_eq_zero_of_gt A (by omega)
  have h2 : kthSingVal A m = singVal A ⟨m - 1, by omega⟩ :=
    kthSingVal_eq_singVal A hm (by omega)
  rw [h1, h2]
  exact hpos

private theorem kthSingVal_lt_of_resultant_ne_zero {d m k : ℕ} (hmd : m ≤ d) (hk1 : 1 ≤ k)
    (hkm : k < m) {A : Matrix (Fin d) (Fin m) ℝ}
    (hres : Polynomial.resultant (Aᵀ * A).charpoly (Aᵀ * A).charpoly.derivative ≠ 0) :
    kthSingVal A (k + 1) < kthSingVal A k := by
  have hle : kthSingVal A (k + 1) ≤ kthSingVal A k :=
    kthSingVal_antitone A hk1 (Nat.le_succ k)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 : kthSingVal A k = singVal A ⟨k - 1, by omega⟩ :=
    kthSingVal_eq_singVal A hk1 (by omega)
  have h2 : kthSingVal A (k + 1) = singVal A ⟨k, by omega⟩ :=
    kthSingVal_eq_singVal A (Nat.succ_pos k) (by omega)
  rw [h1, h2] at heq
  set s := singVal A ⟨k - 1, by omega⟩
  set p := (Aᵀ * A).charpoly
  set q : Polynomial ℝ := Polynomial.X - Polynomial.C (s ^ 2)
  have hp_eq : p = ∏ i : Fin m, (Polynomial.X - Polynomial.C (singVal A ⟨i.1, by omega⟩ ^ 2)) :=
    gram_charpoly_eq_prod_singVal_sq hmd A
  let i₁ : Fin m := ⟨k - 1, by omega⟩
  let i₂ : Fin m := ⟨k, by omega⟩
  have hi_ne : i₁ ≠ i₂ := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [i₁, i₂] at this; omega
  have hq2_dvd : q ^ 2 ∣ p := by
    rw [hp_eq]
    have hmem1 : i₁ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i₁
    have hmem2 : i₂ ∈ (Finset.univ.erase i₁ : Finset (Fin m)) :=
      Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₂⟩
    rw [← Finset.mul_prod_erase _ _ hmem1, ← Finset.mul_prod_erase _ _ hmem2, ← mul_assoc]
    have hf1 : Polynomial.X - Polynomial.C (singVal A ⟨i₁.1, by omega⟩ ^ 2) = q := rfl
    have hf2 : Polynomial.X - Polynomial.C (singVal A ⟨i₂.1, by omega⟩ ^ 2) = q := by
      simp [q, s, i₂, heq]
    rw [hf1, hf2, ← sq]
    exact dvd_mul_right _ _
  obtain ⟨r, hr⟩ := hq2_dvd
  have hq_dvd_p : q ∣ p := ⟨q * r, by rw [hr, sq, mul_assoc]⟩
  have hq_dvd_dp : q ∣ p.derivative := by
    rw [hr, Polynomial.derivative_mul, Polynomial.derivative_pow]
    refine dvd_add ?_ ?_
    · refine dvd_mul_of_dvd_left ?_ _
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl q) _) _
    · exact dvd_mul_of_dvd_left (dvd_pow_self q (by norm_num)) _
  have hunit : IsUnit (Polynomial.resultant p p.derivative) := isUnit_iff_ne_zero.mpr hres
  have hcop : IsCoprime p p.derivative :=
    (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).mp hunit
  have hq_unit : IsUnit q := isUnit_of_dvd_one (hcop.isUnit_of_dvd' hq_dvd_p hq_dvd_dp).dvd
  have hdeg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
  have hdeg1 : q.natDegree = 1 := Polynomial.natDegree_X_sub_C (s ^ 2)
  omega

private theorem natDegree_derivative_of_monic_charZero {R : Type*} [CommRing R] [CharZero R]
    {p : Polynomial R} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  refine le_antisymm (Polynomial.natDegree_derivative_le p) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg, hp.coeff_natDegree, one_mul]
  have hcast : ((p.natDegree - 1 : ℕ) : R) + 1 = (p.natDegree : R) := by
    exact_mod_cast Nat.sub_add_cancel hdeg
  rw [hcast]
  exact (Nat.cast_ne_zero (R := R)).mpr (Nat.ne_of_gt hdeg)

private theorem separable_prod_X_sub_C_sq {m : ℕ} :
    (∏ j : Fin m, (Polynomial.X - Polynomial.C (((j.1 : ℝ) + 1) ^ 2))).Separable := by
  refine Polynomial.separable_prod' ?_ fun j _ ↦ Polynomial.separable_X_sub_C
  intro i _ j _ hij
  set a : ℝ := ((i.1 : ℝ) + 1) ^ 2
  set b : ℝ := ((j.1 : ℝ) + 1) ^ 2
  have hab : a ≠ b := by
    intro h
    have hi : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
    have hj : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
    have h1 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := by nlinarith
    have h2 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact hij (Fin.ext (Nat.cast_injective h2))
  refine ⟨Polynomial.C ((b - a)⁻¹), Polynomial.C ((a - b)⁻¹), ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h1 : Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a) +
      Polynomial.C ((a - b)⁻¹) * (Polynomial.X - Polynomial.C b) =
      Polynomial.C ((b - a)⁻¹ + (a - b)⁻¹) * Polynomial.X -
        Polynomial.C ((b - a)⁻¹ * a + (a - b)⁻¹ * b) := by
    simp only [map_add, map_mul]
    ring
  rw [h1]
  have hc1 : (b - a)⁻¹ + (a - b)⁻¹ = 0 := by field_simp [hba, hab']; ring
  have hc2 : (b - a)⁻¹ * a + (a - b)⁻¹ * b = -1 := by field_simp [hba, hab']; ring
  rw [hc1, hc2]
  simp

private theorem ae_kthSingVal_lt_of_le {d m k : ℕ} (hmd : m ≤ d) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (B : Matrix (Fin d) (Fin m) ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 v)
      {f | ¬ kthSingVal (B + Matrix.of fun i j ↦ f (i, j)) (k + 1) <
        kthSingVal (B + Matrix.of fun i j ↦ f (i, j)) k} = 0 := by
  have : NullSingletonClass (gaussianReal 0 v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  let M_poly : Matrix (Fin d) (Fin m) (MvPolynomial (Fin d × Fin m) ℝ) :=
    Matrix.of fun i j ↦ MvPolynomial.C (B i j) + MvPolynomial.X (i, j)
  let G_poly : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d × Fin m) ℝ) := M_polyᵀ * M_poly
  have hG_map : ∀ f : Fin d × Fin m → ℝ,
      G_poly.map (MvPolynomial.eval f) =
        (B + Matrix.of fun i j ↦ f (i, j))ᵀ * (B + Matrix.of fun i j ↦ f (i, j)) := by
    intro f
    ext i j
    simp only [G_poly, M_poly, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.add_apply, map_sum, map_mul, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
  by_cases hkeq : k = m
  · subst k
    let P : MvPolynomial (Fin d × Fin m) ℝ := G_poly.det
    have hP_eval : ∀ f : Fin d × Fin m → ℝ,
        MvPolynomial.eval f P =
          ((B + Matrix.of fun i j ↦ f (i, j))ᵀ * (B + Matrix.of fun i j ↦ f (i, j))).det := by
      intro f
      change (MvPolynomial.eval f) G_poly.det = _
      rw [RingHom.map_det (MvPolynomial.eval f) G_poly]
      exact congrArg Matrix.det (hG_map f)
    have hP_ne : P ≠ 0 := by
      intro h0
      let f₀ : Fin d × Fin m → ℝ := fun p ↦ (if p.1.1 = p.2.1 then 1 else 0) - B p.1 p.2
      have hA₀ : B + Matrix.of (fun i j ↦ f₀ (i, j)) = rectDiag d m (fun _ ↦ 1) := by
        ext i j
        simp only [f₀, Matrix.add_apply, Matrix.of_apply, add_sub_cancel]
        by_cases hij : i.1 = j.1
        · simp only [hij, ↓reduceIte]; rw [rectDiag_apply_of_eq d m _ hij]
        · simp only [hij, ↓reduceIte]; rw [rectDiag_apply_of_ne d m _ hij]
      have hG₀ : (B + Matrix.of fun i j ↦ f₀ (i, j))ᵀ * (B + Matrix.of fun i j ↦ f₀ (i, j)) =
        1 := by
        rw [hA₀]
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin d)]
          · rw [Matrix.transpose_apply,
              rectDiag_apply_of_eq d m _ (show (⟨i.1, by omega⟩ : Fin d).1 = i.1 from rfl),
              one_mul]
          · intro r _ hr
            have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
            rw [Matrix.transpose_apply, rectDiag_apply_of_ne d m _ hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hri : r.1 = i.1
          · have hrj : r.1 ≠ j.1 := fun h ↦ hij (Fin.ext (hri.symm.trans h))
            rw [Matrix.transpose_apply, rectDiag_apply_of_ne d m _ hrj, mul_zero]
          · rw [Matrix.transpose_apply, rectDiag_apply_of_ne d m _ hri, zero_mul]
      have hev := hP_eval f₀
      rw [h0, map_zero, hG₀, Matrix.det_one] at hev
      exact zero_ne_one hev
    have hsub : {f : Fin d × Fin m → ℝ |
          ¬ kthSingVal (B + Matrix.of fun i j ↦ f (i, j)) (m + 1) <
            kthSingVal (B + Matrix.of fun i j ↦ f (i, j)) m} ⊆
        {f : Fin d × Fin m → ℝ | MvPolynomial.eval f P = 0} := by
      intro f hf
      simp only [Set.mem_ofPred_eq] at hf ⊢
      by_contra hne
      rw [hP_eval f] at hne
      exact hf (kthSingVal_lt_of_det_ne_zero hmd hk1 hne)
    exact measure_mono_null hsub (MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ P hP_ne)
  · have hlt : k < m := lt_of_le_of_ne hkm hkeq
    have hm1 : 1 ≤ m := by omega
    let p_poly : Polynomial (MvPolynomial (Fin d × Fin m) ℝ) := G_poly.charpoly
    let P : MvPolynomial (Fin d × Fin m) ℝ :=
      Polynomial.resultant p_poly p_poly.derivative m (m - 1)
    have hP_eval : ∀ f : Fin d × Fin m → ℝ,
        MvPolynomial.eval f P =
          Polynomial.resultant
            ((B + Matrix.of fun i j ↦ f (i, j))ᵀ * (B + Matrix.of fun i j ↦ f (i, j))).charpoly
            ((B + Matrix.of fun i j ↦ f (i, j))ᵀ *
              (B + Matrix.of fun i j ↦ f (i, j))).charpoly.derivative := by
      intro f
      let A := B + Matrix.of fun i j ↦ f (i, j)
      have hmap_p : p_poly.map (MvPolynomial.eval f) = (Aᵀ * A).charpoly := by
        rw [← hG_map f, Matrix.charpoly_map]
      have hmap_dp : p_poly.derivative.map (MvPolynomial.eval f) =
        (Aᵀ * A).charpoly.derivative := by
        rw [← Polynomial.derivative_map, hmap_p]
      have hdeg1 : (Aᵀ * A).charpoly.natDegree = m := by
        simp [Matrix.charpoly_natDegree_eq_dim]
      have hdeg2 : (Aᵀ * A).charpoly.derivative.natDegree = m - 1 := by
        rw [natDegree_derivative_of_monic_charZero (Matrix.charpoly_monic _) (by omega), hdeg1]
      change (MvPolynomial.eval f) (Polynomial.resultant p_poly p_poly.derivative m (m - 1)) = _
      rw [← Polynomial.resultant_map_map p_poly p_poly.derivative m (m - 1) (MvPolynomial.eval f),
        hmap_p, hmap_dp]
      unfold Polynomial.resultant
      rw [hdeg1, hdeg2]
    have hP_ne : P ≠ 0 := by
      intro h0
      let f₀ : Fin d × Fin m → ℝ :=
        fun p ↦ (if p.1.1 = p.2.1 then ((p.2.1 : ℝ) + 1) else 0) - B p.1 p.2
      have hA₀ : B + Matrix.of (fun i j ↦ f₀ (i, j)) =
          rectDiag d m (fun i ↦ (i.1 : ℝ) + 1) := by
        ext i j
        simp only [f₀, Matrix.add_apply, Matrix.of_apply, add_sub_cancel]
        by_cases hij : i.1 = j.1
        · simp only [hij, ↓reduceIte]; rw [rectDiag_apply_of_eq d m _ hij]; simp [hij]
        · simp only [hij, ↓reduceIte]; rw [rectDiag_apply_of_ne d m _ hij]
      have hG₀ : (B + Matrix.of fun i j ↦ f₀ (i, j))ᵀ * (B + Matrix.of fun i j ↦ f₀ (i, j)) =
          Matrix.diagonal (fun j : Fin m ↦ ((j.1 : ℝ) + 1) ^ 2) := by
        rw [hA₀]
        ext i j
        rw [Matrix.mul_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin d)]
          · rw [Matrix.transpose_apply,
              rectDiag_apply_of_eq d m _ (show (⟨i.1, by omega⟩ : Fin d).1 = i.1 from rfl), sq]
          · intro r _ hr
            have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
            rw [Matrix.transpose_apply, rectDiag_apply_of_ne d m _ hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hri : r.1 = i.1
          · have hrj : r.1 ≠ j.1 := fun h ↦ hij (Fin.ext (hri.symm.trans h))
            rw [Matrix.transpose_apply, rectDiag_apply_of_ne d m _ hrj, mul_zero]
          · rw [Matrix.transpose_apply, rectDiag_apply_of_ne d m _ hri, zero_mul]
      have hsep : ((B + Matrix.of fun i j ↦ f₀ (i, j))ᵀ *
          (B + Matrix.of fun i j ↦ f₀ (i, j))).charpoly.Separable := by
        rw [hG₀, Matrix.charpoly_diagonal]
        exact separable_prod_X_sub_C_sq
      have hunit : IsUnit (Polynomial.resultant
          ((B + Matrix.of fun i j ↦ f₀ (i, j))ᵀ * (B + Matrix.of fun i j ↦ f₀ (i, j))).charpoly
          ((B + Matrix.of fun i j ↦ f₀ (i, j))ᵀ *
            (B + Matrix.of fun i j ↦ f₀ (i, j))).charpoly.derivative) :=
        (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).mpr hsep
      have hev := hP_eval f₀
      rw [h0, map_zero] at hev
      exact hunit.ne_zero hev.symm
    have hsub : {f : Fin d × Fin m → ℝ |
          ¬ kthSingVal (B + Matrix.of fun i j ↦ f (i, j)) (k + 1) <
            kthSingVal (B + Matrix.of fun i j ↦ f (i, j)) k} ⊆
        {f : Fin d × Fin m → ℝ | MvPolynomial.eval f P = 0} := by
      intro f hf
      simp only [Set.mem_ofPred_eq] at hf ⊢
      by_contra hne
      rw [hP_eval f] at hne
      exact hf (kthSingVal_lt_of_resultant_ne_zero hmd hk1 hlt hne)
    exact measure_mono_null hsub (MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ P hP_ne)

end AlmostSureGap

/-! ### Section 2: Continuity on the Gap Locus and Global Borel Measurability -/

section ContinuityAndMeasurability

private theorem entry_abs_le_spectralOpNorm {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ)
    (i : Fin d) (j : Fin m) :
    |M i j| ≤ spectralOpNorm M := by
  have hcol : Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ)) =
      WithLp.toLp 2 (fun r ↦ M r j) := by
    ext r
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h1 : |M i j| ≤ ‖WithLp.toLp 2 (fun r ↦ M r j)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (fun r ↦ M r j)) i
  have h2 : ‖Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))‖ ≤
      spectralOpNorm M * ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ :=
    norm_toEuclideanLin_le_spectralOpNorm_mul M _
  rw [hcol] at h2
  have hsingle : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1 := by simp
  rw [hsingle, mul_one] at h2
  exact h1.trans h2

private theorem continuous_spectralOpNorm_sub {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    Continuous (fun B : Matrix (Fin d) (Fin m) ℝ ↦ spectralOpNorm (B - A)) := by
  have heq : (fun B : Matrix (Fin d) (Fin m) ℝ ↦ spectralOpNorm (B - A)) =
      (fun x : EuclideanSpace ℝ (Fin d × Fin m) ↦ spectralOpNorm (vecToMatrix x)) ∘
        (fun B : Matrix (Fin d) (Fin m) ℝ ↦
          WithLp.toLp 2 (fun p : Fin d × Fin m ↦ (B - A) p.1 p.2)) := by
    ext B; simp only [Function.comp_apply, vecToMatrix_toLp]
  rw [heq]
  refine (lipschitzWith_spectralOpNorm_vecToMatrix d m).continuous.comp ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ ?_)
  have hrow : Continuous (fun B : Matrix (Fin d) (Fin m) ℝ ↦ B p.1) := continuous_apply p.1
  have hentry : Continuous (fun B : Matrix (Fin d) (Fin m) ℝ ↦ B p.1 p.2) :=
    (continuous_apply p.2).comp hrow
  exact hentry.sub continuous_const

/-- `X ↦ kthSingVal X k` is continuous on `Matrix (Fin d) (Fin m) ℝ`. -/
theorem continuous_kthSingVal (d m k : ℕ) :
    Continuous (fun X : Matrix (Fin d) (Fin m) ℝ ↦ kthSingVal X k) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hc : ContinuousAt (fun B : Matrix (Fin d) (Fin m) ℝ ↦ spectralOpNorm (B - A)) A :=
    (continuous_spectralOpNorm_sub A).continuousAt
  have h0 : spectralOpNorm (A - A) = 0 := by simp [spectralOpNorm_zero]
  have hev : ∀ᶠ B in 𝓝 A, spectralOpNorm (B - A) < ε := by
    have hball : Metric.ball (0 : ℝ) ε ∈ 𝓝 (spectralOpNorm (A - A)) := by
      rw [h0]; exact Metric.ball_mem_nhds 0 hε
    filter_upwards [hc.preimage_mem_nhds hball] with B hB
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (spectralOpNorm_nonneg _)] at hB
    exact hB
  filter_upwards [hev] with B hop
  rw [Real.dist_eq, abs_lt]
  have h1 : kthSingVal B k ≤ kthSingVal A k + spectralOpNorm (B - A) := by
    simpa [add_sub_cancel] using kthSingVal_add_le_add_spectralOpNorm A (B - A) k
  have h2 : kthSingVal A k ≤ kthSingVal B k + spectralOpNorm (B - A) := by
    have h := kthSingVal_add_le_add_spectralOpNorm B (A - B) k
    have hneg : spectralOpNorm (A - B) = spectralOpNorm (B - A) := by
      rw [show A - B = -(B - A) by abel, spectralOpNorm_neg]
    simpa [add_sub_cancel, hneg] using h
  constructor <;> linarith

/-- The strict singular-value gap locus `{X | s_{k+1}(X) < s_k(X)}` is open. -/
theorem isOpen_kthSingVal_gap (d m k : ℕ) :
    IsOpen {X : Matrix (Fin d) (Fin m) ℝ | kthSingVal X (k + 1) < kthSingVal X k} :=
  isOpen_lt (continuous_kthSingVal d m (k + 1)) (continuous_kthSingVal d m k)

/-- **Almost-sure singular-value gap** for any `d × m` matrix `B + C` with i.i.d. `N(0, v)` entries
(`v ≠ 0`) and any `1 ≤ k ≤ min d m`: `s_{k+1}(B + C) < s_k(B + C)` almost surely. -/
theorem ae_kthSingVal_lt {d m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (B : Matrix (Fin d) (Fin m) ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 v)
      {f | ¬ kthSingVal (B + Matrix.of fun i j ↦ f (i, j)) (k + 1) <
        kthSingVal (B + Matrix.of fun i j ↦ f (i, j)) k} = 0 := by
  rcases le_or_gt m d with hmd | hdm
  · exact ae_kthSingVal_lt_of_le hmd hk1 (le_trans hkm (Nat.min_le_right d m)) B hv
  · have hswap :=
    ae_kthSingVal_lt_of_le (le_of_lt hdm) hk1 (le_trans hkm (Nat.min_le_left d m)) Bᵀ hv
    let e : Fin d × Fin m ≃ Fin m × Fin d := Equiv.prodComm (Fin d) (Fin m)
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin m × Fin d ↦ gaussianReal 0 v) e
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin d ↦ ℝ) e) ⁻¹'
        {g : Fin m × Fin d → ℝ |
          ¬ kthSingVal (Bᵀ + Matrix.of fun i j ↦ g (i, j)) (k + 1) <
            kthSingVal (Bᵀ + Matrix.of fun i j ↦ g (i, j)) k} =
        {f : Fin d × Fin m → ℝ |
          ¬ kthSingVal (B + Matrix.of fun i j ↦ f (i, j)) (k + 1) <
            kthSingVal (B + Matrix.of fun i j ↦ f (i, j)) k} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hmat : Bᵀ + Matrix.of (fun i j ↦
            MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin d ↦ ℝ) e f (i, j)) =
          (B + Matrix.of fun i j ↦ f (i, j))ᵀ := by
        ext i j
        simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hmat, kthSingVal_transpose, kthSingVal_transpose]
    have hnull : (Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 v)
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin d ↦ ℝ) e) ⁻¹'
          {g | ¬ kthSingVal (Bᵀ + Matrix.of fun i j ↦ g (i, j)) (k + 1) <
            kthSingVal (Bᵀ + Matrix.of fun i j ↦ g (i, j)) k}) = 0 := by
      have hmset : MeasurableSet {g : Fin m × Fin d → ℝ |
          ¬ kthSingVal (Bᵀ + Matrix.of fun i j ↦ g (i, j)) (k + 1) <
            kthSingVal (Bᵀ + Matrix.of fun i j ↦ g (i, j)) k} :=
        ((isOpen_kthSingVal_gap m d k).preimage
          (continuous_const.add (continuous_pi fun i ↦ continuous_pi fun j ↦
            continuous_apply (i, j)))).measurableSet.compl
      rw [hmp.measure_preimage hmset.nullMeasurableSet, hswap]
    rwa [hpre] at hnull

/-- On the open singular-value gap locus `{X | s_{k+1}(X) < s_k(X)}`, the top-`k` left singular
subspace projector `X ↦ topLeftProj X k hk` is continuous. -/
theorem continuousOn_topLeftProj_gap {d m k : ℕ} (hk : k ≤ min d m) :
    ContinuousOn (fun X : Matrix (Fin d) (Fin m) ℝ ↦ topLeftProj X k hk)
      {X : Matrix (Fin d) (Fin m) ℝ | kthSingVal X (k + 1) < kthSingVal X k} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j ↦ ?_
  change Continuous
    ({X : Matrix (Fin d) (Fin m) ℝ | kthSingVal X (k + 1) < kthSingVal X k}.domRestrict
      (fun X ↦ topLeftProj X k hk i j))
  rw [← continuousOn_iff_continuous_domRestrict]
  intro A hA
  refine ContinuousAt.continuousWithinAt ?_
  have hgap : 0 < kthSingVal A k - kthSingVal A (k + 1) := sub_pos.mpr hA
  set g := kthSingVal A k - kthSingVal A (k + 1)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set η := min (g / 2) (ε * g / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hc : ContinuousAt (fun B : Matrix (Fin d) (Fin m) ℝ ↦ spectralOpNorm (B - A)) A :=
    (continuous_spectralOpNorm_sub A).continuousAt
  have h0 : spectralOpNorm (A - A) = 0 := by simp [spectralOpNorm_zero]
  have hev : ∀ᶠ B in 𝓝 A, spectralOpNorm (B - A) < η := by
    have hball : Metric.ball (0 : ℝ) η ∈ 𝓝 (spectralOpNorm (A - A)) := by
      rw [h0]; exact Metric.ball_mem_nhds 0 hη
    filter_upwards [hc.preimage_mem_nhds hball] with B hB
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (spectralOpNorm_nonneg _)] at hB
    exact hB
  filter_upwards [hev] with B hE_lt
  have hE_half : spectralOpNorm (B - A) < g / 2 := lt_of_lt_of_le hE_lt (min_le_left _ _)
  have hE_eps : spectralOpNorm (B - A) < ε * g / 2 := lt_of_lt_of_le hE_lt (min_le_right _ _)
  have hA_spec := topSingularSubspacePair_spec A hk
  have hB_spec := topSingularSubspacePair_spec B hk
  have hBk_ge : kthSingVal A k - spectralOpNorm (B - A) ≤ kthSingVal B k := by
    have h := kthSingVal_add_le_add_spectralOpNorm B (A - B) k
    have hneg : spectralOpNorm (A - B) = spectralOpNorm (B - A) := by
      rw [show A - B = -(B - A) by abel, spectralOpNorm_neg]
    have h' : kthSingVal A k ≤ kthSingVal B k + spectralOpNorm (B - A) := by
      simpa [add_sub_cancel, hneg] using h
    linarith
  set α := kthSingVal B k
  set δ_gap := α - kthSingVal A (k + 1)
  have hδ_gap_gt : g / 2 < δ_gap := by linarith
  have hδ_gap_pos : 0 < δ_gap := lt_trans (by positivity) hδ_gap_gt
  have hδ_le_α : δ_gap ≤ α := by linarith [kthSingVal_nonneg A (k + 1)]
  have hBA_eq : A + (B - A) = B := add_sub_cancel A B
  have hwed := wedin_sinTheta_perturbation (A := A) (E := B - A) hA_spec.1
    (show IsSingularSubspacePair (A + (B - A)) _ _ by rw [hBA_eq]; exact hB_spec.1)
    hδ_gap_pos hδ_le_α
    (fun v hv ↦ by rw [hBA_eq]; exact hB_spec.2.2.2.1 v hv)
    (fun u hu ↦ by rw [hBA_eq]; exact hB_spec.2.2.2.2.1 u hu)
    (fun v hv ↦ by simpa only [δ_gap, sub_sub_cancel] using hA_spec.2.2.2.2.2.1 v hv)
  have hsin_eq : sinThetaOpDist (topLeftSingularSubspace B k hk)
      (topLeftSingularSubspace A k hk) =
      spectralOpNorm (topLeftProj B k hk - topLeftProj A k hk) := by
    rw [topLeftProj_eq, topLeftProj_eq,
      sinThetaOpDist_eq_spectralOpNorm_proj_sub_of_finrank_eq
        (hB_spec.2.1.trans hA_spec.2.1.symm)]
  have hop_le : spectralOpNorm (topLeftProj B k hk - topLeftProj A k hk) ≤
      spectralOpNorm (B - A) / δ_gap := by
    rw [← hsin_eq]
    exact (le_max_left _ _).trans hwed
  rw [Real.dist_eq]
  have hentry : |(topLeftProj B k hk - topLeftProj A k hk) i j| ≤
      spectralOpNorm (topLeftProj B k hk - topLeftProj A k hk) :=
    entry_abs_le_spectralOpNorm _ i j
  calc |topLeftProj B k hk i j - topLeftProj A k hk i j|
      ≤ spectralOpNorm (B - A) / δ_gap := hentry.trans hop_le
    _ < (ε * g / 2) / (g / 2) := by
        rw [div_lt_div_iff₀ hδ_gap_pos (by positivity)]
        have h1 : spectralOpNorm (B - A) * (g / 2) ≤ spectralOpNorm (B - A) * δ_gap :=
          mul_le_mul_of_nonneg_left hδ_gap_gt.le (spectralOpNorm_nonneg _)
        have h2 : spectralOpNorm (B - A) * δ_gap < (ε * g / 2) * δ_gap :=
          mul_lt_mul_of_pos_right hE_eps hδ_gap_pos
        linarith
    _ = ε := by field_simp [hgap.ne']

/-- Fixed `k`-dimensional fallback subspace `span {e_0, ..., e_{k-1}} ⊆ ℝ^d`. -/
private noncomputable def fallbackSubspace (d k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range fun i : Fin k ↦
    if h : i.1 < d then EuclideanSpace.single (⟨i.1, h⟩ : Fin d) (1 : ℝ) else 0)

private theorem finrank_fallbackSubspace {d k : ℕ} (hkd : k ≤ d) :
    Module.finrank ℝ (fallbackSubspace d k) = k := by
  let v : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ EuclideanSpace.single (⟨i.1, by omega⟩ : Fin d) (1 : ℝ)
  have hsub : fallbackSubspace d k = Submodule.span ℝ (Set.range v) := by
    unfold fallbackSubspace
    congr 1; ext x; simp [v, show ∀ i : Fin k, i.1 < d from fun i ↦ by omega]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [v, EuclideanSpace.inner_single_right]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.1, by omega⟩ : Fin d) ≠ ⟨j.1, by omega⟩ := fun h ↦ by
        have hval : (⟨i.1, by omega⟩ : Fin d).1 = (⟨j.1, by omega⟩ : Fin d).1 := congrArg Fin.val h
        exact hij (Fin.ext hval)
      simp [hij, hne]
  rw [hsub, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]

/-- Globally Borel-measurable version of `topLeftProj` agreeing with `topLeftProj` on the
full-measure open singular-value gap locus `{X | s_{k+1}(X) < s_k(X)}`. -/
noncomputable def topLeftProjMeas {d m : ℕ} (k : ℕ) (hk : k ≤ min d m)
    (X : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  if kthSingVal X (k + 1) < kthSingVal X k then
    topLeftProj X k hk
  else
    orthProjMatrix (fallbackSubspace d k)

/-- Every value of `topLeftProjMeas` is the orthogonal projection matrix of some `k`-dimensional
subspace `U ⊆ ℝ^d`. -/
theorem exists_subspace_eq_topLeftProjMeas {d m k : ℕ} (hk : k ≤ min d m)
    (X : Matrix (Fin d) (Fin m) ℝ) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      Module.finrank ℝ U = k ∧ topLeftProjMeas k hk X = orthProjMatrix U := by
  unfold topLeftProjMeas
  split_ifs
  · exact ⟨topLeftSingularSubspace X k hk, (topSingularSubspacePair_spec X hk).2.1,
      topLeftProj_eq X k hk⟩
  · exact ⟨fallbackSubspace d k, finrank_fallbackSubspace (le_trans hk (Nat.min_le_left d m)), rfl⟩

/-- On the open singular-value gap locus `s_{k+1}(X) < s_k(X)`, `topLeftProjMeas` agrees with
`topLeftProj`. -/
theorem topLeftProjMeas_of_lt {d m k : ℕ} (hk : k ≤ min d m) {X : Matrix (Fin d) (Fin m) ℝ}
    (hlt : kthSingVal X (k + 1) < kthSingVal X k) :
    topLeftProjMeas k hk X = topLeftProj X k hk := by
  unfold topLeftProjMeas
  simp [hlt]

/-- `topLeftProjMeas k hk` is globally Borel measurable. -/
theorem measurable_topLeftProjMeas {d m k : ℕ} (hk : k ≤ min d m) :
    Measurable (topLeftProjMeas (d := d) (m := m) k hk) := by
  classical
  let U : Set (Matrix (Fin d) (Fin m) ℝ) :=
    {X | kthSingVal X (k + 1) < kthSingVal X k}
  have hU : IsOpen U := isOpen_kthSingVal_gap d m k
  have hcont : ContinuousOn (fun X : Matrix (Fin d) (Fin m) ℝ ↦ topLeftProj X k hk) U :=
    continuousOn_topLeftProj_gap hk
  refine measurable_of_isOpen fun W hW ↦ ?_
  have hpre : (topLeftProjMeas (d := d) (m := m) k hk) ⁻¹' W =
      (U ∩ (fun X ↦ topLeftProj X k hk) ⁻¹' W) ∪
        (if orthProjMatrix (fallbackSubspace d k) ∈ W then Uᶜ else ∅) := by
    ext X
    simp only [Set.mem_preimage, topLeftProjMeas, Set.mem_union, Set.mem_inter_iff]
    by_cases hX : X ∈ U
    · have hlt : kthSingVal X (k + 1) < kthSingVal X k := hX
      simp [hlt, hX]
    · have hnot : ¬ kthSingVal X (k + 1) < kthSingVal X k := hX
      simp only [hnot, ↓reduceIte, hX, false_and, false_or]
      split_ifs with hmem
      · simp [hmem, hX]
      · simp [hmem]
  rw [hpre]
  refine MeasurableSet.union (hcont.isOpen_inter_preimage hU hW).measurableSet ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

end ContinuityAndMeasurability

/-! ### Section 3: Half-Split Fubini Conditioning -/

section HalfSplitConditioning

private theorem matrix_of_measurable (d q : ℕ) :
    Measurable (fun f : Fin d × Fin q → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  exact measurable_pi_apply (i, j)

/-- **First-half Fubini conditioning bridge**: given an i.i.d. `N(0, σ²)` noise matrix
`C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ` (`σ > 0`), deterministic signal `B`, and any
measurable bad event `Bad ⊆ Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ`,
if `Bad` has probability at most `δ` under `firstHalf C` for every fixed `k`-dimensional subspace
`U ⊆ ℝ^d`, then the joint event with the random SVD projector `topLeftProj (secondHalfData (B + C))`
also has probability at most `δ`. -/
theorem prob_firstHalf_topLeftProj_le_of_fixed_subspace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    {σ : ℝ} (hσ : 0 < σ) (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun ω (p : Fin d × Fin (2 * m + 1)) ↦ C ω p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {Bad : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ)}
    (hBad : MeasurableSet Bad) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfixed : ∀ U : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ U = k →
      (Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
        {f | (orthProjMatrix U, Matrix.of fun i j ↦ f (i, j)) ∈ Bad} ≤ δ) :
    P.real {ω | (topLeftProj (secondHalfData (B + C ω)) k hkm, firstHalf (C ω)) ∈ Bad} ≤ δ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 = 0 at this
    nlinarith
  let μ_all := Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 v
  let φ_all : (Fin d × Fin (2 * m + 1) → ℝ) → Matrix (Fin d) (Fin (2 * m + 1)) ℝ :=
    fun f ↦ Matrix.of fun i j ↦ f (i, j)
  let p1 : Fin d × Fin (2 * m + 1) → Prop := fun p ↦ p.2.1 < m ∨ p.2.1 = 2 * m
  have : DecidablePred p1 := fun p ↦ inferInstance
  -- Define index bijections between `Fin d × Fin (m + 1)` and `{p // p1 p}`,
  -- and between `Fin d × Fin m` and `{p // ¬ p1 p}`:
  let e1 : Fin d × Fin (m + 1) ≃ {p : Fin d × Fin (2 * m + 1) // p1 p} :=
    { toFun := fun q ↦
        ⟨(q.1, if h : q.2.1 < m then ⟨q.2.1, by omega⟩ else ⟨2 * m, by omega⟩), by
          dsimp only [p1]; split_ifs with h <;> simp [h]⟩
      invFun := fun p ↦
        (p.1.1, if h : p.1.2.1 < m then ⟨p.1.2.1, by omega⟩ else ⟨m, by omega⟩)
      left_inv := fun q ↦ by
        refine Prod.ext rfl (Fin.ext ?_)
        dsimp only
        by_cases h1 : q.2.1 < m
        · simp [h1]
        · have hnot : ¬ (2 * m < m) := by omega
          have hqm : q.2.1 = m := by omega
          simp [hnot, hqm]
      right_inv := fun p ↦ by
        refine Subtype.ext (Prod.ext rfl (Fin.ext ?_))
        dsimp only
        rcases p.2 with h | h
        · simp [h]
        · have hnot2m : ¬ 2 * m < m := by omega
          simp [hnot2m, h] }
  let e2 : Fin d × Fin m ≃ {p : Fin d × Fin (2 * m + 1) // ¬ p1 p} :=
    { toFun := fun q ↦
        ⟨(q.1, ⟨q.2.1 + m, by omega⟩), by dsimp only [p1]; omega⟩
      invFun := fun p ↦ (p.1.1, ⟨p.1.2.1 - m, by have := p.2; dsimp only [p1] at this; omega⟩)
      left_inv := fun q ↦ Prod.ext rfl (Fin.ext (by dsimp only; omega))
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (Fin.ext (by
        have := p.2; dsimp only [p1] at this; dsimp only; omega))) }
  -- Construct the measure-preserving split `μ_all → μ₁ × μ₂`:
  let μ₁ := Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 v
  let μ₂ := Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 v
  let splitEquiv : (Fin d × Fin (2 * m + 1) → ℝ) ≃ᵐ
      (Fin d × Fin (m + 1) → ℝ) × (Fin d × Fin m → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d × Fin (2 * m + 1) ↦ ℝ) p1).trans
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e1.symm).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e2.symm))
  have hmp_split : MeasurePreserving splitEquiv μ_all (μ₁.prod μ₂) := by
    have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 v) p1
    have h2 := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 v) e1.symm
    have h3 := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin d × Fin m ↦ gaussianReal 0 v) e2.symm
    exact (h2.prod h3).comp h1
  -- Check how `firstHalf` and `secondHalfData` factor through `splitEquiv`:
  have hfirst_eq : ∀ f : Fin d × Fin (2 * m + 1) → ℝ,
      firstHalf (φ_all f) = Matrix.of fun i j ↦ (splitEquiv f).1 (i, j) := by
    intro f; ext i j
    rw [firstHalf_apply]
    simp only [φ_all, splitEquiv, MeasurableEquiv.trans_apply,
      MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_apply,
      MeasurableEquiv.piCongrLeft, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piCongrLeft,
      Equiv.piCongrLeft'_symm_apply, Equiv.piEquivPiSubtypeProd, Equiv.symm_symm,
      Matrix.of_apply, e1, Equiv.coe_fn_mk, eq_rec_constant]
    split_ifs <;> rfl
  have hsecond_eq : ∀ f : Fin d × Fin (2 * m + 1) → ℝ,
      secondHalfData (B + φ_all f) =
        secondHalfData B + Matrix.of fun i j ↦ (splitEquiv f).2 (i, j) := by
    intro f; ext i j
    rw [secondHalfData_apply, Matrix.add_apply, Matrix.add_apply, secondHalfData_apply]
    simp only [φ_all, splitEquiv, MeasurableEquiv.trans_apply,
      MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_apply,
      MeasurableEquiv.piCongrLeft, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piCongrLeft,
      Equiv.piCongrLeft'_symm_apply, Equiv.piEquivPiSubtypeProd, Equiv.symm_symm,
      Matrix.of_apply, e2, Equiv.coe_fn_mk, eq_rec_constant]
  -- Define the measurable surrogate event using `topLeftProjMeas`:
  let g : (Fin d × Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun f₂ ↦ topLeftProjMeas k hkm (secondHalfData B + Matrix.of fun i j ↦ f₂ (i, j))
  have hm_add : Measurable (fun f₂ : Fin d × Fin m → ℝ ↦
      secondHalfData B + Matrix.of fun i j ↦ f₂ (i, j)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.add (measurable_pi_apply (i, j))
  have hm_g : Measurable g := (measurable_topLeftProjMeas hkm).comp hm_add
  let S_meas : Set ((Fin d × Fin (m + 1) → ℝ) × (Fin d × Fin m → ℝ)) :=
    {q | (g q.2, Matrix.of fun i j ↦ q.1 (i, j)) ∈ Bad}
  have hm_S : MeasurableSet S_meas :=
    hBad.preimage ((hm_g.comp measurable_snd).prodMk
      ((matrix_of_measurable d (m + 1)).comp measurable_fst))
  -- Step 1: Bound `(μ₁.prod μ₂).real S_meas ≤ δ` by Fubini!
  have hprod_le : (μ₁.prod μ₂).real S_meas ≤ δ := by
    rw [Measure.real_def, Measure.prod_apply_symm hm_S]
    have hslice : ∀ f₂ : Fin d × Fin m → ℝ,
        μ₁ ((fun f₁ ↦ (f₁, f₂)) ⁻¹' S_meas) ≤ ENNReal.ofReal δ := by
      intro f₂
      obtain ⟨U, hdimU, hUeq⟩ := exists_subspace_eq_topLeftProjMeas hkm
        (secondHalfData B + Matrix.of fun i j ↦ f₂ (i, j))
      have hset_eq : (fun f₁ ↦ (f₁, f₂)) ⁻¹' S_meas =
          {f₁ | (orthProjMatrix U, Matrix.of fun i j ↦ f₁ (i, j)) ∈ Bad} := by
        ext f₁; simp [S_meas, g, hUeq]
      rw [hset_eq]
      have hbd := hfixed U hdimU
      rw [Measure.real_def] at hbd
      exact ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ₁ _) hδ |>.mpr hbd
    have hlint : ∫⁻ f₂, μ₁ ((fun f₁ ↦ (f₁, f₂)) ⁻¹' S_meas) ∂μ₂ ≤ ENNReal.ofReal δ := by
      calc ∫⁻ f₂, μ₁ ((fun f₁ ↦ (f₁, f₂)) ⁻¹' S_meas) ∂μ₂
          ≤ ∫⁻ _f₂, ENNReal.ofReal δ ∂μ₂ := lintegral_mono hslice
        _ = ENNReal.ofReal δ := by simp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hδ)
  -- Step 2: Pull back through `splitEquiv` and `hC`, using a.s. equality `topLeftProj = g`!
  let N_bad : Set (Fin d × Fin m → ℝ) :=
    {f₂ | ¬ kthSingVal (secondHalfData B + Matrix.of fun i j ↦ f₂ (i, j)) (k + 1) <
      kthSingVal (secondHalfData B + Matrix.of fun i j ↦ f₂ (i, j)) k}
  have hm_N : MeasurableSet N_bad :=
    ((isOpen_kthSingVal_gap d m k).preimage
      (continuous_const.add (continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_apply (i, j)))).measurableSet.compl
  have hN_zero : μ₂ N_bad = 0 := ae_kthSingVal_lt hk1 hkm (secondHalfData B) hv
  let E_all : Set (Fin d × Fin (2 * m + 1) → ℝ) :=
    splitEquiv ⁻¹' (S_meas ∪ Set.univ ×ˢ N_bad)
  have hm_E : MeasurableSet E_all :=
    (hm_S.union (MeasurableSet.univ.prod hm_N)).preimage splitEquiv.measurable
  have hE_sub : {ω | (topLeftProj (secondHalfData (B + C ω)) k hkm, firstHalf (C ω)) ∈ Bad} ⊆
      (fun ω p ↦ C ω p.1 p.2) ⁻¹' E_all := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E_all, Set.mem_union, Set.mem_prod,
      Set.mem_univ, true_and] at hω ⊢
    by_cases hgap : (splitEquiv (fun p ↦ C ω p.1 p.2)).2 ∈ N_bad
    · exact Or.inr hgap
    · left
      simp only [N_bad, Set.mem_ofPred_eq, not_not] at hgap
      have hCeq : C ω = φ_all (fun p ↦ C ω p.1 p.2) := by ext i j; rfl
      have hsec := hsecond_eq (fun p ↦ C ω p.1 p.2)
      have hfir := hfirst_eq (fun p ↦ C ω p.1 p.2)
      simp only [S_meas, Set.mem_ofPred_eq, g, topLeftProjMeas, hgap, ↓reduceIte]
      rwa [← hsec, ← hfir, ← hCeq]
  have hmeas_E : P ((fun ω p ↦ C ω p.1 p.2) ⁻¹' E_all) = (μ₁.prod μ₂) S_meas := by
    rw [← Measure.map_apply_of_aemeasurable hC.aemeasurable hm_E, hC.map_eq,
      hmp_split.measure_preimage (hm_S.union (MeasurableSet.univ.prod hm_N)).nullMeasurableSet]
    have hnull : (μ₁.prod μ₂) (Set.univ ×ˢ N_bad) = 0 := by
      rw [Measure.prod_prod, hN_zero, mul_zero]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
      (measure_mono Set.subset_union_left)
  have hprob_E : P.real ((fun ω p ↦ C ω p.1 p.2) ⁻¹' E_all) = (μ₁.prod μ₂).real S_meas := by
    rw [Measure.real_def, Measure.real_def, hmeas_E]
  have hP_ne_top : P ((fun ω p ↦ C ω p.1 p.2) ⁻¹' E_all) ≠ ⊤ := by
    rw [hmeas_E]; exact measure_ne_top _ _
  exact (measureReal_mono hE_sub hP_ne_top).trans (hprob_E.le.trans hprod_le)

/-- **Second-half Fubini conditioning bridge**: exact symmetric twin of
`prob_firstHalf_topLeftProj_le_of_fixed_subspace` for
`(topLeftProj (firstHalfData (B + C ω)) k hkm, secondHalf (C ω))`. -/
theorem prob_secondHalf_topLeftProj_le_of_fixed_subspace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    {σ : ℝ} (hσ : 0 < σ) (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun ω (p : Fin d × Fin (2 * m + 1)) ↦ C ω p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {Bad : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ)}
    (hBad : MeasurableSet Bad) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfixed : ∀ U : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ U = k →
      (Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
        {f | (orthProjMatrix U, Matrix.of fun i j ↦ f (i, j)) ∈ Bad} ≤ δ) :
    P.real {ω | (topLeftProj (firstHalfData (B + C ω)) k hkm, secondHalf (C ω)) ∈ Bad} ≤ δ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  -- Swap the first `m` columns with columns `m .. 2m - 1`, leaving query column `2m` fixed!
  let swapFun : Fin (2 * m + 1) → Fin (2 * m + 1) := fun j ↦
    if h1 : j.1 < m then ⟨j.1 + m, by omega⟩
    else if h2 : j.1 < 2 * m then ⟨j.1 - m, by omega⟩
    else j
  have hswap_inv : ∀ j : Fin (2 * m + 1), swapFun (swapFun j) = j := fun j ↦ by
    apply Fin.ext
    by_cases h1 : j.1 < m
    · have hnot : ¬ j.1 + m < m := by omega
      have hlt : j.1 + m < 2 * m := by omega
      simp [swapFun, h1, hnot, hlt]
    · by_cases h2 : j.1 < 2 * m
      · have hlt : j.1 - m < m := by omega
        simp only [swapFun, h1, h2, ↓reduceDIte, hlt]
        omega
      · simp [swapFun, h1, h2]
  let swapCol : Fin (2 * m + 1) ≃ Fin (2 * m + 1) :=
    { toFun := swapFun
      invFun := swapFun
      left_inv := hswap_inv
      right_inv := hswap_inv }
  let B' : Matrix (Fin d) (Fin (2 * m + 1)) ℝ := Matrix.of fun i j ↦ B i (swapCol j)
  let C' : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ := fun ω ↦ Matrix.of fun i j ↦ C ω i (swapCol j)
  have hC' : HasLaw (fun ω (p : Fin d × Fin (2 * m + 1)) ↦ C' ω p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 v) P := by
    let e : Fin d × Fin (2 * m + 1) ≃ Fin d × Fin (2 * m + 1) :=
      Equiv.prodCongr (Equiv.refl (Fin d)) swapCol
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 v) e.symm
    have hcomp : (fun ω (p : Fin d × Fin (2 * m + 1)) ↦ C' ω p.1 p.2) =
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm) ∘
          (fun ω p ↦ C ω p.1 p.2) := by
      ext ω p
      simp [C', e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact (MeasurableEquiv.piCongrLeft _ e.symm).measurable.comp_aemeasurable hC.aemeasurable
    · rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
        (MeasurableEquiv.piCongrLeft _ e.symm).measurable.aemeasurable hC.aemeasurable,
        hC.map_eq, hmp.map_eq]
  have heq_set :
      {ω | (topLeftProj (firstHalfData (B + C ω)) k hkm, secondHalf (C ω)) ∈ Bad} =
      {ω | (topLeftProj (secondHalfData (B' + C' ω)) k hkm, firstHalf (C' ω)) ∈ Bad} := by
    ext ω
    have h1 : secondHalfData (B' + C' ω) = firstHalfData (B + C ω) := by
      ext i j
      rw [secondHalfData_apply, firstHalfData_apply]
      have hj : j.1 + m < 2 * m := by omega
      have hnot : ¬ j.1 + m < m := by omega
      simp [B', C', swapCol, swapFun, hnot, hj]
    have h2 : firstHalf (C' ω) = secondHalf (C ω) := by
      ext i j
      rw [firstHalf_apply, secondHalf_apply]
      by_cases hj : j.1 < m
      · simp [C', swapCol, swapFun, hj]
      · have hnot1 : ¬ 2 * m < m := by omega
        simp [C', swapCol, swapFun, hj, hnot1]
    simp [h1, h2]
  rw [heq_set]
  exact prob_firstHalf_topLeftProj_le_of_fixed_subspace hk1 hkm hσ B' hC' hBad hδ hfixed

end HalfSplitConditioning

end Papers.arxiv_2604_03831
