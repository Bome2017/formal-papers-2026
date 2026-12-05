module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.GaussianPairings

/-!
# Fourth-Moment Hypercontractivity, Disjoint-Octuple Covariance, and Shifted-Lattice Angles

This module formalizes the fourth-moment Gaussian hypercontractivity bound, disjoint-octuple
covariance vanishing, and shifted-lattice non-degenerate angle geometry used in the proof of Lemma
`\label{lem:Gaussian expectations}` in Section 3 of Niko Nikov and
Leonardo Tolomeo, *"Gaussian measures under the Navier-Stokes and heat flows are mutually
singular"*, `arXiv:2610.23591`, under standard Lean axioms:

1. **Fourth-moment hypercontractivity and disjoint-octuple covariance vanishing**:
   `integral_norm_pow_four_quadModePair_le` establishing `𝔼[‖V‖^4] ≤ 4 (𝔼[‖V‖^2])^2` for quadratic
   mode interactions, and `cov_quadModePair_inner_eq_zero_of_disjoint` establishing covariance
   vanishing across sign-disjoint frequency octuples.
2. **Shifted-lattice non-degenerate angle lemma**:
   `exists_shifted_lattice_good_angle` constructing for every `d ≥ 2` and `n ≠ 0` integer
   frequencies `n₁ + n₂ = n` whose half-difference `m = (n₂ - n₁) / 2` satisfies `1 ≤ ‖m‖ ≤ C_d`
   and `(1/4) ‖n‖^2 ‖m‖^2 ≤ ⟪n, m⟫^2 ≤ (3/4) ‖n‖^2 ‖m‖^2`.

## Main declarations

* `integral_norm_pow_four_quadModePair_le`
* `cov_quadModePair_inner_eq_zero_of_disjoint`
* `exists_shifted_lattice_good_angle`

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 3 (`\label{sec:gaussian}`, Proof of Lemma `\label{lem:Gaussian expectations}`,
  lines 755–830, including `\label{eqn:good m}`).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open Finset MeasureTheory Complex WithLp
open scoped BigOperators Real ComplexConjugate InnerProductSpace

/-! ### 1. Fourth-Moment Hypercontractivity and Disjoint-Octuple Covariance Vanishing -/

private lemma mul_sum_mul_sum {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..

section HypercontractivityAndCov

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {G : (Fin d → ℤ) → Ω → CVec d} {P : Measure Ω} [IsVecHermitianGaussianModes G P]

private lemma sum_quad_re_le_sq {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ) :
    (∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
      f a₁ b₁ * starRingEnd ℂ (f a₁ b₂) * (f a₂ b₂ * starRingEnd ℂ (f a₂ b₁))).re ≤
    (∑ a : α, ∑ b : β, ‖f a b‖ ^ 2) ^ 2 := by
  have hC : ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
      f a₁ b₁ * starRingEnd ℂ (f a₁ b₂) * (f a₂ b₂ * starRingEnd ℂ (f a₂ b₁)) =
      ∑ b₁ : β, ∑ b₂ : β,
        (∑ a₁ : α, f a₁ b₁ * starRingEnd ℂ (f a₁ b₂)) *
        starRingEnd ℂ (∑ a₂ : α, f a₂ b₁ * starRingEnd ℂ (f a₂ b₂)) := by
    have hswap (b₁ b₂ : β) :
        (∑ a₁ : α, f a₁ b₁ * starRingEnd ℂ (f a₁ b₂)) *
        starRingEnd ℂ (∑ a₂ : α, f a₂ b₁ * starRingEnd ℂ (f a₂ b₂)) =
        ∑ a₁ : α, ∑ a₂ : α,
          f a₁ b₁ * starRingEnd ℂ (f a₁ b₂) * (f a₂ b₂ * starRingEnd ℂ (f a₂ b₁)) := by
      rw [map_sum, mul_sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    simp_rw [hswap]
    conv_rhs => arg 2; ext b₁; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    conv_rhs => arg 2; ext b₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hC]
  simp only [Complex.re_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  calc ∑ b₁ : β, ∑ b₂ : β, ‖∑ a : α, f a b₁ * starRingEnd ℂ (f a b₂)‖ ^ 2
      ≤ ∑ b₁ : β, ∑ b₂ : β, (∑ a : α, ‖f a b₁‖ * ‖f a b₂‖) ^ 2 :=
        Finset.sum_le_sum fun b₁ _ ↦ Finset.sum_le_sum fun b₂ _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le ..).trans (by simp)) 2
    _ ≤ ∑ b₁ : β, ∑ b₂ : β, (∑ a : α, ‖f a b₁‖ ^ 2) * (∑ a : α, ‖f a b₂‖ ^ 2) :=
        Finset.sum_le_sum fun b₁ _ ↦ Finset.sum_le_sum fun b₂ _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ ‖f a b₁‖) (fun a ↦ ‖f a b₂‖)
    _ = (∑ a : α, ∑ b : β, ‖f a b‖ ^ 2) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
        conv_lhs => arg 1; rw [Finset.sum_comm]

private lemma sum_four_delta_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → ι → ι → ι → ℂ) :
    ∑ u₁, ∑ u₂, ∑ u₃, ∑ u₄, F u₁ u₂ u₃ u₄ *
      ((if u₁ = u₃ then (1 : ℂ) else 0) * (if u₂ = u₄ then 1 else 0) +
       (if u₁ = u₄ then 1 else 0) * (if u₂ = u₃ then 1 else 0)) =
    ∑ u₁, ∑ u₂, (F u₁ u₂ u₁ u₂ + F u₁ u₂ u₂ u₁) := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp [mul_ite]
  · refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [Finset.sum_comm]
    simp [mul_ite]

/-- Fourth-moment hypercontractivity for bilinear Gaussian mode interactions: for every $n \ne 0$
and $n_1 + n_2 = n$,
$$
  \mathbb{E}\bigl| \Pi_n [(g_{n_1} \cdot n) g_{n_2} + (g_{n_2} \cdot n) g_{n_1}] \bigr|^4
  \le 4 \Bigl( \mathbb{E}\bigl|
    \Pi_n [(g_{n_1} \cdot n) g_{n_2} + (g_{n_2} \cdot n) g_{n_1}] \bigr|^2 \Bigr)^2.
$$
-/
theorem integral_norm_pow_four_quadModePair_le {n n₁ n₂ : Fin d → ℤ}
    (hn : n ≠ 0) (hsum : n₁ + n₂ = n) :
    ∫ ω, ‖quadModePair G n n₁ n₂ ω‖ ^ 4 ∂P ≤
      4 * (∫ ω, ‖quadModePair G n n₁ n₂ ω‖ ^ 2 ∂P) ^ 2 := by
  by_cases h12 : n₁ = n₂
  · subst h12; simp [quadModePair_eq_zero_of_eq G hsum]
  by_cases hn₁ : n₁ = 0
  · subst hn₁; simp
  by_cases hn₂ : n₂ = 0
  · subst hn₂; simp
  let B := quadModeCoeff n n₁ n₂
  have hadd_ne : n₁ + n₂ ≠ 0 := hsum.symm ▸ hn
  have hdisj : ∀ a ∈ ({n₁, -n₁} : Finset (Fin d → ℤ)),
      ∀ b ∈ ({n₂, -n₂} : Finset (Fin d → ℤ)), a + b ≠ 0 := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hadd_ne
    · exact mt add_neg_eq_zero.mp h12
    · exact mt neg_add_eq_zero.mp h12
    · intro h; apply hadd_ne; rw [← neg_eq_zero, neg_add]; exact h
  have hsq_pt (ω : Ω) : ((‖quadModePair G n n₁ n₂ ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Fin d × Fin d × Fin d × Fin d × Fin d,
        (B p.1 p.2.1 p.2.2.1 * starRingEnd ℂ (B p.1 p.2.2.2.1 p.2.2.2.2)) *
          ((G n₁ ω p.2.1 * G (-n₁) ω p.2.2.2.1) * (G n₂ ω p.2.2.1 * G (-n₂) ω p.2.2.2.2)) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Complex.ofReal_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, quadModePair_apply_eq_sum, map_sum]
    simp_rw [map_sum, map_mul, IsVecHermitianGaussianModes.conj_apply P, Fintype.sum_prod_type]
    rw [mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    simp_rw [mul_sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun k₂ _ ↦ by simp only [B]; ring
  set M2 : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ‖B i j k‖ ^ 2
  have hM2 : ∫ ω, ‖quadModePair G n n₁ n₂ ω‖ ^ 2 ∂P = M2 := by
    have hC : ((∫ ω, ‖quadModePair G n n₁ n₂ ω‖ ^ 2 ∂P : ℝ) : ℂ) = (M2 : ℂ) := by
      rw [← integral_complex_ofReal, show _ = _ from funext hsq_pt,
        integral_finsetSum _ fun p _ ↦
          ((integrable_mul_four_G (G := G) (P := P) n₁ (-n₁) n₂ (-n₂)
            p.2.1 p.2.2.2.1 p.2.2.1 p.2.2.2.2).congr (ae_of_all _ fun _ ↦ by ring)).const_mul _]
      have hfac (j₁ j₂ k₁ k₂ : Fin d) :
          ∫ ω, (G n₁ ω j₁ * G (-n₁) ω j₂) * (G n₂ ω k₁ * G (-n₂) ω k₂) ∂P =
            (if j₁ = j₂ then (1 : ℂ) else 0) * (if k₁ = k₂ then 1 else 0) := by
        have h := IsVecHermitianGaussianModes.integral_mul_prod_eq_of_add_ne_zero
          (G := G) (P := P) (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
          ![n₁, -n₁] ![j₁, j₂] ![n₂, -n₂] ![k₁, k₂] (fun u _ v _ ↦ by
            fin_cases u <;> fin_cases v <;> exact hdisj _ (by simp) _ (by simp))
        simpa [Fin.prod_univ_two, add_neg_cancel] using h
      simp only [Fintype.sum_prod_type, integral_const_mul, hfac, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, M2, Complex.ofReal_sum]
    exact Complex.ofReal_injective hC
  have h4_self (a : Fin d → ℤ) (ha : a ≠ 0) (u₁ u₂ u₃ u₄ : Fin d) :
      ∫ ω, G a ω u₁ * G a ω u₂ * G (-a) ω u₃ * G (-a) ω u₄ ∂P =
        (if u₁ = u₃ then (1 : ℂ) else 0) * (if u₂ = u₄ then 1 else 0) +
        (if u₁ = u₄ then 1 else 0) * (if u₂ = u₃ then 1 else 0) := by
    have h2a : a + a ≠ 0 := fun h ↦ ha (funext fun i ↦ by
      have hi : a i + a i = 0 := congrFun h i; change a i = 0; omega)
    rw [integral_mul_four_G_wick (G := G) (P := P)]
    simp only [h2a, add_neg_cancel, and_false, and_true, ↓reduceIte, zero_mul, zero_add]
  have hfac8 (j₁ j₂ j₃ j₄ k₁ k₂ k₃ k₄ : Fin d) :
      ∫ ω, (G n₁ ω j₁ * G n₁ ω j₂ * G (-n₁) ω j₃ * G (-n₁) ω j₄) *
           (G n₂ ω k₁ * G n₂ ω k₂ * G (-n₂) ω k₃ * G (-n₂) ω k₄) ∂P =
        ((if j₁ = j₃ then (1 : ℂ) else 0) * (if j₂ = j₄ then 1 else 0) +
         (if j₁ = j₄ then 1 else 0) * (if j₂ = j₃ then 1 else 0)) *
        ((if k₁ = k₃ then (1 : ℂ) else 0) * (if k₂ = k₄ then 1 else 0) +
         (if k₁ = k₄ then 1 else 0) * (if k₂ = k₃ then 1 else 0)) := by
    have h := IsVecHermitianGaussianModes.integral_mul_prod_eq_of_add_ne_zero
      (G := G) (P := P) (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 4))
      ![n₁, n₁, -n₁, -n₁] ![j₁, j₂, j₃, j₄] ![n₂, n₂, -n₂, -n₂] ![k₁, k₂, k₃, k₄]
      (fun u _ v _ ↦ by fin_cases u <;> fin_cases v <;> exact hdisj _ (by simp) _ (by simp))
    have hp1 (ω : Ω) :
        (∏ u : Fin 4, G (![n₁, n₁, -n₁, -n₁] u) ω (![j₁, j₂, j₃, j₄] u)) =
          G n₁ ω j₁ * G n₁ ω j₂ * G (-n₁) ω j₃ * G (-n₁) ω j₄ := by
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hp2 (ω : Ω) :
        (∏ v : Fin 4, G (![n₂, n₂, -n₂, -n₂] v) ω (![k₁, k₂, k₃, k₄] v)) =
          G n₂ ω k₁ * G n₂ ω k₂ * G (-n₂) ω k₃ * G (-n₂) ω k₄ := by
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp_rw [hp1, hp2] at h
    rwa [h4_self n₁ hn₁, h4_self n₂ hn₂] at h
  have h4_C : ((∫ ω, ‖quadModePair G n n₁ n₂ ω‖ ^ 4 ∂P : ℝ) : ℂ) =
      ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        (B i₁ j₁ k₁ * starRingEnd ℂ (B i₁ j₁ k₁) *
          (B i₂ j₂ k₂ * starRingEnd ℂ (B i₂ j₂ k₂)) +
         B i₁ j₁ k₁ * starRingEnd ℂ (B i₁ j₁ k₂) *
          (B i₂ j₂ k₂ * starRingEnd ℂ (B i₂ j₂ k₁)) +
         B i₁ j₁ k₁ * starRingEnd ℂ (B i₁ j₂ k₁) *
          (B i₂ j₂ k₂ * starRingEnd ℂ (B i₂ j₁ k₂)) +
         B i₁ j₁ k₁ * starRingEnd ℂ (B i₁ j₂ k₂) *
          (B i₂ j₂ k₂ * starRingEnd ℂ (B i₂ j₁ k₁))) := by
    rw [← integral_complex_ofReal]
    let Q := Fin d × Fin d × Fin d × Fin d × Fin d
    have hpt4 : (fun ω ↦ ((‖quadModePair G n n₁ n₂ ω‖ ^ 4 : ℝ) : ℂ)) =
        fun ω ↦ ∑ q : Q × Q,
          (B q.1.1 q.1.2.1 q.1.2.2.1 * B q.2.1 q.2.2.1 q.2.2.2.1 *
            starRingEnd ℂ (B q.1.1 q.1.2.2.2.1 q.1.2.2.2.2) *
            starRingEnd ℂ (B q.2.1 q.2.2.2.2.1 q.2.2.2.2.2)) *
          ((G n₁ ω q.1.2.1 * G n₁ ω q.2.2.1 * G (-n₁) ω q.1.2.2.2.1 * G (-n₁) ω q.2.2.2.2.1) *
           (G n₂ ω q.1.2.2.1 * G n₂ ω q.2.2.2.1 * G (-n₂) ω q.1.2.2.2.2 *
            G (-n₂) ω q.2.2.2.2.2)) := by
      ext ω
      have hpow : ((‖quadModePair G n n₁ n₂ ω‖ ^ 4 : ℝ) : ℂ) =
          ((‖quadModePair G n n₁ n₂ ω‖ ^ 2 : ℝ) : ℂ) *
          ((‖quadModePair G n n₁ n₂ ω‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hpow, hsq_pt ω, mul_sum_mul_sum]
      conv_rhs => rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpt4, integral_finsetSum _ fun q _ ↦
      (integrable_mul_eight_G (G := G) (P := P) n₁ n₁ (-n₁) (-n₁) n₂ n₂ (-n₂) (-n₂)
        q.1.2.1 q.2.2.1 q.1.2.2.2.1 q.2.2.2.2.1
        q.1.2.2.1 q.2.2.2.1 q.1.2.2.2.2 q.2.2.2.2.2).const_mul _]
    simp_rw [integral_const_mul, hfac8]
    let R := Fin d × Fin d × Fin d × Fin d × Fin d × Fin d × Fin d × Fin d × Fin d × Fin d
    let e : Q × Q ≃ R :=
      { toFun := fun q ↦
          (q.1.1, q.2.1, q.1.2.1, q.2.2.1, q.1.2.2.2.1, q.2.2.2.2.1,
           q.1.2.2.1, q.2.2.2.1, q.1.2.2.2.2, q.2.2.2.2.2)
        invFun := fun r ↦
          ((r.1, r.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1),
           (r.2.1, r.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2))
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    refine (Fintype.sum_equiv e _
      (fun r : R ↦
        (B r.1 r.2.2.1 r.2.2.2.2.2.2.1 * B r.2.1 r.2.2.2.1 r.2.2.2.2.2.2.2.1 *
          starRingEnd ℂ (B r.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1) *
          starRingEnd ℂ (B r.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2)) *
        (((if r.2.2.1 = r.2.2.2.2.1 then (1 : ℂ) else 0) *
          (if r.2.2.2.1 = r.2.2.2.2.2.1 then 1 else 0) +
          (if r.2.2.1 = r.2.2.2.2.2.1 then 1 else 0) *
          (if r.2.2.2.1 = r.2.2.2.2.1 then 1 else 0)) *
         ((if r.2.2.2.2.2.2.1 = r.2.2.2.2.2.2.2.2.1 then (1 : ℂ) else 0) *
          (if r.2.2.2.2.2.2.2.1 = r.2.2.2.2.2.2.2.2.2 then 1 else 0) +
          (if r.2.2.2.2.2.2.1 = r.2.2.2.2.2.2.2.2.2 then 1 else 0) *
          (if r.2.2.2.2.2.2.2.1 = r.2.2.2.2.2.2.2.2.1 then 1 else 0))))
      (fun _ ↦ rfl)).trans ?_
    simp only [R, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    have hk_col (j₁ j₂ j₃ j₄ : Fin d) :
        ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄,
          (B i₁ j₁ k₁ * B i₂ j₂ k₂ * starRingEnd ℂ (B i₁ j₃ k₃) * starRingEnd ℂ (B i₂ j₄ k₄)) *
          (((if j₁ = j₃ then (1 : ℂ) else 0) * (if j₂ = j₄ then 1 else 0) +
            (if j₁ = j₄ then 1 else 0) * (if j₂ = j₃ then 1 else 0)) *
           ((if k₁ = k₃ then (1 : ℂ) else 0) * (if k₂ = k₄ then 1 else 0) +
            (if k₁ = k₄ then 1 else 0) * (if k₂ = k₃ then 1 else 0))) =
        (∑ k₁, ∑ k₂,
          (B i₁ j₁ k₁ * B i₂ j₂ k₂ * starRingEnd ℂ (B i₁ j₃ k₁) * starRingEnd ℂ (B i₂ j₄ k₂) +
           B i₁ j₁ k₁ * B i₂ j₂ k₂ * starRingEnd ℂ (B i₁ j₃ k₂) * starRingEnd ℂ (B i₂ j₄ k₁))) *
        ((if j₁ = j₃ then (1 : ℂ) else 0) * (if j₂ = j₄ then 1 else 0) +
         (if j₁ = j₄ then 1 else 0) * (if j₂ = j₃ then 1 else 0)) := by
      simp_rw [← mul_assoc]
      rw [sum_four_delta_pair (fun k₁ k₂ k₃ k₄ ↦
        B i₁ j₁ k₁ * B i₂ j₂ k₂ * starRingEnd ℂ (B i₁ j₃ k₃) * starRingEnd ℂ (B i₂ j₄ k₄) *
          ((if j₁ = j₃ then (1 : ℂ) else 0) * (if j₂ = j₄ then 1 else 0) +
           (if j₁ = j₄ then 1 else 0) * (if j₂ = j₃ then 1 else 0)))]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k₂ _ ↦ (add_mul ..).symm
    simp_rw [hk_col, sum_four_delta_pair]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
  rw [hM2]
  have hre4 := congrArg Complex.re h4_C
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.add_re, Finset.sum_add_distrib] at hre4
  rw [hre4]
  have hb1 : ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
      (B i₁ j₁ k₁ * starRingEnd ℂ (B i₁ j₁ k₁) *
        (B i₂ j₂ k₂ * starRingEnd ℂ (B i₂ j₂ k₂))).re = M2 ^ 2 := by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    conv_lhs =>
      arg 2; ext i₁; arg 2; ext i₂; arg 2; ext j₁; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i₁; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i₁; arg 2; ext j₁; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    rfl
  have hb2 : ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
      (B i₁ j₁ k₁ * starRingEnd ℂ (B i₁ j₁ k₂) *
        (B i₂ j₂ k₂ * starRingEnd ℂ (B i₂ j₂ k₁))).re ≤ M2 ^ 2 := by
    have h := sum_quad_re_le_sq (fun (p : Fin d × Fin d) (k : Fin d) ↦ B p.1 p.2 k)
    simp only [Fintype.sum_prod_type, Complex.re_sum] at h
    refine le_trans ?_ (h.trans_eq (by simp only [M2]))
    apply le_of_eq
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
  have hb3 : ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
      (B i₁ j₁ k₁ * starRingEnd ℂ (B i₁ j₂ k₁) *
        (B i₂ j₂ k₂ * starRingEnd ℂ (B i₂ j₁ k₂))).re ≤ M2 ^ 2 := by
    have h := sum_quad_re_le_sq (fun (p : Fin d × Fin d) (j : Fin d) ↦ B p.1 j p.2)
    simp only [Fintype.sum_prod_type, Complex.re_sum] at h
    have hM2' : ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, ‖B i j k‖ ^ 2 = M2 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    refine le_trans ?_ (h.trans_eq (by rw [hM2']))
    apply le_of_eq
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext i₂; rw [Finset.sum_comm]
      arg 2; ext k₂; rw [Finset.sum_comm]
      arg 2; ext j₁; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext j₁; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext j₁; arg 2; ext j₂; rw [Finset.sum_comm]
  have hb4 : ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
      (B i₁ j₁ k₁ * starRingEnd ℂ (B i₁ j₂ k₂) *
        (B i₂ j₂ k₂ * starRingEnd ℂ (B i₂ j₁ k₁))).re ≤ M2 ^ 2 := by
    have h := sum_quad_re_le_sq (fun (i : Fin d) (p : Fin d × Fin d) ↦ B i p.1 p.2)
    simp only [Fintype.sum_prod_type, Complex.re_sum] at h
    refine le_trans ?_ (h.trans_eq (by simp only [M2]))
    apply le_of_eq
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    conv_rhs => arg 2; ext j₁; rw [Finset.sum_comm]
  linarith

/-- Disjoint-octuple covariance vanishing: if no frequency among $\{n_1, n_2, n_3, n_4\}$ equals
$\pm$ any frequency among $\{n_1', n_2', n_3', n_4'\}$, then the complex covariance
$$
  \mathrm{cov}\bigl( \langle V_{n, n_1, n_2}, V_{n, n_3, n_4} \rangle,\,
    \langle V_{n', n_1', n_2'}, V_{n', n_3', n_4'} \rangle \bigr)
  = \mathbb{E}[X \overline{Y}] - \mathbb{E}[X] \overline{\mathbb{E}[Y]}
$$
vanishes identically. -/
theorem cov_quadModePair_inner_eq_zero_of_disjoint
    {n n' n₁ n₂ n₃ n₄ n₁' n₂' n₃' n₄' : Fin d → ℤ}
    (hdisj : ∀ a ∈ ([n₁, n₂, n₃, n₄] : List (Fin d → ℤ)),
      ∀ b ∈ ([n₁', n₂', n₃', n₄'] : List (Fin d → ℤ)), a ≠ b ∧ a + b ≠ 0) :
    let X : Ω → ℂ := fun ω ↦ ⟪quadModePair G n n₁ n₂ ω, quadModePair G n n₃ n₄ ω⟫_ℂ
    let Y : Ω → ℂ := fun ω ↦ ⟪quadModePair G n' n₁' n₂' ω, quadModePair G n' n₃' n₄' ω⟫_ℂ
    (∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P) -
      (∫ ω, X ω ∂P) * starRingEnd ℂ (∫ ω, Y ω ∂P) = 0 := by
  intro X Y
  have hstar_Y (ω : Ω) : starRingEnd ℂ (Y ω) =
      ⟪quadModePair G n' n₃' n₄' ω, quadModePair G n' n₁' n₂' ω⟫_ℂ := inner_conj_symm ..
  rw [← integral_conj (f := Y) (μ := P), sub_eq_zero]
  let CX (p : Fin d × Fin d × Fin d × Fin d) : ℂ :=
    ∑ i : Fin d, starRingEnd ℂ (quadModeCoeff n n₁ n₂ i p.1 p.2.1) *
      quadModeCoeff n n₃ n₄ i p.2.2.1 p.2.2.2
  let CY (q : Fin d × Fin d × Fin d × Fin d) : ℂ :=
    ∑ i : Fin d, starRingEnd ℂ (quadModeCoeff n' n₃' n₄' i q.1 q.2.1) *
      quadModeCoeff n' n₁' n₂' i q.2.2.1 q.2.2.2
  let MX (p : Fin d × Fin d × Fin d × Fin d) (ω : Ω) : ℂ :=
    G (-n₁) ω p.1 * G (-n₂) ω p.2.1 * G n₃ ω p.2.2.1 * G n₄ ω p.2.2.2
  let MY (q : Fin d × Fin d × Fin d × Fin d) (ω : Ω) : ℂ :=
    G (-n₃') ω q.1 * G (-n₄') ω q.2.1 * G n₁' ω q.2.2.1 * G n₂' ω q.2.2.2
  have hexpand (m a₁ a₂ b₁ b₂ : Fin d → ℤ) (ω : Ω) :
      ⟪quadModePair G m a₁ a₂ ω, quadModePair G m b₁ b₂ ω⟫_ℂ =
        ∑ p : Fin d × Fin d × Fin d × Fin d,
          (∑ i : Fin d, starRingEnd ℂ (quadModeCoeff m a₁ a₂ i p.1 p.2.1) *
            quadModeCoeff m b₁ b₂ i p.2.2.1 p.2.2.2) *
          (G (-a₁) ω p.1 * G (-a₂) ω p.2.1 * G b₁ ω p.2.2.1 * G b₂ ω p.2.2.2) := by
    rw [inner_eq_cvecDot_conj, cvecDot_def]
    simp_rw [cvecConj_apply, quadModePair_apply_eq_sum, map_sum, map_mul,
      IsVecHermitianGaussianModes.conj_apply P, Fintype.sum_prod_type]
    have hi (i : Fin d) :
        (∑ j₁, ∑ k₁,
          starRingEnd ℂ (quadModeCoeff m a₁ a₂ i j₁ k₁) * G (-a₁) ω j₁ * G (-a₂) ω k₁) *
        (∑ j₂, ∑ k₂, quadModeCoeff m b₁ b₂ i j₂ k₂ * G b₁ ω j₂ * G b₂ ω k₂) =
        ∑ j₁, ∑ k₁, ∑ j₂, ∑ k₂,
          (starRingEnd ℂ (quadModeCoeff m a₁ a₂ i j₁ k₁) * quadModeCoeff m b₁ b₂ i j₂ k₂) *
          (G (-a₁) ω j₁ * G (-a₂) ω k₁ * G b₁ ω j₂ * G b₂ ω k₂) := by
      rw [mul_sum_mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      simp_rw [mul_sum_mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun k₂ _ ↦ by ring
    simp_rw [hi]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k₂ _ ↦ (Finset.sum_mul ..).symm
  have hX_eq (ω : Ω) : X ω = ∑ p, CX p * MX p ω := hexpand n n₁ n₂ n₃ n₄ ω
  have hY_eq (ω : Ω) : starRingEnd ℂ (Y ω) = ∑ q, CY q * MY q ω := by
    rw [hstar_Y ω]; exact hexpand n' n₃' n₄' n₁' n₂' ω
  have hdisj_sign : ∀ a ∈ ([-n₁, -n₂, n₃, n₄] : List (Fin d → ℤ)),
      ∀ b ∈ ([-n₃', -n₄', n₁', n₂'] : List (Fin d → ℤ)), a + b ≠ 0 := by
    have hmem : ∀ x ∈ ([n₁, n₂, n₃, n₄] : List (Fin d → ℤ)),
        ∀ y ∈ ([n₁', n₂', n₃', n₄'] : List (Fin d → ℤ)),
          x + y ≠ 0 ∧ -x + y ≠ 0 ∧ x + -y ≠ 0 ∧ -x + -y ≠ 0 := fun x hx y hy ↦ by
      obtain ⟨hne, hadd⟩ := hdisj x hx y hy
      refine ⟨hadd, mt neg_add_eq_zero.mp hne, mt add_neg_eq_zero.mp hne, ?_⟩
      intro h; apply hadd; rw [← neg_eq_zero, neg_add]; exact h
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rw [ha, hb]
    · exact (hmem n₁ (by simp) n₃' (by simp)).2.2.2
    · exact (hmem n₁ (by simp) n₄' (by simp)).2.2.2
    · exact (hmem n₁ (by simp) n₁' (by simp)).2.1
    · exact (hmem n₁ (by simp) n₂' (by simp)).2.1
    · exact (hmem n₂ (by simp) n₃' (by simp)).2.2.2
    · exact (hmem n₂ (by simp) n₄' (by simp)).2.2.2
    · exact (hmem n₂ (by simp) n₁' (by simp)).2.1
    · exact (hmem n₂ (by simp) n₂' (by simp)).2.1
    · exact (hmem n₃ (by simp) n₃' (by simp)).2.2.1
    · exact (hmem n₃ (by simp) n₄' (by simp)).2.2.1
    · exact (hmem n₃ (by simp) n₁' (by simp)).1
    · exact (hmem n₃ (by simp) n₂' (by simp)).1
    · exact (hmem n₄ (by simp) n₃' (by simp)).2.2.1
    · exact (hmem n₄ (by simp) n₄' (by simp)).2.2.1
    · exact (hmem n₄ (by simp) n₁' (by simp)).1
    · exact (hmem n₄ (by simp) n₂' (by simp)).1
  have hfac (p q : Fin d × Fin d × Fin d × Fin d) :
      ∫ ω, MX p ω * MY q ω ∂P = (∫ ω, MX p ω ∂P) * (∫ ω, MY q ω ∂P) := by
    have h := IsVecHermitianGaussianModes.integral_mul_prod_eq_of_add_ne_zero
      (G := G) (P := P) (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 4))
      ![-n₁, -n₂, n₃, n₄] ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      ![-n₃', -n₄', n₁', n₂'] ![q.1, q.2.1, q.2.2.1, q.2.2.2]
      (fun u _ v _ ↦ by fin_cases u <;> fin_cases v <;> exact hdisj_sign _ (by simp) _ (by simp))
    have hp1 (ω : Ω) :
        (∏ u : Fin 4, G (![-n₁, -n₂, n₃, n₄] u) ω (![p.1, p.2.1, p.2.2.1, p.2.2.2] u)) =
          MX p ω := by
      simp only [MX, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    have hp2 (ω : Ω) :
        (∏ v : Fin 4, G (![-n₃', -n₄', n₁', n₂'] v) ω (![q.1, q.2.1, q.2.2.1, q.2.2.2] v)) =
          MY q ω := by
      simp only [MY, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    simp_rw [hp1, hp2] at h
    exact h
  have hintX (p) : Integrable (fun ω ↦ CX p * MX p ω) P :=
    (integrable_mul_four_G (G := G) (P := P) (-n₁) (-n₂) n₃ n₄
      p.1 p.2.1 p.2.2.1 p.2.2.2).const_mul _
  have hintY (q) : Integrable (fun ω ↦ CY q * MY q ω) P :=
    (integrable_mul_four_G (G := G) (P := P) (-n₃') (-n₄') n₁' n₂'
      q.1 q.2.1 q.2.2.1 q.2.2.2).const_mul _
  have hintXY (p q) : Integrable (fun ω ↦ (CX p * CY q) * (MX p ω * MY q ω)) P :=
    (integrable_mul_eight_G (G := G) (P := P) (-n₁) (-n₂) n₃ n₄ (-n₃') (-n₄') n₁' n₂'
      p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2).const_mul _
  have hprod_eq : (fun ω ↦ X ω * starRingEnd ℂ (Y ω)) =
      fun ω ↦ ∑ p, ∑ q, (CX p * CY q) * (MX p ω * MY q ω) := by
    ext ω; rw [hX_eq ω, hY_eq ω, mul_sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprod_eq, show X = fun ω ↦ ∑ p, CX p * MX p ω from funext hX_eq,
    show (fun ω ↦ starRingEnd ℂ (Y ω)) = fun ω ↦ ∑ q, CY q * MY q ω from funext hY_eq,
    integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hintXY p q,
    integral_finsetSum _ fun p _ ↦ hintX p, integral_finsetSum _ fun q _ ↦ hintY q,
    mul_sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hintXY p q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hfac p q]; ring

end HypercontractivityAndCov

/-! ### 2. Shifted-Lattice Non-Degenerate Angle Lemma -/

/-- Shifted-lattice non-degenerate angle lemma: for every dimension $d \ge 2$, there exists a
constant $C_d > 0$ such that for every nonzero integer frequency
$n \in \mathbb{Z}^d \setminus \{0\}$, there exist $n_1, n_2 \in \mathbb{Z}^d$ with
$n_1 + n_2 = n$ such that $m = \frac{1}{2}(n_2 - n_1) \in \mathbb{R}^d$ satisfies
$$
  1 \le |m| \le C_d
  \qquad\text{and}\qquad
  \tfrac{1}{4} |n|^2 |m|^2 \le \langle n, m \rangle^2 \le \tfrac{3}{4} |n|^2 |m|^2.
$$
-/
theorem exists_shifted_lattice_good_angle {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : Fin d → ℤ, n ≠ 0 →
      ∃ n₁ n₂ : Fin d → ℤ, n₁ + n₂ = n ∧
        let n_real : Vec d := WithLp.toLp 2 fun i ↦ (n i : ℝ)
        let m : Vec d := WithLp.toLp 2 fun i ↦ ((n₂ i : ℝ) - (n₁ i : ℝ)) / 2
        1 ≤ ‖m‖ ∧ ‖m‖ ≤ C ∧
          (1 / 4 : ℝ) * ‖n_real‖ ^ 2 * ‖m‖ ^ 2 ≤ ⟪n_real, m⟫_ℝ ^ 2 ∧
          ⟪n_real, m⟫_ℝ ^ 2 ≤ (3 / 4 : ℝ) * ‖n_real‖ ^ 2 * ‖m‖ ^ 2 := by
  refine ⟨9 * Real.sqrt d, by positivity, fun n hn ↦ ?_⟩
  let n_real : Vec d := WithLp.toLp 2 fun i ↦ (n i : ℝ)
  have hn_pos : 0 < ‖n_real‖ := by
    have hpos : (0 : ℝ) < (freqSq n : ℝ) := by exact_mod_cast freqSq_pos_iff.mpr hn
    have hsq : ‖n_real‖ ^ 2 = (freqSq n : ℝ) := (cast_freqSq_eq_norm_sq n).symm
    nlinarith only [hpos, hsq, norm_nonneg n_real]
  let θ : Vec d := ‖n_real‖⁻¹ • n_real
  have hθ_norm : ‖θ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']
  have hex_perp : ∃ e_perp : Vec d, ‖e_perp‖ = 1 ∧ ⟪θ, e_perp⟫_ℝ = 0 := by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let v : Vec d := WithLp.toLp 2 fun i ↦
      if i = i0 then -(θ i1) else if i = i1 then θ i0 else 0
    have hv_orth : ⟪θ, v⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, ⟪θ x, v x⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx0 : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
          simp [v, hx0, hx1]
      rw [hrest, add_zero]; simp [v, hi01.symm]; ring
    by_cases hv0 : v = 0
    · have hθ0 : θ i0 = 0 := by
        simpa [v, hi01.symm] using congrArg (fun u : Vec d ↦ u i1) hv0
      let e0 : Vec d := WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
      refine ⟨e0, ?_, ?_⟩
      · rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i0]
        · simp [e0]
        · intro j _ hj; simp [e0, hj]
        · intro h; exact (h (Finset.mem_univ i0)).elim
      · rw [PiLp.inner_apply, Finset.sum_eq_single i0]
        · simp [e0, hθ0]
        · intro j _ hj; simp [e0, hj]
        · intro h; exact (h (Finset.mem_univ i0)).elim
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      refine ⟨‖v‖⁻¹ • v, ?_, by rw [inner_smul_right, hv_orth, mul_zero]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨e_perp, he_norm, he_orth⟩ := hex_perp
  let x : Vec d := (Real.sqrt 2)⁻¹ • (θ + e_perp)
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_add_sq_real, hθ_norm, he_norm, he_orth]
      ring
    nlinarith only [hsq, norm_nonneg x]
  have hx_inner : ⟪θ, x⟫_ℝ = (Real.sqrt 2)⁻¹ := by
    rw [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hθ_norm, he_orth]; ring
  let ρ : ℝ := 8 * Real.sqrt d
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hρ_pos : 0 < ρ := by positivity
  let n₂ : Fin d → ℤ := fun i ↦ ⌊(n i : ℝ) / 2 + ρ * x i + 1 / 2⌋
  let n₁ : Fin d → ℤ := fun i ↦ n i - n₂ i
  refine ⟨n₁, n₂, by ext i; simp [n₁], ?_⟩
  intro n_real' m
  change 1 ≤ ‖m‖ ∧ ‖m‖ ≤ 9 * Real.sqrt d ∧
    (1 / 4 : ℝ) * ‖n_real‖ ^ 2 * ‖m‖ ^ 2 ≤ ⟪n_real, m⟫_ℝ ^ 2 ∧
    ⟪n_real, m⟫_ℝ ^ 2 ≤ (3 / 4 : ℝ) * ‖n_real‖ ^ 2 * ‖m‖ ^ 2
  have hm_err_coord (i : Fin d) : |m i - ρ * x i| ≤ 1 / 2 := by
    have hm_c : m i = (n₂ i : ℝ) - (n i : ℝ) / 2 := by simp only [m, n₁, Int.cast_sub]; ring
    rw [hm_c, abs_le]
    have hlo := Int.floor_le ((n i : ℝ) / 2 + ρ * x i + 1 / 2)
    have hhi := Int.lt_floor_add_one ((n i : ℝ) / 2 + ρ * x i + 1 / 2)
    exact ⟨by linarith only [hhi], by linarith only [hlo]⟩
  have hm_err_ρ : ‖m - ρ • x‖ ≤ ρ / 16 := by
    have hsq : ‖m - ρ • x‖ ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        div_pow, Real.sq_sqrt hd_pos.le]
      calc ∑ i : Fin d, ‖(m - ρ • x) i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi := hm_err_coord i
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs]
            nlinarith only [hi, abs_nonneg (m i - ρ * x i)]
        _ = (d : ℝ) / 2 ^ 2 := by simp; ring
    have h1 : ‖m - ρ • x‖ ≤ Real.sqrt d / 2 := by
      nlinarith only [hsq, norm_nonneg (m - ρ • x), hsd_pos]
    have h2 : Real.sqrt d / 2 = ρ / 16 := by simp only [ρ]; ring
    linarith only [h1, h2]
  have hρx_norm : ‖ρ • x‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hx_norm, mul_one]
  have hm_lo : (15 / 16 : ℝ) * ρ ≤ ‖m‖ := by
    have htri := norm_add_le m (ρ • x - m)
    rw [add_sub_cancel, hρx_norm, norm_sub_rev] at htri
    linarith only [htri, hm_err_ρ]
  have hm_hi : ‖m‖ ≤ (17 / 16 : ℝ) * ρ := by
    have htri := norm_add_le (ρ • x) (m - ρ • x)
    rw [add_sub_cancel, hρx_norm] at htri
    linarith only [htri, hm_err_ρ]
  have hsd_ge : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ d)
  have hm_ge_one : 1 ≤ ‖m‖ := by
    have h1 : (15 / 16 : ℝ) * ρ = 15 / 2 * Real.sqrt d := by simp only [ρ]; ring
    nlinarith only [hm_lo, h1, hsd_ge]
  have hm_le_C : ‖m‖ ≤ 9 * Real.sqrt d := by
    have h1 : (17 / 16 : ℝ) * ρ = 17 / 2 * Real.sqrt d := by simp only [ρ]; ring
    nlinarith only [hm_hi, h1, hsd_pos]
  have hinner_diff : |⟪θ, m⟫_ℝ - ρ / Real.sqrt 2| ≤ ρ / 16 := by
    have hsub : ⟪θ, m⟫_ℝ - ρ / Real.sqrt 2 = ⟪θ, m - ρ • x⟫_ℝ := by
      rw [inner_sub_right, inner_smul_right, hx_inner, div_eq_mul_inv]
    rw [hsub]
    calc |⟪θ, m - ρ • x⟫_ℝ| ≤ ‖θ‖ * ‖m - ρ • x‖ := abs_real_inner_le_norm θ (m - ρ • x)
      _ ≤ 1 * (ρ / 16) := by rw [hθ_norm]; linarith only [hm_err_ρ]
      _ = ρ / 16 := one_mul _
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lo : (1.4 : ℝ) < Real.sqrt 2 := by nlinarith only [hs2_sq, hs2_pos]
  have hinv_lo : (0.6 : ℝ) < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ hs2_pos]; nlinarith only [hs2_sq, hs2_pos]
  have hinv_hi : 1 / Real.sqrt 2 < (0.72 : ℝ) := by
    rw [div_lt_iff₀ hs2_pos]; nlinarith only [hs2_lo]
  have hθm_lo : (1 / Real.sqrt 2 - 1 / 16) * ρ ≤ ⟪θ, m⟫_ℝ := by
    have h1 := (abs_le.mp hinner_diff).1
    have h2 : (1 / Real.sqrt 2 - 1 / 16) * ρ = ρ / Real.sqrt 2 - ρ / 16 := by ring
    linarith only [h1, h2]
  have hθm_hi : ⟪θ, m⟫_ℝ ≤ (1 / Real.sqrt 2 + 1 / 16) * ρ := by
    have h1 := (abs_le.mp hinner_diff).2
    have h2 : (1 / Real.sqrt 2 + 1 / 16) * ρ = ρ / Real.sqrt 2 + ρ / 16 := by ring
    linarith only [h1, h2]
  have hθm_eq : ⟪n_real, m⟫_ℝ = ‖n_real‖ * ⟪θ, m⟫_ℝ := by
    rw [show ⟪θ, m⟫_ℝ = ‖n_real‖⁻¹ * ⟪n_real, m⟫_ℝ from inner_smul_left ..]
    field_simp [hn_pos.ne']
  have hc_lo : (0.5375 : ℝ) * ρ ≤ ⟪θ, m⟫_ℝ := by nlinarith only [hθm_lo, hinv_lo, hρ_pos]
  have hc_hi : ⟪θ, m⟫_ℝ ≤ (0.7825 : ℝ) * ρ := by nlinarith only [hθm_hi, hinv_hi, hρ_pos]
  have hcos_lo : (1 / 4 : ℝ) * ‖m‖ ^ 2 ≤ ⟪θ, m⟫_ℝ ^ 2 := by
    have h1 : (0.5375 : ℝ) ^ 2 * ρ ^ 2 ≤ ⟪θ, m⟫_ℝ ^ 2 := by nlinarith only [hc_lo, hρ_pos]
    have h2 : ‖m‖ ^ 2 ≤ (17 / 16 : ℝ) ^ 2 * ρ ^ 2 := by
      nlinarith only [hm_hi, norm_nonneg m, hρ_pos]
    nlinarith only [h1, h2, sq_nonneg ρ]
  have hcos_hi : ⟪θ, m⟫_ℝ ^ 2 ≤ (3 / 4 : ℝ) * ‖m‖ ^ 2 := by
    have h1 : ⟪θ, m⟫_ℝ ^ 2 ≤ (0.7825 : ℝ) ^ 2 * ρ ^ 2 := by
      nlinarith only [hc_lo, hc_hi, hρ_pos]
    have h2 : (15 / 16 : ℝ) ^ 2 * ρ ^ 2 ≤ ‖m‖ ^ 2 := by
      nlinarith only [hm_lo, norm_nonneg m, hρ_pos]
    nlinarith only [h1, h2, sq_nonneg ρ]
  refine ⟨hm_ge_one, hm_le_C, ?_, ?_⟩
  · rw [hθm_eq, mul_pow]; nlinarith only [hcos_lo, sq_nonneg ‖n_real‖]
  · rw [hθm_eq, mul_pow]; nlinarith only [hcos_hi, sq_nonneg ‖n_real‖]

end Papers.arxiv_2610_23591
