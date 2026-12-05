module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchuan Yang, Selim Esedoglu, "A
   Phase-Field Method for Curvature Flow of Networks with Triple Junction Drag",
   arXiv:2608.00293, https://arxiv.org/abs/2608.00293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00293.DiscreteStability

/-!
# Centered-Difference Counterexamples for Discrete Stability (`8-numerics.tex`)

Formalizes under standard Lean axioms explicit counterexamples for the literal centered-difference
spatial gradient (`gradCenteredPeriodic`) paired with the standard 5-point discrete Laplacian
(`lap5Periodic`) in Section 8 (`8-numerics.tex`, lines 6, 21, 37, 39) of `arXiv:2608.00293`.

## Main declarations

- `gradCenteredPeriodic`: periodic centered-difference spatial gradient $\nabla^0_{\delta x}$.
- `centered_sbp_counterexample_fin4`: `4 × 4` periodic mode $u_4(i, j) = (\cos(\pi i / 2), 0)$
  refuting discrete summation by parts (`hSBP`) and `E_{δx,ε}(u) ≤ G_n(u)` for all `0 < δt < 1`.
- `centered_stability_counterexample_fin8`: `8 × 8` initial grid mode proving strict energy
  increase `E_{δx,ε}(u_n) < E_{δx,ε}(u_{next})` for every explicit Euler step size $\delta t > 0$
  at $m_{TJ} = 10^{-8}$.

## Source correspondence

- `8-numerics.tex` (lines 6, 21, 37, 39; `\eqref{eq:stability0}`,
  `\eqref{eq:stability1}`).
-/

public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-- Centered-difference spatial gradient $\nabla^0_{\delta x}$ on a periodic `M × N` grid (the
literal operator of `8-numerics.tex:6` that violates `hSBP` with `lap5Periodic`). -/
noncomputable def gradCenteredPeriodic {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin M × Fin N) :
    Matrix (Fin d) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    match b with
    | 0 => (v (p.1 + 1, p.2) a - v (p.1 - 1, p.2) a) / (2 * dx)
    | 1 => (v (p.1, p.2 + 1) a - v (p.1, p.2 - 1) a) / (2 * dx)

/-- Entrywise formula for `gradCenteredPeriodic` in coordinate 0. -/
@[simp]
theorem gradCenteredPeriodic_apply_zero {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin M × Fin N) (a : Fin d) :
    gradCenteredPeriodic dx v p a 0 =
      (v (p.1 + 1, p.2) a - v (p.1 - 1, p.2) a) / (2 * dx) := by
  simp [gradCenteredPeriodic]

/-- Entrywise formula for `gradCenteredPeriodic` in coordinate 1. -/
@[simp]
theorem gradCenteredPeriodic_apply_one {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin M × Fin N) (a : Fin d) :
    gradCenteredPeriodic dx v p a 1 =
      (v (p.1, p.2 + 1) a - v (p.1, p.2 - 1) a) / (2 * dx) := by
  simp [gradCenteredPeriodic]

private lemma sum_fin_shift_one_err {M : ℕ} [NeZero M] (f : Fin M → ℝ) :
    ∑ i : Fin M, f (i + 1) = ∑ i : Fin M, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin M)) f

private lemma sum_fin_sub_one_err {M : ℕ} [NeZero M] (f : Fin M → ℝ) :
    ∑ i : Fin M, f (i - 1) = ∑ i : Fin M, f i :=
  Equiv.sum_comp (Equiv.subRight (1 : Fin M)) f

/-- First counterexample (`8-numerics.tex:6, 21, 37`): pairing centered differences
`gradCenteredPeriodic` (`\nabla_{\delta x}`) with the 5-point Laplacian `lap5Periodic`
(`\Delta_{\delta x}`) on a `4 × 4` periodic grid ($\delta x = \varepsilon = A_W = m_{TJ} = 1$,
$W \equiv 0$) violates summation by parts (`hSBP`) and the majorant inequality
`E_{δx,ε}(u) ≤ G_n(u)` on the mode $u_4(i, j) = (\cos(\pi i/2), 0)$. -/
theorem centered_sbp_counterexample_fin4 :
    ∃ u_n : Fin 4 × Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∑ p : Fin 4 × Fin 4, inner ℝ (-lap5Periodic (1 : ℝ) u_n p) (u_n p) ≠
        ∑ p : Fin 4 × Fin 4, ∑ a : Fin 2, ∑ b : Fin 2,
          gradCenteredPeriodic (1 : ℝ) u_n p a b * gradCenteredPeriodic (1 : ℝ) u_n p a b) ∧
      ∀ dt : ℝ, 0 < dt → dt < 1 →
        discreteProximalMajorant (1 : ℝ) (1 : ℝ) (1 : ℝ) dt
            (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
            (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)))
            (gradCenteredPeriodic (1 : ℝ)) (lap5Periodic (1 : ℝ)) u_n
            (fun p ↦ (1 - dt) • u_n p) <
          discreteModicaMortola (1 : ℝ)
            (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
            (gradCenteredPeriodic (1 : ℝ)) (fun p ↦ (1 - dt) • u_n p) := by
  let c4 : Fin 4 → ℝ
    | 0 => 1
    | 1 => 0
    | 2 => -1
    | 3 => 0
  let u_n : Fin 4 × Fin 4 → EuclideanSpace ℝ (Fin 2) := fun p ↦ !₂[c4 p.1, 0]
  have hc4_0 : c4 (0 + 1) = 0 ∧ c4 (0 - 1) = 0 := ⟨rfl, rfl⟩
  have hc4_1 : c4 (1 + 1) = -1 ∧ c4 (1 - 1) = 1 := ⟨rfl, rfl⟩
  have hc4_2 : c4 (2 + 1) = 0 ∧ c4 (2 - 1) = 0 := ⟨rfl, rfl⟩
  have hc4_3 : c4 (3 + 1) = 1 ∧ c4 (3 - 1) = -1 := ⟨rfl, rfl⟩
  have hu_norm : ∀ i : Fin 4,
      (c4 (i + 1) - 2 * c4 i + c4 (i - 1)) * c4 i = -2 * (c4 i) ^ 2 := by
    have h0 : (c4 ((0 : Fin 4) + 1) - 2 * c4 0 + c4 (0 - 1)) * c4 0 = -2 * (c4 0) ^ 2 := by
      rw [hc4_0.1, hc4_0.2]; norm_num [c4]
    have h1 : (c4 ((1 : Fin 4) + 1) - 2 * c4 1 + c4 (1 - 1)) * c4 1 = -2 * (c4 1) ^ 2 := by
      rw [hc4_1.1, hc4_1.2]; norm_num [c4]
    have h2 : (c4 ((2 : Fin 4) + 1) - 2 * c4 2 + c4 (2 - 1)) * c4 2 = -2 * (c4 2) ^ 2 := by
      rw [hc4_2.1, hc4_2.2]; norm_num [c4]
    have h3 : (c4 ((3 : Fin 4) + 1) - 2 * c4 3 + c4 (3 - 1)) * c4 3 = -2 * (c4 3) ^ 2 := by
      rw [hc4_3.1, hc4_3.2]; norm_num [c4]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hcs_sq : ∑ i : Fin 4, (c4 i) ^ 2 = 2 := by
    simp [Fin.sum_univ_four, c4]
    norm_num
  have hlhs_val : ∑ p : Fin 4 × Fin 4, inner ℝ (-lap5Periodic (1 : ℝ) u_n p) (u_n p) = 16 := by
    have hin : ∀ p : Fin 4 × Fin 4, inner ℝ (-lap5Periodic (1 : ℝ) u_n p) (u_n p) =
        -((c4 (p.1 + 1) - 2 * c4 p.1 + c4 (p.1 - 1)) * c4 p.1) := by
      intro p
      rw [inner_neg_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp [lap5Periodic_apply, u_n]
      ring
    simp_rw [hin, hu_norm, Fintype.sum_prod_type]
    have hfin : ∑ i : Fin 4, ∑ _j : Fin 4, -(-2 * c4 i ^ 2) =
        8 * ∑ i : Fin 4, c4 i ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfin, hcs_sq]
    norm_num
  have hc_diff : ∑ i : Fin 4, ((c4 (i + 1) - c4 (i - 1)) / 2) ^ 2 = 2 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, hc4_0.1, hc4_0.2, hc4_1.1, hc4_1.2, hc4_2.1, hc4_2.2,
      hc4_3.1, hc4_3.2]
    norm_num
  have hrhs_val :
      ∑ p : Fin 4 × Fin 4, ∑ a : Fin 2, ∑ b : Fin 2,
          gradCenteredPeriodic (1 : ℝ) u_n p a b * gradCenteredPeriodic (1 : ℝ) u_n p a b = 8 := by
    have hin : ∀ p : Fin 4 × Fin 4,
        ∑ a : Fin 2, ∑ b : Fin 2,
          gradCenteredPeriodic (1 : ℝ) u_n p a b * gradCenteredPeriodic (1 : ℝ) u_n p a b =
          ((c4 (p.1 + 1) - c4 (p.1 - 1)) / 2) ^ 2 := by
      intro p
      simp [Fin.sum_univ_two, gradCenteredPeriodic_apply_zero, gradCenteredPeriodic_apply_one, u_n]
      ring
    simp_rw [hin, Fintype.sum_prod_type]
    have hfin : ∑ i : Fin 4, ∑ _j : Fin 4, ((c4 (i + 1) - c4 (i - 1)) / 2) ^ 2 =
        4 * ∑ i : Fin 4, ((c4 (i + 1) - c4 (i - 1)) / 2) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfin, hc_diff]
    norm_num
  have hE_un :
      discreteModicaMortola (1 : ℝ)
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
        (gradCenteredPeriodic (1 : ℝ)) u_n = 4 := by
    rw [discreteModicaMortola_def]
    have hin : ∀ p : Fin 4 × Fin 4,
        (1 / 2 : ℝ) * ‖gradCenteredPeriodic (1 : ℝ) u_n p‖ ^ 2 + 1 / 1 * 0 =
          (1 / 2 : ℝ) * ((c4 (p.1 + 1) - c4 (p.1 - 1)) / 2) ^ 2 := by
      intro p
      rw [frobenius_norm_sq_eq_sum]
      simp [Fin.sum_univ_two, gradCenteredPeriodic_apply_zero, gradCenteredPeriodic_apply_one, u_n]
    simp_rw [hin, ← Finset.mul_sum, Fintype.sum_prod_type]
    have hfin : ∑ i : Fin 4, ∑ _j : Fin 4, ((c4 (i + 1) - c4 (i - 1)) / 2) ^ 2 =
        4 * ∑ i : Fin 4, ((c4 (i + 1) - c4 (i - 1)) / 2) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfin, hc_diff]
    norm_num
  have hInv_at_un : ∀ p : Fin 4 × Fin 4,
      invMobilityMatrix (1 : ℝ) (1 : ℝ) (1 : ℝ) (gradCenteredPeriodic (1 : ℝ) u_n p) 0 0 = 1 := by
    intro p
    set G := gradCenteredPeriodic (1 : ℝ) u_n p
    have hG1 : ∀ a : Fin 2, G a 1 = 0 := by
      intro a
      fin_cases a <;> simp [G, gradCenteredPeriodic_apply_one, u_n]
    have hdet0 : (gramMatrix G).det = 0 := by
      rw [gramMatrix_def, Matrix.det_fin_two]
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hG1 0, hG1 1]
    have hJ0 : jacobianDet G = 0 := by rw [jacobianDet_def, hdet0, Real.sqrt_zero]
    simp [invMobilityMatrix_def, hJ0]
  refine ⟨u_n, ?_, ?_⟩
  · rw [hlhs_val, hrhs_val]
    norm_num
  · intro dt hdt0 hdt1
    let u := fun p : Fin 4 × Fin 4 ↦ (1 - dt) • u_n p
    have hE_u :
        discreteModicaMortola (1 : ℝ)
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
          (gradCenteredPeriodic (1 : ℝ)) u = 4 * (1 - dt) ^ 2 := by
      have hgrad_scale : ∀ p, gradCenteredPeriodic (1 : ℝ) u p =
          (1 - dt) • gradCenteredPeriodic (1 : ℝ) u_n p := by
        intro p
        ext a b
        fin_cases b <;>
          simp [u, gradCenteredPeriodic_apply_zero, gradCenteredPeriodic_apply_one] <;> ring
      rw [discreteModicaMortola_def]
      have hin : ∀ p : Fin 4 × Fin 4,
          (1 / 2 : ℝ) * ‖gradCenteredPeriodic (1 : ℝ) u p‖ ^ 2 + 1 / 1 * 0 =
            (1 - dt) ^ 2 * ((1 / 2 : ℝ) * ‖gradCenteredPeriodic (1 : ℝ) u_n p‖ ^ 2) := by
        intro p
        rw [hgrad_scale p, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      simp_rw [hin, ← Finset.mul_sum]
      have hE_un' : ∑ p : Fin 4 × Fin 4, (1 / 2 : ℝ) * ‖gradCenteredPeriodic (1 : ℝ) u_n p‖ ^ 2 =
          4 := by
        simpa [discreteModicaMortola_def] using hE_un
      have hfactor : ∑ p : Fin 4 × Fin 4, (1 / 2 : ℝ) * ‖gradCenteredPeriodic (1 : ℝ) u_n p‖ ^ 2 =
          (1 / 2 : ℝ) * ∑ p : Fin 4 × Fin 4, ‖gradCenteredPeriodic (1 : ℝ) u_n p‖ ^ 2 := by
        rw [Finset.mul_sum]
      rw [← hfactor, hE_un']
      ring
    have hG_u :
        discreteProximalMajorant (1 : ℝ) (1 : ℝ) (1 : ℝ) dt
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)))
          (gradCenteredPeriodic (1 : ℝ)) (lap5Periodic (1 : ℝ)) u_n u =
          4 - 12 * dt := by
      have hdiff_vec : ∀ p : Fin 4 × Fin 4, u p - u_n p = (-dt) • u_n p := by
        intro p
        ext a
        simp [u]
        ring
      have hsum_lin :
          ∑ p : Fin 4 × Fin 4,
            (-1 * inner ℝ (lap5Periodic (1 : ℝ) u_n p) (u p - u_n p) +
              (1 / 1 : ℝ) * inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) (u p - u_n p)) = -16 * dt := by
        have hin : ∀ p : Fin 4 × Fin 4,
            -1 * inner ℝ (lap5Periodic (1 : ℝ) u_n p) (u p - u_n p) +
              (1 / 1 : ℝ) * inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) (u p - u_n p) =
              -dt * inner ℝ (-lap5Periodic (1 : ℝ) u_n p) (u_n p) := by
          intro p
          rw [hdiff_vec p, inner_smul_right, inner_zero_left, mul_zero, add_zero, inner_neg_left]
          ring
        simp_rw [hin, ← Finset.mul_sum, hlhs_val]
        ring
      have hsum_quad :
          ∑ p : Fin 4 × Fin 4,
            (1 / (2 * dt) : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2,
              (u p - u_n p) a * invMobilityMatrix 1 1 1 (gradCenteredPeriodic 1 u_n p) a b *
                (u p - u_n p) b = 4 * dt := by
        have hin : ∀ p : Fin 4 × Fin 4,
            (1 / (2 * dt) : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2,
              (u p - u_n p) a * invMobilityMatrix 1 1 1 (gradCenteredPeriodic 1 u_n p) a b *
                (u p - u_n p) b = (dt / 2) * (c4 p.1) ^ 2 := by
          intro p
          have hz : (u p - u_n p) 1 = 0 := by simp [hdiff_vec, u_n]
          have h0 : (u p - u_n p) 0 = -dt * c4 p.1 := by simp [hdiff_vec, u_n]
          rw [Fin.sum_univ_two]
          simp only [Fin.sum_univ_two, hz, mul_zero, zero_mul, add_zero, h0, hInv_at_un p]
          field_simp [hdt0.ne']
        simp_rw [hin, Fintype.sum_prod_type]
        have hfin : ∑ i : Fin 4, ∑ _j : Fin 4, (dt / 2) * (c4 i) ^ 2 =
            2 * dt * ∑ i : Fin 4, (c4 i) ^ 2 := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
        rw [hfin, hcs_sq]
        ring
      rw [discreteProximalMajorant_def]
      simp only [hE_un, hsum_lin, hsum_quad]
      ring
    rw [hG_u, hE_u]
    nlinarith [mul_pos hdt0 (sub_pos.mpr hdt1)]

private lemma centered_fin8_first_var_ge
    (f8 g8 : Fin 8 → ℝ)
    (dir : Fin 8 × Fin 8 → EuclideanSpace ℝ (Fin 2))
    (m_TJ : ℝ) (hm_pos : 0 < m_TJ) (hm_le : m_TJ ≤ 1 / 10 ^ 8)
    (hf8_def : f8 = fun i ↦ match i with
      | 0 => 0 | 1 => -1 | 2 => 2 | 3 => 5 | 4 => 4 | 5 => 5 | 6 => 2 | 7 => -1)
    (hg8_def : g8 = fun j ↦ match j with
      | 0 => 0 | 1 => 0 | 2 => 1 / 100 | 3 => 1 / 100
      | 4 => 3 / 100 | 5 => 3 / 100 | 6 => 2 / 100 | 7 => 2 / 100)
    (hdir0 : ∀ i j : Fin 8,
      let fx := (f8 (i + 1) - f8 (i - 1)) / 2
      let gy := (g8 (j + 1) - g8 (j - 1)) / 2
      dir (i, j) 0 = (f8 (i + 1) - 2 * f8 i + f8 (i - 1)) *
        (m_TJ * (fx ^ 2 + 1) ^ 2 / (m_TJ * (fx ^ 2 + 1) ^ 2 + |fx * gy| * fx ^ 2)))
    (hdir1 : ∀ i j : Fin 8,
      let fx := (f8 (i + 1) - f8 (i - 1)) / 2
      let gy := (g8 (j + 1) - g8 (j - 1)) / 2
      dir (i, j) 1 = (g8 (j + 1) - 2 * g8 j + g8 (j - 1)) *
        (m_TJ * (gy ^ 2 + 1) ^ 2 / (m_TJ * (gy ^ 2 + 1) ^ 2 + |fx * gy| * gy ^ 2))) :
    (29 : ℝ) ≤
      ∑ p : Fin 8 × Fin 8,
        (((f8 (p.1 + 2) - 2 * f8 p.1 + f8 (p.1 - 2)) / (-4 : ℝ)) * dir p 0 +
         ((g8 (p.2 + 2) - 2 * g8 p.2 + g8 (p.2 - 2)) / (-4 : ℝ)) * dir p 1) := by
  let fZ : Fin 8 → ℤ := fun i ↦ match i with
    | 0 => 0 | 1 => -1 | 2 => 2 | 3 => 5 | 4 => 4 | 5 => 5 | 6 => 2 | 7 => -1
  let gZ : Fin 8 → ℤ := fun j ↦ match j with
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 2 | 7 => 2
  have hf_cast : ∀ i : Fin 8, f8 i = (fZ i : ℝ) := by
    intro i
    rw [hf8_def]
    fin_cases i <;> norm_num [fZ]
  have hg_cast : ∀ j : Fin 8, g8 j = (gZ j : ℝ) / 100 := by
    intro j
    rw [hg8_def]
    fin_cases j <;> norm_num [gZ]
  have hfZ : ∀ i : Fin 8,
      (i = 0 → fZ (i + 1) - 2 * fZ i + fZ (i - 1) = -2 ∧
        fZ (i + 2) - 2 * fZ i + fZ (i - 2) = 4 ∧ fZ (i + 1) - fZ (i - 1) = 0) ∧
      (i = 1 → fZ (i + 1) - 2 * fZ i + fZ (i - 1) = 4 ∧
        fZ (i + 2) - 2 * fZ i + fZ (i - 2) = 6 ∧ fZ (i + 1) - fZ (i - 1) = 2) ∧
      (i = 2 → fZ (i + 1) - 2 * fZ i + fZ (i - 1) = 0 ∧
        fZ (i + 2) - 2 * fZ i + fZ (i - 2) = 0 ∧ fZ (i + 1) - fZ (i - 1) = 6) ∧
      (i = 3 → fZ (i + 1) - 2 * fZ i + fZ (i - 1) = -4 ∧
        fZ (i + 2) - 2 * fZ i + fZ (i - 2) = -6 ∧ fZ (i + 1) - fZ (i - 1) = 2) ∧
      (i = 4 → fZ (i + 1) - 2 * fZ i + fZ (i - 1) = 2 ∧
        fZ (i + 2) - 2 * fZ i + fZ (i - 2) = -4 ∧ fZ (i + 1) - fZ (i - 1) = 0) ∧
      (i = 5 → fZ (i + 1) - 2 * fZ i + fZ (i - 1) = -4 ∧
        fZ (i + 2) - 2 * fZ i + fZ (i - 2) = -6 ∧ fZ (i + 1) - fZ (i - 1) = -2) ∧
      (i = 6 → fZ (i + 1) - 2 * fZ i + fZ (i - 1) = 0 ∧
        fZ (i + 2) - 2 * fZ i + fZ (i - 2) = 0 ∧ fZ (i + 1) - fZ (i - 1) = -6) ∧
      (i = 7 → fZ (i + 1) - 2 * fZ i + fZ (i - 1) = 4 ∧
        fZ (i + 2) - 2 * fZ i + fZ (i - 2) = 6 ∧ fZ (i + 1) - fZ (i - 1) = -2) := by
    decide
  have hf_vals : ∀ i : Fin 8,
      (i = 0 → f8 (i + 1) - 2 * f8 i + f8 (i - 1) = -2 ∧
        f8 (i + 2) - 2 * f8 i + f8 (i - 2) = 4 ∧ (f8 (i + 1) - f8 (i - 1)) / 2 = 0) ∧
      (i = 1 → f8 (i + 1) - 2 * f8 i + f8 (i - 1) = 4 ∧
        f8 (i + 2) - 2 * f8 i + f8 (i - 2) = 6 ∧ (f8 (i + 1) - f8 (i - 1)) / 2 = 1) ∧
      (i = 2 → f8 (i + 1) - 2 * f8 i + f8 (i - 1) = 0 ∧
        f8 (i + 2) - 2 * f8 i + f8 (i - 2) = 0 ∧ (f8 (i + 1) - f8 (i - 1)) / 2 = 3) ∧
      (i = 3 → f8 (i + 1) - 2 * f8 i + f8 (i - 1) = -4 ∧
        f8 (i + 2) - 2 * f8 i + f8 (i - 2) = -6 ∧ (f8 (i + 1) - f8 (i - 1)) / 2 = 1) ∧
      (i = 4 → f8 (i + 1) - 2 * f8 i + f8 (i - 1) = 2 ∧
        f8 (i + 2) - 2 * f8 i + f8 (i - 2) = -4 ∧ (f8 (i + 1) - f8 (i - 1)) / 2 = 0) ∧
      (i = 5 → f8 (i + 1) - 2 * f8 i + f8 (i - 1) = -4 ∧
        f8 (i + 2) - 2 * f8 i + f8 (i - 2) = -6 ∧ (f8 (i + 1) - f8 (i - 1)) / 2 = -1) ∧
      (i = 6 → f8 (i + 1) - 2 * f8 i + f8 (i - 1) = 0 ∧
        f8 (i + 2) - 2 * f8 i + f8 (i - 2) = 0 ∧ (f8 (i + 1) - f8 (i - 1)) / 2 = -3) ∧
      (i = 7 → f8 (i + 1) - 2 * f8 i + f8 (i - 1) = 4 ∧
        f8 (i + 2) - 2 * f8 i + f8 (i - 2) = 6 ∧ (f8 (i + 1) - f8 (i - 1)) / 2 = -1) := by
    intro i
    simp_rw [hf_cast]
    have h0 := hfZ i
    have hcast1 : ∀ k1 k2 k3 : ℤ,
        fZ (i + 1) - 2 * fZ i + fZ (i - 1) = k1 →
        fZ (i + 2) - 2 * fZ i + fZ (i - 2) = k2 →
        fZ (i + 1) - fZ (i - 1) = k3 →
        (fZ (i + 1) : ℝ) - 2 * (fZ i : ℝ) + (fZ (i - 1) : ℝ) = (k1 : ℝ) ∧
        (fZ (i + 2) : ℝ) - 2 * (fZ i : ℝ) + (fZ (i - 2) : ℝ) = (k2 : ℝ) ∧
        ((fZ (i + 1) : ℝ) - (fZ (i - 1) : ℝ)) / 2 = (k3 : ℝ) / 2 := by
      intro k1 k2 k3 a b c
      refine ⟨by exact_mod_cast a, by exact_mod_cast b, ?_⟩
      have c' : (fZ (i + 1) : ℝ) - (fZ (i - 1) : ℝ) = (k3 : ℝ) := by exact_mod_cast c
      rw [c']
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_, fun hi ↦ ?_, fun hi ↦ ?_,
      fun hi ↦ ?_, fun hi ↦ ?_, fun hi ↦ ?_, fun hi ↦ ?_⟩
    · rcases h0.1 hi with ⟨a, b, c⟩
      have hres := hcast1 (-2) 4 0 a b c; norm_num at hres
      exact ⟨hres.1, hres.2.1, by simp [hres.2.2]⟩
    · rcases h0.2.1 hi with ⟨a, b, c⟩
      have hres := hcast1 4 6 2 a b c; norm_num at hres; exact hres
    · rcases h0.2.2.1 hi with ⟨a, b, c⟩
      have hres := hcast1 0 0 6 a b c; norm_num at hres; exact hres
    · rcases h0.2.2.2.1 hi with ⟨a, b, c⟩
      have hres := hcast1 (-4) (-6) 2 a b c; norm_num at hres; exact hres
    · rcases h0.2.2.2.2.1 hi with ⟨a, b, c⟩
      have hres := hcast1 2 (-4) 0 a b c; norm_num at hres
      exact ⟨hres.1, hres.2.1, by simp [hres.2.2]⟩
    · rcases h0.2.2.2.2.2.1 hi with ⟨a, b, c⟩
      have hres := hcast1 (-4) (-6) (-2) a b c; norm_num at hres; exact hres
    · rcases h0.2.2.2.2.2.2.1 hi with ⟨a, b, c⟩
      have hres := hcast1 0 0 (-6) a b c; norm_num at hres; exact hres
    · rcases h0.2.2.2.2.2.2.2 hi with ⟨a, b, c⟩
      have hres := hcast1 4 6 (-2) a b c; norm_num at hres; exact hres
  have hgZ : ∀ j : Fin 8,
      (-2 ≤ gZ (j + 1) - 2 * gZ j + gZ (j - 1) ∧ gZ (j + 1) - 2 * gZ j + gZ (j - 1) ≤ 2) ∧
      (-4 ≤ gZ (j + 2) - 2 * gZ j + gZ (j - 2) ∧ gZ (j + 2) - 2 * gZ j + gZ (j - 2) ≤ 4) ∧
      (1 ≤ gZ (j + 1) - gZ (j - 1) ∨ gZ (j + 1) - gZ (j - 1) ≤ -1) := by
    decide
  have hg_tbl : ∀ j : Fin 8,
      |(g8 (j + 1) - 2 * g8 j + g8 (j - 1))| ≤ 1 / 50 ∧
      |(g8 (j + 2) - 2 * g8 j + g8 (j - 2)) / (-4 : ℝ)| ≤ 1 / 100 ∧
      (1 : ℝ) / 200 ≤ |((g8 (j + 1) - g8 (j - 1)) / 2)| := by
    intro j
    rcases hgZ j with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hc⟩
    have ha1' : (-2 : ℝ) ≤ (gZ (j + 1) : ℝ) - 2 * (gZ j : ℝ) + (gZ (j - 1) : ℝ) := by
      exact_mod_cast ha1
    have ha2' : (gZ (j + 1) : ℝ) - 2 * (gZ j : ℝ) + (gZ (j - 1) : ℝ) ≤ 2 := by
      exact_mod_cast ha2
    have hb1' : (-4 : ℝ) ≤ (gZ (j + 2) : ℝ) - 2 * (gZ j : ℝ) + (gZ (j - 2) : ℝ) := by
      exact_mod_cast hb1
    have hb2' : (gZ (j + 2) : ℝ) - 2 * (gZ j : ℝ) + (gZ (j - 2) : ℝ) ≤ 4 := by
      exact_mod_cast hb2
    simp_rw [hg_cast]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (gZ (j + 1) : ℝ) / 100 - 2 * ((gZ j : ℝ) / 100) + (gZ (j - 1) : ℝ) / 100 =
          ((gZ (j + 1) : ℝ) - 2 * (gZ j : ℝ) + (gZ (j - 1) : ℝ)) / 100 by ring, abs_le]
      constructor <;> linarith
    · rw [show ((gZ (j + 2) : ℝ) / 100 - 2 * ((gZ j : ℝ) / 100) + (gZ (j - 2) : ℝ) / 100) /
            (-4 : ℝ) =
          ((gZ (j + 2) : ℝ) - 2 * (gZ j : ℝ) + (gZ (j - 2) : ℝ)) / (-400 : ℝ) by ring, abs_le]
      constructor <;> linarith
    · rw [show ((gZ (j + 1) : ℝ) / 100 - (gZ (j - 1) : ℝ) / 100) / 2 =
          ((gZ (j + 1) : ℝ) - (gZ (j - 1) : ℝ)) / 200 by ring, le_abs]
      rcases hc with hc1 | hc2
      · have hc1' : (1 : ℝ) ≤ (gZ (j + 1) : ℝ) - (gZ (j - 1) : ℝ) := by exact_mod_cast hc1
        left; linarith
      · have hc2' : (gZ (j + 1) : ℝ) - (gZ (j - 1) : ℝ) ≤ -1 := by exact_mod_cast hc2
        right; linarith
  have hg_term_bound : ∀ i j : Fin 8,
      -(1 : ℝ) / 100 ≤ ((g8 (j + 2) - 2 * g8 j + g8 (j - 2)) / (-4 : ℝ)) * dir (i, j) 1 := by
    intro i j
    rw [hdir1 i j]
    set fx := (f8 (i + 1) - f8 (i - 1)) / 2
    set gy := (g8 (j + 1) - g8 (j - 1)) / 2
    have hratio_nonneg : 0 ≤ m_TJ * (gy ^ 2 + 1) ^ 2 /
        (m_TJ * (gy ^ 2 + 1) ^ 2 + |fx * gy| * gy ^ 2) := by positivity
    have hratio_le : m_TJ * (gy ^ 2 + 1) ^ 2 /
        (m_TJ * (gy ^ 2 + 1) ^ 2 + |fx * gy| * gy ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hnn : 0 ≤ |fx * gy| * gy ^ 2 := by positivity
      linarith
    have hdir1_abs :
        |(g8 (j + 1) - 2 * g8 j + g8 (j - 1)) *
          (m_TJ * (gy ^ 2 + 1) ^ 2 / (m_TJ * (gy ^ 2 + 1) ^ 2 + |fx * gy| * gy ^ 2))| ≤
          1 / 50 := by
      rw [abs_mul, abs_of_nonneg hratio_nonneg]
      calc
        |g8 (j + 1) - 2 * g8 j + g8 (j - 1)| *
            (m_TJ * (gy ^ 2 + 1) ^ 2 / (m_TJ * (gy ^ 2 + 1) ^ 2 + |fx * gy| * gy ^ 2))
          ≤ (1 / 50) * 1 := mul_le_mul (hg_tbl j).1 hratio_le (by positivity) (by norm_num)
        _ = 1 / 50 := mul_one _
    have habs :
        |((g8 (j + 2) - 2 * g8 j + g8 (j - 2)) / (-4 : ℝ)) *
          ((g8 (j + 1) - 2 * g8 j + g8 (j - 1)) *
            (m_TJ * (gy ^ 2 + 1) ^ 2 / (m_TJ * (gy ^ 2 + 1) ^ 2 + |fx * gy| * gy ^ 2)))| ≤
          1 / 100 := by
      rw [abs_mul]
      calc
        |(g8 (j + 2) - 2 * g8 j + g8 (j - 2)) / (-4 : ℝ)| *
            |(g8 (j + 1) - 2 * g8 j + g8 (j - 1)) *
              (m_TJ * (gy ^ 2 + 1) ^ 2 / (m_TJ * (gy ^ 2 + 1) ^ 2 + |fx * gy| * gy ^ 2))|
          ≤ (1 / 100) * (1 / 50) := mul_le_mul (hg_tbl j).2.1 hdir1_abs (abs_nonneg _) (by norm_num)
        _ ≤ 1 / 100 := by norm_num
    linarith [(abs_le.mp habs).1]
  have hsum1_ge : -(64 : ℝ) / 100 ≤
      ∑ i : Fin 8, ∑ j : Fin 8,
        ((g8 (j + 2) - 2 * g8 j + g8 (j - 2)) / (-4 : ℝ)) * dir (i, j) 1 := by
    calc
      -(64 : ℝ) / 100 = ∑ _i : Fin 8, ∑ _j : Fin 8, -(1 : ℝ) / 100 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring
      _ ≤ ∑ i : Fin 8, ∑ j : Fin 8,
            ((g8 (j + 2) - 2 * g8 j + g8 (j - 2)) / (-4 : ℝ)) * dir (i, j) 1 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hg_term_bound i j
  have hrow0_ge : ∀ j : Fin 8, (376 / 100 : ℝ) ≤
      ∑ i : Fin 8, ((f8 (i + 2) - 2 * f8 i + f8 (i - 2)) / (-4 : ℝ)) * dir (i, j) 0 := by
    intro j
    set gy := (g8 (j + 1) - g8 (j - 1)) / 2
    set r : ℝ := 4 * m_TJ / (4 * m_TJ + |gy|)
    have h0 : ((f8 (0 + 2) - 2 * f8 0 + f8 (0 - 2)) / (-4 : ℝ)) * dir (0, j) 0 = 2 := by
      have ⟨hl1, hl2, hfx⟩ := (hf_vals 0).1 rfl
      rw [hdir0 0 j, hl1, hl2, hfx]
      simp [hm_pos.ne']
    have h1 : ((f8 (1 + 2) - 2 * f8 1 + f8 (1 - 2)) / (-4 : ℝ)) * dir (1, j) 0 = -6 * r := by
      have ⟨hl1, hl2, hfx⟩ := (hf_vals 1).2.1 rfl
      rw [hdir0 1 j, hl1, hl2, hfx]
      dsimp only [r]
      simp only [one_pow, mul_one, one_mul]
      ring
    have h2 : ((f8 (2 + 2) - 2 * f8 2 + f8 (2 - 2)) / (-4 : ℝ)) * dir (2, j) 0 = 0 := by
      have ⟨hl1, hl2, _⟩ := (hf_vals 2).2.2.1 rfl
      rw [hdir0 2 j, hl1, hl2]; norm_num
    have h3 : ((f8 (3 + 2) - 2 * f8 3 + f8 (3 - 2)) / (-4 : ℝ)) * dir (3, j) 0 = -6 * r := by
      have ⟨hl1, hl2, hfx⟩ := (hf_vals 3).2.2.2.1 rfl
      rw [hdir0 3 j, hl1, hl2, hfx]
      dsimp only [r]
      simp only [one_pow, mul_one, one_mul]
      ring
    have h4 : ((f8 (4 + 2) - 2 * f8 4 + f8 (4 - 2)) / (-4 : ℝ)) * dir (4, j) 0 = 2 := by
      have ⟨hl1, hl2, hfx⟩ := (hf_vals 4).2.2.2.2.1 rfl
      rw [hdir0 4 j, hl1, hl2, hfx]
      simp [hm_pos.ne']
    have h5 : ((f8 (5 + 2) - 2 * f8 5 + f8 (5 - 2)) / (-4 : ℝ)) * dir (5, j) 0 = -6 * r := by
      have ⟨hl1, hl2, hfx⟩ := (hf_vals 5).2.2.2.2.2.1 rfl
      rw [hdir0 5 j, hl1, hl2, hfx]
      dsimp only [r]
      simp only [one_pow, neg_sq, mul_one, abs_mul, abs_neg, abs_one, one_mul]
      ring
    have h6 : ((f8 (6 + 2) - 2 * f8 6 + f8 (6 - 2)) / (-4 : ℝ)) * dir (6, j) 0 = 0 := by
      have ⟨hl1, hl2, _⟩ := (hf_vals 6).2.2.2.2.2.2.1 rfl
      rw [hdir0 6 j, hl1, hl2]; norm_num
    have h7 : ((f8 (7 + 2) - 2 * f8 7 + f8 (7 - 2)) / (-4 : ℝ)) * dir (7, j) 0 = -6 * r := by
      have ⟨hl1, hl2, hfx⟩ := (hf_vals 7).2.2.2.2.2.2.2 rfl
      rw [hdir0 7 j, hl1, hl2, hfx]
      dsimp only [r]
      simp only [one_pow, neg_sq, mul_one, abs_mul, abs_neg, abs_one, one_mul]
      ring
    have hsum_j : ∑ i : Fin 8, ((f8 (i + 2) - 2 * f8 i + f8 (i - 2)) / (-4 : ℝ)) * dir (i, j) 0 =
        4 - 24 * r := by
      rw [Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6, h7]
      ring
    have hr_le : r ≤ 1 / 100 := by
      dsimp [r]
      have hden : 0 < 4 * m_TJ + |gy| := by positivity
      rw [div_le_div_iff₀ hden (by norm_num)]
      have hgy : 1 / 200 ≤ |gy| := (hg_tbl j).2.2
      linarith
    rw [hsum_j]
    linarith
  have hsum0_ge : (3008 / 100 : ℝ) ≤
      ∑ i : Fin 8, ∑ j : Fin 8,
        ((f8 (i + 2) - 2 * f8 i + f8 (i - 2)) / (-4 : ℝ)) * dir (i, j) 0 := by
    rw [Finset.sum_comm]
    calc
      (3008 / 100 : ℝ) = ∑ _j : Fin 8, (376 / 100 : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num
      _ ≤ ∑ j : Fin 8, ∑ i : Fin 8,
            ((f8 (i + 2) - 2 * f8 i + f8 (i - 2)) / (-4 : ℝ)) * dir (i, j) 0 :=
          Finset.sum_le_sum fun j _ ↦ hrow0_ge j
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_add_distrib]
  linarith

/-- Second counterexample (`8-numerics.tex:6, 39`): with centered differences
`gradCenteredPeriodic` and 5-point `lap5Periodic` on an `8 × 8` periodic grid
($\delta x = \varepsilon = A_W = 1$, $m_{TJ} = 10^{-8}$, $W \equiv 0$), there exists a state
$u_n$ such that for every step size $\delta t > 0$, the discrete energy strictly increases along
the explicit Euler update $u_{\text{next}} = u_n + \delta t M(\nabla^0 u_n)\Delta_5 u_n$,
refuting the existence of any stability constant $C > 0$ for small $\delta t$. -/
theorem centered_stability_counterexample_fin8 :
    ∃ u_n : Fin 8 × Fin 8 → EuclideanSpace ℝ (Fin 2),
      ∀ dt : ℝ, 0 < dt →
        ∃ u_next : Fin 8 × Fin 8 → EuclideanSpace ℝ (Fin 2),
          (∀ p : Fin 8 × Fin 8,
            (invMobilityMatrix (1 : ℝ) (1 : ℝ) ((10 : ℝ) ^ (-8 : ℤ))
                (gradCenteredPeriodic (1 : ℝ) u_n p)).toEuclideanLin (u_next p - u_n p) =
              dt • lap5Periodic (1 : ℝ) u_n p) ∧
          discreteModicaMortola (1 : ℝ)
              (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
              (gradCenteredPeriodic (1 : ℝ)) u_n <
            discreteModicaMortola (1 : ℝ)
              (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
              (gradCenteredPeriodic (1 : ℝ)) u_next := by
  let f8 : Fin 8 → ℝ := fun i ↦ match i with
    | 0 => 0 | 1 => -1 | 2 => 2 | 3 => 5 | 4 => 4 | 5 => 5 | 6 => 2 | 7 => -1
  let g8 : Fin 8 → ℝ := fun j ↦ match j with
    | 0 => 0 | 1 => 0 | 2 => 1 / 100 | 3 => 1 / 100
    | 4 => 3 / 100 | 5 => 3 / 100 | 6 => 2 / 100 | 7 => 2 / 100
  let A_W : ℝ := 1
  let eps : ℝ := 1
  let m_TJ : ℝ := 1 / 10 ^ 8
  have hm_eq : (10 : ℝ) ^ (-8 : ℤ) = m_TJ := by norm_num [m_TJ]
  let u_n : Fin 8 × Fin 8 → EuclideanSpace ℝ (Fin 2) := fun p ↦ !₂[f8 p.1, g8 p.2]
  let grad_c := gradCenteredPeriodic (M := 8) (N := 8) (d := 2) (1 : ℝ)
  let lap_5 := lap5Periodic (M := 8) (N := 8) (d := 2) (1 : ℝ)
  let dir : Fin 8 × Fin 8 → EuclideanSpace ℝ (Fin 2) := fun q ↦
    (mobilityMatrix A_W eps m_TJ (grad_c u_n q)).toEuclideanLin (lap_5 u_n q)
  have hM_diag : ∀ i j : Fin 8,
      let fx := (f8 (i + 1) - f8 (i - 1)) / 2
      let gy := (g8 (j + 1) - g8 (j - 1)) / 2
      let den0 := m_TJ * (fx ^ 2 + 1) ^ 2 + |fx * gy| * fx ^ 2
      let den1 := m_TJ * (gy ^ 2 + 1) ^ 2 + |fx * gy| * gy ^ 2
      dir (i, j) 0 = (lap_5 u_n (i, j) 0) * (m_TJ * (fx ^ 2 + 1) ^ 2 / den0) ∧
        dir (i, j) 1 = (lap_5 u_n (i, j) 1) * (m_TJ * (gy ^ 2 + 1) ^ 2 / den1) := by
    intro i j fx gy den0 den1
    set G := grad_c u_n (i, j)
    have hG00 : G 0 0 = fx := by simp [G, fx, grad_c, gradCenteredPeriodic_apply_zero, u_n]
    have hG01 : G 0 1 = 0 := by simp [G, grad_c, gradCenteredPeriodic_apply_one, u_n]
    have hG10 : G 1 0 = 0 := by simp [G, grad_c, gradCenteredPeriodic_apply_zero, u_n]
    have hG11 : G 1 1 = gy := by simp [G, gy, grad_c, gradCenteredPeriodic_apply_one, u_n]
    have hdet : (gramMatrix G).det = (fx * gy) ^ 2 := by
      rw [gramMatrix_def, Matrix.det_fin_two]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hG00, hG01, hG10, hG11]
      ring
    have hJ : jacobianDet G = |fx * gy| := by
      rw [jacobianDet_def, hdet, Real.sqrt_sq_eq_abs]
    have hm_pos : 0 < m_TJ := by positivity
    have hden0 : 0 < den0 := by positivity
    have hden1 : 0 < den1 := by positivity
    have hinvM : invMobilityMatrix A_W eps m_TJ G =
        Matrix.of fun a b : Fin 2 ↦
          if a = b then
            if a = 0 then (den0 / (m_TJ * (fx ^ 2 + 1) ^ 2))
            else (den1 / (m_TJ * (gy ^ 2 + 1) ^ 2))
          else 0 := by
      have hB : gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of fun a b : Fin 2 ↦
            if a = b then (if a = 0 then fx ^ 2 + 1 else gy ^ 2 + 1) else 0 := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
            hG00, hG01, hG10, hG11] <;> ring
      have hB2_inv : ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ =
          Matrix.of fun a b : Fin 2 ↦
            if a = b then (if a = 0 then ((fx ^ 2 + 1) ^ 2)⁻¹ else ((gy ^ 2 + 1) ^ 2)⁻¹)
            else 0 := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hB]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [sq, Matrix.mul_apply]
        · field_simp
        · field_simp
      rw [invMobilityMatrix_def, hJ, hB2_inv]
      ext a b
      fin_cases a <;> fin_cases b
      · simp [A_W, eps, den0, hG00, hG01, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two]
        field_simp [hm_pos.ne']
      · simp [hG00, hG01, hG10, hG11, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      · simp [hG00, hG01, hG10, hG11, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      · simp [A_W, eps, den1, hG10, hG11, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two]
        field_simp [hm_pos.ne']
    have hM_inv : mobilityMatrix A_W eps m_TJ G =
        Matrix.of fun a b : Fin 2 ↦
          if a = b then
            if a = 0 then m_TJ * (fx ^ 2 + 1) ^ 2 / den0
            else m_TJ * (gy ^ 2 + 1) ^ 2 / den1
          else 0 := by
      have hm_eq' := mobilityMatrix_mul_invMobilityMatrix (A_W := A_W) (eps := eps) (m_TJ := m_TJ)
        one_pos one_pos hm_pos G
      have hinv2 : (invMobilityMatrix A_W eps m_TJ G)⁻¹ = mobilityMatrix A_W eps m_TJ G :=
        Matrix.inv_eq_left_inv hm_eq'
      rw [← hinv2, hinvM]
      refine Matrix.inv_eq_right_inv ?_
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
      · field_simp [hm_pos.ne', hden0.ne']
      · field_simp [hm_pos.ne', hden1.ne']
    constructor
    · simp only [dir, toEuclideanLin_apply_eq_mulVec, Fin.sum_univ_two]
      rw [hM_inv]
      simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, zero_mul, add_zero]
      ring
    · simp only [dir, toEuclideanLin_apply_eq_mulVec, Fin.sum_univ_two]
      rw [hM_inv]
      simp only [Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_mul, zero_add]
      ring
  have hfirst_var :
      ∑ p : Fin 8 × Fin 8, ∑ a : Fin 2, ∑ b : Fin 2,
          grad_c u_n p a b * grad_c dir p a b =
        ∑ p : Fin 8 × Fin 8,
          (((f8 (p.1 + 2) - 2 * f8 p.1 + f8 (p.1 - 2)) / (-4 : ℝ)) * dir p 0 +
           ((g8 (p.2 + 2) - 2 * g8 p.2 + g8 (p.2 - 2)) / (-4 : ℝ)) * dir p 1) := by
    have hsub1 : ∀ i : Fin 8, (i + 1 : Fin 8) - 2 = i - 1 := by decide
    have hadd1 : ∀ i : Fin 8, (i - 1 : Fin 8) + 2 = i + 1 := by decide
    have hsbp_dir0 : ∀ j : Fin 8,
        ∑ i : Fin 8, ((f8 (i + 1) - f8 (i - 1)) / 2) *
            ((dir (i + 1, j) 0 - dir (i - 1, j) 0) / 2) =
          ∑ i : Fin 8, ((f8 (i + 2) - 2 * f8 i + f8 (i - 2)) / (-4 : ℝ)) * dir (i, j) 0 := by
      intro j
      have hc1 : ∑ i : Fin 8, (f8 (i + 1) - f8 (i - 1)) * dir (i + 1, j) 0 =
          ∑ i : Fin 8, (f8 i - f8 (i - 2)) * dir (i, j) 0 := by
        have h := sum_fin_shift_one_err (fun i : Fin 8 ↦ (f8 i - f8 (i - 2)) * dir (i, j) 0)
        calc
          ∑ i : Fin 8, (f8 (i + 1) - f8 (i - 1)) * dir (i + 1, j) 0
            = ∑ i : Fin 8, (f8 (i + 1) - f8 ((i + 1) - 2)) * dir (i + 1, j) 0 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hsub1 i]
          _ = ∑ i : Fin 8, (f8 i - f8 (i - 2)) * dir (i, j) 0 := h
      have hc2 : ∑ i : Fin 8, (f8 (i + 1) - f8 (i - 1)) * dir (i - 1, j) 0 =
          ∑ i : Fin 8, (f8 (i + 2) - f8 i) * dir (i, j) 0 := by
        have h := sum_fin_sub_one_err (fun i : Fin 8 ↦ (f8 (i + 2) - f8 i) * dir (i, j) 0)
        calc
          ∑ i : Fin 8, (f8 (i + 1) - f8 (i - 1)) * dir (i - 1, j) 0
            = ∑ i : Fin 8, (f8 ((i - 1) + 2) - f8 (i - 1)) * dir (i - 1, j) 0 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hadd1 i]
          _ = ∑ i : Fin 8, (f8 (i + 2) - f8 i) * dir (i, j) 0 := h
      have hexp1 : ∀ i : Fin 8,
          ((f8 (i + 1) - f8 (i - 1)) / 2) * ((dir (i + 1, j) 0 - dir (i - 1, j) 0) / 2) =
            (1 / 4 : ℝ) * ((f8 (i + 1) - f8 (i - 1)) * dir (i + 1, j) 0 -
              (f8 (i + 1) - f8 (i - 1)) * dir (i - 1, j) 0) := fun i ↦ by ring
      have hexp2 : ∀ i : Fin 8,
          ((f8 (i + 2) - 2 * f8 i + f8 (i - 2)) / (-4 : ℝ)) * dir (i, j) 0 =
            (1 / 4 : ℝ) * ((f8 i - f8 (i - 2)) * dir (i, j) 0 -
              (f8 (i + 2) - f8 i) * dir (i, j) 0) := fun i ↦ by ring
      simp_rw [hexp1, hexp2, ← Finset.mul_sum, Finset.sum_sub_distrib, hc1, hc2]
    have hsbp_dir1 : ∀ i : Fin 8,
        ∑ j : Fin 8, ((g8 (j + 1) - g8 (j - 1)) / 2) *
            ((dir (i, j + 1) 1 - dir (i, j - 1) 1) / 2) =
          ∑ j : Fin 8, ((g8 (j + 2) - 2 * g8 j + g8 (j - 2)) / (-4 : ℝ)) * dir (i, j) 1 := by
      intro i
      have hc1 : ∑ j : Fin 8, (g8 (j + 1) - g8 (j - 1)) * dir (i, j + 1) 1 =
          ∑ j : Fin 8, (g8 j - g8 (j - 2)) * dir (i, j) 1 := by
        have h := sum_fin_shift_one_err (fun j : Fin 8 ↦ (g8 j - g8 (j - 2)) * dir (i, j) 1)
        calc
          ∑ j : Fin 8, (g8 (j + 1) - g8 (j - 1)) * dir (i, j + 1) 1
            = ∑ j : Fin 8, (g8 (j + 1) - g8 ((j + 1) - 2)) * dir (i, j + 1) 1 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hsub1 j]
          _ = ∑ j : Fin 8, (g8 j - g8 (j - 2)) * dir (i, j) 1 := h
      have hc2 : ∑ j : Fin 8, (g8 (j + 1) - g8 (j - 1)) * dir (i, j - 1) 1 =
          ∑ j : Fin 8, (g8 (j + 2) - g8 j) * dir (i, j) 1 := by
        have h := sum_fin_sub_one_err (fun j : Fin 8 ↦ (g8 (j + 2) - g8 j) * dir (i, j) 1)
        calc
          ∑ j : Fin 8, (g8 (j + 1) - g8 (j - 1)) * dir (i, j - 1) 1
            = ∑ j : Fin 8, (g8 ((j - 1) + 2) - g8 (j - 1)) * dir (i, j - 1) 1 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hadd1 j]
          _ = ∑ j : Fin 8, (g8 (j + 2) - g8 j) * dir (i, j) 1 := h
      have hexp1 : ∀ j : Fin 8,
          ((g8 (j + 1) - g8 (j - 1)) / 2) * ((dir (i, j + 1) 1 - dir (i, j - 1) 1) / 2) =
            (1 / 4 : ℝ) * ((g8 (j + 1) - g8 (j - 1)) * dir (i, j + 1) 1 -
              (g8 (j + 1) - g8 (j - 1)) * dir (i, j - 1) 1) := fun j ↦ by ring
      have hexp2 : ∀ j : Fin 8,
          ((g8 (j + 2) - 2 * g8 j + g8 (j - 2)) / (-4 : ℝ)) * dir (i, j) 1 =
            (1 / 4 : ℝ) * ((g8 j - g8 (j - 2)) * dir (i, j) 1 -
              (g8 (j + 2) - g8 j) * dir (i, j) 1) := fun j ↦ by ring
      simp_rw [hexp1, hexp2, ← Finset.mul_sum, Finset.sum_sub_distrib, hc1, hc2]
    have hkill01 : ∀ p : Fin 8 × Fin 8, grad_c u_n p 0 1 = 0 := fun p ↦ by
      simp [grad_c, gradCenteredPeriodic_apply_one, u_n]
    have hkill10 : ∀ p : Fin 8 × Fin 8, grad_c u_n p 1 0 = 0 := fun p ↦ by
      simp [grad_c, gradCenteredPeriodic_apply_zero, u_n]
    have h00 : ∀ i j : Fin 8, grad_c u_n (i, j) 0 0 = (f8 (i + 1) - f8 (i - 1)) / 2 :=
      fun i j ↦ by simp [grad_c, gradCenteredPeriodic_apply_zero, u_n]
    have h11 : ∀ i j : Fin 8, grad_c u_n (i, j) 1 1 = (g8 (j + 1) - g8 (j - 1)) / 2 :=
      fun i j ↦ by simp [grad_c, gradCenteredPeriodic_apply_one, u_n]
    have hGdir0 : ∀ i j : Fin 8,
        grad_c dir (i, j) 0 0 = (dir (i + 1, j) 0 - dir (i - 1, j) 0) / 2 :=
      fun i j ↦ by simp [grad_c, gradCenteredPeriodic_apply_zero]
    have hGdir1 : ∀ i j : Fin 8,
        grad_c dir (i, j) 1 1 = (dir (i, j + 1) 1 - dir (i, j - 1) 1) / 2 :=
      fun i j ↦ by simp [grad_c, gradCenteredPeriodic_apply_one]
    have hexpand : ∀ p : Fin 8 × Fin 8,
        ∑ a : Fin 2, ∑ b : Fin 2, grad_c u_n p a b * grad_c dir p a b =
          grad_c u_n p 0 0 * grad_c dir p 0 0 + grad_c u_n p 1 1 * grad_c dir p 1 1 := fun p ↦ by
      simp [Fin.sum_univ_two, hkill01 p, hkill10 p]
    simp_rw [hexpand, Finset.sum_add_distrib]
    have hs1 : (∑ p : Fin 8 × Fin 8, grad_c u_n p 0 0 * grad_c dir p 0 0) =
        ∑ p : Fin 8 × Fin 8,
          ((f8 (p.1 + 2) - 2 * f8 p.1 + f8 (p.1 - 2)) / (-4 : ℝ)) * dir p 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      nth_rw 2 [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [h00, hGdir0]
      exact hsbp_dir0 j
    have hs2 : (∑ p : Fin 8 × Fin 8, grad_c u_n p 1 1 * grad_c dir p 1 1) =
        ∑ p : Fin 8 × Fin 8,
          ((g8 (p.2 + 2) - 2 * g8 p.2 + g8 (p.2 - 2)) / (-4 : ℝ)) * dir p 1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [h11, hGdir1]
      exact hsbp_dir1 i
    rw [hs1, hs2, ← Finset.sum_add_distrib]
  have hdir_formula0 : ∀ i j : Fin 8,
      let fx := (f8 (i + 1) - f8 (i - 1)) / 2
      let gy := (g8 (j + 1) - g8 (j - 1)) / 2
      dir (i, j) 0 = (f8 (i + 1) - 2 * f8 i + f8 (i - 1)) *
        (m_TJ * (fx ^ 2 + 1) ^ 2 / (m_TJ * (fx ^ 2 + 1) ^ 2 + |fx * gy| * fx ^ 2)) := by
    intro i j
    have h0 := (hM_diag i j).1
    have hlap0 : lap_5 u_n (i, j) 0 = f8 (i + 1) - 2 * f8 i + f8 (i - 1) := by
      simp only [lap_5, lap5Periodic_apply, u_n]
      norm_num
      ring
    rwa [hlap0] at h0
  have hdir_formula1 : ∀ i j : Fin 8,
      let fx := (f8 (i + 1) - f8 (i - 1)) / 2
      let gy := (g8 (j + 1) - g8 (j - 1)) / 2
      dir (i, j) 1 = (g8 (j + 1) - 2 * g8 j + g8 (j - 1)) *
        (m_TJ * (gy ^ 2 + 1) ^ 2 / (m_TJ * (gy ^ 2 + 1) ^ 2 + |fx * gy| * gy ^ 2)) := by
    intro i j
    have h1 := (hM_diag i j).2
    have hlap1 : lap_5 u_n (i, j) 1 = g8 (j + 1) - 2 * g8 j + g8 (j - 1) := by
      simp only [lap_5, lap5Periodic_apply, u_n]
      norm_num
      ring
    rwa [hlap1] at h1
  have h1_bound : (29 : ℝ) ≤
      ∑ p : Fin 8 × Fin 8, ∑ a : Fin 2, ∑ b : Fin 2, grad_c u_n p a b * grad_c dir p a b := by
    rw [hfirst_var]
    exact centered_fin8_first_var_ge f8 g8 dir m_TJ (by positivity) (by norm_num [m_TJ])
      rfl rfl hdir_formula0 hdir_formula1
  refine ⟨u_n, fun dt hdt_pos ↦ ?_⟩
  let u_next : Fin 8 × Fin 8 → EuclideanSpace ℝ (Fin 2) := fun p ↦ u_n p + dt • dir p
  have hStep : ∀ p : Fin 8 × Fin 8,
      (invMobilityMatrix A_W eps m_TJ (grad_c u_n p)).toEuclideanLin (u_next p - u_n p) =
        dt • lap_5 u_n p := by
    intro p
    have hdiff : u_next p - u_n p = dt • dir p := by simp [u_next]
    rw [hdiff, map_smul, ← toEuclideanLin_mul_apply,
      invMobilityMatrix_mul_mobilityMatrix one_pos one_pos (by positivity) (grad_c u_n p),
      toEuclideanLin_one_apply]
  have hDiff_decomp :
      discreteModicaMortola eps (fun _ ↦ (0 : ℝ)) grad_c u_next -
        discreteModicaMortola eps (fun _ ↦ (0 : ℝ)) grad_c u_n =
        dt * (∑ p : Fin 8 × Fin 8, ∑ a : Fin 2, ∑ b : Fin 2,
            grad_c u_n p a b * grad_c dir p a b) +
          (dt ^ 2 / 2) * ∑ p : Fin 8 × Fin 8, ‖grad_c dir p‖ ^ 2 := by
    have hgrad_lin : ∀ p : Fin 8 × Fin 8,
        grad_c u_next p = grad_c u_n p + dt • grad_c dir p := by
      intro p
      ext a b
      fin_cases b <;>
        simp [grad_c, gradCenteredPeriodic_apply_zero, gradCenteredPeriodic_apply_one, u_next] <;>
        ring
    rw [discreteModicaMortola_def, discreteModicaMortola_def, ← Finset.sum_sub_distrib]
    have hin : ∀ p : Fin 8 × Fin 8,
        ((eps / 2) * ‖grad_c u_next p‖ ^ 2 + (1 / eps) * 0) -
          ((eps / 2) * ‖grad_c u_n p‖ ^ 2 + (1 / eps) * 0) =
          dt * (∑ a : Fin 2, ∑ b : Fin 2, grad_c u_n p a b * grad_c dir p a b) +
            (dt ^ 2 / 2) * ‖grad_c dir p‖ ^ 2 := by
      intro p
      rw [hgrad_lin p, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
        frobenius_norm_sq_eq_sum]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, eps, one_div, inv_one,
        mul_zero, add_zero, Fin.sum_univ_two]
      ring
    simp_rw [hin, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨u_next, fun p ↦ ?_, ?_⟩
  · simpa only [hm_eq] using hStep p
  · have h2_nonneg : 0 ≤ (dt ^ 2 / 2) * ∑ p : Fin 8 × Fin 8, ‖grad_c dir p‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hdiff_pos :
        0 < discreteModicaMortola eps (fun _ ↦ (0 : ℝ)) grad_c u_next -
          discreteModicaMortola eps (fun _ ↦ (0 : ℝ)) grad_c u_n := by
      rw [hDiff_decomp]
      nlinarith
    exact sub_pos.mp hdiff_pos

end Papers.arxiv_2608_00293
