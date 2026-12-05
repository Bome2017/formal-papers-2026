module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky, "The
   wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
   operator", arXiv:2601.09392, https://arxiv.org/abs/2601.09392. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky,
"The wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
operator", arXiv:2601.09392 (v3), https://arxiv.org/abs/2601.09392. Original paper copyright (c)
2026 Albrecht Böttcher, Ilya M. Spitkovsky, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09392/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Papers.arxiv_2601_09392.BellChsh
public import Papers.arxiv_2601_09392.OneShiftedOperators

import PaperLib.Analysis.Fredholm.DirectSumSpectrum
import PaperLib.Analysis.Fredholm.EssentialSpectrum
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Section 4: Block Toeplitz Symbols $a$, $\tilde{a}$, Gap Ordering, and Decomposition

This module formalizes the block Toeplitz decomposition and gap parameters of the symbol
$a$ and its reflected symbol $\tilde{a}$ from Section 4 of
Böttcher--Spitkovsky (`arXiv:2601.09392v3`):

* **Gap parameters and ordering (, lines 671--679)**:
  $$\lambda_1(\omega, \theta) = \sqrt{(c - \gamma)^2 + (s - \delta)^2} =
      2\left|\sin\frac{\theta - \omega}{2}\right|,$$
  $$\lambda_2(\omega, \theta) = \sqrt{(c - \gamma)^2 + (s + \delta)^2} =
      2\left|\sin\frac{\theta + \omega}{2}\right|,$$
  and for $\omega, \theta \in (0, \pi)$ with $\sin\theta \ne \sin\omega$,
  $$-2 \le -\lambda_2 < -\lambda_1 < c - \gamma < \lambda_1 < \lambda_2 \le 2.$$
* **$2 \times 2$ block Toeplitz operators $T(a)$ and $T(\tilde{a})$**: constructed on `WithLp 2
  (TauCeti.HardySpace × TauCeti.HardySpace)` via
  `ContinuousLinearMap.blockOp` and `TauCeti.continuousToeplitz`, and transported to `ℓ²(ℕ, ℂ)`
  by the even-odd unitary decomposition `hardyBlockIsometry`.
* **Compact perturbation decomposition**: for any converging sequences $\omega_j \to \omega$ and
  $\theta_j \to \theta$, the operator $A + B - T(a)$ is compact on `ℓ²(ℕ, ℂ)` (and equals the
  rank-1 operator $(1 + \cos\theta) P_1$ when $\omega_j \equiv \omega$ and $\theta_j \equiv
  \theta$).

## Main declarations

* `Papers.arxiv_2601_09392.blockGapInner`, `Papers.arxiv_2601_09392.blockGapOuter`,
  `Papers.arxiv_2601_09392.blockGap_chain_of_sin_ne`: gap endpoints $\lambda_1, \lambda_2$ and
  strict ordering.
* `Papers.arxiv_2601_09392.blockToeplitzA`, `Papers.arxiv_2601_09392.blockToeplitzTildeA`:
  $2 \times 2$ block Toeplitz operators $T(a)$ and $T(\tilde{a})$ on `ℓ²(ℕ, ℂ)`.
* `Papers.arxiv_2601_09392.constTwoAngle_add_sub_blockToeplitzA`,
  `Papers.arxiv_2601_09392.isCompactOperator_oneShifted_add_sub_blockToeplitzA`: compact
  perturbation decomposition $A + B = T(a) + K$.

## Source correspondence

* `Fujii-Tsurumaru-v3-aXv.tex` (, lines 648--696):
  - Gap parameters &  (lines 671--679): `blockGapInner`, `blockGapOuter`,
    `blockGapInner_eq_two_abs_sin`, `blockGapOuter_eq_two_abs_sin`,
    `blockGap_chain_of_sin_ne`.
  - Symbols  and  (lines 657--696): `hardyBlockToeplitzA`,
    `hardyBlockToeplitzTildeA`, `blockToeplitzA`, `blockToeplitzTildeA`,
    `constTwoAngle_add_sub_blockToeplitzA`,
    `isCompactOperator_oneShifted_add_sub_blockToeplitzA`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set ContinuousLinearMap
open scoped Topology ENNReal InnerProductSpace lp

namespace Papers.arxiv_2601_09392

/-! ### Section 4 gap endpoints $\lambda_1, \lambda_2$ and strict ordering -/

section BlockGapOrdering

/-- Inner gap endpoint $\lambda_1(\omega, \theta) = \sqrt{(\cos\theta - \cos\omega)^2 +
(\sin\theta - \sin\omega)^2}$ from Section 4 (`arXiv:2601.09392v3`, line 672). -/
noncomputable def blockGapInner (ω θ : ℝ) : ℝ :=
  Real.sqrt ((Real.cos θ - Real.cos ω) ^ 2 + (Real.sin θ - Real.sin ω) ^ 2)

/-- Outer spectral bound $\lambda_2(\omega, \theta) = \sqrt{(\cos\theta - \cos\omega)^2 +
(\sin\theta + \sin\omega)^2}$ from Section 4 (`arXiv:2601.09392v3`, line 673). -/
noncomputable def blockGapOuter (ω θ : ℝ) : ℝ :=
  Real.sqrt ((Real.cos θ - Real.cos ω) ^ 2 + (Real.sin θ + Real.sin ω) ^ 2)

/-- Definitional unfolding of `blockGapInner`. -/
theorem blockGapInner_def (ω θ : ℝ) :
    blockGapInner ω θ =
      Real.sqrt ((Real.cos θ - Real.cos ω) ^ 2 + (Real.sin θ - Real.sin ω) ^ 2) := (rfl)

/-- Definitional unfolding of `blockGapOuter`. -/
theorem blockGapOuter_def (ω θ : ℝ) :
    blockGapOuter ω θ =
      Real.sqrt ((Real.cos θ - Real.cos ω) ^ 2 + (Real.sin θ + Real.sin ω) ^ 2) := (rfl)

theorem blockGapInner_nonneg (ω θ : ℝ) : 0 ≤ blockGapInner ω θ := Real.sqrt_nonneg _

theorem blockGapOuter_nonneg (ω θ : ℝ) : 0 ≤ blockGapOuter ω θ := Real.sqrt_nonneg _

theorem blockGapInner_sq (ω θ : ℝ) :
    blockGapInner ω θ ^ 2 = (Real.cos θ - Real.cos ω) ^ 2 + (Real.sin θ - Real.sin ω) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem blockGapOuter_sq (ω θ : ℝ) :
    blockGapOuter ω θ ^ 2 = (Real.cos θ - Real.cos ω) ^ 2 + (Real.sin θ + Real.sin ω) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Trigonometric identity $\lambda_1(\omega, \theta) = 2\left|\sin\frac{\theta - \omega}{2}\right|$
(`arXiv:2601.09392v3`, line 672). -/
theorem blockGapInner_eq_two_abs_sin (ω θ : ℝ) :
    blockGapInner ω θ = 2 * |Real.sin ((θ - ω) / 2)| := by
  have hcos : Real.cos (θ - ω) = 1 - 2 * Real.sin ((θ - ω) / 2) ^ 2 := by
    have h1 := Real.cos_two_mul ((θ - ω) / 2)
    have h2 := Real.cos_sq_add_sin_sq ((θ - ω) / 2)
    have h3 : 2 * ((θ - ω) / 2) = θ - ω := by ring
    rw [h3] at h1
    linear_combination h1 + 2 * h2
  have hsq : (Real.cos θ - Real.cos ω) ^ 2 + (Real.sin θ - Real.sin ω) ^ 2 =
      (2 * Real.sin ((θ - ω) / 2)) ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq θ + Real.cos_sq_add_sin_sq ω +
      2 * Real.cos_sub θ ω - 2 * hcos
  rw [blockGapInner_def, hsq, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Trigonometric identity $\lambda_2(\omega, \theta) = 2\left|\sin\frac{\theta + \omega}{2}\right|$
(`arXiv:2601.09392v3`, line 673). -/
theorem blockGapOuter_eq_two_abs_sin (ω θ : ℝ) :
    blockGapOuter ω θ = 2 * |Real.sin ((θ + ω) / 2)| := by
  have hcos : Real.cos (θ + ω) = 1 - 2 * Real.sin ((θ + ω) / 2) ^ 2 := by
    have h1 := Real.cos_two_mul ((θ + ω) / 2)
    have h2 := Real.cos_sq_add_sin_sq ((θ + ω) / 2)
    have h3 : 2 * ((θ + ω) / 2) = θ + ω := by ring
    rw [h3] at h1
    linear_combination h1 + 2 * h2
  have hsq : (Real.cos θ - Real.cos ω) ^ 2 + (Real.sin θ + Real.sin ω) ^ 2 =
      (2 * Real.sin ((θ + ω) / 2)) ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq θ + Real.cos_sq_add_sin_sq ω +
      2 * Real.cos_add θ ω - 2 * hcos
  rw [blockGapOuter_def, hsq, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Universal upper bound $\lambda_2(\omega, \theta) \le 2$. -/
theorem blockGapOuter_le_two (ω θ : ℝ) : blockGapOuter ω θ ≤ 2 := by
  rw [blockGapOuter_eq_two_abs_sin]
  nlinarith [Real.abs_sin_le_one ((θ + ω) / 2)]

/-- Always $|\cos\theta - \cos\omega| \le \lambda_1(\omega, \theta)$. -/
theorem abs_cos_sub_le_blockGapInner (ω θ : ℝ) :
    |Real.cos θ - Real.cos ω| ≤ blockGapInner ω θ := by
  rw [← Real.sqrt_sq_eq_abs, blockGapInner_def]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.sin θ - Real.sin ω)])

/-- Whenever $\sin\theta \ne \sin\omega$, $|\cos\theta - \cos\omega| <
\lambda_1(\omega, \theta)$. -/
theorem abs_cos_sub_lt_blockGapInner {ω θ : ℝ} (h : Real.sin θ ≠ Real.sin ω) :
    |Real.cos θ - Real.cos ω| < blockGapInner ω θ := by
  rw [← Real.sqrt_sq_eq_abs, blockGapInner_def]
  exact Real.sqrt_lt_sqrt (sq_nonneg _)
    (by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)])

/-- For $\omega, \theta \in (0, \pi)$, $\lambda_1(\omega, \theta) < \lambda_2(\omega, \theta)$. -/
theorem blockGapInner_lt_blockGapOuter {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    blockGapInner ω θ < blockGapOuter ω θ := by
  have hδ : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [blockGapInner_def, blockGapOuter_def]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- **Strict gap ordering (, line 678)**: for $\omega, \theta \in (0, \pi)$ with
$\sin\theta \ne \sin\omega$,
$$-2 \le -\lambda_2 < -\lambda_1 < \cos\theta - \cos\omega < \lambda_1 < \lambda_2 \le 2.$$ -/
theorem blockGap_chain_of_sin_ne {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) (h : Real.sin θ ≠ Real.sin ω) :
    -2 ≤ -blockGapOuter ω θ ∧
      -blockGapOuter ω θ < -blockGapInner ω θ ∧
      -blockGapInner ω θ < Real.cos θ - Real.cos ω ∧
      Real.cos θ - Real.cos ω < blockGapInner ω θ ∧
      blockGapInner ω θ < blockGapOuter ω θ ∧
      blockGapOuter ω θ ≤ 2 := by
  have h2 := blockGapOuter_le_two ω θ
  have h12 := blockGapInner_lt_blockGapOuter hω hθ
  obtain ⟨hc1, hc2⟩ := abs_lt.mp (abs_cos_sub_lt_blockGapInner h)
  exact ⟨by linarith, by linarith, hc1, hc2, h12, h2⟩

end BlockGapOrdering

/-! ### Even-odd isometric decomposition of `ℓ²(ℕ, ℂ)` -/

section EvenOddIsometry

private lemma memℓp_two_iff_summable_norm_sq'' {f : ℕ → ℂ} :
    Memℓp f 2 ↔ Summable fun i : ℕ ↦ ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]; norm_cast

private lemma lp_norm_sq_eq_tsum'' (x : ℓ²(ℕ, ℂ)) :
    ‖x‖ ^ 2 = ∑' i : ℕ, ‖x i‖ ^ 2 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hpos : 0 ≤ ∑' i : ℕ, ‖x i‖ ^ (2 : ℝ≥0∞).toReal :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

/-- Even subsequence $k \mapsto x_{2k}$ in `ℓ²(ℕ, ℂ)`. -/
noncomputable def evenSubseq (x : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) :=
  ⟨fun k : ℕ ↦ x (2 * k),
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <| by
      norm_cast
      have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
      norm_cast at hx
      exact hx.comp_injective (fun _ _ h ↦ by omega)⟩

/-- Odd subsequence $k \mapsto x_{2k+1}$ in `ℓ²(ℕ, ℂ)`. -/
noncomputable def oddSubseq (x : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) :=
  ⟨fun k : ℕ ↦ x (2 * k + 1),
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <| by
      norm_cast
      have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
      norm_cast at hx
      exact hx.comp_injective (fun _ _ h ↦ by omega)⟩

@[simp] theorem evenSubseq_apply (x : ℓ²(ℕ, ℂ)) (k : ℕ) : evenSubseq x k = x (2 * k) := rfl

@[simp] theorem oddSubseq_apply (x : ℓ²(ℕ, ℂ)) (k : ℕ) : oddSubseq x k = x (2 * k + 1) := rfl

/-- Interleaving $(u, v) \in \ell^2(\mathbb{N}, \mathbb{C}) \times \ell^2(\mathbb{N}, \mathbb{C})$
into `ℓ²(ℕ, ℂ)` via $2k \mapsto u_k$, $2k + 1 \mapsto v_k$. -/
noncomputable def interleaveSubseq (p : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) : ℓ²(ℕ, ℂ) :=
  ⟨fun n : ℕ ↦ if n % 2 = 0 then p.fst (n / 2) else p.snd (n / 2),
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <| by
      norm_cast
      have hp1 :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp p.fst)
      have hp2 :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp p.snd)
      norm_cast at hp1 hp2
      refine Summable.even_add_odd ?_ ?_
      · simpa [Nat.mul_div_right _ (by norm_num : 0 < 2)] using hp1
      · have hmod (k : ℕ) : ¬ ((2 * k + 1) % 2 = 0) := by omega
        have hdiv (k : ℕ) : (2 * k + 1) / 2 = k := by omega
        simpa [hmod, hdiv] using hp2⟩

@[simp] theorem interleaveSubseq_even (p : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) (k : ℕ) :
    interleaveSubseq p (2 * k) = p.fst k := by
  change (if (2 * k) % 2 = 0 then p.fst ((2 * k) / 2) else p.snd ((2 * k) / 2)) = p.fst k
  simp [Nat.mul_div_right _ (by norm_num : 0 < 2)]

@[simp] theorem interleaveSubseq_odd (p : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))) (k : ℕ) :
    interleaveSubseq p (2 * k + 1) = p.snd k := by
  change (if (2 * k + 1) % 2 = 0 then p.fst ((2 * k + 1) / 2) else p.snd ((2 * k + 1) / 2)) =
    p.snd k
  have hmod : ¬ ((2 * k + 1) % 2 = 0) := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hdiv]

/-- Canonical unitary equivalence `ℓ²(ℕ, ℂ) ≃ₗᵢ[ℂ] WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))` separating
even and odd coordinates. -/
noncomputable def evenOddIsometry : ℓ²(ℕ, ℂ) ≃ₗᵢ[ℂ] WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) where
  toFun x := WithLp.toLp 2 (evenSubseq x, oddSubseq x)
  invFun := interleaveSubseq
  left_inv x := by
    apply lp.ext; ext n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact interleaveSubseq_even _ k
    · exact interleaveSubseq_odd _ k
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext k <;> simp
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext k <;> rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext k <;> rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (evenSubseq x, oddSubseq x)‖ = ‖x‖
    have hx_sum : Summable fun i : ℕ ↦ ‖x i‖ ^ 2 :=
      memℓp_two_iff_summable_norm_sq''.mp (lp.memℓp x)
    have hprod : ‖WithLp.toLp 2 (evenSubseq x, oddSubseq x)‖ ^ 2 =
        ‖evenSubseq x‖ ^ 2 + ‖oddSubseq x‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (evenSubseq x, oddSubseq x))
    have hsq : ‖WithLp.toLp 2 (evenSubseq x, oddSubseq x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hprod, lp_norm_sq_eq_tsum'', lp_norm_sq_eq_tsum'', lp_norm_sq_eq_tsum'']
      exact tsum_even_add_odd (f := fun i : ℕ ↦ ‖x i‖ ^ 2)
        (hx_sum.comp_injective (fun _ _ h ↦ by omega))
        (hx_sum.comp_injective (fun _ _ h ↦ by omega))
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x), hsq]

/-- Unitary equivalence between `WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)` and
`ℓ²(ℕ, ℂ)` identifying the first Hardy factor with even indices and the second with odd
indices. -/
noncomputable def hardyBlockIsometry :
    WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ) where
  toFun p := interleaveSubseq
    (WithLp.toLp 2 (TauCeti.hardyBasis.repr p.fst, TauCeti.hardyBasis.repr p.snd))
  invFun x := WithLp.toLp 2
    (TauCeti.hardyBasis.repr.symm (evenSubseq x), TauCeti.hardyBasis.repr.symm (oddSubseq x))
  left_inv p := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · apply TauCeti.hardyBasis.repr.injective; apply lp.ext; ext k
      simp [evenSubseq_apply, interleaveSubseq_even]
    · apply TauCeti.hardyBasis.repr.injective; apply lp.ext; ext k
      simp [oddSubseq_apply, interleaveSubseq_odd]
  right_inv x := by
    apply lp.ext; ext n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [interleaveSubseq_even, evenSubseq_apply]
    · simp [interleaveSubseq_odd, oddSubseq_apply]
  map_add' p q := by
    apply lp.ext; ext n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [interleaveSubseq_even]
    · simp [interleaveSubseq_odd]
  map_smul' c p := by
    apply lp.ext; ext n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [interleaveSubseq_even]
    · simp [interleaveSubseq_odd]
  norm_map' p := by
    change ‖evenOddIsometry.symm
      (WithLp.toLp 2 (TauCeti.hardyBasis.repr p.fst, TauCeti.hardyBasis.repr p.snd))‖ = ‖p‖
    rw [evenOddIsometry.symm.norm_map]
    have hsq : ‖WithLp.toLp 2 (TauCeti.hardyBasis.repr p.fst, TauCeti.hardyBasis.repr p.snd)‖ ^ 2 =
        ‖p‖ ^ 2 := by
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        TauCeti.hardyBasis.repr.norm_map]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg p), hsq]

@[simp] theorem hardyBlockIsometry_apply_even
    (p : WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)) (k : ℕ) :
    hardyBlockIsometry p (2 * k) = TauCeti.hardyBasis.repr p.fst k :=
  interleaveSubseq_even _ k

@[simp] theorem hardyBlockIsometry_apply_odd
    (p : WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)) (k : ℕ) :
    hardyBlockIsometry p (2 * k + 1) = TauCeti.hardyBasis.repr p.snd k :=
  interleaveSubseq_odd _ k

@[simp] theorem hardyBlockIsometry_symm_apply_fst (x : ℓ²(ℕ, ℂ)) :
    (hardyBlockIsometry.symm x).fst = TauCeti.hardyBasis.repr.symm (evenSubseq x) := rfl

@[simp] theorem hardyBlockIsometry_symm_apply_snd (x : ℓ²(ℕ, ℂ)) :
    (hardyBlockIsometry.symm x).snd = TauCeti.hardyBasis.repr.symm (oddSubseq x) := rfl

end EvenOddIsometry

/-! ### $2 \times 2$ block Toeplitz operators $T(a)$ and $T(\tilde{a})$ -/

section BlockToeplitzOperators

/-- Upper off-diagonal Toeplitz symbol $\delta + s e^{i\phi}$ of $T(a)$. -/
noncomputable def upperOffDiagSymbol (ω θ : ℝ) : C(UnitAddCircle, ℂ) :=
  (Real.sin ω : ℂ) • 1 + (Real.sin θ : ℂ) • fourier (T := 1) 1

/-- Lower off-diagonal Toeplitz symbol $\delta + s e^{-i\phi}$ of $T(a)$. -/
noncomputable def lowerOffDiagSymbol (ω θ : ℝ) : C(UnitAddCircle, ℂ) :=
  (Real.sin ω : ℂ) • 1 + (Real.sin θ : ℂ) • fourier (T := 1) (-1)

private lemma star_upperOffDiagSymbol (ω θ : ℝ) :
    star (upperOffDiagSymbol ω θ) = lowerOffDiagSymbol ω θ := by
  ext t
  simp only [upperOffDiagSymbol, lowerOffDiagSymbol, ContinuousMap.star_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul,
    star_add, star_mul', RCLike.star_def, Complex.conj_ofReal, star_one, ← fourier_neg]

private lemma star_lowerOffDiagSymbol (ω θ : ℝ) :
    star (lowerOffDiagSymbol ω θ) = upperOffDiagSymbol ω θ := by
  rw [← star_upperOffDiagSymbol, star_star]

/-- The $2 \times 2$ block Toeplitz operator $T(a)$ on
`WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)` with symbol (, Eq. 6)
$$a(e^{i\phi}) = \begin{pmatrix} \gamma - c & \delta + s e^{i\phi} \\
\delta + s e^{-i\phi} & c - \gamma \end{pmatrix}.$$ -/
noncomputable def hardyBlockToeplitzA (ω θ : ℝ) :
    WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) →L[ℂ]
      WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) :=
  ContinuousLinearMap.blockOp
    ((Real.cos ω - Real.cos θ : ℂ) • 1)
    (TauCeti.continuousToeplitz (upperOffDiagSymbol ω θ))
    (TauCeti.continuousToeplitz (lowerOffDiagSymbol ω θ))
    ((Real.cos θ - Real.cos ω : ℂ) • 1)

/-- The reflected $2 \times 2$ block Toeplitz operator $T(\tilde{a})$ on
`WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)` with symbol (, Eq. 9)
$$\tilde{a}(e^{i\phi}) = a(e^{-i\phi}) = \begin{pmatrix} \gamma - c & \delta + s e^{-i\phi} \\
\delta + s e^{i\phi} & c - \gamma \end{pmatrix}.$$ -/
noncomputable def hardyBlockToeplitzTildeA (ω θ : ℝ) :
    WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) →L[ℂ]
      WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) :=
  ContinuousLinearMap.blockOp
    ((Real.cos ω - Real.cos θ : ℂ) • 1)
    (TauCeti.continuousToeplitz (lowerOffDiagSymbol ω θ))
    (TauCeti.continuousToeplitz (upperOffDiagSymbol ω θ))
    ((Real.cos θ - Real.cos ω : ℂ) • 1)

/-- The $2 \times 2$ block Toeplitz operator $T(a)$ transported to `ℓ²(ℕ, ℂ)`. -/
noncomputable def blockToeplitzA (ω θ : ℝ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  hardyBlockIsometry.conjStarAlgEquiv (hardyBlockToeplitzA ω θ)

/-- Definitional unfolding of `blockToeplitzA`. -/
theorem blockToeplitzA_def (ω θ : ℝ) :
    blockToeplitzA ω θ = hardyBlockIsometry.conjStarAlgEquiv (hardyBlockToeplitzA ω θ) := (rfl)

/-- The reflected $2 \times 2$ block Toeplitz operator $T(\tilde{a})$ transported to `ℓ²(ℕ, ℂ)`. -/
noncomputable def blockToeplitzTildeA (ω θ : ℝ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  hardyBlockIsometry.conjStarAlgEquiv (hardyBlockToeplitzTildeA ω θ)

/-- Definitional unfolding of `blockToeplitzTildeA`. -/
theorem blockToeplitzTildeA_def (ω θ : ℝ) :
    blockToeplitzTildeA ω θ =
      hardyBlockIsometry.conjStarAlgEquiv (hardyBlockToeplitzTildeA ω θ) := (rfl)

theorem isSelfAdjoint_hardyBlockToeplitzA (ω θ : ℝ) :
    IsSelfAdjoint (hardyBlockToeplitzA ω θ) := by
  rw [hardyBlockToeplitzA, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isSelfAdjoint_iff, star_smul, star_one, RCLike.star_def, map_sub,
      Complex.conj_ofReal, Complex.conj_ofReal]
  · rw [isSelfAdjoint_iff, star_smul, star_one, RCLike.star_def, map_sub,
      Complex.conj_ofReal, Complex.conj_ofReal]
  · rw [← star_eq_adjoint, TauCeti.star_continuousToeplitz, star_lowerOffDiagSymbol]

theorem isSelfAdjoint_hardyBlockToeplitzTildeA (ω θ : ℝ) :
    IsSelfAdjoint (hardyBlockToeplitzTildeA ω θ) := by
  rw [hardyBlockToeplitzTildeA, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isSelfAdjoint_iff, star_smul, star_one, RCLike.star_def, map_sub,
      Complex.conj_ofReal, Complex.conj_ofReal]
  · rw [isSelfAdjoint_iff, star_smul, star_one, RCLike.star_def, map_sub,
      Complex.conj_ofReal, Complex.conj_ofReal]
  · rw [← star_eq_adjoint, TauCeti.star_continuousToeplitz, star_upperOffDiagSymbol]

private lemma isSelfAdjoint_conjStarAlgEquiv' {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H ≃ₗᵢ[ℂ] K) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (e.conjStarAlgEquiv T) := by
  rw [isSelfAdjoint_iff'] at hT ⊢
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← e.symm.inner_map_map,
    e.symm_apply_apply, ← e.symm.inner_map_map, e.symm_apply_apply, ← adjoint_inner_left, hT]

theorem isSelfAdjoint_blockToeplitzA (ω θ : ℝ) : IsSelfAdjoint (blockToeplitzA ω θ) :=
  isSelfAdjoint_conjStarAlgEquiv' hardyBlockIsometry (isSelfAdjoint_hardyBlockToeplitzA ω θ)

theorem isSelfAdjoint_blockToeplitzTildeA (ω θ : ℝ) :
    IsSelfAdjoint (blockToeplitzTildeA ω θ) :=
  isSelfAdjoint_conjStarAlgEquiv' hardyBlockIsometry (isSelfAdjoint_hardyBlockToeplitzTildeA ω θ)

private lemma hardy_shift_repr_zero' (f : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) f) 0 = 0 := by
  rw [TauCeti.hardyBasis.repr_apply_apply, ← adjoint_inner_left]
  have hadj0 : adjoint (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) (TauCeti.hardyBasis 0) = 0 := by
    apply TauCeti.hardyBasis.repr.injective; apply lp.ext; ext k
    rw [map_zero TauCeti.hardyBasis.repr, lp.coeFn_zero, Pi.zero_apply,
      TauCeti.hardyBasis.repr_apply_apply, adjoint_inner_right,
      TauCeti.toeplitz_fourierLp_one_hardyBasis,
      orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal (k + 1) 0]; simp
  rw [hadj0, inner_zero_left]

private lemma hardy_shift_repr_succ' (f : TauCeti.HardySpace) (m : ℕ) :
    TauCeti.hardyBasis.repr (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) f) (m + 1) =
      TauCeti.hardyBasis.repr f m := by
  rw [TauCeti.hardyBasis.repr_apply_apply, ← adjoint_inner_left]
  have hadjm : adjoint (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) (TauCeti.hardyBasis (m + 1)) =
      TauCeti.hardyBasis m := by
    apply TauCeti.hardyBasis.repr.injective; apply lp.ext; ext k
    rw [TauCeti.hardyBasis.repr_apply_apply, TauCeti.hardyBasis.repr_apply_apply,
      adjoint_inner_right, TauCeti.toeplitz_fourierLp_one_hardyBasis,
      orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal (k + 1) (m + 1),
      orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal k m]; simp
  rw [hadjm, ← TauCeti.hardyBasis.repr_apply_apply]

private lemma hardy_backshift_repr' (f : TauCeti.HardySpace) (m : ℕ) :
    TauCeti.hardyBasis.repr (TauCeti.toeplitz (fourierLp (T := 1) ∞ (-1)) f) m =
      TauCeti.hardyBasis.repr f (m + 1) := by
  rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, TauCeti.toeplitz_fourierLp_neg 1,
    TauCeti.hardyBasis.repr_apply_apply, adjoint_inner_right,
    TauCeti.toeplitz_fourierLp_one_hardyBasis, ← TauCeti.hardyBasis.repr_apply_apply]

@[simp] theorem blockToeplitzA_apply_zero (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) :
    blockToeplitzA ω θ x 0 =
      (Real.cos ω - Real.cos θ : ℂ) * x 0 + (Real.sin ω : ℂ) * x 1 := by
  have h0 : blockToeplitzA ω θ x 0 = blockToeplitzA ω θ x (2 * 0) := rfl
  rw [h0, blockToeplitzA_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    hardyBlockIsometry_apply_even, hardyBlockToeplitzA, ContinuousLinearMap.blockOp_apply,
    WithLp.toLp_fst, hardyBlockIsometry_symm_apply_fst, hardyBlockIsometry_symm_apply_snd]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
    one_apply_eq_self, upperOffDiagSymbol, TauCeti.continuousToeplitz_one,
    TauCeti.continuousToeplitz_fourier, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hardy_shift_repr_zero',
    LinearIsometryEquiv.apply_symm_apply, evenSubseq_apply, oddSubseq_apply]
  ring

@[simp] theorem blockToeplitzA_apply_even_succ (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    blockToeplitzA ω θ x (2 * (k + 1)) =
      (Real.sin θ : ℂ) * x (2 * k + 1) +
        (Real.cos ω - Real.cos θ : ℂ) * x (2 * k + 2) +
        (Real.sin ω : ℂ) * x (2 * k + 3) := by
  rw [blockToeplitzA_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    hardyBlockIsometry_apply_even, hardyBlockToeplitzA, ContinuousLinearMap.blockOp_apply,
    WithLp.toLp_fst, hardyBlockIsometry_symm_apply_fst, hardyBlockIsometry_symm_apply_snd]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
    one_apply_eq_self, upperOffDiagSymbol, TauCeti.continuousToeplitz_one,
    TauCeti.continuousToeplitz_fourier, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hardy_shift_repr_succ',
    LinearIsometryEquiv.apply_symm_apply, evenSubseq_apply, oddSubseq_apply]
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega]
  ring

@[simp] theorem blockToeplitzA_apply_odd (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    blockToeplitzA ω θ x (2 * k + 1) =
      (Real.sin ω : ℂ) * x (2 * k) +
        (Real.cos θ - Real.cos ω : ℂ) * x (2 * k + 1) +
        (Real.sin θ : ℂ) * x (2 * k + 2) := by
  rw [blockToeplitzA_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    hardyBlockIsometry_apply_odd, hardyBlockToeplitzA, ContinuousLinearMap.blockOp_apply,
    WithLp.toLp_snd, hardyBlockIsometry_symm_apply_fst, hardyBlockIsometry_symm_apply_snd]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
    one_apply_eq_self, lowerOffDiagSymbol, TauCeti.continuousToeplitz_one,
    TauCeti.continuousToeplitz_fourier, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hardy_backshift_repr',
    LinearIsometryEquiv.apply_symm_apply, evenSubseq_apply, oddSubseq_apply]
  rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  ring

@[simp] theorem blockToeplitzTildeA_apply_even (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    blockToeplitzTildeA ω θ x (2 * k) =
      (Real.cos ω - Real.cos θ : ℂ) * x (2 * k) +
        (Real.sin ω : ℂ) * x (2 * k + 1) +
        (Real.sin θ : ℂ) * x (2 * k + 3) := by
  rw [blockToeplitzTildeA_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    hardyBlockIsometry_apply_even, hardyBlockToeplitzTildeA, ContinuousLinearMap.blockOp_apply,
    WithLp.toLp_fst, hardyBlockIsometry_symm_apply_fst, hardyBlockIsometry_symm_apply_snd]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
    one_apply_eq_self, lowerOffDiagSymbol, TauCeti.continuousToeplitz_one,
    TauCeti.continuousToeplitz_fourier, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hardy_backshift_repr',
    LinearIsometryEquiv.apply_symm_apply, evenSubseq_apply, oddSubseq_apply]
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
  ring

@[simp] theorem blockToeplitzTildeA_apply_one (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) :
    blockToeplitzTildeA ω θ x 1 =
      (Real.sin ω : ℂ) * x 0 + (Real.cos θ - Real.cos ω : ℂ) * x 1 := by
  have h1 : blockToeplitzTildeA ω θ x 1 = blockToeplitzTildeA ω θ x (2 * 0 + 1) := rfl
  rw [h1, blockToeplitzTildeA_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    hardyBlockIsometry_apply_odd, hardyBlockToeplitzTildeA, ContinuousLinearMap.blockOp_apply,
    WithLp.toLp_snd, hardyBlockIsometry_symm_apply_fst, hardyBlockIsometry_symm_apply_snd]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
    one_apply_eq_self, upperOffDiagSymbol, TauCeti.continuousToeplitz_one,
    TauCeti.continuousToeplitz_fourier, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hardy_shift_repr_zero',
    LinearIsometryEquiv.apply_symm_apply, evenSubseq_apply, oddSubseq_apply]
  ring

@[simp] theorem blockToeplitzTildeA_apply_odd_succ (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    blockToeplitzTildeA ω θ x (2 * (k + 1) + 1) =
      (Real.sin θ : ℂ) * x (2 * k) +
        (Real.sin ω : ℂ) * x (2 * k + 2) +
        (Real.cos θ - Real.cos ω : ℂ) * x (2 * k + 3) := by
  rw [blockToeplitzTildeA_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    hardyBlockIsometry_apply_odd, hardyBlockToeplitzTildeA, ContinuousLinearMap.blockOp_apply,
    WithLp.toLp_snd, hardyBlockIsometry_symm_apply_fst, hardyBlockIsometry_symm_apply_snd]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
    one_apply_eq_self, upperOffDiagSymbol, TauCeti.continuousToeplitz_one,
    TauCeti.continuousToeplitz_fourier, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hardy_shift_repr_succ',
    LinearIsometryEquiv.apply_symm_apply, evenSubseq_apply, oddSubseq_apply]
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega]
  ring

/-- When $\omega_0 = \theta_0$, the $2 \times 2$ block Toeplitz operator $T(a)$ reduces to the
scalar tridiagonal cosine Toeplitz operator $T(2\sin\theta_0 \cos\phi)$. -/
theorem blockToeplitzA_diag_eq_tridiagCosToeplitz (θ₀ : ℝ) :
    blockToeplitzA θ₀ θ₀ = tridiagCosToeplitz (Real.sin θ₀) := by
  ext x n
  rcases n with _ | m
  · simp
  · obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (m + 1)
    · rw [hk]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [blockToeplitzA_apply_even_succ]
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, tridiagCosToeplitz_apply_succ,
        show 2 * j + 1 + 2 = 2 * j + 3 by omega]
      ring
    · rw [hk]
      simp only [blockToeplitzA_apply_odd, tridiagCosToeplitz_apply_succ]
      rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega]
      ring

/-- **Constant two-angle rank-1 decomposition (Section 5, line 850)**: for constant angles
$\omega, \theta$, $A(\omega) + B(\theta) - T(a) = \mathrm{diag}(1 + \cos\theta, 0, 0, \dots)$. -/
theorem constTwoAngle_add_sub_blockToeplitzA (ω θ : ℝ) :
    oneShiftedA (fun _ ↦ ω) + constOneShiftedB θ - blockToeplitzA ω θ =
      ((1 + Real.cos θ : ℝ) : ℂ) • truncProjection 1 := by
  ext x n
  rw [sub_apply, add_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, truncProjection_apply]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · cases k with
    | zero =>
      have hA0 : oneShiftedA (fun _ ↦ ω) x 0 =
          (Real.cos ω : ℂ) * x 0 + (Real.sin ω : ℂ) * x 1 := by
        simpa using oneShiftedA_apply_even (fun _ ↦ ω) x 0
      simp only [mul_zero, Nat.zero_lt_one, ↓reduceIte, hA0,
        constOneShiftedB_apply_zero, blockToeplitzA_apply_zero, Complex.ofReal_add,
        Complex.ofReal_one]
      ring
    | succ m =>
      have hnot : ¬ (2 * m + 2 < 1) := by omega
      have hA : oneShiftedA (fun _ ↦ ω) x (2 * (m + 1)) =
          (Real.cos ω : ℂ) * x (2 * (m + 1)) + (Real.sin ω : ℂ) * x (2 * (m + 1) + 1) :=
        oneShiftedA_apply_even (fun _ ↦ ω) x (m + 1)
      rw [hA, blockToeplitzA_apply_even_succ, show 2 * (m + 1) = 2 * m + 2 by omega,
        constOneShiftedB_apply_even_succ]
      simp only [hnot, ↓reduceIte, mul_zero, show 2 * m + 2 + 1 = 2 * m + 3 by omega]
      ring
  · have hnot : ¬ (2 * k + 1 < 1) := by omega
    simp only [hnot, ↓reduceIte, mul_zero, oneShiftedA_apply_odd, constOneShiftedB_apply_odd,
      blockToeplitzA_apply_odd]
    ring

private lemma summable_tsum_le_of_even_odd {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (h : ∀ k : ℕ, f (2 * k) + f (2 * k + 1) ≤ g (2 * k) + g (2 * k + 1)) :
    ∑' n : ℕ, f n ≤ ∑' n : ℕ, g n := by
  have hf0 : Summable fun k : ℕ ↦ f (2 * k) := hf.comp_injective (fun _ _ h ↦ by omega)
  have hf1 : Summable fun k : ℕ ↦ f (2 * k + 1) := hf.comp_injective (fun _ _ h ↦ by omega)
  have hg0 : Summable fun k : ℕ ↦ g (2 * k) := hg.comp_injective (fun _ _ h ↦ by omega)
  have hg1 : Summable fun k : ℕ ↦ g (2 * k + 1) := hg.comp_injective (fun _ _ h ↦ by omega)
  rw [← tsum_even_add_odd hf0 hf1, ← tsum_even_add_odd hg0 hg1,
    ← hf0.tsum_add hf1, ← hg0.tsum_add hg1]
  exact (hf0.add hf1).tsum_le_tsum h (hg0.add hg1)

private lemma summable_tsum_le_of_shift_even_odd {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (h0 : f 0 ≤ g 0)
    (h : ∀ k : ℕ, f (2 * k + 1) + f (2 * (k + 1)) ≤ g (2 * k + 1) + g (2 * (k + 1))) :
    ∑' n : ℕ, f n ≤ ∑' n : ℕ, g n := by
  rw [← hf.sum_add_tsum_nat_add 1, ← hg.sum_add_tsum_nat_add 1,
    Finset.sum_range_one, Finset.sum_range_one]
  refine add_le_add h0 ?_
  have hf' : Summable fun n : ℕ ↦ f (n + 1) := hf.comp_injective (add_left_injective 1)
  have hg' : Summable fun n : ℕ ↦ g (n + 1) := hg.comp_injective (add_left_injective 1)
  refine summable_tsum_le_of_even_odd hf' hg' fun k ↦ ?_
  have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  simpa only [h1] using h k

private lemma norm_neg_mul_sub_mul_sq_le (a b : ℝ) (u v : ℂ) :
    ‖-(a : ℂ) * u - (b : ℂ) * v‖ ^ 2 ≤ 2 * (|a| ^ 2 * ‖u‖ ^ 2 + |b| ^ 2 * ‖v‖ ^ 2) := by
  have hle1 : ‖-(a : ℂ) * u - (b : ℂ) * v‖ ≤ |a| * ‖u‖ + |b| * ‖v‖ := by
    calc ‖-(a : ℂ) * u - (b : ℂ) * v‖
        ≤ ‖-(a : ℂ) * u‖ + ‖(b : ℂ) * v‖ := norm_sub_le _ _
      _ = |a| * ‖u‖ + |b| * ‖v‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
  have hle2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
  nlinarith [sq_nonneg (|a| * ‖u‖ - |b| * ‖v‖)]

private lemma norm_neg_mul_add_mul_sq_le (a b : ℝ) (u v : ℂ) :
    ‖-(a : ℂ) * u + (b : ℂ) * v‖ ^ 2 ≤ 2 * (|a| ^ 2 * ‖u‖ ^ 2 + |b| ^ 2 * ‖v‖ ^ 2) := by
  have hle1 : ‖-(a : ℂ) * u + (b : ℂ) * v‖ ≤ |a| * ‖u‖ + |b| * ‖v‖ := by
    calc ‖-(a : ℂ) * u + (b : ℂ) * v‖
        ≤ ‖-(a : ℂ) * u‖ + ‖(b : ℂ) * v‖ := norm_add_le _ _
      _ = |a| * ‖u‖ + |b| * ‖v‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
  have hle2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
  nlinarith [sq_nonneg (|a| * ‖u‖ - |b| * ‖v‖)]

/-- **Convergent-angle compact perturbation decomposition (Section 4, line 657)**: whenever
$\omega_j \to \omega_0$ and $\theta_j \to \theta_0$, the difference $A + B - T(a)$ is compact on
`ℓ²(ℕ, ℂ)`. -/
theorem isCompactOperator_oneShifted_add_sub_blockToeplitzA {ω θ : ℕ → ℝ} {ω₀ θ₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀)) :
    IsCompactOperator (oneShiftedA ω + oneShiftedB θ - blockToeplitzA ω₀ θ₀) := by
  let DA : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := oneShiftedA ω - oneShiftedA (fun _ ↦ ω₀)
  let DB : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := oneShiftedB θ - constOneShiftedB θ₀
  have hdecomp : oneShiftedA ω + oneShiftedB θ - blockToeplitzA ω₀ θ₀ =
      DA + DB + ((1 + Real.cos θ₀ : ℝ) : ℂ) • truncProjection 1 := by
    rw [← constTwoAngle_add_sub_blockToeplitzA ω₀ θ₀]
    dsimp [DA, DB]; abel
  rw [hdecomp]
  refine IsCompactOperator.add (IsCompactOperator.add ?_ ?_)
    ((isCompactOperator_truncProjection 1).smul _)
  · have hlimA : Tendsto (fun N : ℕ ↦ DA ∘L truncProjection (2 * N)) atTop (𝓝 DA) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hcosω : Tendsto (fun k : ℕ ↦ |Real.cos (ω k) - Real.cos ω₀|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ Real.cos (ω k) - Real.cos ω₀) atTop (𝓝 0) := by
          simpa using (Real.continuous_cos.tendsto ω₀ |>.comp hω).sub_const (Real.cos ω₀)
        simpa [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp h1
      have hsinω : Tendsto (fun k : ℕ ↦ |Real.sin (ω k) - Real.sin ω₀|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ Real.sin (ω k) - Real.sin ω₀) atTop (𝓝 0) := by
          simpa using (Real.continuous_sin.tendsto ω₀ |>.comp hω).sub_const (Real.sin ω₀)
        simpa [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp h1
      rw [Metric.tendsto_atTop] at hcosω hsinω ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hcosω (ε / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hsinω (ε / 4) (by positivity)
      refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hbound : ‖DA ∘L truncProjection (2 * N) - DA‖ ≤ ε / 2 := by
        refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
        have hsq : ‖(DA ∘L truncProjection (2 * N) - DA) x‖ ^ 2 ≤ (ε / 2 * ‖x‖) ^ 2 := by
          rw [mul_pow, lp_norm_sq_eq_tsum'', lp_norm_sq_eq_tsum'', ← tsum_mul_left]
          have hf_sum : Summable fun n ↦ ‖(DA ∘L truncProjection (2 * N) - DA) x n‖ ^ 2 :=
            memℓp_two_iff_summable_norm_sq''.mp
              (lp.memℓp ((DA ∘L truncProjection (2 * N) - DA) x))
          have hg_sum : Summable fun n ↦ (ε / 2) ^ 2 * ‖x n‖ ^ 2 :=
            (memℓp_two_iff_summable_norm_sq''.mp (lp.memℓp x)).mul_left ((ε / 2) ^ 2)
          refine summable_tsum_le_of_even_odd hf_sum hg_sum fun k ↦ ?_
          by_cases hk : k < N
          · have h2k : 2 * k < 2 * N := by omega
            have h2k1 : 2 * k + 1 < 2 * N := by omega
            have h0 : (DA ∘L truncProjection (2 * N) - DA) x (2 * k) = 0 := by
              simp [DA, sub_apply, comp_apply, oneShiftedA_apply_even, truncProjection_apply,
                h2k, h2k1]
            have h1 : (DA ∘L truncProjection (2 * N) - DA) x (2 * k + 1) = 0 := by
              simp [DA, sub_apply, comp_apply, oneShiftedA_apply_odd, truncProjection_apply,
                h2k, h2k1]
            rw [h0, h1]; norm_num; positivity
          · have h2k : ¬ (2 * k < 2 * N) := by omega
            have h2k1 : ¬ (2 * k + 1 < 2 * N) := by omega
            have hc_lt : |Real.cos (ω k) - Real.cos ω₀| < ε / 4 := by
              have h1 := hN₁ k (le_trans (le_max_left _ _) (le_trans hN (not_lt.mp hk)))
              rwa [Real.dist_eq, sub_zero, abs_abs] at h1
            have hs_lt : |Real.sin (ω k) - Real.sin ω₀| < ε / 4 := by
              have h1 := hN₂ k (le_trans (le_max_right _ _) (le_trans hN (not_lt.mp hk)))
              rwa [Real.dist_eq, sub_zero, abs_abs] at h1
            have h0 : (DA ∘L truncProjection (2 * N) - DA) x (2 * k) =
                -((Real.cos (ω k) - Real.cos ω₀ : ℝ) : ℂ) * x (2 * k) -
                  ((Real.sin (ω k) - Real.sin ω₀ : ℝ) : ℂ) * x (2 * k + 1) := by
              simp only [sub_apply, comp_apply, lp.coeFn_sub, Pi.sub_apply, DA,
                oneShiftedA_apply_even, truncProjection_apply, h2k, h2k1, ↓reduceIte,
                Complex.ofReal_sub]
              ring
            have h1 : (DA ∘L truncProjection (2 * N) - DA) x (2 * k + 1) =
                -((Real.sin (ω k) - Real.sin ω₀ : ℝ) : ℂ) * x (2 * k) +
                  ((Real.cos (ω k) - Real.cos ω₀ : ℝ) : ℂ) * x (2 * k + 1) := by
              simp only [sub_apply, comp_apply, lp.coeFn_sub, Pi.sub_apply, DA,
                oneShiftedA_apply_odd, truncProjection_apply, h2k, h2k1, ↓reduceIte,
                Complex.ofReal_sub]
              ring
            rw [h0, h1]
            have htri0 := norm_neg_mul_sub_mul_sq_le
              (Real.cos (ω k) - Real.cos ω₀) (Real.sin (ω k) - Real.sin ω₀)
              (x (2 * k)) (x (2 * k + 1))
            have htri1 := norm_neg_mul_add_mul_sq_le
              (Real.sin (ω k) - Real.sin ω₀) (Real.cos (ω k) - Real.cos ω₀)
              (x (2 * k)) (x (2 * k + 1))
            have h2cs : 2 * (|Real.cos (ω k) - Real.cos ω₀| ^ 2 +
                |Real.sin (ω k) - Real.sin ω₀| ^ 2) ≤ (ε / 2) ^ 2 := by
              nlinarith [abs_nonneg (Real.cos (ω k) - Real.cos ω₀),
                abs_nonneg (Real.sin (ω k) - Real.sin ω₀)]
            nlinarith [sq_nonneg ‖x (2 * k)‖, sq_nonneg ‖x (2 * k + 1)‖]
        by_contra! hlt
        have hlt2 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
        linarith
      linarith
    exact isCompactOperator_of_tendsto hlimA
      (Filter.Eventually.of_forall fun N ↦
        ((isCompactOperator_truncProjection (2 * N)).clm_comp DA :
          IsCompactOperator (DA ∘L truncProjection (2 * N))))
  · have hlimB : Tendsto (fun N : ℕ ↦ DB ∘L truncProjection (2 * N + 1)) atTop (𝓝 DB) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hcosθ : Tendsto (fun k : ℕ ↦ |Real.cos (θ k) - Real.cos θ₀|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ Real.cos (θ k) - Real.cos θ₀) atTop (𝓝 0) := by
          simpa using (Real.continuous_cos.tendsto θ₀ |>.comp hθ).sub_const (Real.cos θ₀)
        simpa [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp h1
      have hsinθ : Tendsto (fun k : ℕ ↦ |Real.sin (θ k) - Real.sin θ₀|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ Real.sin (θ k) - Real.sin θ₀) atTop (𝓝 0) := by
          simpa using (Real.continuous_sin.tendsto θ₀ |>.comp hθ).sub_const (Real.sin θ₀)
        simpa [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp h1
      rw [Metric.tendsto_atTop] at hcosθ hsinθ ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hcosθ (ε / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hsinθ (ε / 4) (by positivity)
      refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hbound : ‖DB ∘L truncProjection (2 * N + 1) - DB‖ ≤ ε / 2 := by
        refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
        have hsq : ‖(DB ∘L truncProjection (2 * N + 1) - DB) x‖ ^ 2 ≤ (ε / 2 * ‖x‖) ^ 2 := by
          rw [mul_pow, lp_norm_sq_eq_tsum'', lp_norm_sq_eq_tsum'', ← tsum_mul_left]
          have hf_sum : Summable fun n ↦ ‖(DB ∘L truncProjection (2 * N + 1) - DB) x n‖ ^ 2 :=
            memℓp_two_iff_summable_norm_sq''.mp
              (lp.memℓp ((DB ∘L truncProjection (2 * N + 1) - DB) x))
          have hg_sum : Summable fun n ↦ (ε / 2) ^ 2 * ‖x n‖ ^ 2 :=
            (memℓp_two_iff_summable_norm_sq''.mp (lp.memℓp x)).mul_left ((ε / 2) ^ 2)
          have hf0 : ‖(DB ∘L truncProjection (2 * N + 1) - DB) x 0‖ ^ 2 ≤
              (ε / 2) ^ 2 * ‖x 0‖ ^ 2 := by
            have h0lt : 0 < 2 * N + 1 := by omega
            have hz : (DB ∘L truncProjection (2 * N + 1) - DB) x 0 = 0 := by
              simp [DB, sub_apply, comp_apply, oneShiftedB_apply_zero,
                constOneShiftedB_apply_zero, truncProjection_apply, h0lt]
            rw [hz, norm_zero]; norm_num; positivity
          refine summable_tsum_le_of_shift_even_odd hf_sum hg_sum hf0 fun k ↦ ?_
          by_cases hk : k < N
          · have h2k1 : 2 * k + 1 < 2 * N + 1 := by omega
            have h2k2 : 2 * k + 2 < 2 * N + 1 := by omega
            have h1 : (DB ∘L truncProjection (2 * N + 1) - DB) x (2 * k + 1) = 0 := by
              simp [DB, sub_apply, comp_apply, oneShiftedB_apply_odd,
                constOneShiftedB_apply_odd, truncProjection_apply, h2k1, h2k2]
            have h2 : (DB ∘L truncProjection (2 * N + 1) - DB) x (2 * (k + 1)) = 0 := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega]
              simp [DB, sub_apply, comp_apply, oneShiftedB_apply_even_succ,
                constOneShiftedB_apply_even_succ, truncProjection_apply, h2k1, h2k2]
            rw [h1, h2]; norm_num; positivity
          · have h2k1 : ¬ (2 * k + 1 < 2 * N + 1) := by omega
            have h2k2 : ¬ (2 * k + 2 < 2 * N + 1) := by omega
            have hc_lt : |Real.cos (θ k) - Real.cos θ₀| < ε / 4 := by
              have h1 := hN₁ k (le_trans (le_max_left _ _) (le_trans hN (not_lt.mp hk)))
              rwa [Real.dist_eq, sub_zero, abs_abs] at h1
            have hs_lt : |Real.sin (θ k) - Real.sin θ₀| < ε / 4 := by
              have h1 := hN₂ k (le_trans (le_max_right _ _) (le_trans hN (not_lt.mp hk)))
              rwa [Real.dist_eq, sub_zero, abs_abs] at h1
            have h1 : (DB ∘L truncProjection (2 * N + 1) - DB) x (2 * k + 1) =
                -((Real.cos (θ k) - Real.cos θ₀ : ℝ) : ℂ) * x (2 * k + 1) -
                  ((Real.sin (θ k) - Real.sin θ₀ : ℝ) : ℂ) * x (2 * k + 2) := by
              simp only [sub_apply, comp_apply, lp.coeFn_sub, Pi.sub_apply, DB,
                oneShiftedB_apply_odd, constOneShiftedB_apply_odd, truncProjection_apply,
                h2k1, h2k2, ↓reduceIte, Complex.ofReal_sub]
              ring
            have h2 : (DB ∘L truncProjection (2 * N + 1) - DB) x (2 * (k + 1)) =
                -((Real.sin (θ k) - Real.sin θ₀ : ℝ) : ℂ) * x (2 * k + 1) +
                  ((Real.cos (θ k) - Real.cos θ₀ : ℝ) : ℂ) * x (2 * k + 2) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega]
              simp only [sub_apply, comp_apply, lp.coeFn_sub, Pi.sub_apply, DB,
                oneShiftedB_apply_even_succ, constOneShiftedB_apply_even_succ,
                truncProjection_apply, h2k1, h2k2, ↓reduceIte, Complex.ofReal_sub]
              ring
            rw [h1, h2, show 2 * (k + 1) = 2 * k + 2 by omega]
            have htri1 := norm_neg_mul_sub_mul_sq_le
              (Real.cos (θ k) - Real.cos θ₀) (Real.sin (θ k) - Real.sin θ₀)
              (x (2 * k + 1)) (x (2 * k + 2))
            have htri2 := norm_neg_mul_add_mul_sq_le
              (Real.sin (θ k) - Real.sin θ₀) (Real.cos (θ k) - Real.cos θ₀)
              (x (2 * k + 1)) (x (2 * k + 2))
            have h2cs : 2 * (|Real.cos (θ k) - Real.cos θ₀| ^ 2 +
                |Real.sin (θ k) - Real.sin θ₀| ^ 2) ≤ (ε / 2) ^ 2 := by
              nlinarith [abs_nonneg (Real.cos (θ k) - Real.cos θ₀),
                abs_nonneg (Real.sin (θ k) - Real.sin θ₀)]
            nlinarith [sq_nonneg ‖x (2 * k + 1)‖, sq_nonneg ‖x (2 * k + 2)‖]
        by_contra! hlt
        have hlt2 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
        linarith
      linarith
    exact isCompactOperator_of_tendsto hlimB
      (Filter.Eventually.of_forall fun N ↦
        ((isCompactOperator_truncProjection (2 * N + 1)).clm_comp DB :
          IsCompactOperator (DB ∘L truncProjection (2 * N + 1))))

end BlockToeplitzOperators

end Papers.arxiv_2601_09392

end
