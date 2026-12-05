module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiril Bangachev, Guy Bresler, Jonathan
   Kogan, Yury Polyanskiy, "Is Dimensionality a Barrier for Retrieval Models?", arXiv:2605.23556
   (v1), https://arxiv.org/abs/2605.23556v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.DualCertificate
public import PaperLib.Statistics.HighDimensional.GaussianVectorRIP
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Papers.arxiv_2605_23556.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Large-Margin Sparse-Coding Embeddings via RIP and Dual Certificates

Formalization of `LargeMarginFromSparseCoding.tex` from Bangachev, Bresler, Kogan, and Polyanskiy
("Is Dimensionality a Barrier for Retrieval Models?", `arXiv:2605.23556v1`), proved under standard
Lean axioms:

1. `isRestrictedIsometry_mono_paper`: monotonicity of the restricted isometry property in sparsity
   order and distortion constant.
2. `exists_dualCertificate_rip` and `exists_dualCertificate_rip_of_norm_le_one`
   (`thm:candestaocertificates`): Candès–Tao dual certificates in `EuclideanSpace ℝ (Fin d)` with
   explicit `‖c‖₂` scaling, plus `not_dualCertificate_unscaled_norm_bound_counterexample` showing
   that dropping `‖c‖₂` makes the `‖U‖` bound false.
3. `exists_gaussian_rip_high_prob` (`prop:candestaogaussianrip`): high-probability `(3k, 1/6)`-RIP
   for `gaussianRIPMatrix` when `d ≥ C * k * log (n / k)`.
4. `exists_kSubset_margin_sqrt_from_rip` and `exists_kSubset_margin_sqrt_from_rip_succ`
   (`cor:sqrtkfromRIP`): margin `Ω(1 / √k)` embeddings of `kSubsetIncidenceMatrix n k` in
   dimension `O(k * log (n / k))`, together with
   `exists_normalized_inner_le_inv_sqrt_of_dualCertificate` (`rmk:candestaoinsufficient`).
-/

public section

namespace Papers.arxiv_2605_23556

open scoped BigOperators InnerProductSpace Matrix

/-! ## 1. RIP Monotonicity -/

section RIPMonotonicity

/-- **RIP monotonicity (`LargeMarginFromSparseCoding.tex`)**: if `M` satisfies `(k, δk)`-RIP,
then `M` satisfies `(m, δm)`-RIP whenever `m ≤ k` and `δk ≤ δm`. -/
theorem isRestrictedIsometry_mono_paper {d n m k : ℕ} {M : Matrix (Fin d) (Fin n) ℝ}
    {δm δk : ℝ} (hm : m ≤ k) (hδ : δk ≤ δm) (hM : M.IsRestrictedIsometry k δk) :
    M.IsRestrictedIsometry m δm :=
  hM.mono hm hδ

end RIPMonotonicity

/-! ## 2. Dual Certificates (`thm:candestaocertificates`) and Norm-Scaling Counterexample -/

section DualCertificates

private lemma toLp_inner_col {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (u : Fin d → ℝ) (i : Fin n) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 (fun r ↦ V r i)⟫_ℝ = (Vᵀ *ᵥ u) i := by
  rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [RCLike.inner_apply, Matrix.transpose_apply]

/-- **Theorem `thm:candestaocertificates` (`LargeMarginFromSparseCoding.tex`)**: if `V` satisfies
`(3 * k, δ)`-RIP with `δ ≤ 1 / 3`, `T` is a nonempty support of size at most `k`, and `c` is
supported on `T`, there exists `U : EuclideanSpace ℝ (Fin d)` matching `c` on `T`, bounded off
`T` by `(δ / ((1 - 2 * δ) * √|T|)) * ‖c‖₂`, and with `‖U‖ ≤ (√(1 - δ) / (1 - 2 * δ)) * ‖c‖₂`.
-/
theorem exists_dualCertificate_rip {d n k : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {δ : ℝ} (hV : V.IsRestrictedIsometry (3 * k) δ) (hδ : δ ≤ 1 / 3)
    {T : Finset (Fin n)} (hT : T.card ≤ k) (hTne : T.Nonempty) {c : Fin n → ℝ}
    (hc : ∀ i ∉ T, c i = 0) :
    ∃ U : EuclideanSpace ℝ (Fin d),
      (∀ i ∈ T, ⟪U, WithLp.toLp 2 (fun r ↦ V r i)⟫_ℝ = c i) ∧
      (∀ i ∉ T,
        |⟪U, WithLp.toLp 2 (fun r ↦ V r i)⟫_ℝ| ≤
          (δ / ((1 - 2 * δ) * Real.sqrt (T.card : ℝ))) * Matrix.vecL2Norm c) ∧
      ‖U‖ ≤ (Real.sqrt (1 - δ) / (1 - 2 * δ)) * Matrix.vecL2Norm c := by
  have hkT : 1 ≤ T.card := Finset.card_pos.mpr hTne
  have hVT : V.IsRestrictedIsometry (3 * T.card) δ := hV.mono (by omega) le_rfl
  have hδ_half : δ < 1 / 2 := by linarith
  obtain ⟨u, h1, h2, h3⟩ := hVT.exists_dualCertificate hkT hδ_half le_rfl hc
  refine ⟨WithLp.toLp 2 u, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · rw [toLp_inner_col]; exact h1 i hi
  · rw [toLp_inner_col]; exact h2 i hi
  · rw [← Matrix.vecL2Norm_eq_norm_toLp u]; exact h3

/-- Specialization of `exists_dualCertificate_rip` when `Matrix.vecL2Norm c ≤ 1`,
giving `‖U‖ ≤ 3`. -/
theorem exists_dualCertificate_rip_of_norm_le_one {d n k : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} {δ : ℝ} (hV : V.IsRestrictedIsometry (3 * k) δ)
    (hδ : δ ≤ 1 / 3) {T : Finset (Fin n)} (hT : T.card ≤ k) (hTne : T.Nonempty)
    {c : Fin n → ℝ} (hc : ∀ i ∉ T, c i = 0) (hc_norm : Matrix.vecL2Norm c ≤ 1) :
    ∃ U : EuclideanSpace ℝ (Fin d),
      (∀ i ∈ T, ⟪U, WithLp.toLp 2 (fun r ↦ V r i)⟫_ℝ = c i) ∧
      (∀ i ∉ T,
        |⟪U, WithLp.toLp 2 (fun r ↦ V r i)⟫_ℝ| ≤
          (δ / ((1 - 2 * δ) * Real.sqrt (T.card : ℝ))) * Matrix.vecL2Norm c) ∧
      ‖U‖ ≤ 3 := by
  obtain ⟨U, h1, h2, h3⟩ := exists_dualCertificate_rip hV hδ hT hTne hc
  have hsqrt_le : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hV.delta_nonneg])
  have hfac_le : Real.sqrt (1 - δ) / (1 - 2 * δ) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨U, h1, h2, h3.trans ?_⟩
  calc (Real.sqrt (1 - δ) / (1 - 2 * δ)) * Matrix.vecL2Norm c
    _ ≤ 3 * Matrix.vecL2Norm c :=
        mul_le_mul_of_nonneg_right hfac_le (Matrix.vecL2Norm_nonneg c)
    _ ≤ 3 * 1 := by linarith
    _ = 3 := mul_one 3

/-- **Errata counterexample (`thm:candestaocertificates`)**: without scaling by `‖c‖₂`, no bound
`‖U‖ ≤ C` depending only on `δ` can hold, even when `V = 1 : Matrix (Fin 3) (Fin 3) ℝ` and
`T = {0}`. -/
theorem not_dualCertificate_unscaled_norm_bound_counterexample (C : ℝ) :
    ∃ (V : Matrix (Fin 3) (Fin 3) ℝ) (T : Finset (Fin 3)) (c : Fin 3 → ℝ),
      V.IsRestrictedIsometry 3 (1 / 6) ∧
      T.card ≤ 1 ∧
      T.Nonempty ∧
      (∀ i ∉ T, c i = 0) ∧
      ∀ U : EuclideanSpace ℝ (Fin 3),
        (∀ i ∈ T, ⟪U, WithLp.toLp 2 (fun r ↦ V r i)⟫_ℝ = c i) → C < ‖U‖ := by
  let V : Matrix (Fin 3) (Fin 3) ℝ := 1
  let T : Finset (Fin 3) := {0}
  let c : Fin 3 → ℝ := ![|C| + 1, 0, 0]
  refine ⟨V, T, c, Matrix.isOrthonormalCols_one.isRestrictedIsometry 3 (by norm_num),
    by simp [T], Finset.singleton_nonempty 0, fun i hi ↦ ?_, fun U hU ↦ ?_⟩
  · fin_cases i
    · exact absurd (Finset.mem_singleton_self 0) hi
    · rfl
    · rfl
  · have h0 := hU 0 (Finset.mem_singleton_self 0)
    have hcol : WithLp.toLp 2 (fun r : Fin 3 ↦ V r 0) = EuclideanSpace.single (0 : Fin 3) 1 := by
      ext r; fin_cases r <;> simp [V]
    rw [hcol] at h0
    have hcs : |C| + 1 ≤ ‖U‖ := by
      have hc0 : c 0 = |C| + 1 := rfl
      calc |C| + 1 = ⟪U, EuclideanSpace.single (0 : Fin 3) 1⟫_ℝ := by rw [h0, hc0]
        _ ≤ ‖U‖ * ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ := real_inner_le_norm _ _
        _ = ‖U‖ := by rw [EuclideanSpace.orthonormal_single.1 0, mul_one]
    linarith [le_abs_self C]

end DualCertificates

/-! ## 3. Gaussian Matrix RIP (`prop:candestaogaussianrip`) -/

section GaussianRIP

open PaperLib

/-- **Proposition `prop:candestaogaussianrip` (`LargeMarginFromSparseCoding.tex`)**: for
sufficiently large constants `C, c > 0`, whenever `1 ≤ k`, `3 * k ≤ n`, and
`C * k * log (n / k) ≤ d`, a scaled `d × n` i.i.d. Gaussian matrix satisfies `(3 * k, 1 / 6)`-RIP
with probability at least `1 - 2 * exp (-c * k * log (n / k))`. -/
theorem exists_gaussian_rip_high_prob :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {k n d : ℕ}, 1 ≤ k → 3 * k ≤ n →
        C * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤ (d : ℝ) →
        1 - 2 * Real.exp (-c * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) ≤
          (ProbabilityTheory.jlGaussianMatrixMeasure d n).real
        {G | (ProbabilityTheory.gaussianRIPMatrix G).IsRestrictedIsometry (3 * k) (1 / 6)} := by
  obtain ⟨C₀, hC₀, c₀, hc₀, h⟩ :=
    PaperLib.ProbabilityTheory.measureReal_isRestrictedIsometry_gaussianRIPMatrix_ge
  refine ⟨108 * C₀, 3 * C₀ * c₀, by positivity, by positivity, fun {k n d} hk hkn hd ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h3k_pos : (0 : ℝ) < ((3 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * k)
  have hdiv_pos : 0 < Real.exp 1 * (n : ℝ) / ((3 * k : ℕ) : ℝ) :=
    div_pos (mul_pos (Real.exp_pos 1) hn_pos) h3k_pos
  have hle_div : Real.exp 1 * (n : ℝ) / ((3 * k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    push_cast
    have hexp_lt : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    calc Real.exp 1 * (n : ℝ) / (3 * (k : ℝ))
        ≤ 3 * (n : ℝ) / (3 * (k : ℝ)) := by gcongr
      _ = (n : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne']
  have hlog_le : Real.log (Real.exp 1 * (n : ℝ) / ((3 * k : ℕ) : ℝ)) ≤
      Real.log ((n : ℝ) / (k : ℝ)) := Real.log_le_log hdiv_pos hle_div
  have hlog_nk_nonneg : 0 ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hk_pos]
    exact_mod_cast (by omega : k ≤ n)
  have hd_rip :
      C₀ * (1 / 6 : ℝ)⁻¹ ^ 2 * ((3 * k : ℕ) : ℝ) *
        Real.log (Real.exp 1 * (n : ℝ) / ((3 * k : ℕ) : ℝ)) ≤ (d : ℝ) := by
    have hcoeff : C₀ * (1 / 6 : ℝ)⁻¹ ^ 2 * ((3 * k : ℕ) : ℝ) = 108 * C₀ * (k : ℝ) := by
      push_cast; ring
    rw [hcoeff]
    calc 108 * C₀ * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / ((3 * k : ℕ) : ℝ))
        ≤ 108 * C₀ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ (d : ℝ) := hd
  have hrip := h (d := d) (n := n) (s := 3 * k) (δ := 1 / 6)
    (by omega) hkn (by norm_num) (by norm_num) hd_rip
  have hexp_le : Real.exp (-c₀ * (1 / 6 : ℝ) ^ 2 * (d : ℝ)) ≤
      Real.exp (-(3 * C₀ * c₀) * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hd' : 108 * C₀ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤ (d : ℝ) := hd
    have h1 : 3 * C₀ * c₀ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤
        c₀ * (1 / 6 : ℝ) ^ 2 * (d : ℝ) := by
      calc 3 * C₀ * c₀ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))
          = c₀ * (1 / 6 : ℝ) ^ 2 * (108 * C₀ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by
            ring
        _ ≤ c₀ * (1 / 6 : ℝ) ^ 2 * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hd' (by positivity)
    linarith
  linarith

end GaussianRIP

/-! ## 4. Large Margin `Ω(1 / √k)` from RIP (`cor:sqrtkfromRIP`) -/

section MarginFromRIP

private noncomputable def appendCoordRIP {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc u.ofLp t)

private lemma inner_appendCoordRIP {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    ⟪appendCoordRIP u s, appendCoordRIP v t⟫_ℝ = ⟪u, v⟫_ℝ + s * t := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc (n := d)]
  simp only [appendCoordRIP, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm t s]

private lemma norm_sq_appendCoordRIP {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ‖appendCoordRIP u s‖ ^ 2 = ‖u‖ ^ 2 + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_appendCoordRIP, real_inner_self_eq_norm_sq]
  ring

private lemma hasMarginEmbedding_kSubset_of_rip {d' n k : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin d') (Fin n) ℝ} (hM : M.IsRestrictedIsometry (3 * k) (1 / 6)) :
    HasMarginEmbedding (d' + 1) (kSubsetIncidenceMatrix n k) ((3 / 32 : ℝ) / Real.sqrt k) 0 := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1_le_sqrtk : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
  let Vtilde : Fin n → EuclideanSpace ℝ (Fin d') :=
    fun i ↦ WithLp.toLp 2 (fun r ↦ M r i)
  have hVtilde_norm_sq : ∀ i : Fin n, ‖Vtilde i‖ ^ 2 ≤ 7 / 6 := by
    intro i
    let e : Fin n → ℝ := fun j ↦ if j = i then 1 else 0
    have he_sparse : Matrix.IsSparseVec (3 * k) e :=
      ⟨{i}, by simp only [Finset.card_singleton]; omega, fun j hj ↦ by
        simp only [Finset.mem_singleton] at hj
        simp [e, hj]⟩
    have he_sq : PaperLib.Matrix.vecL2NormSq e = 1 := by
      simp [PaperLib.Matrix.vecL2NormSq_def, e]
    have hMe_sq : PaperLib.Matrix.vecL2NormSq (M *ᵥ e) = ‖Vtilde i‖ ^ 2 := by
      rw [PaperLib.Matrix.vecL2NormSq_def, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : (M *ᵥ e) r = M r i := by
        simp [Matrix.mulVec, dotProduct, e]
      rw [hr]
    have hup := hM.upper_bound he_sparse
    rw [he_sq, hMe_sq] at hup
    linarith
  let α : ℝ := Real.sqrt (5 / (8 * Real.sqrt (k : ℝ)))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = 5 / (8 * Real.sqrt (k : ℝ)) := Real.sq_sqrt (by positivity)
  have hα_sq_le : α ^ 2 ≤ 5 / 8 := by
    rw [hα_sq]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  let Vbar : Fin n → EuclideanSpace ℝ (Fin (d' + 1)) :=
    fun i ↦ appendCoordRIP (Vtilde i) α
  have hVbar_pos : ∀ i : Fin n, 0 < ‖Vbar i‖ := by
    intro i
    have hsq : α ^ 2 ≤ ‖Vbar i‖ ^ 2 := by
      rw [norm_sq_appendCoordRIP]; linarith [sq_nonneg ‖Vtilde i‖]
    have hge : α ≤ ‖Vbar i‖ := by nlinarith [norm_nonneg (Vbar i)]
    exact lt_of_lt_of_le hα_pos hge
  have hVbar_le2 : ∀ i : Fin n, ‖Vbar i‖ ≤ 2 := by
    intro i
    have hsq : ‖Vbar i‖ ^ 2 ≤ 4 := by
      rw [norm_sq_appendCoordRIP]; linarith [hVtilde_norm_sq i, hα_sq_le]
    nlinarith [norm_nonneg (Vbar i)]
  let V : Fin n → EuclideanSpace ℝ (Fin (d' + 1)) := fun i ↦ ‖Vbar i‖⁻¹ • Vbar i
  have hV_norm : ∀ i : Fin n, ‖V i‖ = 1 := by
    intro i
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (hVbar_pos i).ne']
  let A := kSubsetIncidenceMatrix n k
  let N := Nat.choose n k
  have hdual_row : ∀ j : Fin N, ∃ Ubar_j : EuclideanSpace ℝ (Fin (d' + 1)),
      0 < ‖Ubar_j‖ ∧ ‖Ubar_j‖ ≤ 2 ∧
      (∀ i : Fin n, A j i = 1 → (3 / 8 : ℝ) / Real.sqrt k ≤ ⟪Ubar_j, Vbar i⟫_ℝ) ∧
      (∀ i : Fin n, A j i = 0 → ⟪Ubar_j, Vbar i⟫_ℝ ≤ -((3 / 8 : ℝ) / Real.sqrt k)) := by
    intro j
    let T : Finset (Fin n) := rowSupport A j
    have hT_card : T.card = k := by
      simp only [T, A, rowSupport_kSubsetIncidenceMatrix]
      exact (kSubsetEquiv n k j).2
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    let c : Fin n → ℝ := fun i ↦ if i ∈ T then 1 / Real.sqrt (k : ℝ) else 0
    have hc_supp : ∀ i ∉ T, c i = 0 := fun i hi ↦ by simp [c, hi]
    have hc_norm : Matrix.vecL2Norm c = 1 := by
      have hsq : PaperLib.Matrix.vecL2NormSq c = 1 := by
        rw [PaperLib.Matrix.vecL2NormSq_def]
        calc ∑ i : Fin n, (c i) ^ 2
          _ = ∑ i ∈ T, (1 / Real.sqrt (k : ℝ)) ^ 2 := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· ∈ T)]
              have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ T), (c i) ^ 2 = 0 :=
                Finset.sum_eq_zero fun i hi ↦ by
                  have hni : i ∉ T := (Finset.mem_filter.mp hi).2
                  simp [c, hni]
              rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
              exact Finset.sum_congr rfl fun i hi ↦ by simp [c, hi]
          _ = (T.card : ℝ) * (1 / Real.sqrt (k : ℝ)) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (k : ℝ) * (1 / (k : ℝ)) := by
              rw [hT_card, one_div_pow, Real.sq_sqrt hk_pos.le, one_div]
          _ = 1 := mul_one_div_cancel hk_pos.ne'
      rw [Matrix.vecL2Norm_def, hsq, Real.sqrt_one]
    obtain ⟨Utilde_j, hUt_on, hUt_off, hUt_norm⟩ :=
      exists_dualCertificate_rip hM (by norm_num : (1 / 6 : ℝ) ≤ 1 / 3)
        hT_card.le hT_ne hc_supp
    have hUt_sq : ‖Utilde_j‖ ^ 2 ≤ 15 / 8 := by
      have hfac :
          (Real.sqrt (1 - (1 / 6 : ℝ)) / (1 - 2 * (1 / 6 : ℝ))) * Matrix.vecL2Norm c =
            (3 / 2 : ℝ) * Real.sqrt (5 / 6) := by
        rw [hc_norm, mul_one]; norm_num; ring
      rw [hfac] at hUt_norm
      have hsq : ((3 / 2 : ℝ) * Real.sqrt (5 / 6)) ^ 2 = 15 / 8 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc ‖Utilde_j‖ ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt (5 / 6)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hUt_norm 2
        _ = 15 / 8 := hsq
    let Ubar_j : EuclideanSpace ℝ (Fin (d' + 1)) := appendCoordRIP Utilde_j (-α)
    refine ⟨Ubar_j, ?_, ?_, ?_, ?_⟩
    · have hsq : α ^ 2 ≤ ‖Ubar_j‖ ^ 2 := by
        rw [norm_sq_appendCoordRIP]; linarith [sq_nonneg ‖Utilde_j‖]
      have hge : α ≤ ‖Ubar_j‖ := by nlinarith [norm_nonneg Ubar_j]
      exact lt_of_lt_of_le hα_pos hge
    · have hsq : ‖Ubar_j‖ ^ 2 ≤ 4 := by
        rw [norm_sq_appendCoordRIP]; linarith [hUt_sq, hα_sq_le]
      nlinarith [norm_nonneg Ubar_j]
    · intro i hA1
      have hiT : i ∈ T := (mem_rowSupport_iff A j i).2 hA1
      have h_in : ⟪Utilde_j, Vtilde i⟫_ℝ = 1 / Real.sqrt (k : ℝ) := by
        simpa [c, hiT, Vtilde] using hUt_on i hiT
      rw [inner_appendCoordRIP, h_in]
      apply le_of_eq
      calc (3 / 8 : ℝ) / Real.sqrt (k : ℝ)
        _ = 1 / Real.sqrt (k : ℝ) - 5 / (8 * Real.sqrt (k : ℝ)) := by ring
        _ = 1 / Real.sqrt (k : ℝ) + -α * α := by rw [neg_mul, ← sq, hα_sq]; ring
    · intro i hA0
      have hiT : i ∉ T := fun hm ↦ by
        have h1 := (mem_rowSupport_iff A j i).1 hm
        linarith
      have h_out := hUt_off i hiT
      have h_bnd : ((1 / 6 : ℝ) / ((1 - 2 * (1 / 6 : ℝ)) * Real.sqrt (T.card : ℝ))) *
          Matrix.vecL2Norm c = 1 / (4 * Real.sqrt (k : ℝ)) := by
        rw [hc_norm, mul_one, hT_card]; ring
      rw [h_bnd] at h_out
      have h_le : ⟪Utilde_j, Vtilde i⟫_ℝ ≤ 1 / (4 * Real.sqrt (k : ℝ)) :=
        (le_abs_self _).trans h_out
      rw [inner_appendCoordRIP]
      calc ⟪Utilde_j, Vtilde i⟫_ℝ + -α * α
        _ = ⟪Utilde_j, Vtilde i⟫_ℝ - 5 / (8 * Real.sqrt (k : ℝ)) := by
            rw [neg_mul, ← sq, hα_sq]; ring
        _ ≤ 1 / (4 * Real.sqrt (k : ℝ)) - 5 / (8 * Real.sqrt (k : ℝ)) := by linarith
        _ = -((3 / 8 : ℝ) / Real.sqrt (k : ℝ)) := by ring
  let Ubar : Fin N → EuclideanSpace ℝ (Fin (d' + 1)) := fun j ↦ Classical.choose (hdual_row j)
  have hUbar_pos : ∀ j : Fin N, 0 < ‖Ubar j‖ := fun j ↦ (Classical.choose_spec (hdual_row j)).1
  have hUbar_le2 : ∀ j : Fin N, ‖Ubar j‖ ≤ 2 :=
    fun j ↦ (Classical.choose_spec (hdual_row j)).2.1
  have hUbar_one : ∀ j : Fin N, ∀ i : Fin n, A j i = 1 →
      (3 / 8 : ℝ) / Real.sqrt k ≤ ⟪Ubar j, Vbar i⟫_ℝ :=
    fun j ↦ (Classical.choose_spec (hdual_row j)).2.2.1
  have hUbar_zero : ∀ j : Fin N, ∀ i : Fin n, A j i = 0 →
      ⟪Ubar j, Vbar i⟫_ℝ ≤ -((3 / 8 : ℝ) / Real.sqrt k) :=
    fun j ↦ (Classical.choose_spec (hdual_row j)).2.2.2
  let U : Fin N → EuclideanSpace ℝ (Fin (d' + 1)) := fun j ↦ ‖Ubar j‖⁻¹ • Ubar j
  have hU_norm : ∀ j : Fin N, ‖U j‖ = 1 := by
    intro j
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (hUbar_pos j).ne']
  refine (hasMarginEmbedding_iff _ _ _ _).mpr ⟨U, V, (isMarginEmbedding_iff _ _ _ _ _).mpr
    ⟨by positivity, hU_norm, hV_norm, fun j i ↦ ⟨fun hA1 ↦ ?_, fun hA0 ↦ ?_⟩⟩⟩
  · have hden_pos : 0 < ‖Ubar j‖ * ‖Vbar i‖ := mul_pos (hUbar_pos j) (hVbar_pos i)
    have hden_le : ‖Ubar j‖ * ‖Vbar i‖ ≤ 4 := by
      calc ‖Ubar j‖ * ‖Vbar i‖ ≤ 2 * 2 :=
            mul_le_mul (hUbar_le2 j) (hVbar_le2 i) (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have hinn : ⟪U j, V i⟫_ℝ = ⟪Ubar j, Vbar i⟫_ℝ / (‖Ubar j‖ * ‖Vbar i‖) := by
      dsimp only [U, V]
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [zero_add, hinn]
    calc (3 / 32 : ℝ) / Real.sqrt (k : ℝ)
      _ = ((3 / 8 : ℝ) / Real.sqrt (k : ℝ)) / 4 := by ring
      _ ≤ ((3 / 8 : ℝ) / Real.sqrt (k : ℝ)) / (‖Ubar j‖ * ‖Vbar i‖) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ ⟪Ubar j, Vbar i⟫_ℝ / (‖Ubar j‖ * ‖Vbar i‖) :=
          div_le_div_of_nonneg_right (hUbar_one j i hA1) hden_pos.le
  · have hden_pos : 0 < ‖Ubar j‖ * ‖Vbar i‖ := mul_pos (hUbar_pos j) (hVbar_pos i)
    have hden_le : ‖Ubar j‖ * ‖Vbar i‖ ≤ 4 := by
      calc ‖Ubar j‖ * ‖Vbar i‖ ≤ 2 * 2 :=
            mul_le_mul (hUbar_le2 j) (hVbar_le2 i) (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have hinn : ⟪U j, V i⟫_ℝ = ⟪Ubar j, Vbar i⟫_ℝ / (‖Ubar j‖ * ‖Vbar i‖) := by
      dsimp only [U, V]
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [zero_sub, hinn]
    calc ⟪Ubar j, Vbar i⟫_ℝ / (‖Ubar j‖ * ‖Vbar i‖)
      _ ≤ (-((3 / 8 : ℝ) / Real.sqrt (k : ℝ))) / (‖Ubar j‖ * ‖Vbar i‖) :=
          div_le_div_of_nonneg_right (hUbar_zero j i hA0) hden_pos.le
      _ = -(((3 / 8 : ℝ) / Real.sqrt (k : ℝ)) / (‖Ubar j‖ * ‖Vbar i‖)) := neg_div _ _
      _ ≤ -(((3 / 8 : ℝ) / Real.sqrt (k : ℝ)) / 4) :=
          neg_le_neg (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
      _ = -((3 / 32 : ℝ) / Real.sqrt (k : ℝ)) := by ring

/-- **Corollary `cor:sqrtkfromRIP` (`LargeMarginFromSparseCoding.tex`)**: there exist universal
constants `C, c₀ > 0` such that whenever `1 ≤ k`, `3 * k ≤ n`, and `C * k * log (n / k) ≤ d`,
`c₀ / √k ≤ restrictedMargin d (kSubsetIncidenceMatrix n k)`. -/
theorem exists_kSubset_margin_sqrt_from_rip :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
      ∀ {k n d : ℕ}, 1 ≤ k → 3 * k ≤ n →
        C * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤ (d : ℝ) →
        c₀ / Real.sqrt (k : ℝ) ≤ restrictedMargin d (kSubsetIncidenceMatrix n k) := by
  obtain ⟨C₁, hC₁, hrip⟩ :=
    PaperLib.ProbabilityTheory.exists_isRestrictedIsometry_gaussianRIPMatrix
  refine ⟨108 * C₁ + 1, 3 / 32, by positivity, by norm_num, fun {k n d} hk hkn hd ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h3k_pos : (0 : ℝ) < ((3 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * k)
  have hr_ge3 : (3 : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by exact_mod_cast (show 3 * k ≤ n by omega))
  have hlog_gt1 : (1 : ℝ) < Real.log ((n : ℝ) / (k : ℝ)) := by
    linarith [Real.log_le_log (by norm_num) hr_ge3, Real.log_three_gt_d9]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx_gt1 : 1 < (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by nlinarith
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by nlinarith
  have hd2 : 2 ≤ d := by
    by_contra hlt
    push Not at hlt
    have hle1 : (d : ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
    linarith
  let d' : ℕ := d - 1
  have hd_eq : d' + 1 = d := by omega
  have hdiv_pos : 0 < Real.exp 1 * (n : ℝ) / ((3 * k : ℕ) : ℝ) :=
    div_pos (mul_pos (Real.exp_pos 1) hn_pos) h3k_pos
  have hle_div : Real.exp 1 * (n : ℝ) / ((3 * k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    push_cast
    have hexp_lt : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    calc Real.exp 1 * (n : ℝ) / (3 * (k : ℝ))
        ≤ 3 * (n : ℝ) / (3 * (k : ℝ)) := by gcongr
      _ = (n : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne']
  have hlog_le : Real.log (Real.exp 1 * (n : ℝ) / ((3 * k : ℕ) : ℝ)) ≤
      Real.log ((n : ℝ) / (k : ℝ)) := Real.log_le_log hdiv_pos hle_div
  have hd'_ge :
      C₁ * (1 / 6 : ℝ)⁻¹ ^ 2 * ((3 * k : ℕ) : ℝ) *
        Real.log (Real.exp 1 * (n : ℝ) / ((3 * k : ℕ) : ℝ)) ≤ (d' : ℝ) := by
    have hd'_cast : (d' : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hd'_cast]
    have hcoeff : C₁ * (1 / 6 : ℝ)⁻¹ ^ 2 * ((3 * k : ℕ) : ℝ) = 108 * C₁ * (k : ℝ) := by
      push_cast; ring
    rw [hcoeff]
    have h1 : 108 * C₁ * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / ((3 * k : ℕ) : ℝ)) ≤
        108 * C₁ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    nlinarith
  obtain ⟨G, hG⟩ := hrip (d := d') (n := n) (s := 3 * k) (δ := 1 / 6)
    (by omega) hkn (by norm_num) (by norm_num) hd'_ge
  have hmargin := hasMarginEmbedding_kSubset_of_rip hk hG
  rw [hd_eq] at hmargin
  exact le_restrictedMargin_of_hasMarginEmbedding (Nat.choose_pos (by omega : k ≤ n))
    (by omega : 1 ≤ n) (isBinaryMatrix_kSubsetIncidenceMatrix n k) hmargin

/-- `(d + 1)`-dimension variant of `exists_kSubset_margin_sqrt_from_rip`. -/
theorem exists_kSubset_margin_sqrt_from_rip_succ :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
      ∀ {k n d : ℕ}, 1 ≤ k → 3 * k ≤ n →
        C * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤ (d : ℝ) →
        c₀ / Real.sqrt (k : ℝ) ≤ restrictedMargin (d + 1) (kSubsetIncidenceMatrix n k) := by
  obtain ⟨C, c₀, hC, hc₀, h⟩ := exists_kSubset_margin_sqrt_from_rip
  refine ⟨C, c₀, hC, hc₀, fun {k n d} hk hkn hd ↦ ?_⟩
  exact (h hk hkn hd).trans
    (restrictedMargin_mono_dim (Nat.le_succ d) (Nat.choose_pos (by omega : k ≤ n))
      (by omega : 1 ≤ n) (isBinaryMatrix_kSubsetIncidenceMatrix n k))

/-- **Remark `rmk:candestaoinsufficient` (`LargeMarginFromSparseCoding.tex`)**: if `‖c‖₂ ≤ 1`,
`|T| = k ≥ 1`, `⟪U, V i⟫ = c i` for `i ∈ T`, and `‖U‖ * ‖V i‖ ≥ 1` on `T`, then some `i ∈ T`
satisfies `⟪‖U‖⁻¹ • U, ‖V i‖⁻¹ • V i⟫ ≤ 1 / √k`. -/
theorem exists_normalized_inner_le_inv_sqrt_of_dualCertificate {d n k : ℕ} (hk : 1 ≤ k)
    {T : Finset (Fin n)} (hT : T.card = k) {c : Fin n → ℝ} (hc_norm : Matrix.vecL2Norm c ≤ 1)
    {U : EuclideanSpace ℝ (Fin d)} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (hUV : ∀ i ∈ T, 1 ≤ ‖U‖ * ‖V i‖) (hmatch : ∀ i ∈ T, ⟪U, V i⟫_ℝ = c i) :
    ∃ i ∈ T, ⟪‖U‖⁻¹ • U, ‖V i‖⁻¹ • V i⟫_ℝ ≤ 1 / Real.sqrt (k : ℝ) := by
  by_contra hgt
  push Not at hgt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsq_gt : ∀ i ∈ T, 1 / (k : ℝ) < c i ^ 2 := by
    intro i hi
    have h1 : 1 / Real.sqrt (k : ℝ) < ⟪‖U‖⁻¹ • U, ‖V i‖⁻¹ • V i⟫_ℝ := hgt i hi
    have hUV_ge : 1 ≤ ‖U‖ * ‖V i‖ := hUV i hi
    have hUV_pos : 0 < ‖U‖ * ‖V i‖ := lt_of_lt_of_le zero_lt_one hUV_ge
    have hci : 1 / Real.sqrt (k : ℝ) < c i := by
      calc 1 / Real.sqrt (k : ℝ)
        _ ≤ (‖U‖ * ‖V i‖) * (1 / Real.sqrt (k : ℝ)) :=
            le_mul_of_one_le_left (by positivity) hUV_ge
        _ < (‖U‖ * ‖V i‖) * ⟪‖U‖⁻¹ • U, ‖V i‖⁻¹ • V i⟫_ℝ :=
            mul_lt_mul_of_pos_left h1 hUV_pos
        _ = ⟪U, V i⟫_ℝ := by
            rw [real_inner_smul_left, real_inner_smul_right]
            have hne := mul_ne_zero_iff.mp hUV_pos.ne'
            field_simp [hne.1, hne.2]
        _ = c i := hmatch i hi
    have hsq : (1 / Real.sqrt (k : ℝ)) ^ 2 < c i ^ 2 :=
      pow_lt_pow_left₀ hci (by positivity) (by norm_num)
    simpa [one_div_pow, Real.sq_sqrt hk_pos.le] using hsq
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_gt : (1 : ℝ) < ∑ i ∈ T, c i ^ 2 := by
    have h1 : ∑ _i ∈ T, (1 / (k : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hT, mul_one_div_cancel hk_pos.ne']
    rw [← h1]
    exact Finset.sum_lt_sum_of_nonempty hT_ne hsq_gt
  have hsum_le : ∑ i ∈ T, c i ^ 2 ≤ Matrix.vecL2Norm c ^ 2 := by
    rw [Matrix.sq_vecL2Norm, PaperLib.Matrix.vecL2NormSq_def]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (c i)
  have hnorm_sq : Matrix.vecL2Norm c ^ 2 ≤ 1 := by
    nlinarith [Matrix.vecL2Norm_nonneg c]
  linarith

end MarginFromRIP

end Papers.arxiv_2605_23556
