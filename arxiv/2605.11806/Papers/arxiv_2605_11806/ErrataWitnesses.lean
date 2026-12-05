module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11806.NonVacuity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Counterexamples for Scaling, Regularity, Sub-Root, and Ridge Identities (`arXiv:2605.11806`)

Explicit counterexamples on valid model instances satisfying the standing and local assumptions of
Bing and Wang (`arXiv:2605.11806`), establishing the necessity of the exact scaling, regularity,
continuity, trace, and ridge projection bounds proved in this formalization:

* **E1 (`main.tex` ll. 308, 1007)**: `erratum_coeff_and_fit_missing_sqrt_n` refutes
  $\widehat g(\mathbb{X}) = \mathbb{K} \widehat w$ and
  $\widehat \omega = (Q_{\mathbb{X}}\mathbb{K} + \lambda \mathbb{I}_n)^{-1}Q_{\mathbb{X}}\mathbb{Y}$
  (missing $\sqrt{n}$ and $n^{-1/2}$ factors).
* **E2 (`main.tex` l. 553)**: `erratum_head_sum_not_regular_tail` shows that satisfying the
  head-sum condition $\sum_{j < d(\delta_n)} \mu_j \le d(\delta_n)\delta_n$ with
  $d(\delta_n) \ge 128 \log 2$ on a compact domain with genuine Mercer decomposition does not imply
  either the Yang–Pilanci–Wainwright tail-sum regularity bound or $\delta_n \le C d(\delta_n)/n$.
* **E3 (`main.tex` l. 1296)**: `erratum_subroot_not_continuousAt_zero` refutes continuity on
  $[0, \infty)$ for general nontrivial sub-root functions (via
  `indicator_Ioi_isNontrivialSubRoot_not_continuousAt_zero`).
* **E4 (`main.tex` ll. 1337, 1348)**: `erratum_lem_var_com_stated_false` disproves the displayed
  reversed trace inequality in Lemma 5, and `erratum_lem_var_com_proof_false` disproves the proof's
  $\sigma^2 d / n$-scaled upper bound (showing the unscaled `+ d` in
  `akrr_var_le_twoStep_var_add_dim` is essential).
* **E5 (`main.tex` ll. 1604–1605, 1634)**: `erratum_ridge_projComp_identities_false` disproves
  $Q_\mu P_{\mu,\lambda} = \widetilde{\mathbb{V}}\widetilde{\mathbb{V}}_\lambda^{-1}$,
  $Q_\mu Q_{\mu,\lambda} = \lambda Q_\mu \widetilde{\mathbb{V}}_\lambda^{-1} Q_\mu$, and
  $\mathrm{Tr}((Q_\mu P_{\mu,\lambda})^2) =
  \mathrm{Tr}(\widetilde{\mathbb{V}}^2\widetilde{\mathbb{V}}_\lambda^{-2})$ in Lemma 7.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Filter Matrix MeasureTheory ProbabilityTheory RKHS Topology
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### E1: Missing `√n` and `n⁻¹/²` factors (`main.tex` ll. 308 and 1007) -/

section Erratum1

private def e1X : Fin 2 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
  | 0 => ⟨WithLp.toLp 2 ![-1], Set.mem_univ _⟩
  | 1 => ⟨WithLp.toLp 2 ![1], Set.mem_univ _⟩

private lemma e1X_injective : Function.Injective (designMatrix e1X).mulVec := by
  intro v w hvw
  have h1 := congrFun hvw 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, designMatrix_apply,
    e1X, Matrix.cons_val_zero, one_mul] at h1
  ext i
  fin_cases i
  exact h1

private def e1Kernel (_ _ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) : ℝ := 1

private lemma posSemidef_e1Kernel : Matrix.PosSemidef e1Kernel :=
  TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by simp [e1Kernel]

/-- **Erratum E1 (`main.tex` ll. 308, 1007)**: On a full-rank `n = 2, d = 1` design with positive
semidefinite kernel `K ≡ 1`, `y = ![1, 1]`, and `λ = 1`, both the literal line-308 formula
`g(X) = K *ᵥ w_hat` (omitting `√n`) and the literal line-1007 formula
`w_hat = (Q_X K + λ I)⁻¹ Q_X y` (omitting `n⁻¹/²`) fail. -/
theorem erratum_coeff_and_fit_missing_sqrt_n :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ℝ)
      (X : Fin 2 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) (y : Fin 2 → ℝ),
      Function.Injective (designMatrix X).mulVec ∧
        (fun i : Fin 2 ↦ akrrG H X y 1 (X i)) ≠ kernelMatrix H X *ᵥ akrrW H X y 1 ∧
        akrrW H X y 1 ≠
          (projCompMatrix X * kernelMatrix H X + (1 : ℝ) • 1)⁻¹ *ᵥ (projCompMatrix X *ᵥ y) ∧
        akrrWObj H X y 1 (akrrW H X y 1) <
          akrrWObj H X y 1
            ((projCompMatrix X * kernelMatrix H X + (1 : ℝ) • 1)⁻¹ *ᵥ (projCompMatrix X *ᵥ y)) := by
  let hk := posSemidef_e1Kernel
  let _ := hk.rkhs
  let H := hk.KolmogorovSpace
  let y : Fin 2 → ℝ := ![1, 1]
  have hQ_eq : projCompMatrix e1X = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
    have hG : ProbabilityTheory.gramMatrix (designMatrix e1X) = Matrix.of ![![2]] := by
      ext i j; fin_cases i; fin_cases j
      simp [e1X]; norm_num
    have hG_inv : (ProbabilityTheory.gramMatrix (designMatrix e1X))⁻¹ = Matrix.of ![![1 / 2]] := by
      rw [hG]
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projCompMatrix_def, projMatrix_def, hG_inv, Matrix.mul_apply, e1X] <;> norm_num
  have hK_eq : kernelMatrix H e1X = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, kernelMatrix_apply, hk.rkhs_kernel_one, e1Kernel]
  have hQy : projCompMatrix e1X *ᵥ y = ![1, 1] := by
    ext i; fin_cases i <;> simp [hQ_eq, y, Matrix.mulVec, dotProduct] <;> norm_num
  have hsys : (projCompMatrix e1X * kernelMatrix H e1X + (1 : ℝ) • 1) *ᵥ ![1 / 2, 1 / 2] =
      projCompMatrix e1X *ᵥ y := by
    rw [hQy]
    ext i; fin_cases i <;>
      simp [hQ_eq, hK_eq, Matrix.mulVec, dotProduct] <;> norm_num
  have hinv_eq : (projCompMatrix e1X * kernelMatrix H e1X + (1 : ℝ) • 1)⁻¹ *ᵥ
      (projCompMatrix e1X *ᵥ y) = ![1 / 2, 1 / 2] := by
    let _ : Invertible (projCompMatrix e1X * kernelMatrix H e1X + (1 : ℝ) • 1) :=
      (isUnit_projCompMatrix_mul_kernelMatrix_add_smul H e1X_injective zero_lt_one).invertible
    calc (projCompMatrix e1X * kernelMatrix H e1X + (1 : ℝ) • 1)⁻¹ *ᵥ (projCompMatrix e1X *ᵥ y)
        = (projCompMatrix e1X * kernelMatrix H e1X + (1 : ℝ) • 1)⁻¹ *ᵥ
            ((projCompMatrix e1X * kernelMatrix H e1X + (1 : ℝ) • 1) *ᵥ ![1 / 2, 1 / 2]) := by
          rw [hsys]
      _ = ![1 / 2, 1 / 2] := by rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible,
          Matrix.one_mulVec]
  have hw_eq : akrrW H e1X y 1 = (Real.sqrt 2)⁻¹ • ![1 / 2, 1 / 2] := by
    rw [akrrW_def, hinv_eq]; norm_num
  have hg_eq : (fun i : Fin 2 ↦ akrrG H e1X y 1 (e1X i)) = ![1 / 2, 1 / 2] := by
    rw [akrrG_apply_sample H Nat.zero_lt_two e1X y 1, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hinv_eq, hK_eq]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  have hKw_eq : kernelMatrix H e1X *ᵥ akrrW H e1X y 1 = (Real.sqrt 2)⁻¹ • ![1 / 2, 1 / 2] := by
    rw [hw_eq, Matrix.mulVec_smul, hK_eq]
    congr 1
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  have hsr_ne : (Real.sqrt 2 : ℝ) ≠ 1 := by
    intro h
    have hsq := congrArg (· ^ 2) h
    norm_num at hsq
  have hne1 : (fun i : Fin 2 ↦ akrrG H e1X y 1 (e1X i)) ≠
      kernelMatrix H e1X *ᵥ akrrW H e1X y 1 := by
    intro h
    rw [hg_eq, hKw_eq] at h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h0
    have hsr_inv : (Real.sqrt 2)⁻¹ = 1 := by linarith
    exact hsr_ne (inv_eq_one.mp hsr_inv)
  have hne2 : akrrW H e1X y 1 ≠
      (projCompMatrix e1X * kernelMatrix H e1X + (1 : ℝ) • 1)⁻¹ *ᵥ (projCompMatrix e1X *ᵥ y) := by
    intro h
    rw [hw_eq, hinv_eq] at h
    have h0 := congrFun h 0
    simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h0
    have hsr_inv : (Real.sqrt 2)⁻¹ = 1 := by linarith
    exact hsr_ne (inv_eq_one.mp hsr_inv)
  have hobj_lt : akrrWObj H e1X y 1 (akrrW H e1X y 1) <
      akrrWObj H e1X y 1
        ((projCompMatrix e1X * kernelMatrix H e1X + (1 : ℝ) • 1)⁻¹ *ᵥ
          (projCompMatrix e1X *ᵥ y)) := by
    rw [hinv_eq]
    have hdiff : (![1 / 2, 1 / 2] : Fin 2 → ℝ) =
        akrrW H e1X y 1 + (1 - (Real.sqrt 2)⁻¹) • ![1 / 2, 1 / 2] := by
      rw [hw_eq]
      ext i
      fin_cases i <;> simp <;> ring
    rw [hdiff, akrrWObj_add_eq H Nat.zero_lt_two e1X_injective y zero_lt_one]
    have hquad_pos : 0 < ((2 : ℝ)⁻¹ * ∑ i : Fin 2,
          (projCompMatrix e1X *ᵥ (Real.sqrt 2 •
            (kernelMatrix H e1X *ᵥ ((1 - (Real.sqrt 2)⁻¹) • ![1 / 2, 1 / 2])))) i ^ 2 +
          1 * (((1 - (Real.sqrt 2)⁻¹) • ![1 / 2, 1 / 2]) ⬝ᵥ
            (kernelMatrix H e1X *ᵥ ((1 - (Real.sqrt 2)⁻¹) • ![1 / 2, 1 / 2])))) := by
      have hterm1 : 0 ≤ (2 : ℝ)⁻¹ * ∑ i : Fin 2,
          (projCompMatrix e1X *ᵥ (Real.sqrt 2 •
            (kernelMatrix H e1X *ᵥ ((1 - (Real.sqrt 2)⁻¹) • ![1 / 2, 1 / 2])))) i ^ 2 := by
        positivity
      have hK_mid : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ⬝ᵥ (kernelMatrix H e1X *ᵥ ![1 / 2, 1 / 2]) =
          1 / 2 := by
        rw [hK_eq]
        norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      have hterm2_eq : (((1 - (Real.sqrt 2)⁻¹) • ![1 / 2, 1 / 2]) ⬝ᵥ
            (kernelMatrix H e1X *ᵥ ((1 - (Real.sqrt 2)⁻¹) • ![1 / 2, 1 / 2]))) =
          (1 - (Real.sqrt 2)⁻¹) ^ 2 * (1 / 2) := by
        rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hK_mid]
        ring
      have hne_c : 1 - (Real.sqrt 2)⁻¹ ≠ 0 := fun h ↦
        hsr_ne (inv_eq_one.mp (sub_eq_zero.mp h).symm)
      have hpos2 : 0 < 1 * (((1 - (Real.sqrt 2)⁻¹) • ![1 / 2, 1 / 2]) ⬝ᵥ
          (kernelMatrix H e1X *ᵥ ((1 - (Real.sqrt 2)⁻¹) • ![1 / 2, 1 / 2]))) := by
        rw [one_mul, hterm2_eq]
        exact mul_pos (sq_pos_of_ne_zero hne_c) (by norm_num)
      linarith
    linarith
  exact ⟨H, inferInstance, inferInstance, inferInstance, hk.rkhs, e1X, y,
    e1X_injective, hne1, hne2, hobj_lt⟩

end Erratum1

/-! ### E2: Head sum vs. tail sum for kernel regularity (`main.tex` l. 553) -/

section Erratum2

private noncomputable def e2Mu (K₀ : ℕ) (j : ℕ) : ℝ :=
  if j < 100 then 1
  else if j < 100 + (2 * K₀ + 1) then 1 / 2
  else (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ (j - (100 + (2 * K₀ + 1)))

private lemma e2Mu_nonneg (K₀ j : ℕ) : 0 ≤ e2Mu K₀ j := by
  dsimp only [e2Mu]
  split_ifs <;> positivity

private lemma e2Mu_antitone (K₀ : ℕ) : Antitone (e2Mu K₀) := by
  intro i j hij
  dsimp only [e2Mu]
  have hpow_le : ∀ m : ℕ, (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ m ≤ 3 / 8 := fun m ↦ by
    have h := pow_le_one₀ (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1) (n := m)
    linarith
  split_ifs
  · norm_num
  · omega
  · omega
  · norm_num
  · norm_num
  · omega
  · linarith [hpow_le (j - (100 + (2 * K₀ + 1)))]
  · linarith [hpow_le (j - (100 + (2 * K₀ + 1)))]
  · have hpow : (1 / 4 : ℝ) ^ (j - (100 + (2 * K₀ + 1))) ≤
        (1 / 4 : ℝ) ^ (i - (100 + (2 * K₀ + 1))) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith

private lemma e2Mu_hasSum_tail (K₀ : ℕ) :
    HasSum (fun k : ℕ ↦ e2Mu K₀ (k + 100)) ((K₀ : ℝ) + 1) := by
  let N := 2 * K₀ + 1
  let f : ℕ → ℝ := fun k ↦ e2Mu K₀ (k + 100)
  have hf_eq : ∀ k : ℕ, f k = if k < N then (1 / 2 : ℝ) else
      (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ (k - N) := fun k ↦ by
    dsimp only [f, e2Mu]
    have hnot : ¬ k + 100 < 100 := by omega
    rw [ite_eq_right hnot]
    have hlt : (k + 100 < 100 + N) ↔ k < N := by omega
    by_cases hk : k < N
    · rw [ite_eq_left (hlt.mpr hk), ite_eq_left hk]
    · rw [ite_eq_right (mt hlt.mp hk), ite_eq_right hk]
      congr 2; omega
  have hgeom : HasSum (fun m : ℕ ↦ (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ m) (1 / 2 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      (3 / 8 : ℝ)
    convert h using 1
    norm_num
  have htail_shift : HasSum (fun k : ℕ ↦ f (k + N)) (1 / 2 : ℝ) := by
    refine hgeom.congr_fun fun k ↦ ?_
    rw [hf_eq (k + N), ite_eq_right (by omega), Nat.add_sub_cancel]
  have hfull : HasSum f ((∑ k ∈ Finset.range N, f k) + 1 / 2) := by
    rw [← hasSum_nat_add_iff' N, add_sub_cancel_left]
    exact htail_shift
  have hhead_sum : ∑ k ∈ Finset.range N, f k = (N : ℝ) * (1 / 2 : ℝ) := by
    have hcongr : ∀ k ∈ Finset.range N, f k = (1 / 2 : ℝ) := fun k hk ↦ by
      rw [hf_eq k, ite_eq_left (Finset.mem_range.mp hk)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hhead_sum] at hfull
  convert hfull using 1
  dsimp only [N]
  push_cast
  ring

private lemma e2Mu_hasSum_total (K₀ : ℕ) :
    HasSum (e2Mu K₀) ((100 : ℝ) + ((K₀ : ℝ) + 1)) := by
  have hhead : ∑ j ∈ Finset.range 100, e2Mu K₀ j = 100 := by
    have hcongr : ∀ j ∈ Finset.range 100, e2Mu K₀ j = (1 : ℝ) := fun j hj ↦ by
      dsimp only [e2Mu]
      rw [ite_eq_left (Finset.mem_range.mp hj)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range]
    norm_num
  rw [← hasSum_nat_add_iff' 100, hhead, add_sub_cancel_left]
  exact e2Mu_hasSum_tail K₀

/-- **Erratum E2 (`main.tex` l. 553)**: On the compact domain `atomicCompactSet ⊆ ℝ¹` with
genuine Mercer decomposition `M` and `d(δ_n) ≥ 128 log 2`, satisfying the literal head-sum
condition `∑_{j < d(δ_n)} μ_j ≤ 1 · d(δ_n) · δ_n` fails to imply either the tail-sum bound
`∑_{k ≥ 0} μ_{k + d(δ_n)} ≤ C · d(δ_n) · δ_n` or the regularity consequence
`δ_n ≤ C · d(δ_n) / n`. -/
theorem erratum_head_sum_not_regular_tail (C : ℝ) :
    ∃ (n : ℕ) (hn : 0 < n) (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (_ : MeasurableSpace ↥𝒳)
      (_ : BorelSpace ↥𝒳) (_ : CompactSpace ↥𝒳) (ρ : Measure ↥𝒳) (_ : IsProbabilityMeasure ρ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ↥𝒳 ℝ) (M : HasMercerDecomposition ρ H),
      let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
      (128 * Real.log 2 ≤ (statDim M.μ δn : ℝ)) ∧
        ∑ j ∈ Finset.range (statDim M.μ δn), M.μ j ≤ 1 * (statDim M.μ δn : ℝ) * δn ∧
        C * (statDim M.μ δn : ℝ) * δn < ∑' k : ℕ, M.μ (k + statDim M.μ δn) ∧
        C * ((statDim M.μ δn : ℝ) / (n : ℝ)) < δn := by
  let K₀ : ℕ := Nat.ceil (100 * C) + 1
  let n : ℕ := 100 + K₀ + 1
  have hn : 0 < n := by omega
  let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ by dsimp only [w]; positivity
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ (hw_pos k).le
  have hw_sum : HasSum w 1 := by
    have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
      have h := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      norm_num at h
      exact h
    have h := hgeom.mul_left (1 / 2 : ℝ)
    simpa [w, pow_succ', mul_comm] using h
  let μ : ℕ → ℝ := e2Mu K₀
  have hμ_nn : ∀ j, 0 ≤ μ j := e2Mu_nonneg K₀
  have hμ_anti : Antitone μ := e2Mu_antitone K₀
  have hμ_pos : 0 < μ 0 := by simp [μ, e2Mu]
  have htend : Tendsto (fun k ↦ μ k / w k) atTop (𝓝 0) := by
    let N := 100 + (2 * K₀ + 1)
    have ht_ev : ∀ k : ℕ, N ≤ k →
        μ k / w k = ((3 / 8 : ℝ) * (2 : ℝ) ^ (2 * N + 1)) * (1 / 2 : ℝ) ^ k := fun k hk ↦ by
      rw [div_eq_iff (hw_pos k).ne']
      have h1 : ¬ k < 100 := by omega
      have h2 : ¬ k < N := by omega
      dsimp only [μ, e2Mu, w]
      rw [ite_eq_right h1, ite_eq_right h2]
      have hexp : k + (k + 1) = (2 * N + 1) + 2 * (k - N) := by omega
      calc (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ (k - N)
          = (3 / 8 : ℝ) * (((2 : ℝ) * (1 / 2 : ℝ)) ^ (2 * N + 1) *
              ((1 / 2 : ℝ) ^ 2) ^ (k - N)) := by norm_num
        _ = (3 / 8 : ℝ) * ((2 : ℝ) ^ (2 * N + 1) *
              ((1 / 2 : ℝ) ^ (2 * N + 1) * (1 / 2 : ℝ) ^ (2 * (k - N)))) := by
            rw [mul_pow, ← pow_mul, mul_assoc]
        _ = (3 / 8 : ℝ) * ((2 : ℝ) ^ (2 * N + 1) * (1 / 2 : ℝ) ^ (k + (k + 1))) := by
            rw [← pow_add, ← hexp]
        _ = ((3 / 8 : ℝ) * (2 : ℝ) ^ (2 * N + 1)) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_add]; ring
    have hpow_lim : Tendsto (fun k : ℕ ↦ ((3 / 8 : ℝ) * (2 : ℝ) ^ (2 * N + 1)) * (1 / 2 : ℝ) ^ k)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [mul_zero] using h0.const_mul ((3 / 8 : ℝ) * (2 : ℝ) ^ (2 * N + 1))
    exact hpow_lim.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ (ht_ev k hk).symm⟩)
  let m𝒳 : MeasurableSpace ↥atomicCompactSet := borel ↥atomicCompactSet
  let hB : BorelSpace ↥atomicCompactSet := ⟨rfl⟩
  let _ := m𝒳
  let _ := hB
  let _ := isProbabilityMeasure_atomicMeasure m𝒳 hw_nn hw_sum
  let _ : CompactSpace ↥atomicCompactSet := isCompact_iff_compactSpace.mp isCompact_atomicCompactSet
  let hk := posSemidef_atomicKernel w μ hw_nn hμ_nn
  let _ := hk.rkhs
  let M := atomicMercerDecomposition m𝒳 hB w μ hw_pos hw_sum hμ_nn hμ_anti hμ_pos htend
  have hδn_eq : criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos = 1 := by
    have hkc : kernelComplexity n M.μ 1 = 1 := by
      have hmin : ∀ j : ℕ, min 1 (M.μ j) = M.μ j := fun j ↦ by
        refine min_eq_right ?_
        change e2Mu K₀ j ≤ 1
        dsimp only [e2Mu]
        split_ifs
        · norm_num
        · norm_num
        · have hpow : (1 / 4 : ℝ) ^ (j - (100 + (2 * K₀ + 1))) ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          linarith
      rw [kernelComplexity_def]
      simp_rw [hmin]
      have hprod : (n : ℝ)⁻¹ * ∑' j : ℕ, M.μ j = 1 := by
        change (n : ℝ)⁻¹ * ∑' j : ℕ, e2Mu K₀ j = 1
        rw [(e2Mu_hasSum_total K₀).tsum_eq]
        dsimp only [n]
        push_cast
        field_simp
        ring
      rw [hprod, Real.sqrt_one]
    exact (criticalRadius_le_iff hn M.mu_nonneg M.summable_mu M.mu_zero_pos zero_lt_one).mpr
      hkc.le |>.antisymm
      ((le_criticalRadius_iff hn M.mu_nonneg M.summable_mu M.mu_zero_pos zero_lt_one).mpr hkc.ge)
  have hstat : statDim M.μ 1 = 100 := by
    have hge : 100 ≤ statDim M.μ 1 := by
      rw [le_statDim_iff M.summable_mu zero_lt_one]
      intro j hj
      change 1 ≤ e2Mu K₀ j
      dsimp only [e2Mu]
      rw [ite_eq_left hj]
    have hlt : statDim M.μ 1 < 101 := by
      by_contra h
      rw [not_lt] at h
      have h100 := statDim_mem M.summable_mu zero_lt_one 100 (by omega)
      have hbad : M.μ 100 < 1 := by
        change e2Mu K₀ 100 < 1
        dsimp only [e2Mu]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        norm_num
      linarith
    omega
  refine ⟨n, hn, atomicCompactSet, m𝒳, hB, inferInstance, atomicMeasure m𝒳 w,
    inferInstance, hk.KolmogorovSpace, inferInstance, inferInstance, inferInstance, hk.rkhs, M, ?_⟩
  rw [hδn_eq]
  dsimp only
  rw [hstat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlog2 := Real.log_two_lt_d9
    norm_num at hlog2 ⊢
    linarith
  · have hhead : ∑ j ∈ Finset.range 100, M.μ j = 100 := by
      have hcongr : ∀ j ∈ Finset.range 100, M.μ j = 1 := fun j hj ↦ by
        change e2Mu K₀ j = 1
        dsimp only [e2Mu]
        rw [ite_eq_left (Finset.mem_range.mp hj)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range]
      norm_num
    rw [hhead]
    norm_num
  · have htail : ∑' k : ℕ, M.μ (k + 100) = (K₀ : ℝ) + 1 := (e2Mu_hasSum_tail K₀).tsum_eq
    rw [htail]
    push_cast
    have hceil : 100 * C ≤ (Nat.ceil (100 * C) : ℝ) := Nat.le_ceil _
    have hK₀ : (K₀ : ℝ) = (Nat.ceil (100 * C) : ℝ) + 1 := by dsimp only [K₀]; push_cast; rfl
    linarith
  · rw [← mul_div_assoc, div_lt_one (Nat.cast_pos.mpr hn)]
    push_cast
    have hceil : 100 * C ≤ (Nat.ceil (100 * C) : ℝ) := Nat.le_ceil _
    have hK₀ : (K₀ : ℝ) = (Nat.ceil (100 * C) : ℝ) + 1 := by dsimp only [K₀]; push_cast; rfl
    have hn_eq : (n : ℝ) = 100 + ((Nat.ceil (100 * C) : ℝ) + 1) + 1 := by
      dsimp only [n, K₀]; push_cast; ring
    linarith

end Erratum2

/-! ### E3: Continuity at `0` for nontrivial sub-root functions (`main.tex` l. 1296) -/

section Erratum3

/-- **Erratum E3 (`main.tex` l. 1296, Lemma 4 `lem_subroot_monotone`)**: a general nontrivial
sub-root function on `[0, ∞)` need not be continuous at `0` (`ContinuousOn ψ (Set.Ici 0)` fails
for `1_{(0, ∞)}`). -/
theorem erratum_subroot_not_continuousAt_zero :
    ∃ ψ : ℝ → ℝ, IsNontrivialSubRoot ψ ∧ ¬ ContinuousOn ψ (Set.Ici 0) := by
  obtain ⟨hsub, hnc⟩ := indicator_Ioi_isNontrivialSubRoot_not_continuousAt_zero
  exact ⟨Set.indicator (Set.Ioi 0) 1, hsub,
    fun hc ↦ hnc (hc 0 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl))⟩

end Erratum3

/-! ### E4: Reversed two-step variance inequality and missing `+ d` scaling (`main.tex`) -/

section Erratum4

/-- Explicit Sherman–Morrison inverse for a rank-one update `c • (v ⊗ v) + lam • 1`. -/
private lemma rankOne_add_smul_inv {n : ℕ} (v : Fin n → ℝ) {c lam : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) :
    let M : Matrix (Fin n) (Fin n) ℝ := c • Matrix.of (fun i j ↦ v i * v j)
    let S := (v ⬝ᵥ v)
    (M + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) -
        (c / (lam * (lam + c * S))) • Matrix.of (fun i j ↦ v i * v j) := by
  intro M S
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j ↦ v i * v j)
  have hRR : R * R = S • R := by
    ext i j
    simp only [R, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, S, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (v i))
  have hpos : 0 < lam + c * S := by positivity
  apply Matrix.inv_eq_right_inv
  change (c • R + lam • 1) * (lam⁻¹ • 1 - (c / (lam * (lam + c * S))) • R) = 1
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hRR, smul_smul, smul_smul, smul_smul,
    smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  ext i j
  simp only [Matrix.one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, R, Matrix.of_apply, inv_eq_one_div]
  field_simp [hlam.ne', hpos.ne']
  ring

private lemma rankOne_kernel_proj_vars {n : ℕ} (hn : 0 < n)
    (X0 : Fin n → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))))
    (hX0_pt : X0 ⟨0, hn⟩ = ⟨WithLp.toLp 2 ![1], Set.mem_univ _⟩)
    (hX0_rest : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → X0 i = ⟨WithLp.toLp 2 ![0], Set.mem_univ _⟩)
    (a b lam : ℝ) (hlam : 0 < lam) :
    let φ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ :=
      fun x ↦ b + (a - b) * (x : EuclideanSpace ℝ (Fin 1)) 0
    let hk := TauCeti.posSemidef_of_inner_eq (𝕜 := ℝ) (Φ₀ := φ) fun _ _ ↦ rfl
    let _ := hk.rkhs
    let H := hk.KolmogorovSpace
    let K := kernelMatrix H X0
    let Q := projCompMatrix X0
    let V := Q * K * Q
    let s : ℝ := (a ^ 2 + ((n : ℝ) - 1) * b ^ 2) / (n : ℝ)
    let t : ℝ := (((n : ℝ) - 1) * b ^ 2) / (n : ℝ)
    Function.Injective (designMatrix X0).mulVec ∧
      ((V * (V + lam • 1)⁻¹) ^ 2).trace = (t / (t + lam)) ^ 2 ∧
      (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace =
        (if s = 0 then 0 else (t / s) * (s / (s + lam)) ^ 2) := by
  intro φ hk _ H K Q V s t
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hX_inj : Function.Injective (designMatrix X0).mulVec := by
    intro v w hvw
    have h0 := congrFun hvw ⟨0, hn⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, designMatrix_apply,
      hX0_pt, Matrix.cons_val_zero, one_mul] at h0
    ext i
    fin_cases i
    exact h0
  have hG : ProbabilityTheory.gramMatrix (designMatrix X0) = 1 := by
    ext i j
    rw [ProbabilityTheory.gramMatrix_def, Matrix.mul_apply, Matrix.one_apply]
    fin_cases i; fin_cases j
    simp only [↓reduceIte, Matrix.transpose_apply, designMatrix_apply]
    exact (Fintype.sum_eq_single (⟨0, hn⟩ : Fin n) fun k hk0 ↦ by simp [hX0_rest k hk0]).trans
      (by simp [hX0_pt])
  have hP_eq : projMatrix X0 = Matrix.of fun i j ↦
      if i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ then (1 : ℝ) else 0 := by
    ext i j
    rw [projMatrix_def, hG, inv_one, Matrix.mul_one, Matrix.mul_apply]
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.transpose_apply, designMatrix_apply,
      Matrix.of_apply]
    by_cases hi : i = ⟨0, hn⟩ <;> by_cases hj : j = ⟨0, hn⟩
    · subst hi; subst hj; simp [hX0_pt]
    · subst hi; simp [hX0_rest j hj, hj]
    · subst hj; simp [hX0_rest i hi, hi]
    · simp [hX0_rest i hi, hX0_rest j hj, hi]
  let v : Fin n → ℝ := fun i ↦ if i = ⟨0, hn⟩ then a else b
  let w : Fin n → ℝ := fun i ↦ if i = ⟨0, hn⟩ then 0 else b
  have hφ_pt : ∀ i : Fin n, φ (X0 i) = v i := fun i ↦ by
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp [φ, v, hX0_pt]
    · simp [φ, v, hi, hX0_rest i hi]
  have hK_eq : K = ((n : ℝ)⁻¹) • Matrix.of fun i j ↦ v i * v j := by
    ext i j
    dsimp only [K, H]
    rw [kernelMatrix_apply, hk.rkhs_kernel_one]
    simp [hφ_pt, mul_comm]
  have hQ_eq : Q = Matrix.of fun i j ↦
      (if i = j then (1 : ℝ) else 0) - (if i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ then 1 else 0) := by
    ext i j
    simp [Q, projCompMatrix_def, hP_eq, Matrix.one_apply]
  have hQv : Q *ᵥ v = w := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have h0 : ∀ j : Fin n, Q ⟨0, hn⟩ j * v j = 0 := fun j ↦ by
        rw [hQ_eq, Matrix.of_apply]
        by_cases hj : j = ⟨0, hn⟩
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      simp [w, h0]
    · rw [Finset.sum_eq_single i]
      · simp [hQ_eq, hi, w, v]
      · intro j _ hji
        simp [hQ_eq, hi, hji.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hV_eq : V = ((n : ℝ)⁻¹) • Matrix.of fun i j ↦ w i * w j := by
    dsimp only [V]
    rw [hK_eq, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    have hinner : ∀ x : Fin n, (Q * Matrix.of fun i j ↦ v i * v j) i x * Q x j =
        (∑ y : Fin n, Q i y * v y) * (v x * Q x j) := fun x ↦ by
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply]
      calc (∑ y : Fin n, Q i y * (v y * v x)) * Q x j
          = ((∑ y : Fin n, Q i y * v y) * v x) * Q x j := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ ↦ by ring
        _ = (∑ y : Fin n, Q i y * v y) * (v x * Q x j) := by ring
    simp_rw [hinner, ← Finset.mul_sum]
    have hl : (∑ y : Fin n, Q i y * v y) = w i := congrFun hQv i
    have hr : (∑ x : Fin n, v x * Q x j) = w j := by
      have hQT : Qᵀ = Q := (projCompMatrix_isSymm X0).eq
      calc (∑ x : Fin n, v x * Q x j) = ∑ x : Fin n, Q j x * v x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have := congrFun (congrFun hQT j) x
            simp only [Matrix.transpose_apply] at this
            rw [this, mul_comm]
        _ = w j := congrFun hQv j
    rw [hl, hr]
  have hvv : v ⬝ᵥ v = a ^ 2 + ((n : ℝ) - 1) * b ^ 2 := by
    have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, v i * v i = ((n : ℝ) - 1) * b ^ 2 := by
      have hcongr : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), v i * v i = b ^ 2 := fun i hi ↦ by
        simp [v, Finset.ne_of_mem_erase hi, sq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)), hrest]
    simp [v, sq]
  have hww : w ⬝ᵥ w = ((n : ℝ) - 1) * b ^ 2 := by
    have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, w i * w i = ((n : ℝ) - 1) * b ^ 2 := by
      have hcongr : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), w i * w i = b ^ 2 := fun i hi ↦ by
        simp [w, Finset.ne_of_mem_erase hi, sq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)), hrest]
    simp [w]
  have hs_eq : (n : ℝ)⁻¹ * (v ⬝ᵥ v) = s := by rw [hvv]; dsimp only [s]; ring
  have ht_eq : (n : ℝ)⁻¹ * (w ⬝ᵥ w) = t := by rw [hww]; dsimp only [t]; ring
  have hV_inv := rankOne_add_smul_inv w (inv_nonneg.mpr hn_pos.le) hlam
  dsimp only at hV_inv
  rw [← hV_eq, ht_eq] at hV_inv
  have hV_tr : ((V * (V + lam • 1)⁻¹) ^ 2).trace = (t / (t + lam)) ^ 2 := by
    let Rw : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ w i * w j
    have hRw2 : Rw * Rw = (w ⬝ᵥ w) • Rw := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Rw]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hRw_tr : Rw.trace = w ⬝ᵥ w := by
      simp [Matrix.trace, Rw, dotProduct]
    have hV_prod : V * (V + lam • 1)⁻¹ = ((n : ℝ)⁻¹ / (t + lam)) • Rw := by
      rw [hV_inv, hV_eq]
      change ((n : ℝ)⁻¹ • Rw) * (lam⁻¹ • 1 - ((n : ℝ)⁻¹ / (lam * (lam + t))) • Rw) =
        ((n : ℝ)⁻¹ / (t + lam)) • Rw
      rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, hRw2, smul_smul, smul_smul, smul_smul, ← sub_smul]
      congr 1
      have ht_ne : t + lam ≠ 0 := by
        have ht0 : 0 ≤ t := by
          dsimp only [t]
          have : (0 : ℝ) ≤ (n : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          positivity
        linarith
      rw [hww]
      have hw_mul : ((n : ℝ) - 1) * b ^ 2 = (n : ℝ) * t := by
        dsimp only [t]; field_simp [hn_pos.ne']
      rw [hw_mul, add_comm lam t]
      simp_rw [inv_eq_one_div]
      field_simp [hn_pos.ne', hlam.ne', ht_ne]
      ring
    rw [hV_prod, sq, Matrix.smul_mul, Matrix.mul_smul, hRw2, smul_smul, smul_smul,
      Matrix.trace_smul, smul_eq_mul, hRw_tr, hww]
    have hw_mul : ((n : ℝ) - 1) * b ^ 2 = (n : ℝ) * t := by
      dsimp only [t]; field_simp [hn_pos.ne']
    rw [hw_mul]
    simp_rw [inv_eq_one_div]
    have ht_ne : t + lam ≠ 0 := by
      have ht0 : 0 ≤ t := by
        dsimp only [t]
        have : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        positivity
      linarith
    field_simp [hn_pos.ne', ht_ne]
  have hK_inv := rankOne_add_smul_inv v (inv_nonneg.mpr hn_pos.le) hlam
  dsimp only at hK_inv
  rw [← hK_eq, hs_eq] at hK_inv
  have hK_tr : (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace =
      if s = 0 then 0 else (t / s) * (s / (s + lam)) ^ 2 := by
    let Rv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ v i * v j
    have hRv2 : Rv * Rv = (v ⬝ᵥ v) • Rv := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Rv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hQRv : (Q * Rv).trace = w ⬝ᵥ w := by
      have hqvv : ∀ i, (Q * Rv) i i = v i * w i := fun i ↦ by
        rw [Matrix.mul_apply]
        calc ∑ k : Fin n, Q i k * Rv k i
            = ∑ k : Fin n, Q i k * (v k * v i) := rfl
          _ = v i * ∑ k : Fin n, Q i k * v k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = v i * w i := congrArg (v i * ·) (congrFun hQv i)
      simp only [Matrix.trace, Matrix.diag, hqvv]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      have hvw : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), v i * w i = b ^ 2 := fun i hi ↦ by
        simp [v, w, Finset.ne_of_mem_erase hi, sq]
      have heq0 : w ⟨0, hn⟩ = 0 := by simp [w]
      rw [heq0, mul_zero, zero_add]
      rw [Finset.sum_congr rfl hvw, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one, hww]
    have hK_prod : K * (K + lam • 1)⁻¹ = ((n : ℝ)⁻¹ / (s + lam)) • Rv := by
      rw [hK_inv, hK_eq]
      change ((n : ℝ)⁻¹ • Rv) * (lam⁻¹ • 1 - ((n : ℝ)⁻¹ / (lam * (lam + s))) • Rv) =
        ((n : ℝ)⁻¹ / (s + lam)) • Rv
      rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, hRv2, smul_smul, smul_smul, smul_smul, ← sub_smul]
      congr 1
      have hs0 : 0 ≤ s := by
        dsimp only [s]
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
        positivity
      have hs_ne : s + lam ≠ 0 := by linarith
      rw [hvv]
      have hv_mul : a ^ 2 + ((n : ℝ) - 1) * b ^ 2 = (n : ℝ) * s := by
        dsimp only [s]; field_simp [hn_pos.ne']
      rw [hv_mul, add_comm lam s]
      simp_rw [inv_eq_one_div]
      field_simp [hn_pos.ne', hlam.ne', hs_ne]
      ring
    have hM2 : Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2 = Q * (K * (K + lam • 1)⁻¹) ^ 2 := by
      have hK_psd : K.PosSemidef := kernelMatrix_posSemidef H X0
      rw [mul_add_smul_inv_sq_eq hK_psd hlam, Matrix.mul_assoc]
    rw [hM2, hK_prod, sq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hRv2, smul_smul, Matrix.trace_smul,
      smul_eq_mul, hQRv, hww, hvv]
    have hw_mul : ((n : ℝ) - 1) * b ^ 2 = (n : ℝ) * t := by
      dsimp only [t]; field_simp [hn_pos.ne']
    have hv_mul : a ^ 2 + ((n : ℝ) - 1) * b ^ 2 = (n : ℝ) * s := by
      dsimp only [s]; field_simp [hn_pos.ne']
    rw [hv_mul, hw_mul]
    simp_rw [inv_eq_one_div]
    split_ifs with hs0
    · simp [hs0]
    · have hs_ne : s + lam ≠ 0 := by
        have hsnn : 0 ≤ s := by
          dsimp only [s]
          have : (0 : ℝ) ≤ (n : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          positivity
        linarith
      field_simp [hn_pos.ne', hs0, hs_ne]
  exact ⟨hX_inj, hV_tr, hK_tr⟩

/-- **Erratum E4 (`main.tex` l. 1337, stated Lemma 5 `lem_var_com`)**: with `n = 82, d = 1, σ = 1,
λ = 162 / 41`, `X = (1, 0, …, 0)`, and `K(x, y) = (1 + 17 x₀)(1 + 17 y₀)`,
`Tr(Q_X K^2 K_λ^{-2}) = 5 / 81 > 1 / 25 + 1 / 82 = Tr(V^2 V_λ^{-2}) + σ^2 d / n`. -/
theorem erratum_lem_var_com_stated_false :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ℝ)
      (X : Fin 82 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) (ε : Ω → Fin 82 → ℝ)
      (lam : ℝ),
      0 < lam ∧ IsZeroMeanVarNoise P ε 1 ∧ Function.Injective (designMatrix X).mulVec ∧
        let K := kernelMatrix H X
        let Q := projCompMatrix X
        let V := Q * K * Q
        ((V * (V + lam • 1)⁻¹) ^ 2).trace + 1 ^ 2 * ((1 : ℝ) / (82 : ℝ)) <
          (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace := by
  let _ := isProbabilityMeasure_coinMeasure
  let X0 : Fin 82 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
    fun i ↦ if i = ⟨0, by omega⟩ then ⟨WithLp.toLp 2 ![1], Set.mem_univ _⟩
      else ⟨WithLp.toLp 2 ![0], Set.mem_univ _⟩
  let φ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ :=
    fun x ↦ 1 + (18 - 1) * (x : EuclideanSpace ℝ (Fin 1)) 0
  let hk := TauCeti.posSemidef_of_inner_eq (𝕜 := ℝ) (Φ₀ := φ) fun _ _ ↦ rfl
  let _ := hk.rkhs
  obtain ⟨hX_inj, hV_tr, hK_tr⟩ := rankOne_kernel_proj_vars (n := 82) (by omega) X0
    (by simp [X0]) (fun i hi ↦ by dsimp only [X0]; exact ite_eq_right hi)
    18 1 (162 / 41) (by norm_num)
  refine ⟨Fin 82 → Bool, inferInstance, Measure.pi fun _ ↦ coinMeasure, inferInstance,
    hk.KolmogorovSpace, inferInstance, inferInstance, inferInstance, hk.rkhs,
    X0, rademacherNoise 82, 162 / 41, by norm_num, isZeroMeanVarNoise_rademacher 82,
    hX_inj, ?_⟩
  dsimp only at hV_tr hK_tr ⊢
  rw [hV_tr, hK_tr]
  norm_num

/-- **Erratum E4 (`main.tex` l. 1348, proof of Lemma 5 `lem_var_com`)**: with `n = 2, d = 1, σ = 1,
λ = 2`, `X = (1, 0)`, and `K(x, y) = (4 + 6 x₀)(4 + 6 y₀)`,
`Tr(V^2 V_λ^{-2}) = 16 / 25 > 29 / 225 + 1 / 2 = Tr(Q_X K^2 K_λ^{-2}) + σ^2 d / n`, showing the
unscaled `+ d` in `akrr_var_le_twoStep_var_add_dim` is sharp and cannot carry `σ^2 / n`. -/
theorem erratum_lem_var_com_proof_false :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ℝ)
      (X : Fin 2 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) (ε : Ω → Fin 2 → ℝ)
      (lam : ℝ),
      0 < lam ∧ IsZeroMeanVarNoise P ε 1 ∧ Function.Injective (designMatrix X).mulVec ∧
        let K := kernelMatrix H X
        let Q := projCompMatrix X
        let V := Q * K * Q
        (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace + 1 ^ 2 * ((1 : ℝ) / (2 : ℝ)) <
          ((V * (V + lam • 1)⁻¹) ^ 2).trace := by
  let _ := isProbabilityMeasure_coinMeasure
  let X0 : Fin 2 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
    fun i ↦ if i = ⟨0, Nat.zero_lt_two⟩ then ⟨WithLp.toLp 2 ![1], Set.mem_univ _⟩
      else ⟨WithLp.toLp 2 ![0], Set.mem_univ _⟩
  let φ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ :=
    fun x ↦ 4 + (10 - 4) * (x : EuclideanSpace ℝ (Fin 1)) 0
  let hk := TauCeti.posSemidef_of_inner_eq (𝕜 := ℝ) (Φ₀ := φ) fun _ _ ↦ rfl
  let _ := hk.rkhs
  obtain ⟨hX_inj, hV_tr, hK_tr⟩ := rankOne_kernel_proj_vars (n := 2) Nat.zero_lt_two X0
    (by simp [X0]) (fun i hi ↦ by dsimp only [X0]; exact ite_eq_right hi) 10 4 2 zero_lt_two
  refine ⟨Fin 2 → Bool, inferInstance, Measure.pi fun _ ↦ coinMeasure, inferInstance,
    hk.KolmogorovSpace, inferInstance, inferInstance, inferInstance, hk.rkhs,
    X0, rademacherNoise 2, 2, zero_lt_two, isZeroMeanVarNoise_rademacher 2, hX_inj, ?_⟩
  dsimp only at hV_tr hK_tr ⊢
  rw [hV_tr, hK_tr]
  norm_num

end Erratum4

/-! ### E5: Ridge projection identities (`main.tex` ll. 1604–1605 and 1634) -/

section Erratum5

private def e5X : Fin 2 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
  | 0 => ⟨WithLp.toLp 2 ![1], Set.mem_univ _⟩
  | 1 => ⟨WithLp.toLp 2 ![-1], Set.mem_univ _⟩

private lemma e5X_injective : Function.Injective (designMatrix e5X).mulVec := by
  intro v w hvw
  have h0 := congrFun hvw 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, designMatrix_apply,
    e5X, Matrix.cons_val_zero, one_mul] at h0
  ext i
  fin_cases i
  exact h0

private def e5Feature (x : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) : ℝ :=
  (x : EuclideanSpace ℝ (Fin 1)) 0

private lemma posSemidef_e5Kernel :
    Matrix.PosSemidef (fun x y : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ↦
      e5Feature x * e5Feature y) :=
  TauCeti.posSemidef_of_inner_eq (Φ₀ := e5Feature) fun _ _ ↦ by
    rw [real_inner_eq_re_inner, mul_comm]; rfl

/-- **Erratum E5 (`main.tex` ll. 1604–1605, 1634, Lemma 7 `lem_rem_Q_PQ_lbd_ridge`)**: for
`n = 2, d = 1, μ = 1, λ = 1`, `X = (1, -1)` (distinct full-rank points), and `K(x, y) = x₀ y₀`,
because `Q_μ^2 ≠ Q_μ`, all three identities
`Q_μ P_{μ,λ} = Ṽ Ṽ_λ⁻¹`, `Q_μ Q_{μ,λ} = λ Q_μ Ṽ_λ⁻¹ Q_μ`, and
`Tr((Q_μ P_{μ,λ})^2) = Tr(Ṽ^2 Ṽ_λ^{-2})` fail (`1/12 ≠ 1/10`, `2/3 ≠ 3/5`, `1/36 ≠ 1/25`). -/
theorem erratum_ridge_projComp_identities_false :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ℝ)
      (X : Fin 2 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))),
      Function.Injective (designMatrix X).mulVec ∧
        let K := kernelMatrix H X
        let Q := ridgeCompMatrix X 1
        let P_ml := K * (Q * K + (1 : ℝ) • 1)⁻¹ * Q
        let Q_ml := 1 - P_ml
        let Vt := Q * K * Q
        Q * P_ml ≠ Vt * (Vt + (1 : ℝ) • 1)⁻¹ ∧
          Q * Q_ml ≠ (1 : ℝ) • (Q * (Vt + (1 : ℝ) • 1)⁻¹ * Q) ∧
          ((Q * P_ml) ^ 2).trace ≠ ((Vt * (Vt + (1 : ℝ) • 1)⁻¹) ^ 2).trace := by
  let hk := posSemidef_e5Kernel
  let _ := hk.rkhs
  let H := hk.KolmogorovSpace
  have hQ : ridgeCompMatrix e5X 1 = Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]] := by
    have hG : ProbabilityTheory.gramMatrix (designMatrix e5X) + (2 : ℝ) • 1 =
        Matrix.of ![![4]] := by
      ext i j; fin_cases i; fin_cases j
      simp [ProbabilityTheory.gramMatrix_def, Matrix.mul_apply, e5X]; norm_num
    have hG_inv :
        (ProbabilityTheory.gramMatrix (designMatrix e5X) + (((2 : ℕ) : ℝ) * 1) • 1)⁻¹ =
        Matrix.of ![![1 / 4]] := by
      rw [show (((2 : ℕ) : ℝ) * 1 : ℝ) = 2 by norm_num, hG]
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    dsimp only [ridgeCompMatrix_def, ridgeProjMatrix_def]
    rw [hG_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, e5X] <;> norm_num
  have hK : kernelMatrix H e5X = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    ext i j
    dsimp only [H]
    rw [kernelMatrix_apply, hk.rkhs_kernel_one]
    fin_cases i <;> fin_cases j <;>
      simp [e5Feature, e5X] <;> norm_num
  have hQK_inv : (ridgeCompMatrix e5X 1 * kernelMatrix H e5X + (1 : ℝ) • 1)⁻¹ =
      Matrix.of ![![5 / 6, 1 / 6], ![1 / 6, 5 / 6]] := by
    apply Matrix.inv_eq_right_inv
    rw [hQ, hK]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> norm_num
  have hVt : ridgeCompMatrix e5X 1 * kernelMatrix H e5X * ridgeCompMatrix e5X 1 =
      Matrix.of ![![1 / 8, -1 / 8], ![-1 / 8, 1 / 8]] := by
    rw [hQ, hK]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> norm_num
  have hVt_inv : (ridgeCompMatrix e5X 1 * kernelMatrix H e5X * ridgeCompMatrix e5X 1 +
      (1 : ℝ) • 1)⁻¹ = Matrix.of ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]] := by
    apply Matrix.inv_eq_right_inv
    rw [hVt]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> norm_num
  have hQP : ridgeCompMatrix e5X 1 *
      (kernelMatrix H e5X * (ridgeCompMatrix e5X 1 * kernelMatrix H e5X + (1 : ℝ) • 1)⁻¹ *
        ridgeCompMatrix e5X 1) =
      Matrix.of ![![1 / 12, -1 / 12], ![-1 / 12, 1 / 12]] := by
    rw [hQK_inv, hQ, hK]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> norm_num
  have hVt_M : (ridgeCompMatrix e5X 1 * kernelMatrix H e5X * ridgeCompMatrix e5X 1) *
      (ridgeCompMatrix e5X 1 * kernelMatrix H e5X * ridgeCompMatrix e5X 1 + (1 : ℝ) • 1)⁻¹ =
      Matrix.of ![![1 / 10, -1 / 10], ![-1 / 10, 1 / 10]] := by
    rw [hVt_inv, hVt]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> norm_num
  refine ⟨H, inferInstance, inferInstance, inferInstance, hk.rkhs, e5X, e5X_injective, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hQP, hVt_M] at h00
    norm_num at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have hQQ1 : (ridgeCompMatrix e5X 1 *
        (1 - kernelMatrix H e5X * (ridgeCompMatrix e5X 1 * kernelMatrix H e5X + (1 : ℝ) • 1)⁻¹ *
          ridgeCompMatrix e5X 1)) 0 0 = 2 / 3 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hQP, hQ]
      simp
      norm_num
    have hQQ2 : ((1 : ℝ) • (ridgeCompMatrix e5X 1 *
        (ridgeCompMatrix e5X 1 * kernelMatrix H e5X * ridgeCompMatrix e5X 1 + (1 : ℝ) • 1)⁻¹ *
        ridgeCompMatrix e5X 1)) 0 0 = 3 / 5 := by
      rw [hVt_inv, hQ]
      simp
      norm_num
    linarith
  · rw [hQP, hVt_M]
    simp [sq, Matrix.trace]
    norm_num

end Erratum5

end Papers.arxiv_2605_11806
