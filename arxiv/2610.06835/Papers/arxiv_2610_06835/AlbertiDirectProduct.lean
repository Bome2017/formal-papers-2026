module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.AlbertiAdversaryDuality
import Papers.arxiv_2610_06835.DistributionalXOR
import Papers.arxiv_2610_06835.Composition

/-!
# Sections 9.1.2 & 9.2: Query Bounds and Direct Product Theorem

This module formalizes Propositions 9.3, 9.4, and Theorem 9.5 of arXiv:2610.06835:

- `aadv_le_distQueryComplexity` & `aadv_query_bounds` (`prop:aadv-lowerbound`,
  `prop:aadv-upperbound`): for `0 < β < α < 1`,
  `((α - β) / (10 α log₂(2(1 - β) / (α - β)))) · Q_{1-β}^μ(f) ≤ AAdv_α^μ(f) ≤ Q_{1-α}^μ(f)`,
  with the right-hand inequality also holding for `α = 1`.
- `aadv_direct_product` (`prop:aadv-direct-product`): exact direct product identity
  `AAdv_{α^k}^{μ^{⊗ k}}(f^{⊗ k}) = k · AAdv_α^μ(f)` for `α ∈ (0, 1]` and `k ≥ 1`.
- `direct_product_distributional_query` (`thm:direct-product-distributional-query`):
  direct product theorem for distributional quantum query complexity,
  `Q_{1-α^k}^{μ^{⊗ k}}(f^{⊗ k}) ≥ (k (α - β) / (10 α log₂(2(1 - β) / (α - β)))) · Q_{1-β}^μ(f)`.
-/

namespace Papers.arxiv_2610_06835

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder

public section

/-! ### Proposition 9.3 (`prop:aadv-lowerbound`, `prop:aadv-upperbound`) -/

section AAdvQueryBounds

/-- Right-hand inequality of Proposition 9.3 (`prop:aadv-lowerbound`): for any `α ∈ (0, 1]`,
`albertiAdv inp f μ α ≤ distQueryComplexity inp f μ (1 - α)`. -/
theorem aadv_le_distQueryComplexity {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    albertiAdv inp f μ α ≤ (distQueryComplexity inp f μ (1 - α) : ℝ) := by
  have hε1 : 1 - α < 1 := by linarith
  -- Existence of a feasible algorithm (at most `card ι` queries)
  have hfeas : ∃ T : ℕ, ComputesWithError inp f μ (1 - α) T := by
    refine ⟨Fintype.card ι, (computesWithError_iff_exists_validGram hμ hε1 _).mpr ?_⟩
    have h1_mem : (1 : Matrix Dom Dom ℂ) ∈ witnessSet f μ := one_mem_witnessSet hμ hnonempty
    have h1_gram : IsGramMatrix (1 : Matrix Dom Dom ℂ) := ⟨Matrix.PosSemidef.one, fun _ => by simp⟩
    have h1_valid : (1 : Matrix Dom Dom ℂ) ∈ validGramSet f μ (1 - α) := by
      refine ⟨h1_gram, 1, h1_mem, ?_⟩
      have hpsd : ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ).PosSemidef :=
        Matrix.PosSemidef.one.hadamard (distProj_posSemidef μ)
      have hself : rootFidelity ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ)
          ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ) = 1 := by
        unfold rootFidelity
        rw [CFC.sqrt_mul_sqrt_self _ hpsd.nonneg, PosSemidef.traceNorm_eq_trace_re hpsd,
          witnessSet_trace_distProj h1_mem, Complex.one_re]
      rw [hself]
      have hsub : 1 - (1 - α) = α := by ring
      rw [hsub]
      exact Real.sqrt_le_one.mpr hα1
    exact ⟨1, h1_valid, canConvert_allOnes_one_of_injective hinj⟩
  have hmem : ComputesWithError inp f μ (1 - α) (distQueryComplexity inp f μ (1 - α)) :=
    Nat.sInf_mem (s := {T : ℕ | ComputesWithError inp f μ (1 - α) T}) hfeas
  obtain ⟨Ψ, hΨ_valid, hConv⟩ := (computesWithError_iff_exists_validGram hμ hε1 _).mp hmem
  obtain ⟨hΨ_gram, W, hW_mem, hF⟩ := hΨ_valid
  have hF' : Real.sqrt α ≤ rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ) := by
    have hsub : 1 - (1 - α) = α := by ring
    rwa [hsub, rootFidelity_symm] at hF
  have hlb : distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) ≤
      ((distQueryComplexity inp f μ (1 - α) : ℝ) : EReal) := by
    simpa using filtered_delta2_lowerbound hμ (witnessSet_posSemidef hW_mem)
      (witnessSet_trace_distProj hW_mem) hα0 hα1 hΨ_gram hF' hConv
  have hale := (coe_albertiAdv_le_distDelta2 hinj hnonempty hμ hα0 hα1 hW_mem).trans hlb
  exact EReal.coe_le_coe_iff.mp hale

/-- Proposition 9.3 (`prop:aadv-lowerbound`, `prop:aadv-upperbound`): two-sided query complexity
characterization of the Alberti adversary measure for `0 < β < α < 1`. -/
theorem aadv_query_bounds {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {α β : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1) :
    ((α - β) / (10 * α * Real.logb 2 (2 * (1 - β) / (α - β)))) *
        (distQueryComplexity inp f μ (1 - β) : ℝ) ≤
      albertiAdv inp f μ α ∧
    albertiAdv inp f μ α ≤ (distQueryComplexity inp f μ (1 - α) : ℝ) := by
  have hα0 : 0 < α := lt_trans hβ0 hβα
  refine ⟨?_, aadv_le_distQueryComplexity hinj hnonempty hμ hα0 (le_of_lt hα1)⟩
  obtain ⟨W, hW_supp, hW_eq⟩ := albertiAdv_attained hinj hnonempty hμ hα0 (le_of_lt hα1)
  have hW_mem : W ∈ witnessSet f μ := hW_supp.1
  have hfin : distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W) < ⊤ := by
    rw [hW_eq]; exact EReal.coe_lt_top _
  obtain ⟨Ψ, T, hΨ_gram, hFβ, hConv, hT_le⟩ := filtered_delta2_upperbound hμ
    (witnessSet_posSemidef hW_mem) (witnessSet_trace_distProj hW_mem) hβ0 hβα hα1 hfin
  have htoReal : (distDelta2 inp μ (allOnes Dom) (((α⁻¹ : ℝ) : ℂ) • W)).toReal =
      albertiAdv inp f μ α := by
    rw [hW_eq, EReal.toReal_coe]
  rw [htoReal] at hT_le
  have hΨ_valid : Ψ ∈ validGramSet f μ (1 - β) := by
    refine ⟨hΨ_gram, W, hW_mem, ?_⟩
    have hsub : 1 - (1 - β) = β := by ring
    rwa [hsub, rootFidelity_symm]
  have hcomp : ComputesWithError inp f μ (1 - β) T :=
    (computesWithError_iff_exists_validGram hμ (by linarith : 1 - β < 1) T).mpr
      ⟨Ψ, hΨ_valid, hConv⟩
  have hQ_le_T : (distQueryComplexity inp f μ (1 - β) : ℝ) ≤ (T : ℝ) :=
    Nat.cast_le.mpr (Nat.sInf_le (s := {t : ℕ | ComputesWithError inp f μ (1 - β) t}) hcomp)
  have hQ_le : (distQueryComplexity inp f μ (1 - β) : ℝ) ≤
      (10 * α / (α - β)) * Real.logb 2 (2 * (1 - β) / (α - β)) * albertiAdv inp f μ α :=
    hQ_le_T.trans hT_le
  have hR_ge2 : 2 ≤ 2 * (1 - β) / (α - β) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hlog_pos : 0 < Real.logb 2 (2 * (1 - β) / (α - β)) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hden_pos : 0 < 10 * α * Real.logb 2 (2 * (1 - β) / (α - β)) := by positivity
  have hfac_pos : 0 < (α - β) / (10 * α * Real.logb 2 (2 * (1 - β) / (α - β))) :=
    div_pos (by linarith) hden_pos
  have hmul := mul_le_mul_of_nonneg_left hQ_le (le_of_lt hfac_pos)
  have hcancel : (α - β) / (10 * α * Real.logb 2 (2 * (1 - β) / (α - β))) *
      ((10 * α / (α - β)) * Real.logb 2 (2 * (1 - β) / (α - β)) * albertiAdv inp f μ α) =
      albertiAdv inp f μ α := by
    have h1 : α - β ≠ 0 := by linarith
    have h2 : α ≠ 0 := ne_of_gt hα0
    have h3 : Real.logb 2 (2 * (1 - β) / (α - β)) ≠ 0 := ne_of_gt hlog_pos
    field_simp
  rwa [hcancel] at hmul

end AAdvQueryBounds

/-! ### Tensor helpers for Proposition 9.4 (`prop:aadv-direct-product`) -/

section TensorHelpers

/-- If `W ∈ witnessSet f μ`, then `W^{⊗ k} ∈ witnessSet (prodSearchProblem k f)
(prodProbDist k μ)`. -/
lemma matTensorPow_mem_witnessSet {Dom Ω : Type*} [Fintype Dom] [Fintype Ω]
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {W : Matrix Dom Dom ℂ} (hW : W ∈ witnessSet f μ) (k : ℕ) :
    matTensorPow k W ∈ witnessSet (prodSearchProblem k f) (prodProbDist k μ) := by
  obtain ⟨Ws, hWs_psd, hWs_zero, hWs_sum, hW_tr⟩ := hW
  refine ⟨fun s : Fin k → Ω => matTensor (fun i : Fin k => Ws (s i)),
    fun s => matTensor_posSemidef fun i => hWs_psd (s i),
    fun s x hs => ?_, ?_, ?_⟩
  · simp only [prodSearchProblem_apply, not_forall] at hs
    obtain ⟨i, hi⟩ := hs
    simp only [matTensor_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hWs_zero (s i) (x i) hi)
  · ext x y
    simp only [Matrix.sum_apply, matTensor_apply, matTensorPow_apply]
    have hps : ∑ c : Fin k → Ω, ∏ i : Fin k, Ws (c i) (x i) (y i) =
        ∏ i : Fin k, ∑ s : Ω, Ws s (x i) (y i) :=
      (Fintype.prod_sum (fun i s => Ws s (x i) (y i))).symm
    rw [hps]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hxy := congr_fun (congr_fun hWs_sum (x i)) (y i)
    simpa [Matrix.sum_apply] using hxy
  · rw [distProj_prodProbDist hμ k, ← matTensorPow_hadamard, matTensorPow_def, matTensor_trace,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hW_tr, one_pow]

/-- The answer projector of `prodSearchProblem k f` factors as a `k`-fold tensor product. -/
lemma answerProj_prodSearchProblem {Dom Ω : Type*} [DecidableEq Dom]
    (f : Dom → Set Ω) (k : ℕ) (s : Fin k → Ω) :
    answerProj (prodSearchProblem k f) s = matTensor (fun i : Fin k => answerProj f (s i)) := by
  classical
  ext x y
  simp only [answerProj_apply, matTensor_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, prodSearchProblem_apply]
    by_cases hall : ∀ i : Fin k, s i ∈ f (x i)
    · simp [hall]
    · simp only [hall, ↓reduceIte]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- Monotonicity of finite tensor products of positive semidefinite matrices:
if `0 ≤ A i ≤ B i` for every `i : Fin k`, then `matTensor A ≤ matTensor B`. -/
lemma matTensor_mono_of_posSemidef {Dom : Type*} [Finite Dom] {k : ℕ}
    {A B : Fin k → Matrix Dom Dom ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hle : ∀ i, A i ≤ B i) :
    matTensor A ≤ matTensor B := by
  classical
  have hB : ∀ i, (B i).PosSemidef := fun i =>
    (hA i).add (Matrix.le_iff.mp (hle i)) |> fun h => by simpa [add_sub_cancel] using h
  let C : ℕ → Matrix (Fin k → Dom) (Fin k → Dom) ℂ :=
    fun j => matTensor (fun i : Fin k => if i.val < j then B i else A i)
  have hC0 : C 0 = matTensor A := by
    ext x y; simp [C, matTensor_apply]
  have hCk : C k = matTensor B := by
    ext x y; simp [C, matTensor_apply]
  have hstep : ∀ j ∈ Finset.range k, (C (j + 1) - C j).PosSemidef := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    let j0 : Fin k := ⟨j, hjk⟩
    have hdiff : C (j + 1) - C j =
        matTensor (fun i : Fin k =>
          if i = j0 then B j0 - A j0 else if i.val < j then B i else A i) := by
      ext x y
      simp only [C, Matrix.sub_apply, matTensor_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      have hprod1 : ∏ i ∈ Finset.univ.erase j0,
            (if i.val < j + 1 then B i else A i) (x i) (y i) =
          ∏ i ∈ Finset.univ.erase j0,
            (if i.val < j then B i else A i) (x i) (y i) :=
        Finset.prod_congr rfl fun i hi => by
          by_cases h1 : i.val < j + 1
          · by_cases h2 : i.val < j
            · simp [h1, h2]
            · have hne : i.val ≠ j := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              omega
          · have h2 : ¬ i.val < j := by omega
            simp [h1, h2]
      have hprod2 : ∏ i ∈ Finset.univ.erase j0,
            (if i = j0 then B j0 - A j0 else if i.val < j then B i else A i) (x i) (y i) =
          ∏ i ∈ Finset.univ.erase j0,
            (if i.val < j then B i else A i) (x i) (y i) :=
        Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ j0 := (Finset.mem_erase.mp hi).1
          simp [hne]
      rw [hprod1, hprod2]
      simp [j0, sub_mul]
    rw [hdiff]
    refine matTensor_posSemidef fun i => ?_
    split_ifs
    · exact Matrix.le_iff.mp (hle j0)
    · exact hB i
    · exact hA i
  rw [Matrix.le_iff, ← hC0, ← hCk, ← Finset.sum_range_sub C k]
  have hsum_psd : ∀ s : Finset ℕ, (∀ j ∈ s, (C (j + 1) - C j).PosSemidef) →
      (∑ j ∈ s, (C (j + 1) - C j)).PosSemidef := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simpa using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self _ _)).add
        (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
  exact hsum_psd (Finset.range k) hstep

/-- The `k`-th tensor power of a positive definite matrix is positive definite. -/
lemma matTensorPow_posDef {Dom : Type*} [Finite Dom]
    {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef) (k : ℕ) :
    (matTensorPow k Γ).PosDef := by
  classical
  have : Fintype Dom := Fintype.ofFinite Dom
  let U : Matrix Dom Dom ℂ := (hΓ.isHermitian.eigenvectorUnitary : Matrix Dom Dom ℂ)
  let ev : Dom → ℝ := hΓ.isHermitian.eigenvalues
  let D : Matrix Dom Dom ℂ := Matrix.diagonal (fun x => (ev x : ℂ))
  have hspec : Γ = U * D * Uᴴ := by
    have h := hΓ.isHermitian.spectral_theorem
    have hD : Matrix.diagonal (Complex.ofReal ∘ ev) = D := rfl
    simpa [U, hD, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc] using h
  have hU_unit : Uᴴ * U = 1 :=
    (Unitary.mem_iff.mp hΓ.isHermitian.eigenvectorUnitary.2).1
  let Uk : Matrix (Fin k → Dom) (Fin k → Dom) ℂ := matTensorPow k U
  let Dk : Matrix (Fin k → Dom) (Fin k → Dom) ℂ := matTensorPow k D
  have hUk_unit : Ukᴴ * Uk = 1 := by
    simp only [Uk, matTensorPow_def, matTensor_conjTranspose, matTensor_mul]
    have h1 : (fun _ : Fin k => Uᴴ * U) = (fun _ : Fin k => (1 : Matrix Dom Dom ℂ)) := by
      funext _; exact hU_unit
    rw [h1, matTensor_one]
  have hΓk_eq : matTensorPow k Γ = Uk * Dk * Ukᴴ := by
    simp only [Uk, Dk, matTensorPow_def, matTensor_conjTranspose, matTensor_mul]
    congr 1; funext _; exact hspec
  have hDk_diag : Dk = Matrix.diagonal (fun x : Fin k →
    Dom => ((∏ i : Fin k, ev (x i) : ℝ) : ℂ)) := by
    ext x y
    simp only [Dk, D, matTensorPow_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp [Complex.ofReal_prod]
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ i : Fin k, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hDk_pd : Dk.PosDef := by
    rw [hDk_diag, Matrix.posDef_diagonal_iff]
    intro x
    exact Complex.zero_lt_real.mpr (Finset.prod_pos fun i _ => hΓ.eigenvalues_pos (x i))
  rw [hΓk_eq]
  have hUk_inj : Function.Injective Ukᴴ.mulVec := by
    intro v w hvw
    have h1 := congrArg Uk.mulVec hvw
    have hUk_unit' : Uk * Ukᴴ = 1 := by
      have hU' : U * Uᴴ = 1 :=
        (Unitary.mem_iff.mp hΓ.isHermitian.eigenvectorUnitary.2).2
      simp only [Uk, matTensorPow_def, matTensor_conjTranspose, matTensor_mul]
      have h2 : (fun _ : Fin k => U * Uᴴ) = (fun _ : Fin k => (1 : Matrix Dom Dom ℂ)) := by
        funext _; exact hU'
      rw [h2, matTensor_one]
    simpa [Matrix.mulVec_mulVec, hUk_unit'] using h1
  simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
    hDk_pd.conjTranspose_mul_mul_same hUk_inj

/-- Helper: `hsInnerRe (matTensorPow k Γ) (distProj (prodProbDist k μ)) =
(hsInnerRe Γ (distProj μ)) ^ k` for any positive semidefinite `Γ`. -/
lemma hsInnerRe_matTensorPow_distProj {Dom : Type*} [Fintype Dom]
    {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosSemidef) {μ : Dom → ℝ} (hμ : ∀ x, 0 ≤ μ x) (k : ℕ) :
    hsInnerRe (matTensorPow k Γ) (distProj (prodProbDist k μ)) =
      (hsInnerRe Γ (distProj μ)) ^ k := by
  have hhs : hsInner (matTensorPow k Γ) (distProj (prodProbDist k μ)) =
      (hsInner Γ (distProj μ)) ^ k := by
    rw [distProj_prodProbDist hμ k, hsInner_def, hsInner_def, matTensorPow_def,
      matTensor_conjTranspose,
      matTensorPow_def, matTensor_mul, matTensor_trace, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have him : (hsInner Γ (distProj μ)).im = 0 := by
    have hconj : star (hsInner Γ (distProj μ)) = hsInner Γ (distProj μ) := by
      rw [hsInner_conj_symm, hsInner_def, hsInner_def, hΓ.isHermitian.eq,
        (distProj_posSemidef μ).isHermitian.eq, Matrix.trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp hconj
  have hreal : hsInner Γ (distProj μ) = ((hsInner Γ (distProj μ)).re : ℂ) :=
    Complex.ext rfl (by simpa using him)
  simp only [hsInnerRe_def]
  conv_lhs => rw [hhs, hreal, ← Complex.ofReal_pow]
  rw [Complex.ofReal_re]

/-- Key invariance for Proposition 9.4 (Claim (ii)): for `k ≥ 1` and `Γ ≻ 0`,
`maxSignDmax (prodInp k inp) (matTensorPow k Γ) = maxSignDmax inp Γ`. -/
lemma maxSignDmax_matTensorPow {Dom ι : Type*} [Finite Dom] [Nonempty Dom]
    [Fintype ι] (inp : Dom → ι → Bool) {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.PosDef)
    {k : ℕ} (hk : 1 ≤ k) :
    maxSignDmax (prodInp k inp) (matTensorPow k Γ) = maxSignDmax inp Γ := by
  classical
  have : Fintype Dom := Fintype.ofFinite Dom
  have hΓk : (matTensorPow k Γ).PosDef := matTensorPow_posDef hΓ k
  have hne : Nonempty (Fin k → Dom) := inferInstance
  -- Factor (Γ^{⊗ k} ⊙ S_{ℓ,j}) and c • Γ^{⊗ k} - Γ^{⊗ k} ⊙ S_{ℓ,j}
  have hdiff_factor : ∀ (c : ℝ) (ℓ : Fin k) (j : ι),
      (c : ℂ) • matTensorPow k Γ - matTensorPow k Γ ⊙ signFilterMat (prodInp k inp) (ℓ, j) =
        matTensor (fun i : Fin k =>
          if i = ℓ then (c : ℂ) • Γ - Γ ⊙ signFilterMat inp j else Γ) := by
    intro c ℓ j
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply, matTensorPow_apply,
      matTensor_apply, signFilterMat_prodInp, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
    have hprod_S : ∏ i ∈ Finset.univ.erase ℓ,
          (if i = ℓ then signFilterMat inp j else allOnes Dom) (x i) (y i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne' : i ≠ ℓ := (Finset.mem_erase.mp hi).1
        simp [hne', allOnes_apply]
    have hprod_R : ∏ i ∈ Finset.univ.erase ℓ,
          (if i = ℓ then (c : ℂ) • Γ - Γ ⊙ signFilterMat inp j else Γ) (x i) (y i) =
        ∏ i ∈ Finset.univ.erase ℓ, Γ (x i) (y i) :=
      Finset.prod_congr rfl fun i hi => by
        have hne' : i ≠ ℓ := (Finset.mem_erase.mp hi).1
        simp [hne']
    rw [hprod_S, hprod_R, mul_one]
    simp only [↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul]
    ring
  refine le_antisymm ?_ ?_
  · -- Direction ≤
    let c : ℝ := Real.exp (maxSignDmax inp Γ)
    have hc1 : 1 ≤ c := Real.one_le_exp (maxSignDmax_nonneg inp hΓ)
    have hle_i : ∀ j : ι, Γ ⊙ signFilterMat inp j ≤ (c : ℂ) • Γ :=
      (maxSignDmax_le_log_iff inp hΓ hc1).mp (by simp [c])
    rw [show maxSignDmax inp Γ = Real.log c by simp [c],
      maxSignDmax_le_log_iff (prodInp k inp) hΓk hc1]
    rintro ⟨ℓ, j⟩
    rw [Matrix.le_iff, hdiff_factor c ℓ j]
    refine matTensor_posSemidef fun i => ?_
    split_ifs
    · exact Matrix.le_iff.mp (hle_i j)
    · exact hΓ.posSemidef
  · -- Direction ≥
    let c' : ℝ := Real.exp (maxSignDmax (prodInp k inp) (matTensorPow k Γ))
    have hc'1 : 1 ≤ c' := Real.one_le_exp (maxSignDmax_nonneg (prodInp k inp) hΓk)
    have hle_prod : ∀ p : Fin k × ι,
        matTensorPow k Γ ⊙ signFilterMat (prodInp k inp) p ≤ (c' : ℂ) • matTensorPow k Γ :=
      (maxSignDmax_le_log_iff (prodInp k inp) hΓk hc'1).mp (by simp [c'])
    rw [show maxSignDmax (prodInp k inp) (matTensorPow k Γ) = Real.log c' by simp [c'],
      maxSignDmax_le_log_iff inp hΓ hc'1]
    intro j
    let ℓ : Fin k := ⟨0, hk⟩
    have hpsd_prod : (matTensor (fun i : Fin k =>
        if i = ℓ then (c' : ℂ) • Γ - Γ ⊙ signFilterMat inp j else Γ)).PosSemidef := by
      rw [← hdiff_factor c' ℓ j]
      exact Matrix.le_iff.mp (hle_prod (ℓ, j))
    -- Restrict to a single-coordinate slice at an arbitrary x₀ : Dom
    obtain ⟨x₀⟩ := ‹Nonempty Dom›
    have hdiag_pos : 0 < (Γ x₀ x₀).re := by
      have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hΓ).2 (x := Pi.single x₀ (1 : ℂ)) (by
        intro h0
        have := congr_fun h0 x₀
        simp at this)
      have heq : star (Pi.single x₀ (1 : ℂ)) ⬝ᵥ Γ *ᵥ Pi.single x₀ 1 = Γ x₀ x₀ := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [heq] at hq
      exact (Complex.zero_lt_real.mp (by
        have him : (Γ x₀ x₀).im = 0 := by
          have h := hΓ.isHermitian.apply x₀ x₀
          exact Complex.conj_eq_iff_im.mp h
        have hre : Γ x₀ x₀ = ((Γ x₀ x₀).re : ℂ) := Complex.ext rfl (by simpa using him)
        rwa [← hre]))
    have hdiag_real : Γ x₀ x₀ = ((Γ x₀ x₀).re : ℂ) := by
      have him : (Γ x₀ x₀).im = 0 := Complex.conj_eq_iff_im.mp (hΓ.isHermitian.apply x₀ x₀)
      exact Complex.ext rfl (by simpa using him)
    let M : Matrix Dom Dom ℂ := (c' : ℂ) • Γ - Γ ⊙ signFilterMat inp j
    have hM_herm : M.IsHermitian := by
      have hS_herm : (signFilterMat inp j).IsHermitian := by
        ext x y; by_cases h : inp x j = inp y j
        · simp [signFilterMat_apply, h, Eq.symm]
        · have h' : inp y j ≠ inp x j := Ne.symm h
          simp [signFilterMat_apply, h, h']
      have hhad_herm : (Γ ⊙ signFilterMat inp j).IsHermitian := by
        ext x y
        simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, star_mul']
        rw [hΓ.isHermitian.apply, hS_herm.apply, mul_comm]
      have hsmul_herm : ((c' : ℂ) • Γ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hΓ.isHermitian.eq]
      exact hsmul_herm.sub hhad_herm
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun v => ?_⟩
    -- Define slice vector w x = if (∀ i ≠ ℓ, x i = x₀) then v (x ℓ) else 0
    classical
    let w : (Fin k → Dom) → ℂ := fun x => if ∀ i ≠ ℓ, x i = x₀ then v (x ℓ) else 0
    have hq_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd_prod).2 w
    -- Compute star w ⬝ᵥ matTensor ... *ᵥ w = (Γ x₀ x₀)^(k - 1) * (star v ⬝ᵥ M *ᵥ v)
    let emb : Dom → (Fin k → Dom) := fun d i => if i = ℓ then d else x₀
    have hemb_inj : Function.Injective emb := fun d₁ d₂ h => by
      have := congr_fun h ℓ; simpa [emb] using this
    have hw_zero : ∀ x : Fin k → Dom, x ∉ Finset.univ.image emb → w x = 0 := by
      intro x hx
      have hnot : ¬ (∀ i ≠ ℓ, x i = x₀) := by
        intro hall
        apply hx
        refine Finset.mem_image.mpr ⟨x ℓ, Finset.mem_univ _, ?_⟩
        ext i; by_cases hi : i = ℓ
        · subst hi; simp [emb]
        · simp [emb, hi, hall i hi]
      simp [w, hnot]
    have hw_emb : ∀ d : Dom, w (emb d) = v d := fun d => by
      simp [w, emb]
    have hquad_eq : star w ⬝ᵥ
        (matTensor (fun i : Fin k => if i = ℓ then M else Γ)) *ᵥ w =
        (Γ x₀ x₀) ^ (k - 1) * (star v ⬝ᵥ M *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      have hsum_restrict : ∀ g : (Fin k → Dom) → ℂ,
          (∀ x ∉ Finset.univ.image emb, g x = 0) →
          ∑ x : Fin k → Dom, g x = ∑ d : Dom, g (emb d) := fun g hg => by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
          (fun x _ hx => hg x hx), Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      rw [hsum_restrict _ (fun x hx => by simp [hw_zero x hx])]
      have hinner : ∀ d : Dom,
          ∑ y : Fin k → Dom,
            matTensor (fun i : Fin k => if i = ℓ then M else Γ) (emb d) y * w y =
          (Γ x₀ x₀) ^ (k - 1) * ∑ e : Dom, M d e * v e := fun d => by
        rw [hsum_restrict _ (fun y hy => by simp [hw_zero y hy]), Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hw_emb e, matTensor_apply,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
        have hrest : ∏ i ∈ Finset.univ.erase ℓ,
              (if i = ℓ then M else Γ) (emb d i) (emb e i) = (Γ x₀ x₀) ^ (k - 1) := by
          have hcongr : ∏ i ∈ Finset.univ.erase ℓ,
                (if i = ℓ then M else Γ) (emb d i) (emb e i) =
              ∏ _i ∈ Finset.univ.erase ℓ, Γ x₀ x₀ :=
            Finset.prod_congr rfl fun i hi => by
              have hne' : i ≠ ℓ := (Finset.mem_erase.mp hi).1
              simp [hne', emb]
          rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ℓ),
            Finset.card_univ, Fintype.card_fin]
        rw [hrest]
        simp only [↓reduceIte, emb]
        ring
      simp_rw [hw_emb, hinner]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hquad_eq, hdiag_real, ← Complex.ofReal_pow] at hq_nn
    have hpow_pos : 0 < ((Γ x₀ x₀).re) ^ (k - 1) := pow_pos hdiag_pos (k - 1)
    have hq_real := Complex.le_def.mp hq_nn
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hq_real ⊢
    exact ⟨nonneg_of_mul_nonneg_right hq_real.1 hpow_pos,
      (mul_eq_zero.mp hq_real.2.symm).resolve_left (ne_of_gt hpow_pos) |>.symm⟩

end TensorHelpers

/-! ### Proposition 9.4 (`prop:aadv-direct-product`) & Theorem 9.5 -/

section DirectProduct

/-- Proposition 9.4 (`prop:aadv-direct-product`): the Alberti adversary measure satisfies an
exact direct-product identity `AAdv_{α^k}^{μ^{⊗ k}}(f^{⊗ k}) = k · AAdv_α^μ(f)`. -/
theorem aadv_direct_product {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Finite ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    albertiAdv (prodInp k inp) (prodSearchProblem k f) (prodProbDist k μ) (α ^ k) =
      (k : ℝ) * albertiAdv inp f μ α := by
  have : Fintype ι := Fintype.ofFinite ι
  have hDom_ne : Nonempty Dom := by
    by_contra h
    have h0 : ∑ x : Dom, μ x = 0 := Finset.sum_eq_zero fun x _ => (h ⟨x⟩).elim
    linarith [hμ.2]
  have hμk : IsProbDist (prodProbDist k μ) := prodProbDist_isProbDist hμ k
  have hinjk : Function.Injective (prodInp k inp) := prodInp_injective hinj k
  have hnonemptyk : ∀ x : Fin k → Dom, (prodSearchProblem k f x).Nonempty := fun x => by
    choose g hg using fun i => hnonempty (x i)
    exact ⟨g, hg⟩
  have hαk0 : 0 < α ^ k := pow_pos hα0 k
  have hαk1 : α ^ k ≤ 1 := pow_le_one₀ (le_of_lt hα0) hα1
  refine le_antisymm ?_ ?_
  · -- Direction ≤: lift an optimal witness W to W^{⊗ k}
    obtain ⟨W, hW_supp, hW_eq⟩ := albertiAdv_attained hinj hnonempty hμ hα0 hα1
    have hWk_mem : matTensorPow k W ∈
        witnessSet (prodSearchProblem k f) (prodProbDist k μ) :=
      matTensorPow_mem_witnessSet hμ.1 hW_supp.1 k
    have hle := coe_albertiAdv_le_distDelta2 hinjk hnonemptyk hμk hαk0 hαk1 hWk_mem
    have hsmul_pow : (((α ^ k)⁻¹ : ℝ) : ℂ) • matTensorPow k W =
        matTensorPow k (((α⁻¹ : ℝ) : ℂ) • W) := by
      rw [matTensorPow_smul, ← Complex.ofReal_pow, inv_pow]
    rw [← matTensorPow_allOnes k, hsmul_pow,
      distDelta2_tensorPow inp hμ.1 allOnes_posSemidef
        ((witnessSet_posSemidef hW_supp.1).smul
          (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hα0)))) hk,
      hW_eq] at hle
    have hmul_coe : (k : EReal) * (albertiAdv inp f μ α : EReal) =
        (((k : ℝ) * albertiAdv inp f μ α : ℝ) : EReal) := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul]
    rw [hmul_coe, EReal.coe_le_coe_iff] at hle
    exact hle
  · -- Direction ≥: lift dual certificates Γ ≻ 0 to Γ^{⊗ k} via Lemma 9.2
    rw [aadv_universal_hardness_cert hinj hnonempty hμ hα0 hα1]
    let S₁ : Set ℝ := {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ,
      Γ.PosDef ∧
      (∀ s : Ω, answerProj f s ≤ Γ) ∧
      v = if maxSignDmax inp Γ = 0 then 0
          else (Real.log α - Real.log (hsInnerRe Γ (distProj μ))) / maxSignDmax inp Γ}
    have hS₁_ne : S₁.Nonempty := by
      classical
      refine ⟨0, 1, Matrix.PosDef.one, fun s => ?_, by simp [maxSignDmax_one]⟩
      rw [Matrix.le_iff]
      have hrew : (1 : Matrix Dom Dom ℂ) - answerProj f s =
          Matrix.diagonal fun x => if s ∉ f x then (1 : ℂ) else 0 := by
        ext x y; by_cases hxy : x = y
        · subst hxy; by_cases hs : s ∈ f x <;> simp [answerProj_apply, hs]
        · simp [answerProj_apply, hxy]
      rw [hrew, Matrix.posSemidef_diagonal_iff]
      intro x; split_ifs <;> simp
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    rw [← le_div_iff₀' hk_pos]
    refine csSup_le hS₁_ne ?_
    rintro _ ⟨Γ, hΓ, hdom, rfl⟩
    rw [le_div_iff₀' hk_pos]
    have hΓk_pd : (matTensorPow k Γ).PosDef := matTensorPow_posDef hΓ k
    have hdomk : ∀ s : Fin k → Ω, answerProj (prodSearchProblem k f) s ≤ matTensorPow k Γ := by
      intro s
      rw [answerProj_prodSearchProblem, matTensorPow_def]
      refine matTensor_mono_of_posSemidef (fun i => ?_) (fun i => hdom (s i))
      rw [answerProj_def, Matrix.posSemidef_diagonal_iff]
      intro x; split_ifs <;> simp
    have hdual_k := le_albertiAdv_of_dual_cert hinjk hnonemptyk hμk hαk0 hαk1 hΓk_pd hdomk
    rw [maxSignDmax_matTensorPow inp hΓ hk,
      hsInnerRe_matTensorPow_distProj hΓ.posSemidef hμ.1 k] at hdual_k
    by_cases hd0 : maxSignDmax inp Γ = 0
    · simp only [hd0, ↓reduceIte, mul_zero] at hdual_k ⊢
      exact hdual_k
    · simp only [hd0, ↓reduceIte] at hdual_k ⊢
      have hμ_tr : (distProj μ).trace.re = 1 := by
        simp only [Matrix.trace, Matrix.diag, distProj_apply, Complex.re_sum]
        have h1 : ∑ x : Dom, ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ x) : ℂ)).re = ∑ x : Dom, μ x :=
          Finset.sum_congr rfl fun x _ => by
            rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt (hμ.1 x)]
        rw [h1, hμ.2]
      have hΓμ_pos : 0 < hsInnerRe Γ (distProj μ) :=
        (hsInnerRe_matLog_le_log hΓ (distProj_posSemidef μ) hμ_tr).1
      have hlog_eq : (Real.log (α ^ k) - Real.log (hsInnerRe Γ (distProj μ) ^ k)) /
            maxSignDmax inp Γ =
          (k : ℝ) * ((Real.log α - Real.log (hsInnerRe Γ (distProj μ))) / maxSignDmax inp Γ) := by
        rw [Real.log_pow, Real.log_pow]
        ring
      rwa [hlog_eq] at hdual_k

/-- Theorem 9.5 (`thm:direct-product-distributional-query`): direct-product theorem for
distributional quantum query complexity. -/
theorem direct_product_distributional_query {Dom ι Ω : Type*} [Fintype Dom]
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} (hnonempty : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {α β : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) * (α - β) / (10 * α * Real.logb 2 (2 * (1 - β) / (α - β)))) *
        (distQueryComplexity inp f μ (1 - β) : ℝ) ≤
      (distQueryComplexity (prodInp k inp) (prodSearchProblem k f) (prodProbDist k μ)
        (1 - α ^ k) : ℝ) := by
  classical
  have hα0 : 0 < α := lt_trans hβ0 hβα
  have hμk : IsProbDist (prodProbDist k μ) := prodProbDist_isProbDist hμ k
  have hinjk : Function.Injective (prodInp k inp) := prodInp_injective hinj k
  have hnonemptyk : ∀ x : Fin k → Dom, (prodSearchProblem k f x).Nonempty := fun x => by
    choose g hg using fun i => hnonempty (x i)
    exact ⟨g, hg⟩
  have h1 : albertiAdv (prodInp k inp) (prodSearchProblem k f) (prodProbDist k μ) (α ^ k) ≤
      (distQueryComplexity (prodInp k inp) (prodSearchProblem k f) (prodProbDist k μ)
        (1 - α ^ k) : ℝ) :=
    aadv_le_distQueryComplexity hinjk hnonemptyk hμk (pow_pos hα0 k)
      (pow_le_one₀ (le_of_lt hα0) (le_of_lt hα1))
  have h2 := aadv_direct_product hinj hnonempty hμ hα0 (le_of_lt hα1) hk
  have h3 := (aadv_query_bounds hinj hnonempty hμ hβ0 hβα hα1).1
  have hmul : (k : ℝ) *
      (((α - β) / (10 * α * Real.logb 2 (2 * (1 - β) / (α - β)))) *
        (distQueryComplexity inp f μ (1 - β) : ℝ)) ≤
      (k : ℝ) * albertiAdv inp f μ α :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
  have hrew : ((k : ℝ) * (α - β) / (10 * α * Real.logb 2 (2 * (1 - β) / (α - β)))) *
        (distQueryComplexity inp f μ (1 - β) : ℝ) =
      (k : ℝ) * (((α - β) / (10 * α * Real.logb 2 (2 * (1 - β) / (α - β)))) *
        (distQueryComplexity inp f μ (1 - β) : ℝ)) := by ring
  rw [hrew]
  exact hmul.trans (h2 ▸ h1)

end DirectProduct

end

/-! ### Joint non-vacuity sanity witnesses on concrete intended-domain problems -/

section SanityWitnesses

/-- Concrete 2-bit Boolean parity function on `Fin 2 → Bool`. -/
private def parity2 (x : Fin 2 → Bool) : Bool := xor (x 0) (x 1)

/-- Uniform distribution on `Fin 2 → Bool`. -/
private noncomputable def unif2 (_ : Fin 2 → Bool) : ℝ := (1 : ℝ) / 4

private lemma isProbDist_unif2 : IsProbDist unif2 := by
  refine ⟨fun _ => by norm_num [unif2], ?_⟩
  simp [unif2]

/-- Conditional uniform distribution on the 0-inputs of `parity2`. -/
private noncomputable def parity2Dist0 (x : Fin 2 → Bool) : ℝ :=
  if parity2 x = false then (1 : ℝ) / 2 else 0

/-- Conditional uniform distribution on the 1-inputs of `parity2`. -/
private noncomputable def parity2Dist1 (x : Fin 2 → Bool) : ℝ :=
  if parity2 x = true then (1 : ℝ) / 2 else 0

private lemma sum_fin2_bool (g : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, g x =
      g (fun _ => false) + g (fun i => decide (i = 0)) +
      g (fun i => decide (i = 1)) + g (fun _ => true) := by
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {fun _ => false, fun i => decide (i = 0), fun i => decide (i = 1), fun _ => true} := by
    ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : f 0 <;> cases h1 : f 1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  rw [huniv]
  have h1 : (fun _ : Fin 2 => false) ∉
      ({fun i => decide (i = 0), fun i => decide (i = 1), fun _ => true} :
        Finset (Fin 2 → Bool)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := congr_fun h 0; simp at this
    · have := congr_fun h 1; simp at this
    · have := congr_fun h 0; simp at this
  have h2 : (fun i : Fin 2 => decide (i = 0)) ∉
      ({fun i => decide (i = 1), fun _ => true} : Finset (Fin 2 → Bool)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congr_fun h 0; simp at this
    · have := congr_fun h 1; simp at this
  have h3 : (fun i : Fin 2 => decide (i = 1)) ∉
      ({fun _ => true} : Finset (Fin 2 → Bool)) := by
    simp only [Finset.mem_singleton]
    intro h; have := congr_fun h 0; simp at this
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  ring

private lemma isProbDist_parity2Dist0 : IsProbDist parity2Dist0 := by
  refine ⟨fun x => by unfold parity2Dist0; split_ifs <;> norm_num, ?_⟩
  rw [sum_fin2_bool]; norm_num [parity2Dist0, parity2]

private lemma isProbDist_parity2Dist1 : IsProbDist parity2Dist1 := by
  refine ⟨fun x => by unfold parity2Dist1; split_ifs <;> norm_num, ?_⟩
  rw [sum_fin2_bool]; norm_num [parity2Dist1, parity2]

/-- Joint non-vacuity sanity check: instantiates the main adversary, direct-sum, XOR lemma,
Alberti adversary direct-product, and distributional direct-product theorems simultaneously on
2-bit Boolean parity under the uniform distribution. -/
example :
    (distAdv (id : (Fin 2 → Bool) → Fin 2 → Bool) (fun x => {parity2 x}) unif2 (1 / 4) / 2 ≤
        (distQueryComplexity id (fun x => {parity2 x}) unif2 (1 / 4) : ℝ)) ∧
    ((2 : ℝ) * distAdv id (fun x => {parity2 x}) unif2 (1 / 4) ≤
        distAdv (prodInp 2 id) (prodSearchProblem 2 fun x => {parity2 x})
          (prodProbDist 2 unif2) (1 / 4)) ∧
    (((2 : ℝ) * (1 - 2 * ((1 : ℝ) / 8)) / (40 * Real.logb 2 (1 / ((1 : ℝ) / 8)))) *
        (distQueryComplexity id (fun x => {parity2 x}) unif2 (1 / 2 - 1 / 8) : ℝ) ≤
      (distQueryComplexity (prodInp 2 id) (fun x => {xorPow 2 parity2 x})
        (prodProbDist 2 unif2) (1 / 2 - (1 / 2) * (2 * ((1 : ℝ) / 8)) ^ ((2 : ℝ) / 2)) : ℝ)) ∧
    (albertiAdv (prodInp 2 id) (prodSearchProblem 2 fun x => {parity2 x})
        (prodProbDist 2 unif2) (((3 : ℝ) / 4) ^ 2) =
      (2 : ℝ) * albertiAdv id (fun x => {parity2 x}) unif2 (3 / 4)) ∧
    (((2 : ℝ) * ((3 : ℝ) / 4 - 1 / 2) /
        (10 * ((3 : ℝ) / 4) * Real.logb 2 (2 * (1 - 1 / 2) / ((3 : ℝ) / 4 - 1 / 2)))) *
        (distQueryComplexity id (fun x => {parity2 x}) unif2 (1 - 1 / 2) : ℝ) ≤
      (distQueryComplexity (prodInp 2 id) (prodSearchProblem 2 fun x => {parity2 x})
        (prodProbDist 2 unif2) (1 - ((3 : ℝ) / 4) ^ 2) : ℝ)) := by
  have hμ := isProbDist_unif2
  have hinj : Function.Injective (id : (Fin 2 → Bool) → Fin 2 → Bool) := Function.injective_id
  have hne_f : ∀ x : Fin 2 → Bool, ({parity2 x} : Set Bool).Nonempty := fun x => ⟨parity2 x, rfl⟩
  have h1_valid : ∀ ε : ℝ, 0 ≤ ε → (validGramSet (fun x => {parity2 x}) unif2 ε).Nonempty :=
    fun ε hε => by
      refine ⟨1, ⟨Matrix.PosSemidef.one, fun _ => by simp⟩, 1, one_mem_witnessSet hμ hne_f, ?_⟩
      have h1 : (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ⊙ distProj unif2 =
          Matrix.diagonal (fun x => (unif2 x : ℂ)) := by
        ext x y; by_cases hxy : x = y
        · subst hxy
          simp [Matrix.hadamard_apply, distProj_apply, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (hμ.1 x)]
        · simp [Matrix.hadamard_apply, Matrix.one_apply_ne hxy, hxy]
      have hpsd : ((1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ⊙ distProj unif2).PosSemidef :=
        Matrix.PosSemidef.one.hadamard (distProj_posSemidef unif2)
      have htr : ((1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ⊙ distProj unif2).trace = 1 := by
        rw [h1, Matrix.trace_diagonal]
        simpa [← Complex.ofReal_sum] using congrArg ((↑) : ℝ → ℂ) hμ.2
      unfold rootFidelity
      rw [CFC.sqrt_mul_sqrt_self _ hpsd.nonneg, PosSemidef.traceNorm_eq_trace_re hpsd, htr,
        Complex.one_re]
      exact Real.sqrt_le_one.mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (adv_query_bounds hinj hμ (by norm_num) (by norm_num) (h1_valid _ (by norm_num))).2.1
  · exact (direct_sum_distributional_adversary hinj hμ (by norm_num) (Nat.zero_lt_two)
      (h1_valid _ (by
        have hle : (1 - (1 : ℝ) / 4) ^ (1 / (2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
        linarith))).1
  · exact distributional_xor hinj parity2 hμ (by norm_num) (by norm_num) (by decide)
  · exact aadv_direct_product hinj hne_f hμ (by norm_num) (by norm_num) (by decide)
  · exact direct_product_distributional_query hinj hne_f hμ (by norm_num) (by norm_num)
      (by norm_num) (by decide)

/-- Joint non-vacuity sanity check for the composition theorem (`composition_distributional_query`)
on `parity2 ∘ parity2` with balanced conditional input distributions `parity2Dist0`,
`parity2Dist1`. -/
example :
    let τ : ℝ := (Real.sqrt (1 / 4) - Real.sqrt (1 / 8)) ^ 2
    (τ / 8) * (distQueryComplexity (id : (Fin 2 → Bool) → Fin 2 → Bool)
        (fun z => {parity2 z}) unif2 (1 / 4) : ℝ) *
      sfAdv (id : (Fin 2 → Bool) → Fin 2 → Bool) parity2 parity2Dist0 parity2Dist1 ≤
    (distQueryComplexity (compInp id id parity2)
      (fun x => {parity2 (compProj Function.injective_id x)})
      (compDist Function.injective_id unif2 parity2Dist0 parity2Dist1) (1 / 8) : ℝ) := by
  have hcomp := composition_distributional_query Function.injective_id Function.injective_id
    parity2 parity2 isProbDist_unif2 isProbDist_parity2Dist0 isProbDist_parity2Dist1
    (fun a ha => by simp [parity2Dist0, ha]) (fun a ha => by simp [parity2Dist1, ha])
  exact hcomp.1 (by norm_num) (by norm_num) (by norm_num)

end SanityWitnesses

end Papers.arxiv_2610_06835
