module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoxing Sun, Jinchuan Hou, Xiaofei Qi,
   "Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra",
   arXiv:2610.33422, https://arxiv.org/abs/2610.33422. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33422.SelfAdjointStrongProps

import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Diameter of the Non-Invertible Self-Adjoint Strong Orthograph (`arXiv:2610.33422`)

This module formalizes Theorem 5.2 of Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi,
*Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra*
(`arXiv:2610.33422`), computing the diameter of `saStrongNINumRadiusGraph H` for every complex
Hilbert space `H` of dimension at least `3`.

## Main declarations

- `Papers.arxiv_2610_33422.thm_5_2_rank_ge_four`:
  `SimpleGraph.ediam (saStrongNINumRadiusGraph H) = 3` whenever `4 ≤ Module.rank ℂ H`.
- `Papers.arxiv_2610_33422.thm_5_2_rank_eq_three`:
  `SimpleGraph.ediam (saStrongNINumRadiusGraph H) = 4` when `Module.rank ℂ H = 3`.

## Source correspondence

- `orthograph-SQH.tex`, Section 5, `\label{prop5.2}` (lines
  890–940).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization ComplexConjugate Topology
open Filter ContinuousLinearMap

namespace Papers.arxiv_2610_33422

/-! ### Theorem 5.2: Diameter of `Γ(NI(ℬ_s(H)), ⊥⊥_w^s)` -/

section Thm5_2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def eigOrBot (T : H →L[ℂ] H) (μ : ℂ) : Submodule ℂ H := by
  classical
  exact if h : ∃ e : H, ‖e‖ = 1 ∧ T e = μ • e then
    Submodule.span ℂ ({Classical.choose h} : Set H)
  else ⊥

private lemma eigOrBot_eq_span_of_exists {T : H →L[ℂ] H} {μ : ℂ}
    (h : ∃ e : H, ‖e‖ = 1 ∧ T e = μ • e) :
    eigOrBot T μ = Submodule.span ℂ ({Classical.choose h} : Set H) := by
  simp [eigOrBot, h]

private lemma eigOrBot_eq_bot_of_not_exists {T : H →L[ℂ] H} {μ : ℂ}
    (h : ¬ ∃ e : H, ‖e‖ = 1 ∧ T e = μ • e) :
    eigOrBot T μ = ⊥ := by
  simp [eigOrBot, h]

private lemma eigOrBot_mem_of_exists {T : H →L[ℂ] H} {μ : ℂ}
    (h : ∃ e : H, ‖e‖ = 1 ∧ T e = μ • e) :
    Classical.choose h ∈ eigOrBot T μ := by
  rw [eigOrBot_eq_span_of_exists h]; exact Submodule.subset_span (Set.mem_singleton _)

private instance eigOrBot_finiteDimensional (T : H →L[ℂ] H) (μ : ℂ) :
    FiniteDimensional ℂ (eigOrBot T μ) := by
  by_cases h : ∃ e : H, ‖e‖ = 1 ∧ T e = μ • e
  · rw [eigOrBot_eq_span_of_exists h]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  · rw [eigOrBot_eq_bot_of_not_exists h]; infer_instance

private lemma eigOrBot_orth_of_ne [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂) {v : H} (hv : T v = μ₂ • v) :
    v ∈ (eigOrBot T μ₁)ᗮ := by
  by_cases h : ∃ e : H, ‖e‖ = 1 ∧ T e = μ₁ • e
  · rw [eigOrBot_eq_span_of_exists h, Submodule.mem_orthogonal_singleton_iff_inner_left]
    obtain ⟨he₁_norm, he₁⟩ := Classical.choose_spec h; set e₁ := Classical.choose h
    have hμ₁_real : (starRingEnd ℂ) μ₁ = μ₁ := by
      have hsq : μ₁ * ⟪e₁, e₁⟫_ℂ = (starRingEnd ℂ) μ₁ * ⟪e₁, e₁⟫_ℂ := by
        calc μ₁ * ⟪e₁, e₁⟫_ℂ = ⟪e₁, μ₁ • e₁⟫_ℂ := (inner_smul_right _ _ _).symm
          _ = ⟪e₁, T e₁⟫_ℂ := by rw [he₁]
          _ = ⟪T e₁, e₁⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq]
          _ = (starRingEnd ℂ) μ₁ * ⟪e₁, e₁⟫_ℂ := by rw [he₁, inner_smul_left]
      rw [inner_self_eq_norm_sq_to_K, he₁_norm, RCLike.ofReal_one, one_pow, mul_one,
        mul_one] at hsq
      exact hsq.symm
    have h1 : μ₁ * ⟪e₁, v⟫_ℂ = μ₂ * ⟪e₁, v⟫_ℂ := by
      calc μ₁ * ⟪e₁, v⟫_ℂ = (starRingEnd ℂ) μ₁ * ⟪e₁, v⟫_ℂ := by rw [hμ₁_real]
        _ = ⟪μ₁ • e₁, v⟫_ℂ := (inner_smul_left _ _ _).symm
        _ = ⟪T e₁, v⟫_ℂ := by rw [he₁]
        _ = ⟪e₁, T.adjoint v⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪e₁, T v⟫_ℂ := by rw [hT.adjoint_eq]
        _ = ⟪e₁, μ₂ • v⟫_ℂ := by rw [hv]
        _ = μ₂ * ⟪e₁, v⟫_ℂ := inner_smul_right _ _ _
    have hdiff : (μ₁ - μ₂) * ⟪e₁, v⟫_ℂ = 0 := by linear_combination h1
    exact inner_eq_zero_symm.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
  · rw [eigOrBot_eq_bot_of_not_exists h]; simp

private noncomputable def buildSpectralStepSucc [CompleteSpace H] (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (μ : ℂ) (hμ : μ ∈ spectrum ℂ T) (h0 : (0 : ℂ) ∈ spectrum ℂ T)
    (hμ_ne : μ ≠ 0) (F₀ : Submodule ℂ H) [FiniteDimensional ℂ F₀]
    (hF₀_μ : F₀ ≤ (eigOrBot T μ)ᗮ) (hF₀_0 : F₀ ≤ (eigOrBot T 0)ᗮ) (n : ℕ)
    (prev : { p : (Fin n → H) × (Fin n → H) //
      (∀ k : Fin n, ‖p.1 k‖ = 1 ∧ p.1 k ∈ (F₀ ⊔ eigOrBot T 0)ᗮ ∧
        ‖(T - μ • 1) (p.1 k)‖ < ((k : ℝ) + 1)⁻¹) ∧
      (∀ j : Fin n, ‖p.2 j‖ = 1 ∧ p.2 j ∈ (F₀ ⊔ eigOrBot T μ)ᗮ ∧
        ‖T (p.2 j)‖ < ((j : ℝ) + 1)⁻¹) ∧
      (∀ k j : Fin n, ⟪p.1 k, p.2 j⟫_ℂ = 0) }) :
    { p : (Fin (n + 1) → H) × (Fin (n + 1) → H) //
      (∀ k : Fin (n + 1), ‖p.1 k‖ = 1 ∧ p.1 k ∈ (F₀ ⊔ eigOrBot T 0)ᗮ ∧
        ‖(T - μ • 1) (p.1 k)‖ < ((k : ℝ) + 1)⁻¹) ∧
      (∀ j : Fin (n + 1), ‖p.2 j‖ = 1 ∧ p.2 j ∈ (F₀ ⊔ eigOrBot T μ)ᗮ ∧
        ‖T (p.2 j)‖ < ((j : ℝ) + 1)⁻¹) ∧
      (∀ k j : Fin (n + 1), ⟪p.1 k, p.2 j⟫_ℂ = 0) } := by
  classical
  let u := prev.1.1
  let v := prev.1.2
  have hu := prev.2.1
  have hv := prev.2.2.1
  have huv := prev.2.2.2
  have hv_ex : ∃ vn : H, ‖vn‖ = 1 ∧ vn ∈ (F₀ ⊔ eigOrBot T μ)ᗮ ∧
      ‖T vn‖ < ((n : ℝ) + 1)⁻¹ ∧ ∀ k : Fin n, ⟪u k, vn⟫_ℂ = 0 := by
    by_cases heig0 : ∃ e : H, ‖e‖ = 1 ∧ T e = (0 : ℂ) • e
    · have hmem : Classical.choose heig0 ∈ eigOrBot T 0 := eigOrBot_mem_of_exists heig0
      refine ⟨Classical.choose heig0, (Classical.choose_spec heig0).1, ?_, ?_, fun k ↦ ?_⟩
      · rw [mem_orthogonal_sup_iff]
        exact ⟨(Submodule.mem_orthogonal F₀ _).mpr fun w hw ↦
            inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ w).mp (hF₀_0 hw) _ hmem),
          eigOrBot_orth_of_ne hT hμ_ne (Classical.choose_spec heig0).2⟩
      · have h0' : T (Classical.choose heig0) = 0 := by
          simpa using (Classical.choose_spec heig0).2
        rw [h0', norm_zero]; positivity
      · exact inner_eq_zero_symm.mp
          ((Submodule.mem_orthogonal _ _).mp (mem_orthogonal_sup_iff.mp (hu k).2.1).2 _ hmem)
    · have hno0 : ∀ x : H, T x = 0 → x = 0 := fun x hx ↦ by
        by_contra hx0; exact heig0 ⟨((‖x‖ : ℂ)⁻¹) • x, unitNormalize_norm hx0, by simp [hx]⟩
      let G : Submodule ℂ H := (F₀ ⊔ eigOrBot T μ) ⊔ Submodule.span ℂ (Set.range u)
      have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
      have : FiniteDimensional ℂ G := inferInstance
      obtain ⟨vn, hvn_norm, hvn_G, hvn_T⟩ :=
        hT.exists_norm_sub_smul_lt_of_mem_spectrum_not_eigenvalue h0 (by simpa using hno0) G
          (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      rw [mem_orthogonal_sup_iff] at hvn_G
      exact ⟨vn, hvn_norm, hvn_G.1, by simpa using hvn_T, fun k ↦
        (mem_orthogonal_span_iff.mp hvn_G.2) (u k) ⟨k, rfl⟩⟩
  let vn := Classical.choose hv_ex
  obtain ⟨hvn_norm, hvn_orth, hvn_T, hvn_u⟩ := Classical.choose_spec hv_ex
  let v' : Fin (n + 1) → H := Fin.snoc v vn
  have hu_ex : ∃ un : H, ‖un‖ = 1 ∧ un ∈ (F₀ ⊔ eigOrBot T 0)ᗮ ∧
      ‖(T - μ • 1) un‖ < ((n : ℝ) + 1)⁻¹ ∧ ∀ j : Fin (n + 1), ⟪un, v' j⟫_ℂ = 0 := by
    by_cases heigμ : ∃ e : H, ‖e‖ = 1 ∧ T e = μ • e
    · have hmem : Classical.choose heigμ ∈ eigOrBot T μ := eigOrBot_mem_of_exists heigμ
      refine ⟨Classical.choose heigμ, (Classical.choose_spec heigμ).1, ?_, ?_, fun j ↦ ?_⟩
      · rw [mem_orthogonal_sup_iff]
        exact ⟨(Submodule.mem_orthogonal F₀ _).mpr fun w hw ↦
            inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ w).mp (hF₀_μ hw) _ hmem),
          eigOrBot_orth_of_ne hT hμ_ne.symm (Classical.choose_spec heigμ).2⟩
      · have h0' : (T - μ • 1) (Classical.choose heigμ) = 0 := by
          simp [sub_apply, (Classical.choose_spec heigμ).2]
        rw [h0', norm_zero]; positivity
      · have hvj : v' j ∈ (eigOrBot T μ)ᗮ := Fin.lastCases
          (by simpa [v'] using (mem_orthogonal_sup_iff.mp hvn_orth).2)
          (fun j₀ ↦ by simpa [v'] using (mem_orthogonal_sup_iff.mp (hv j₀).2.1).2) j
        exact (Submodule.mem_orthogonal (eigOrBot T μ) (v' j)).mp hvj _ hmem
    · have hnoμ : ∀ x : H, T x = μ • x → x = 0 := fun x hx ↦ by
        by_contra hx0
        exact heigμ ⟨((‖x‖ : ℂ)⁻¹) • x, unitNormalize_norm hx0,
          by rw [map_smul, hx, smul_comm]⟩
      let G : Submodule ℂ H := (F₀ ⊔ eigOrBot T 0) ⊔ Submodule.span ℂ (Set.range v')
      have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v')) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range v')
      have : FiniteDimensional ℂ G := inferInstance
      obtain ⟨un, hun_norm, hun_G, hun_T⟩ :=
        hT.exists_norm_sub_smul_lt_of_mem_spectrum_not_eigenvalue hμ hnoμ G
          (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      rw [mem_orthogonal_sup_iff] at hun_G
      exact ⟨un, hun_norm, hun_G.1, hun_T, fun j ↦
        inner_eq_zero_symm.mp ((mem_orthogonal_span_iff.mp hun_G.2) (v' j) ⟨j, rfl⟩)⟩
  let un := Classical.choose hu_ex
  obtain ⟨hun_norm, hun_orth, hun_T, hun_v'⟩ := Classical.choose_spec hu_ex
  let u' : Fin (n + 1) → H := Fin.snoc u un
  exact ⟨⟨u', v'⟩,
    fun k ↦ Fin.lastCases (by simpa [u'] using ⟨hun_norm, hun_orth, hun_T⟩)
      (fun k₀ ↦ by simpa [u'] using hu k₀) k,
    fun j ↦ Fin.lastCases (by simpa [v'] using ⟨hvn_norm, hvn_orth, hvn_T⟩)
      (fun j₀ ↦ by simpa [v'] using hv j₀) j,
    fun k j ↦ Fin.lastCases (by simpa [u', un] using hun_v' j)
      (fun k₀ ↦ Fin.lastCases (by simpa [u', v'] using hvn_u k₀)
        (fun j₀ ↦ by simpa [u', v'] using huv k₀ j₀) j) k⟩

private noncomputable def buildSpectralStep [CompleteSpace H] (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (μ : ℂ) (hμ : μ ∈ spectrum ℂ T) (h0 : (0 : ℂ) ∈ spectrum ℂ T)
    (hμ_ne : μ ≠ 0) (F₀ : Submodule ℂ H) [FiniteDimensional ℂ F₀]
    (hF₀_μ : F₀ ≤ (eigOrBot T μ)ᗮ) (hF₀_0 : F₀ ≤ (eigOrBot T 0)ᗮ) :
    (n : ℕ) →
      { p : (Fin n → H) × (Fin n → H) //
        (∀ k : Fin n, ‖p.1 k‖ = 1 ∧ p.1 k ∈ (F₀ ⊔ eigOrBot T 0)ᗮ ∧
          ‖(T - μ • 1) (p.1 k)‖ < ((k : ℝ) + 1)⁻¹) ∧
        (∀ j : Fin n, ‖p.2 j‖ = 1 ∧ p.2 j ∈ (F₀ ⊔ eigOrBot T μ)ᗮ ∧
          ‖T (p.2 j)‖ < ((j : ℝ) + 1)⁻¹) ∧
        (∀ k j : Fin n, ⟪p.1 k, p.2 j⟫_ℂ = 0) }
  | 0 => ⟨⟨Fin.elim0, Fin.elim0⟩, fun k ↦ Fin.elim0 k, fun j ↦ Fin.elim0 j, fun k ↦ Fin.elim0 k⟩
  | n + 1 => buildSpectralStepSucc T hT μ hμ h0 hμ_ne F₀ hF₀_μ hF₀_0 n
      (buildSpectralStep T hT μ hμ h0 hμ_ne F₀ hF₀_μ hF₀_0 n)

private lemma exists_spectral_sequences_orth_subspace [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hTne : T ≠ 0) (hnot : ¬ IsUnit T)
    (F₀ : Submodule ℂ H) [FiniteDimensional ℂ F₀]
    (hF₀_μ : F₀ ≤ (eigOrBot T (sa_exists_spectral_norm_of_not_isUnit hT hnot).choose)ᗮ)
    (hF₀_0 : F₀ ≤ (eigOrBot T 0)ᗮ) :
    ∃ (u v : ℕ → H) (μ : ℂ),
      ‖μ‖ = T.numericalRadius ∧ (∀ n, ‖u n‖ = 1) ∧ (∀ n, ‖v n‖ = 1) ∧
      Filter.Tendsto (fun n ↦ ‖(T - μ • 1) (u n)‖) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ ‖T (v n)‖) Filter.atTop (nhds 0) ∧
      (∀ n, u n ∈ F₀ᗮ) ∧ (∀ n, v n ∈ F₀ᗮ) ∧ (∀ k j, ⟪u k, v j⟫_ℂ = 0) := by
  let μ := (sa_exists_spectral_norm_of_not_isUnit hT hnot).choose
  have hμ : μ ∈ spectrum ℂ T := (sa_exists_spectral_norm_of_not_isUnit hT hnot).choose_spec.1
  have hμ_norm : ‖μ‖ = ‖T‖ := (sa_exists_spectral_norm_of_not_isUnit hT hnot).choose_spec.2
  have h0 : (0 : ℂ) ∈ spectrum ℂ T := zero_mem_spectrum_of_not_isUnit T hnot
  have hμ_ne : μ ≠ 0 := fun h0' ↦ by
    rw [h0', norm_zero] at hμ_norm; exact hTne (norm_le_zero_iff.mp hμ_norm.symm.le)
  let seq := fun n : ℕ ↦ (buildSpectralStep T hT μ hμ h0 hμ_ne F₀ hF₀_μ hF₀_0 (n + 1)).1
  let u : ℕ → H := fun n ↦ (seq n).1 (Fin.last n)
  let v : ℕ → H := fun n ↦ (seq n).2 (Fin.last n)
  have hu_spec := fun n ↦
    (buildSpectralStep T hT μ hμ h0 hμ_ne F₀ hF₀_μ hF₀_0 (n + 1)).2.1 (Fin.last n)
  have hv_spec := fun n ↦
    (buildSpectralStep T hT μ hμ h0 hμ_ne F₀ hF₀_μ hF₀_0 (n + 1)).2.2.1 (Fin.last n)
  have hstep_castSucc : ∀ (k : ℕ) (m : Fin (k + 1)),
      (seq (k + 1)).1 m.castSucc = (seq k).1 m ∧
      (seq (k + 1)).2 m.castSucc = (seq k).2 m := by
    intro k m
    simp only [seq, buildSpectralStep, buildSpectralStepSucc, Fin.snoc_castSucc, and_self]
  have hagree : ∀ m n (hm : m ≤ n),
      (seq n).1 ⟨m, Nat.lt_succ_of_le hm⟩ = u m ∧
      (seq n).2 ⟨m, Nat.lt_succ_of_le hm⟩ = v m := by
    intro m n hm; induction n, hm using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ k hk ih =>
        have hk1 : (⟨m, Nat.lt_succ_of_le (Nat.le_succ_of_le hk)⟩ : Fin (k + 2)) =
            (⟨m, Nat.lt_succ_of_le hk⟩ : Fin (k + 1)).castSucc := rfl
        rw [hk1]; exact ⟨(hstep_castSucc k _).1.trans ih.1, (hstep_castSucc k _).2.trans ih.2⟩
  refine ⟨u, v, μ, hμ_norm.trans hT.numericalRadius_eq_opNorm.symm,
    fun n ↦ (hu_spec n).1, fun n ↦ (hv_spec n).1, ?_, ?_,
    fun n ↦ (mem_orthogonal_sup_iff.mp (hu_spec n).2.1).1,
    fun n ↦ (mem_orthogonal_sup_iff.mp (hv_spec n).2.1).1, fun k j ↦ ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), one_div]; exact (hu_spec n).2.2.le
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), one_div]; exact (hv_spec n).2.2.le
  · set m := max k j
    have horth := (buildSpectralStep T hT μ hμ h0 hμ_ne F₀ hF₀_μ hF₀_0 (m + 1)).2.2.2
      ⟨k, Nat.lt_succ_of_le (le_max_left k j)⟩ ⟨j, Nat.lt_succ_of_le (le_max_right k j)⟩
    rwa [(hagree k m (le_max_left k j)).1, (hagree j m (le_max_right k j)).2] at horth

/-- **Theorem 5.2 (first part)**: if `4 ≤ Module.rank ℂ H`, then
`(saStrongNINumRadiusGraph H).ediam = 3`. -/
theorem thm_5_2_rank_ge_four [CompleteSpace H] (hdim : (4 : Cardinal) ≤ Module.rank ℂ H) :
    (saStrongNINumRadiusGraph H).ediam = 3 := by
  obtain ⟨p₀, q₀, hpq₀⟩ := prop_5_1_rank_ge_three (le_trans (by norm_num) hdim)
  refine ediam_eq_of_le_of_exists_gt ?_ ⟨p₀, q₀, hpq₀⟩
  rw [SimpleGraph.ediam_le_iff]; intro p q
  set A : H →L[ℂ] H := (p.1.rep : H →L[ℂ] H); set B : H →L[ℂ] H := (q.1.rep : H →L[ℂ] H)
  have hAnot : ¬ IsUnit A :=
    ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_iff_rep.mp p.2
  have hBnot : ¬ IsUnit B :=
    ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_iff_rep.mp q.2
  by_cases hfd : FiniteDimensional ℂ H
  · have hnt : Nontrivial H := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      exact op_ne_zero_of_rep p.1 (Subsingleton.elim A 0)
    obtain ⟨e₁, he₁, hAe₁⟩ := sa_exists_unit_attains_numericalRadius_of_finiteDimensional A
    obtain ⟨e₂, he₂, hAe₂⟩ := sa_exists_unit_ker_of_finiteDimensional hAnot
    obtain ⟨x₁, hx₁, hBx₁⟩ := sa_exists_unit_attains_numericalRadius_of_finiteDimensional B
    obtain ⟨x₂, hx₂, hBx₂⟩ := sa_exists_unit_ker_of_finiteDimensional hBnot
    let G₁ : Submodule ℂ H := Submodule.span ℂ ({e₁, x₂} : Set H)
    have : FiniteDimensional ℂ G₁ := FiniteDimensional.span_of_finite ℂ (by simp)
    obtain ⟨y, hy, hyG₁⟩ := exists_unit_orthogonal_of_finrank_lt G₁
      (lt_of_le_of_lt (Nat.cast_le.mpr (finrank_span_pair_le e₁ x₂))
        (lt_of_lt_of_le (by norm_num) hdim))
    let G₂ : Submodule ℂ H := Submodule.span ℂ ({x₁, e₂, y} : Set H)
    have : FiniteDimensional ℂ G₂ := FiniteDimensional.span_of_finite ℂ (by simp)
    obtain ⟨z, hz, hzG₂⟩ := exists_unit_orthogonal_of_finrank_lt G₂
      (lt_of_le_of_lt (Nat.cast_le.mpr (finrank_span_triple_le x₁ e₂ y))
        (lt_of_lt_of_le (by norm_num) hdim))
    let K₁ : Submodule ℂ H := Submodule.span ℂ ({e₂, y} : Set H)
    let K₂ : Submodule ℂ H := Submodule.span ℂ ({x₂, z} : Set H)
    have : FiniteDimensional ℂ K₁ := FiniteDimensional.span_of_finite ℂ (by simp)
    have : FiniteDimensional ℂ K₂ := FiniteDimensional.span_of_finite ℂ (by simp)
    have hyG₁' := mem_orthogonal_span_iff.mp hyG₁
    have hzG₂' := mem_orthogonal_span_iff.mp hzG₂
    have he₁K₁ : e₁ ∈ K₁ᗮ := mem_orthogonal_pair
      (inner_eq_zero_symm.mp (sa_inner_eq_zero_of_attains_numericalRadius_of_ker p.1.rep.2
        (op_ne_zero_of_rep p.1) he₁ he₂ hAe₁ hAe₂))
      (inner_eq_zero_symm.mp (hyG₁' e₁ (by simp)))
    have hx₁K₂ : x₁ ∈ K₂ᗮ := mem_orthogonal_pair
      (inner_eq_zero_symm.mp (sa_inner_eq_zero_of_attains_numericalRadius_of_ker q.1.rep.2
        (op_ne_zero_of_rep q.1) hx₁ hx₂ hBx₁ hBx₂))
      (inner_eq_zero_symm.mp (hzG₂' x₁ (by simp)))
    have hyK₂ : y ∈ K₂ᗮ := mem_orthogonal_pair (hyG₁' x₂ (by simp))
      (inner_eq_zero_symm.mp (hzG₂' y (by simp)))
    have hzK₁ : z ∈ K₁ᗮ := mem_orthogonal_pair (hzG₂' e₂ (by simp)) (hzG₂' y (by simp))
    let C₁ : SelfAdjointOp H := ⟨K₁.starProjection, isSelfAdjoint_starProjection K₁⟩
    let C₂ : SelfAdjointOp H := ⟨K₂.starProjection, isSelfAdjoint_starProjection K₂⟩
    have hC₁ne : C₁ ≠ 0 := fun h0 ↦ starProjection_op_ne_zero K₁ hy
      (Submodule.subset_span (by simp)) (congrArg Subtype.val h0)
    have hC₂ne : C₂ ≠ 0 := fun h0 ↦ starProjection_op_ne_zero K₂ hz
      (Submodule.subset_span (by simp)) (congrArg Subtype.val h0)
    have hC₁not : ¬ IsUnit (C₁ : H →L[ℂ] H) :=
      not_isUnit_of_apply_eq_zero hz (starProjection_eq_zero_of_mem_orthogonal K₁ hzK₁)
    have hC₂not : ¬ IsUnit (C₂ : H →L[ℂ] H) :=
      not_isUnit_of_apply_eq_zero hy (starProjection_eq_zero_of_mem_orthogonal K₂ hyK₂)
    obtain ⟨h1a, h1b⟩ := isStrongNumericalRadiusOrthogonal_starProjection_of_unit_ker
      K₁ he₂ (Submodule.subset_span (by simp)) he₁ he₁K₁ p.1.rep.2 hAe₁ hAe₂
    obtain ⟨h2a, h2b⟩ := isStrongNumericalRadiusOrthogonal_starProjection_of_unit_ker
      K₂ hz (Submodule.subset_span (by simp)) hy hyK₂ (isSelfAdjoint_starProjection K₁)
      (starProjection_unit_numericalRadius_self K₁ hy (Submodule.subset_span (by simp)))
      (starProjection_eq_zero_of_mem_orthogonal K₁ hzK₁)
    obtain ⟨h3a, h3b⟩ := isStrongNumericalRadiusOrthogonal_starProjection_of_unit_ker
      K₂ hx₂ (Submodule.subset_span (by simp)) hx₁ hx₁K₂ q.1.rep.2 hBx₁ hBx₂
    rw [proj_mk_rep_eq_self p hAnot, proj_mk_rep_eq_self q hBnot]
    exact edist_le_three_of_refl_adj3
      (saNI_eq_or_adj_of_ops p.1.rep_ne_zero hC₁ne hAnot hC₁not h1a h1b)
      (saNI_eq_or_adj_of_ops hC₁ne hC₂ne hC₁not hC₂not h2a h2b)
      (saNI_eq_or_adj_of_ops hC₂ne q.1.rep_ne_zero hC₂not hBnot h3b h3a)
  · have hfin_lt : ∀ (S : Submodule ℂ H) [FiniteDimensional ℂ S],
        (Module.finrank ℂ S : Cardinal) < Module.rank ℂ H := fun S _ ↦ by
      by_contra hle; push Not at hle
      exact hfd (Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hle Cardinal.natCast_lt_aleph0))
    let μA := (sa_exists_spectral_norm_of_not_isUnit p.1.rep.2 hAnot).choose
    let μB := (sa_exists_spectral_norm_of_not_isUnit q.1.rep.2 hBnot).choose
    let S : Submodule ℂ H := eigOrBot A μA ⊔ eigOrBot A 0 ⊔ eigOrBot B μB ⊔ eigOrBot B 0
    have : FiniteDimensional ℂ S := inferInstance
    obtain ⟨y, hy, hyS⟩ := exists_unit_orthogonal_of_finrank_lt S (hfin_lt S)
    let S' : Submodule ℂ H := S ⊔ Submodule.span ℂ ({y} : Set H)
    have : FiniteDimensional ℂ (Submodule.span ℂ ({y} : Set H)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
    have : FiniteDimensional ℂ S' := inferInstance
    obtain ⟨z, hz, hzS'⟩ := exists_unit_orthogonal_of_finrank_lt S' (hfin_lt S')
    let F₀ : Submodule ℂ H := Submodule.span ℂ ({y, z} : Set H)
    have : FiniteDimensional ℂ F₀ := FiniteDimensional.span_of_finite ℂ (by simp)
    have hzy : ⟪z, y⟫_ℂ = 0 := inner_eq_zero_symm.mp
      (mem_orthogonal_span_iff.mp (mem_orthogonal_sup_iff.mp hzS').2 y rfl)
    have hF₀_sub_S : F₀ ≤ Sᗮ := Submodule.span_le.mpr fun w hw ↦ by
      rcases hw with rfl | hw; · exact hyS
      · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact (mem_orthogonal_sup_iff.mp hzS').1
    have hF₀_μA : F₀ ≤ (eigOrBot A μA)ᗮ := fun w hw ↦
      (mem_orthogonal_sup_iff.mp (mem_orthogonal_sup_iff.mp
        (mem_orthogonal_sup_iff.mp (hF₀_sub_S hw)).1).1).1
    have hF₀_0A : F₀ ≤ (eigOrBot A 0)ᗮ := fun w hw ↦
      (mem_orthogonal_sup_iff.mp (mem_orthogonal_sup_iff.mp
        (mem_orthogonal_sup_iff.mp (hF₀_sub_S hw)).1).1).2
    have hF₀_μB : F₀ ≤ (eigOrBot B μB)ᗮ := fun w hw ↦
      (mem_orthogonal_sup_iff.mp (mem_orthogonal_sup_iff.mp (hF₀_sub_S hw)).1).2
    have hF₀_0B : F₀ ≤ (eigOrBot B 0)ᗮ := fun w hw ↦ (mem_orthogonal_sup_iff.mp (hF₀_sub_S hw)).2
    obtain ⟨uA, vA, νA, hνA_norm, huA, hvA, hAuA, _, huA_F₀, hvA_F₀, huvA⟩ :=
      exists_spectral_sequences_orth_subspace p.1.rep.2 (op_ne_zero_of_rep p.1)
        hAnot F₀ hF₀_μA hF₀_0A
    obtain ⟨uB, vB, νB, hνB_norm, huB, hvB, hBuB, _, huB_F₀, hvB_F₀, huvB⟩ :=
      exists_spectral_sequences_orth_subspace q.1.rep.2 (op_ne_zero_of_rep q.1)
        hBnot F₀ hF₀_μB hF₀_0B
    let K₁ : Submodule ℂ H := (Submodule.span ℂ (Set.range vA ∪ {y})).topologicalClosure
    let K₂ : Submodule ℂ H := (Submodule.span ℂ (Set.range vB ∪ {z})).topologicalClosure
    have : CompleteSpace K₁ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have : CompleteSpace K₂ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hyK₁ : y ∈ K₁ := Submodule.le_topologicalClosure _ (Submodule.subset_span (by simp))
    have hzK₂ : z ∈ K₂ := Submodule.le_topologicalClosure _ (Submodule.subset_span (by simp))
    have hvAK₁ : ∀ n, vA n ∈ K₁ := fun n ↦
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨n, rfl⟩))
    have hvBK₂ : ∀ n, vB n ∈ K₂ := fun n ↦
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨n, rfl⟩))
    have hK_orth_of : ∀ (vSeq : ℕ → H) (p₀ w : H),
        (∀ n, ⟪w, vSeq n⟫_ℂ = 0) → ⟪w, p₀⟫_ℂ = 0 →
        w ∈ ((Submodule.span ℂ (Set.range vSeq ∪ {p₀})).topologicalClosure)ᗮ := by
      intro vSeq p₀ w hwv hwp
      have hspan_le : Submodule.span ℂ (Set.range vSeq ∪ {p₀}) ≤
          (Submodule.span ℂ ({w} : Set H))ᗮ := by
        rw [Submodule.span_le]; rintro x (⟨n, rfl⟩ | hx)
        · exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr (hwv n)
        · rw [Set.mem_singleton_iff] at hx
          rw [hx]; exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hwp
      have hcl_le := Submodule.topologicalClosure_minimal (h := hspan_le)
        (ht := Submodule.isClosed_orthogonal _)
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ inner_eq_zero_symm.mp ?_
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hcl_le hu)
    have hzK₁ : z ∈ K₁ᗮ := hK_orth_of vA y z
      (fun n ↦ (Submodule.mem_orthogonal _ _).mp (hvA_F₀ n) z (Submodule.subset_span (by simp)))
      hzy
    have hyK₂ : y ∈ K₂ᗮ := hK_orth_of vB z y
      (fun n ↦ (Submodule.mem_orthogonal _ _).mp (hvB_F₀ n) y (Submodule.subset_span (by simp)))
      (inner_eq_zero_symm.mp hzy)
    have huAK₁ : ∀ n, uA n ∈ K₁ᗮ := fun n ↦ hK_orth_of vA y (uA n) (huvA n)
      (inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (huA_F₀ n) y
        (Submodule.subset_span (by simp))))
    have huBK₂ : ∀ n, uB n ∈ K₂ᗮ := fun n ↦ hK_orth_of vB z (uB n) (huvB n)
      (inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (huB_F₀ n) z
        (Submodule.subset_span (by simp))))
    let C₁ : SelfAdjointOp H := ⟨K₁.starProjection, isSelfAdjoint_starProjection K₁⟩
    let C₂ : SelfAdjointOp H := ⟨K₂.starProjection, isSelfAdjoint_starProjection K₂⟩
    have hC₁ne : C₁ ≠ 0 := fun h0 ↦ starProjection_op_ne_zero K₁ hy hyK₁ (congrArg Subtype.val h0)
    have hC₂ne : C₂ ≠ 0 := fun h0 ↦ starProjection_op_ne_zero K₂ hz hzK₂ (congrArg Subtype.val h0)
    have hC₁not : ¬ IsUnit (C₁ : H →L[ℂ] H) :=
      not_isUnit_of_apply_eq_zero hz (starProjection_eq_zero_of_mem_orthogonal K₁ hzK₁)
    have hC₂not : ¬ IsUnit (C₂ : H →L[ℂ] H) :=
      not_isUnit_of_apply_eq_zero hy (starProjection_eq_zero_of_mem_orthogonal K₂ hyK₂)
    obtain ⟨h2a, h2b⟩ := isStrongNumericalRadiusOrthogonal_starProjection_of_unit_ker
      K₂ hz hzK₂ hy hyK₂ (isSelfAdjoint_starProjection K₁)
      (starProjection_unit_numericalRadius_self K₁ hy hyK₁)
      (starProjection_eq_zero_of_mem_orthogonal K₁ hzK₁)
    rw [proj_mk_rep_eq_self p hAnot, proj_mk_rep_eq_self q hBnot]
    refine edist_le_three_of_refl_adj3 ?_
      (saNI_eq_or_adj_of_ops hC₁ne hC₂ne hC₁not hC₂not h2a h2b) ?_
    · refine saNI_eq_or_adj_of_ops p.1.rep_ne_zero hC₁ne hAnot hC₁not
        (isStrongNumericalRadiusOrthogonal_of_tendsto_sub_smul hνA_norm huA hAuA
          (by rw [(isSelfAdjoint_starProjection K₁).adjoint_eq]
              simp only [starProjection_eq_zero_of_mem_orthogonal K₁ (huAK₁ _), norm_zero]
              exact tendsto_const_nhds))
        (IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint hvA
          (by dsimp only [C₁]
              rw [starProjection_op_numericalRadius_eq_one K₁ hy hyK₁]
              have h1 : (fun n ↦ ‖⟪vA n, K₁.starProjection (vA n)⟫_ℂ‖) = fun _ ↦ (1 : ℝ) := by
                ext n
                rw [Submodule.starProjection_eq_self_iff.mpr (hvAK₁ n),
                  inner_self_eq_norm_sq_to_K, hvA n, RCLike.ofReal_one, one_pow, norm_one]
              rw [h1]; exact tendsto_const_nhds)
          (by rwa [p.1.rep.2.adjoint_eq]))
    · refine saNI_eq_or_adj_of_ops hC₂ne q.1.rep_ne_zero hC₂not hBnot
        (IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint hvB
          (by dsimp only [C₂]
              rw [starProjection_op_numericalRadius_eq_one K₂ hz hzK₂]
              have h1 : (fun n ↦ ‖⟪vB n, K₂.starProjection (vB n)⟫_ℂ‖) = fun _ ↦ (1 : ℝ) := by
                ext n
                rw [Submodule.starProjection_eq_self_iff.mpr (hvBK₂ n),
                  inner_self_eq_norm_sq_to_K, hvB n, RCLike.ofReal_one, one_pow, norm_one]
              rw [h1]; exact tendsto_const_nhds)
          (by rwa [q.1.rep.2.adjoint_eq]))
        (isStrongNumericalRadiusOrthogonal_of_tendsto_sub_smul hνB_norm huB hBuB
          (by rw [(isSelfAdjoint_starProjection K₂).adjoint_eq]
              simp only [starProjection_eq_zero_of_mem_orthogonal K₂ (huBK₂ _), norm_zero]
              exact tendsto_const_nhds))

/-- **Theorem 5.2 (second part)**: if `Module.rank ℂ H = 3`, then
`(saStrongNINumRadiusGraph H).ediam = 4`. -/
theorem thm_5_2_rank_eq_three [CompleteSpace H] (hdim : Module.rank ℂ H = 3) :
    (saStrongNINumRadiusGraph H).ediam = 4 := by
  obtain ⟨p₀, q₀, hpq₀, _⟩ := prop_5_1_rank_eq_three hdim
  refine ediam_eq_of_le_of_exists_gt ?_ ⟨p₀, q₀, hpq₀⟩
  rw [SimpleGraph.ediam_le_iff]; intro p q
  have : FiniteDimensional ℂ H := Module.finite_of_rank_eq_nat (by exact_mod_cast hdim)
  set A : H →L[ℂ] H := (p.1.rep : H →L[ℂ] H); set B : H →L[ℂ] H := (q.1.rep : H →L[ℂ] H)
  have hAnot : ¬ IsUnit A :=
    ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_iff_rep.mp p.2
  have hBnot : ¬ IsUnit B :=
    ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_iff_rep.mp q.2
  have hnt : Nontrivial H := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact op_ne_zero_of_rep p.1 (Subsingleton.elim A 0)
  obtain ⟨e₁, he₁, hAe₁⟩ := sa_exists_unit_attains_numericalRadius_of_finiteDimensional A
  obtain ⟨x, hx, hAx⟩ := sa_exists_unit_ker_of_finiteDimensional hAnot
  obtain ⟨x₁, hx₁, hBx₁⟩ := sa_exists_unit_attains_numericalRadius_of_finiteDimensional B
  obtain ⟨y, hy, hBy⟩ := sa_exists_unit_ker_of_finiteDimensional hBnot
  let G : Submodule ℂ H := Submodule.span ℂ ({x, y} : Set H)
  have : FiniteDimensional ℂ G := FiniteDimensional.span_of_finite ℂ (by simp)
  obtain ⟨z, hz, hzG⟩ := exists_unit_orthogonal_of_finrank_lt G
    (lt_of_le_of_lt (Nat.cast_le.mpr (finrank_span_pair_le x y)) (by rw [hdim]; norm_num))
  have hxz : ⟪x, z⟫_ℂ = 0 := (mem_orthogonal_span_iff.mp hzG) x (by simp)
  have hyz : ⟪y, z⟫_ℂ = 0 := (mem_orthogonal_span_iff.mp hzG) y (by simp)
  have he₁x : ⟪e₁, x⟫_ℂ = 0 := sa_inner_eq_zero_of_attains_numericalRadius_of_ker p.1.rep.2
    (op_ne_zero_of_rep p.1) he₁ hx hAe₁ hAx
  have hx₁y : ⟪x₁, y⟫_ℂ = 0 := sa_inner_eq_zero_of_attains_numericalRadius_of_ker q.1.rep.2
    (op_ne_zero_of_rep q.1) hx₁ hy hBx₁ hBy
  let r1Op : H → SelfAdjointOp H :=
    fun u ↦ ⟨InnerProductSpace.rankOne ℂ u u, rankOne_isSelfAdjoint u⟩
  have hr1_ne : ∀ {u : H}, ‖u‖ = 1 → r1Op u ≠ 0 :=
    fun hu h0 ↦ rankOne_ne_zero hu (congrArg Subtype.val h0)
  have hr1_not_unit : ∀ {u : H}, ‖u‖ = 1 → ¬ IsUnit ((r1Op u : SelfAdjointOp H) : H →L[ℂ] H) :=
    fun {u} hu ↦ by
      let Fu : Submodule ℂ H := Submodule.span ℂ ({u} : Set H)
      have : FiniteDimensional ℂ Fu := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
      have hle : Module.finrank ℂ Fu ≤ 1 :=
        (finrank_span_singleton (fun h0 ↦ by rw [h0, norm_zero] at hu; exact zero_ne_one hu)).le
      obtain ⟨w, hw, hwFu⟩ := exists_unit_orthogonal_of_finrank_lt Fu
        (lt_of_le_of_lt (Nat.cast_le.mpr hle) (by rw [hdim]; norm_num))
      exact not_isUnit_of_apply_eq_zero hw (by
        simp [r1Op, InnerProductSpace.rankOne_apply,
          (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hwFu])
  let mkR1 : ∀ {u : H}, ‖u‖ = 1 → ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H :=
    fun {u} hu ↦ ⟨Projectivization.mk ℝ (r1Op u) (hr1_ne hu),
      (ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk _).mpr (hr1_not_unit hu)⟩
  have hadj_r1 : ∀ {u w : H} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1), ⟪u, w⟫_ℂ = 0 →
      mkR1 hu = mkR1 hw ∨ (saStrongNINumRadiusGraph H).Adj (mkR1 hu) (mkR1 hw) :=
    fun {u w} hu hw huw ↦ saNI_eq_or_adj_of_ops (hr1_ne hu) (hr1_ne hw)
      (hr1_not_unit hu) (hr1_not_unit hw)
      (isStrongNumericalRadiusOrthogonal_of_unit_ker (r1Op w).2 hu
        (rankOne_unit_numericalRadius_self hu)
        (by simp [r1Op, InnerProductSpace.rankOne_apply, inner_eq_zero_symm.mp huw]))
      (isStrongNumericalRadiusOrthogonal_of_unit_ker (r1Op u).2 hw
        (rankOne_unit_numericalRadius_self hw)
        (by simp [r1Op, InnerProductSpace.rankOne_apply, huw]))
  have hp_c1 : p = mkR1 hx ∨ (saStrongNINumRadiusGraph H).Adj p (mkR1 hx) := by
    rw [proj_mk_rep_eq_self p hAnot]
    exact saNI_eq_or_adj_of_ops p.1.rep_ne_zero (hr1_ne hx) hAnot (hr1_not_unit hx)
      (isStrongNumericalRadiusOrthogonal_of_unit_ker (r1Op x).2 he₁ hAe₁
        (by simp [r1Op, InnerProductSpace.rankOne_apply, inner_eq_zero_symm.mp he₁x]))
      (isStrongNumericalRadiusOrthogonal_of_unit_ker p.1.rep.2 hx
        (rankOne_unit_numericalRadius_self hx) hAx)
  have hc2_q : mkR1 hy = q ∨ (saStrongNINumRadiusGraph H).Adj (mkR1 hy) q := by
    rw [proj_mk_rep_eq_self q hBnot]
    exact saNI_eq_or_adj_of_ops (hr1_ne hy) q.1.rep_ne_zero (hr1_not_unit hy) hBnot
      (isStrongNumericalRadiusOrthogonal_of_unit_ker q.1.rep.2 hy
        (rankOne_unit_numericalRadius_self hy) hBy)
      (isStrongNumericalRadiusOrthogonal_of_unit_ker (r1Op y).2 hx₁ hBx₁
        (by simp [r1Op, InnerProductSpace.rankOne_apply, inner_eq_zero_symm.mp hx₁y]))
  have hle1 : (saStrongNINumRadiusGraph H).edist (mkR1 hy) q ≤ 1 := by
    rcases hc2_q with rfl | h; · simp
    · exact (saStrongNINumRadiusGraph H).edist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  calc (saStrongNINumRadiusGraph H).edist p q
      ≤ (saStrongNINumRadiusGraph H).edist p (mkR1 hy) +
          (saStrongNINumRadiusGraph H).edist (mkR1 hy) q :=
        (saStrongNINumRadiusGraph H).edist_triangle
    _ ≤ (3 : ℕ∞) + 1 := add_le_add
          (edist_le_three_of_refl_adj3 hp_c1 (hadj_r1 hx hz hxz)
            (hadj_r1 hz hy (inner_eq_zero_symm.mp hyz))) hle1
    _ = 4 := by norm_num

end Thm5_2

end Papers.arxiv_2610_33422
