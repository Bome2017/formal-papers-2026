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

public import Papers.arxiv_2610_06835.DistAdversary
public import Papers.arxiv_2610_06835.QuantumChannels

/-!
# Relaxed Distributional Adversary Method: Definition and Duality (Section 6.1)

This file formalizes the definition, compact restriction, and dual characterizations of the
relaxed distributional adversary measure from Section 6.1 of *Distributional Quantum Query
Complexity* (Ben-David & Ebtehaj, arXiv:2610.06835):

- `relaxedTargetSet`, `relaxedTargetSetSupp`, and `relaxedAdv` (`def:radv`).
- `radv_compact_restriction` (`lem:radv-compact-restriction`): restriction to the nonempty convex
  compact subset supported on `supp(μ)` and attainment of the minimum.
- `radv_universal_hardness_cert` and `radv_decision_dual` (`lem:radv-universal-hardness-cert`):
  minimax dual characterization for general functional problems and spectral-norm dual for
  decision problems.
-/

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix Cslib.Quantum

namespace Papers.arxiv_2610_06835

public section

/-! ### Helper lemmas: trace-norm and `γ₂` Hadamard contractions -/

section Helpers

private lemma diagSign_mem_unitaryGroup {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    (s : Dom → ℝ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    Matrix.diagonal (fun x : Dom => (s x : ℂ)) ∈ Matrix.unitaryGroup Dom ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal]
    rcases hs x with h | h <;> simp [h]
  · simp [hxy]

/-- For a decision function `g : Dom → Bool`, Hadamard product with `Δ_g` contracts trace norm. -/
lemma traceNorm_hadamard_decision_disagree_le {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    (g : Dom → Bool) (K : Matrix Dom Dom ℂ) :
    (K ⊙ funcDisagreeMat g).traceNorm ≤ K.traceNorm := by
  let s : Dom → ℝ := fun x => if g x then 1 else -1
  let D : Matrix Dom Dom ℂ := Matrix.diagonal fun x => (s x : ℂ)
  have hD : D ∈ Matrix.unitaryGroup Dom ℂ := diagSign_mem_unitaryGroup s fun x => by
    dsimp only [s]; split_ifs <;> simp
  have hdecomp : K ⊙ funcDisagreeMat g = (((1 / 2 : ℝ) : ℂ)) • (K - D * K * D) := by
    ext x y
    simp only [Matrix.hadamard_apply, funcDisagreeMat_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, D, s, smul_eq_mul]
    cases hx : g x <;> cases hy : g y <;> norm_num <;> ring
  rw [hdecomp, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hsub : (K - D * K * D).traceNorm ≤ K.traceNorm + (D * K * D).traceNorm := by
    simpa [sub_eq_add_neg, Matrix.traceNorm_neg] using Matrix.traceNorm_add_le K (-(D * K * D))
  have hDKD : (D * K * D).traceNorm = K.traceNorm := by
    rw [traceNorm_mul_unitary hD, traceNorm_unitary_mul hD]
  linarith

/-- Hadamard product with a principal submatrix indicator `J_S` contracts trace norm. -/
lemma traceNorm_hadamard_subIndicator_le {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    (S : Set Dom) (K : Matrix Dom Dom ℂ) :
    (K ⊙ subIndicator S).traceNorm ≤ K.traceNorm := by
  classical
  let s : Dom → ℝ := fun x => if x ∈ S then 1 else -1
  let U : Matrix Dom Dom ℂ := Matrix.diagonal fun x => (s x : ℂ)
  have hU : U ∈ Matrix.unitaryGroup Dom ℂ := diagSign_mem_unitaryGroup s fun x => by
    dsimp only [s]; split_ifs <;> simp
  have hdecomp : K ⊙ subIndicator S =
      (((1 / 4 : ℝ) : ℂ)) • ((K + U * K) + (K * U + U * K * U)) := by
    ext x y
    simp only [Matrix.hadamard_apply, subIndicator_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, U, s, smul_eq_mul]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
    ring
  rw [hdecomp, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h1 := Matrix.traceNorm_add_le (K + U * K) (K * U + U * K * U)
  have h2 := Matrix.traceNorm_add_le K (U * K)
  have h3 := Matrix.traceNorm_add_le (K * U) (U * K * U)
  rw [traceNorm_unitary_mul hU] at h2
  rw [traceNorm_mul_unitary hU, traceNorm_mul_unitary hU, traceNorm_unitary_mul hU] at h3
  linarith

/-- `gamma2 (subIndicator S) ≤ 1` for any subset `S : Set Dom`. -/
lemma gamma2_subIndicator_le_one {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    (S : Set Dom) :
    gamma2 (subIndicator S) ≤ 1 := by
  classical
  let u : Dom → EuclideanSpace ℂ Unit := fun x =>
    WithLp.toLp 2 fun _ => if x ∈ S then (1 : ℂ) else 0
  have hfac : ∀ x y : Dom, subIndicator S x y = inner ℂ (u x) (u y) := fun x y => by
    rw [inner_eq_star_dotProduct_left]
    simp only [dotProduct, Pi.star_apply, u, subIndicator_apply,
      Finset.univ_unique,
      Finset.sum_singleton]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
  have hbd : ∀ x : Dom, ‖u x‖ ≤ 1 := fun x => by
    have hsq : ‖u x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Finset.sum_singleton, u]
      by_cases hx : x ∈ S <;> simp [hx]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  simpa using gamma2_le_of_vec_factor (subIndicator S) u u zero_le_one zero_le_one hbd hbd hfac

/-- `gamma2` of a rank-one positive scaling matrix `|d⁻¹⟩⟨d⁻¹|` with `d x ≥ 1` is at most `1`. -/
lemma gamma2_invSqrt_le_one {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    (d : Dom → ℝ) (hd : ∀ x, 1 ≤ d x) :
    gamma2 (Matrix.of fun x y : Dom =>
      (((1 / Real.sqrt (d x) : ℝ) : ℂ)) * (((1 / Real.sqrt (d y) : ℝ) : ℂ))) ≤ 1 := by
  let u : Dom → EuclideanSpace ℂ Unit := fun x =>
    WithLp.toLp 2 fun _ => (((1 / Real.sqrt (d x) : ℝ) : ℂ))
  let M : Matrix Dom Dom ℂ := Matrix.of fun x y : Dom =>
    (((1 / Real.sqrt (d x) : ℝ) : ℂ)) * (((1 / Real.sqrt (d y) : ℝ) : ℂ))
  have hfac : ∀ x y : Dom, M x y = inner ℂ (u x) (u y) := fun x y => by
    rw [inner_eq_star_dotProduct_left]
    simp [M, dotProduct, u, Complex.conj_ofReal]
  have hbd : ∀ x : Dom, ‖u x‖ ≤ 1 := fun x => by
    have hsq : ‖u x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Finset.sum_singleton, u, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)), div_pow, one_pow,
        Real.sq_sqrt (le_trans zero_le_one (hd x))]
      exact div_le_one_of_le₀ (hd x) (le_trans zero_le_one (hd x))
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  simpa [M] using gamma2_le_of_vec_factor M u u zero_le_one zero_le_one hbd hbd hfac

/-- Duality between trace norm and spectral norm on Hermitian matrices:
`sup {hsInnerRe H K | K.IsHermitian ∧ K.traceNorm ≤ δ} = δ * opNorm H` for `δ ≥ 0`. -/
lemma sup_hsInnerRe_hermitian_traceNorm_le {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    {H : Matrix Dom Dom ℂ} (hH : H.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup {v : ℝ | ∃ K : Matrix Dom Dom ℂ, K.IsHermitian ∧ K.traceNorm ≤ δ ∧
        v = hsInnerRe H K} = δ * opNorm H := by
  obtain ⟨X, hX_herm, hX_tn, hX_eq⟩ := exists_isHermitian_traceNorm_le_one_hsInnerRe_eq_opNorm hH
  have hδX_herm : ((δ : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hX_herm.eq]
  have hδX_tn : ((δ : ℂ) • X).traceNorm ≤ δ := by
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
    calc δ * X.traceNorm ≤ δ * 1 := mul_le_mul_of_nonneg_left hX_tn hδ
      _ = δ := mul_one δ
  have hδX_val : hsInnerRe H ((δ : ℂ) • X) = δ * opNorm H := by
    simp only [hsInnerRe_def, hsInner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact congr_arg (δ * ·) hX_eq
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨δ * opNorm H, (δ : ℂ) • X, hδX_herm, hδX_tn, hδX_val.symm⟩ ?_
    rintro _ ⟨K, _, hK_tn, rfl⟩
    calc hsInnerRe H K
        ≤ ‖hsInner H K‖ := Complex.re_le_norm _
      _ ≤ opNorm H * K.traceNorm := norm_hsInner_le_opNorm_mul_traceNorm H K
      _ ≤ opNorm H * δ := mul_le_mul_of_nonneg_left hK_tn (opNorm_nonneg H)
      _ = δ * opNorm H := mul_comm _ _
  · refine le_csSup ?_ ⟨(δ : ℂ) • X, hδX_herm, hδX_tn, hδX_val.symm⟩
    refine ⟨δ * opNorm H, ?_⟩
    rintro _ ⟨K, _, hK_tn, rfl⟩
    calc hsInnerRe H K
        ≤ ‖hsInner H K‖ := Complex.re_le_norm _
      _ ≤ opNorm H * K.traceNorm := norm_hsInner_le_opNorm_mul_traceNorm H K
      _ ≤ opNorm H * δ := mul_le_mul_of_nonneg_left hK_tn (opNorm_nonneg H)
      _ = δ * opNorm H := mul_comm _ _

end Helpers

/-! ### Definition and compact restriction (`def:radv`, `lem:radv-compact-restriction`) -/

section DefAndCompact

variable {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Definition 6.1 (`def:radv`): the set of relaxed Hermitian targets
`R_δ^μ(f) := {Ψ ∈ Herm(Dom) | Ψ ⊙ A_f = A_f ∧ ‖Ψ ⊙ Δ_f ⊙ |μ⟩⟨μ|‖_tr ≤ δ}`. -/
@[expose] def relaxedTargetSet [DecidableEq Ω]
    (f : Dom → Ω) (μ : Dom → ℝ) (δ : ℝ) : Set (Matrix Dom Dom ℂ) :=
  {Ψ : Matrix Dom Dom ℂ |
    Ψ.IsHermitian ∧ Ψ ⊙ funcAgreeMat f = funcAgreeMat f ∧
      (Ψ ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm ≤ δ}

/-- Compact support-restricted subset `R ⊆ R_δ^μ(f)` where disagreement entries off `supp(μ)`
vanish. -/
@[expose] def relaxedTargetSetSupp [DecidableEq Ω]
    (f : Dom → Ω) (μ : Dom → ℝ) (δ : ℝ) : Set (Matrix Dom Dom ℂ) :=
  {Ψ : Matrix Dom Dom ℂ |
    Ψ ∈ relaxedTargetSet f μ δ ∧
      ∀ x y : Dom, f x ≠ f y → (μ x = 0 ∨ μ y = 0) → Ψ x y = 0}

/-- Definition 6.1 (`def:radv`): the relaxed adversary measure
`rAdv_δ^μ(f) := inf_{Ψ ∈ R_δ^μ(f)} distGamma2 μ (J - Ψ) (disagreeMat inp)`. -/
@[expose] noncomputable def relaxedAdv [DecidableEq Ω]
    (inp : Dom → ι → Bool) (f : Dom → Ω) (μ : Dom → ℝ) (δ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ Ψ ∈ relaxedTargetSet f μ δ,
    v = distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp)}

lemma funcAgreeMat_mem_relaxedTargetSetSupp [DecidableEq Ω]
    (f : Dom → Ω) (μ : Dom → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    funcAgreeMat f ∈ relaxedTargetSetSupp f μ δ := by
  refine ⟨⟨(funcAgreeMat_isGramMatrix f).1.isHermitian, ?_, ?_⟩, ?_⟩
  · ext x y
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply]
    by_cases h : f x = f y <;> simp [h]
  · have h0 : funcAgreeMat f ⊙ funcDisagreeMat f ⊙ distProj μ = 0 := by
      ext x y
      simp only [Matrix.hadamard_apply, funcAgreeMat_apply, funcDisagreeMat_apply,
        Matrix.zero_apply]
      by_cases h : f x = f y <;> simp [h]
    rw [h0, Matrix.traceNorm_zero]
    exact hδ
  · intro x y hne _
    simp [funcAgreeMat_apply, hne]

lemma relaxedTargetSet_convex [DecidableEq Ω]
    (f : Dom → Ω) (μ : Dom → ℝ) (δ : ℝ) :
    Convex ℝ (relaxedTargetSet f μ δ) := by
  intro Ψ₁ hΨ₁ Ψ₂ hΨ₂ a b ha hb hab
  have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, star_trivial, star_trivial, hΨ₁.1.eq, hΨ₂.1.eq]
  · ext x y
    have h1 := congr_fun (congr_fun hΨ₁.2.1 x) y
    have h2 := congr_fun (congr_fun hΨ₂.2.1 x) y
    simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul] at h1 h2 ⊢
    calc ((a : ℂ) * Ψ₁ x y + (b : ℂ) * Ψ₂ x y) * funcAgreeMat f x y
        = (a : ℂ) * (Ψ₁ x y * funcAgreeMat f x y) +
            (b : ℂ) * (Ψ₂ x y * funcAgreeMat f x y) := by ring
      _ = ((a : ℂ) + (b : ℂ)) * funcAgreeMat f x y := by rw [h1, h2]; ring
      _ = funcAgreeMat f x y := by rw [hab_c, one_mul]
  · have hsplit : (a • Ψ₁ + b • Ψ₂) ⊙ funcDisagreeMat f ⊙ distProj μ =
        (a : ℂ) • (Ψ₁ ⊙ funcDisagreeMat f ⊙ distProj μ) +
        (b : ℂ) • (Ψ₂ ⊙ funcDisagreeMat f ⊙ distProj μ) := by
      ext x y
      simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul]
      ring
    rw [hsplit]
    calc ((a : ℂ) • (Ψ₁ ⊙ funcDisagreeMat f ⊙ distProj μ) +
            (b : ℂ) • (Ψ₂ ⊙ funcDisagreeMat f ⊙ distProj μ)).traceNorm
        ≤ ((a : ℂ) • (Ψ₁ ⊙ funcDisagreeMat f ⊙ distProj μ)).traceNorm +
          ((b : ℂ) • (Ψ₂ ⊙ funcDisagreeMat f ⊙ distProj μ)).traceNorm :=
          Matrix.traceNorm_add_le _ _
      _ = a * (Ψ₁ ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm +
          b * (Ψ₂ ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm := by
          rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * δ + b * δ :=
          add_le_add (mul_le_mul_of_nonneg_left hΨ₁.2.2 ha)
            (mul_le_mul_of_nonneg_left hΨ₂.2.2 hb)
      _ = δ := by rw [← add_mul, hab, one_mul]

lemma relaxedTargetSetSupp_convex [DecidableEq Ω]
    (f : Dom → Ω) (μ : Dom → ℝ) (δ : ℝ) :
    Convex ℝ (relaxedTargetSetSupp f μ δ) := by
  intro Ψ₁ hΨ₁ Ψ₂ hΨ₂ a b ha hb hab
  refine ⟨relaxedTargetSet_convex f μ δ hΨ₁.1 hΨ₂.1 ha hb hab, fun x y hne hμ0 => ?_⟩
  simp [hΨ₁.2 x y hne hμ0, hΨ₂.2 x y hne hμ0]

lemma relaxedTargetSetSupp_isCompact [DecidableEq Ω]
    (f : Dom → Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) (δ : ℝ) :
    IsCompact (relaxedTargetSetSupp f μ δ) := by
  classical
  have hclosed : IsClosed (relaxedTargetSetSupp f μ δ) := by
    have hEq : relaxedTargetSetSupp f μ δ =
        {Ψ : Matrix Dom Dom ℂ | Ψ.IsHermitian} ∩
        {Ψ : Matrix Dom Dom ℂ | Ψ ⊙ funcAgreeMat f = funcAgreeMat f} ∩
        {Ψ : Matrix Dom Dom ℂ | (Ψ ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm ≤ δ} ∩
        ⋂ x : Dom, ⋂ y : Dom,
          {Ψ : Matrix Dom Dom ℂ | f x ≠ f y → (μ x = 0 ∨ μ y = 0) → Ψ x y = 0} := by
      ext Ψ; simp [relaxedTargetSetSupp, relaxedTargetSet, and_assoc]
    rw [hEq]
    have hc1 : IsClosed {Ψ : Matrix Dom Dom ℂ | Ψ.IsHermitian} := by
      have hcont : Continuous (fun Ψ : Matrix Dom Dom ℂ => Ψᴴ) :=
        continuous_matrix fun x y => continuous_star.comp ((continuous_apply x).comp
          (continuous_apply y))
      exact isClosed_eq hcont continuous_id
    have hc2 : IsClosed {Ψ : Matrix Dom Dom ℂ | Ψ ⊙ funcAgreeMat f = funcAgreeMat f} := by
      have hcont : Continuous (fun Ψ : Matrix Dom Dom ℂ => Ψ ⊙ funcAgreeMat f) :=
        continuous_matrix fun x y =>
          ((continuous_apply y).comp (continuous_apply x)).mul continuous_const
      exact isClosed_eq hcont continuous_const
    have hc3 : IsClosed {Ψ : Matrix Dom Dom ℂ |
        (Ψ ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm ≤ δ} := by
      have hcont_had : Continuous (fun Ψ : Matrix Dom Dom ℂ =>
          Ψ ⊙ funcDisagreeMat f ⊙ distProj μ) :=
        continuous_matrix fun x y =>
          (((continuous_apply y).comp (continuous_apply x)).mul continuous_const).mul
            continuous_const
      exact isClosed_le (continuous_traceNorm.comp hcont_had) continuous_const
    have hc4 : IsClosed (⋂ x : Dom, ⋂ y : Dom,
        {Ψ : Matrix Dom Dom ℂ | f x ≠ f y → (μ x = 0 ∨ μ y = 0) → Ψ x y = 0}) := by
      refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      by_cases hcond : f x ≠ f y ∧ (μ x = 0 ∨ μ y = 0)
      · have : {Ψ : Matrix Dom Dom ℂ | f x ≠ f y → (μ x = 0 ∨ μ y = 0) → Ψ x y = 0} =
            {Ψ : Matrix Dom Dom ℂ | Ψ x y = 0} := by
          ext Ψ; simp [hcond.1, hcond.2]
        rw [this]
        exact isClosed_eq ((continuous_apply y).comp (continuous_apply x)) continuous_const
      · have : {Ψ : Matrix Dom Dom ℂ | f x ≠ f y → (μ x = 0 ∨ μ y = 0) → Ψ x y = 0} =
            Set.univ := by
          ext Ψ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro h1 h2; exact (hcond ⟨h1, h2⟩).elim
        rw [this]; exact isClosed_univ
    exact ((hc1.inter hc2).inter hc3).inter hc4
  let B : ℝ := max 1 (∑ x : Dom, ∑ y : Dom,
    if 0 < μ x ∧ 0 < μ y then max δ 0 / (Real.sqrt (μ x) * Real.sqrt (μ y)) else 0)
  have hbox : IsCompact (Set.univ.pi fun _ : Dom =>
      Set.univ.pi fun _ : Dom => Metric.closedBall (0 : ℂ) B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) B
  refine hbox.of_isClosed_subset hclosed fun Ψ hΨ => ?_
  intro x _ y _
  rw [Metric.mem_closedBall, dist_zero_right]
  let ΨM : Matrix Dom Dom ℂ := Ψ
  change ‖ΨM x y‖ ≤ B
  have hΨM : ΨM ∈ relaxedTargetSetSupp f μ δ := hΨ
  by_cases hf : f x = f y
  · have h1 := congr_fun (congr_fun hΨM.1.2.1 x) y
    change ΨM x y * funcAgreeMat f x y = funcAgreeMat f x y at h1
    simp only [funcAgreeMat_apply, hf, ↓reduceIte, mul_one] at h1
    rw [h1, norm_one]
    exact le_max_left _ _
  · by_cases hpos : 0 < μ x ∧ 0 < μ y
    · have hnorm_le : ‖(ΨM ⊙ funcDisagreeMat f ⊙ distProj μ) x y‖ ≤ δ := by
        let E : Matrix Dom Dom ℂ := Matrix.of fun a b => if a = x ∧ b = y then 1 else 0
        have hE_op : opNorm E ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
          change ‖applyMat E v‖ ≤ 1 * ‖v‖
          have hsq : ‖applyMat E v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            have hsingle : ∑ a : Dom, ‖(applyMat E v).ofLp a‖ ^ 2 = ‖v.ofLp y‖ ^ 2 := by
              rw [Finset.sum_eq_single x]
              · have hev : (applyMat E v).ofLp x = v.ofLp y := by
                  change (E *ᵥ v.ofLp) x = v.ofLp y
                  simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply]
                  rw [Finset.sum_eq_single y]
                  · simp
                  · intro b _ hb; simp [hb]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                rw [hev]
              · intro a _ ha
                have hev : (applyMat E v).ofLp a = 0 := by
                  change (E *ᵥ v.ofLp) a = 0
                  simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply]
                  exact Finset.sum_eq_zero fun b _ => by simp [ha]
                rw [hev, norm_zero, sq, mul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hsingle]
            exact Finset.single_le_sum (fun b _ => sq_nonneg ‖v.ofLp b‖) (Finset.mem_univ y)
          have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
          linarith
        have hhs : hsInner E (ΨM ⊙ funcDisagreeMat f ⊙ distProj μ) =
            (ΨM ⊙ funcDisagreeMat f ⊙ distProj μ) x y := by
          rw [hsInner_eq_sum, Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single y]
            · simp [E]
            · intro b _ hb; simp [E, hb]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro a _ ha
            exact Finset.sum_eq_zero fun b _ => by simp [E, ha]
          · intro h; exact (h (Finset.mem_univ _)).elim
        calc ‖(ΨM ⊙ funcDisagreeMat f ⊙ distProj μ) x y‖
            = ‖hsInner E (ΨM ⊙ funcDisagreeMat f ⊙ distProj μ)‖ := by rw [hhs]
          _ ≤ opNorm E * (ΨM ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm :=
              norm_hsInner_le_opNorm_mul_traceNorm _ _
          _ ≤ 1 * (ΨM ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm :=
              mul_le_mul_of_nonneg_right hE_op (Matrix.traceNorm_nonneg _)
          _ = (ΨM ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm := one_mul _
          _ ≤ δ := hΨM.1.2.2
      have hden_pos : 0 < Real.sqrt (μ x) * Real.sqrt (μ y) :=
        mul_pos (Real.sqrt_pos.mpr hpos.1) (Real.sqrt_pos.mpr hpos.2)
      have hent : ‖(ΨM ⊙ funcDisagreeMat f ⊙ distProj μ) x y‖ =
          ‖ΨM x y‖ * (Real.sqrt (μ x) * Real.sqrt (μ y)) := by
        have h1 : (ΨM ⊙ funcDisagreeMat f ⊙ distProj μ) x y =
            ΨM x y * ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ y) : ℂ)) := by
          simp only [Matrix.hadamard_apply, funcDisagreeMat_apply, ne_eq, hf,
            not_false_eq_true, ↓reduceIte, mul_one, distProj_apply]
        rw [h1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hle_div : ‖ΨM x y‖ ≤ max δ 0 / (Real.sqrt (μ x) * Real.sqrt (μ y)) := by
        rw [le_div_iff₀ hden_pos]
        linarith [le_max_left δ 0]
      have hterm_le : (if 0 < μ x ∧ 0 < μ y then
          max δ 0 / (Real.sqrt (μ x) * Real.sqrt (μ y)) else 0) ≤
          ∑ a : Dom, ∑ b : Dom,
            if 0 < μ a ∧ 0 < μ b then
              max δ 0 / (Real.sqrt (μ a) * Real.sqrt (μ b)) else 0 := by
        have hnn : ∀ a b : Dom, 0 ≤ (if 0 < μ a ∧ 0 < μ b then
            max δ 0 / (Real.sqrt (μ a) * Real.sqrt (μ b)) else 0) := fun a b => by
          split_ifs
          · exact div_nonneg (le_max_right _ _) (mul_nonneg (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _))
          · exact le_rfl
        calc (if 0 < μ x ∧ 0 < μ y then
                max δ 0 / (Real.sqrt (μ x) * Real.sqrt (μ y)) else 0)
            ≤ ∑ b : Dom, (if 0 < μ x ∧ 0 < μ b then
                max δ 0 / (Real.sqrt (μ x) * Real.sqrt (μ b)) else 0) :=
              Finset.single_le_sum (fun b _ => hnn x b) (Finset.mem_univ y)
          _ ≤ ∑ a : Dom, ∑ b : Dom, (if 0 < μ a ∧ 0 < μ b then
                max δ 0 / (Real.sqrt (μ a) * Real.sqrt (μ b)) else 0) :=
              Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnn a b)
                (Finset.mem_univ x)
      simp only [hpos, and_self, ↓reduceIte] at hterm_le
      exact hle_div.trans (hterm_le.trans (le_max_right _ _))
    · have h0 : μ x = 0 ∨ μ y = 0 := by
        by_cases hx : 0 < μ x
        · right; exact le_antisymm (not_lt.mp fun hy => hpos ⟨hx, hy⟩) (hμ.1 y)
        · left; exact le_antisymm (not_lt.mp hx) (hμ.1 x)
      rw [hΨM.2 x y hf h0, norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)

/-- Support-masking map `Ψ ↦ Ψ ⊙ (A_f + Δ_f ⊙ J_S)` mapping `R_δ^μ(f)` into `R` without
changing `distGamma2 μ (J - Ψ)`. -/
@[expose] noncomputable def maskToSupp
    (f : Dom → Ω) (μ : Dom → ℝ) (Ψ : Matrix Dom Dom ℂ) : Matrix Dom Dom ℂ :=
  Matrix.of fun x y =>
    @ite ℂ (f x = f y ∨ (0 < μ x ∧ 0 < μ y)) (Classical.propDecidable _) (Ψ x y) 0

omit [Fintype Dom] [DecidableEq Dom] in
lemma maskToSupp_apply (f : Dom → Ω) (μ : Dom → ℝ) (Ψ : Matrix Dom Dom ℂ)
    (x y : Dom) :
    maskToSupp f μ Ψ x y =
      @ite ℂ (f x = f y ∨ (0 < μ x ∧ 0 < μ y)) (Classical.propDecidable _) (Ψ x y) 0 := rfl

lemma maskToSupp_mem_supp [DecidableEq Ω]
    (f : Dom → Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) {δ : ℝ}
    {Ψ : Matrix Dom Dom ℂ} (hΨ : Ψ ∈ relaxedTargetSet f μ δ) :
    maskToSupp f μ Ψ ∈ relaxedTargetSetSupp f μ δ := by
  classical
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext x y
    have hH := congr_fun (congr_fun hΨ.1.eq x) y
    simp only [Matrix.conjTranspose_apply, maskToSupp, Matrix.of_apply] at hH ⊢
    by_cases h : f y = f x ∨ (0 < μ y ∧ 0 < μ x)
    · have h' : f x = f y ∨ (0 < μ x ∧ 0 < μ y) := by
        rcases h with h1 | ⟨h1, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr ⟨h2, h1⟩
      simp [h, h', hH]
    · have h' : ¬ (f x = f y ∨ (0 < μ x ∧ 0 < μ y)) := by
        rintro (h1 | ⟨h1, h2⟩)
        · exact h (Or.inl h1.symm)
        · exact h (Or.inr ⟨h2, h1⟩)
      simp [h, h']
  · ext x y
    have h1 := congr_fun (congr_fun hΨ.2.1 x) y
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, maskToSupp, Matrix.of_apply] at h1 ⊢
    by_cases hf : f x = f y
    · simp only [hf, ↓reduceIte, mul_one, true_or] at h1 ⊢
      exact h1
    · simp [hf]
  · have heq : maskToSupp f μ Ψ ⊙ funcDisagreeMat f ⊙ distProj μ =
        Ψ ⊙ funcDisagreeMat f ⊙ distProj μ := by
      ext x y
      simp only [Matrix.hadamard_apply, maskToSupp, funcDisagreeMat_apply, distProj_apply,
        Matrix.of_apply]
      by_cases hf : f x = f y
      · simp [hf]
      · by_cases hpos : 0 < μ x ∧ 0 < μ y
        · simp [hf, hpos]
        · have h0 : μ x = 0 ∨ μ y = 0 := by
            by_cases hx : 0 < μ x
            · right; exact le_antisymm (not_lt.mp fun hy => hpos ⟨hx, hy⟩) (hμ.1 y)
            · left; exact le_antisymm (not_lt.mp hx) (hμ.1 x)
          rcases h0 with hx | hy
          · simp [hx]
          · simp [hy]
    rw [heq]; exact hΨ.2.2
  · intro x y hne h0
    simp only [maskToSupp, Matrix.of_apply]
    have hnot : ¬ (f x = f y ∨ (0 < μ x ∧ 0 < μ y)) := by
      rintro (h1 | ⟨h1, h2⟩)
      · exact hne h1
      · rcases h0 with hx | hy <;> linarith
    simp [hnot]

lemma distGamma2_maskToSupp_eq [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (f : Dom → Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {Ψ : Matrix Dom Dom ℂ} (hΨ : Ψ ⊙ funcAgreeMat f = funcAgreeMat f) :
    distGamma2 μ (allOnes Dom - maskToSupp f μ Ψ) (disagreeMat inp) =
      distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) := by
  classical
  let S : Set Dom := {x : Dom | 0 < μ x}
  have hdiag1 : ∀ x : Dom, (allOnes Dom - Ψ) x x = 0 := fun x => by
    have h1 := congr_fun (congr_fun hΨ x) x
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
      mul_one] at h1
    simp [allOnes_apply, h1]
  have hdiag2 : ∀ x : Dom, (allOnes Dom - maskToSupp f μ Ψ) x x = 0 := fun x => by
    have h1 := congr_fun (congr_fun hΨ x) x
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
      mul_one] at h1
    simp [allOnes_apply, maskToSupp, h1]
  have hcov1 : FiltersCoverSupport μ (allOnes Dom - Ψ) (disagreeMat inp) := fun x y _ _ h =>
    filtersCover_disagreeMat_of_zeroDiag hinj hdiag1 x y h
  have hcov2 : FiltersCoverSupport μ (allOnes Dom - maskToSupp f μ Ψ) (disagreeMat inp) :=
    fun x y _ _ h => filtersCover_disagreeMat_of_zeroDiag hinj hdiag2 x y h
  have hsub : (allOnes Dom - maskToSupp f μ Ψ) ⊙ subIndicator S =
      (allOnes Dom - Ψ) ⊙ subIndicator S := by
    ext x y
    simp only [Matrix.hadamard_apply, Matrix.sub_apply, maskToSupp, subIndicator_apply,
      Matrix.of_apply,
      S, Set.mem_ofPred_eq]
    by_cases hpos : 0 < μ x ∧ 0 < μ y
    · simp [hpos.1, hpos.2]
    · by_cases hx : 0 < μ x
      · have hy : ¬ 0 < μ y := fun hy => hpos ⟨hx, hy⟩
        simp [hx, hy]
      · simp [hx]
  rw [(distGamma2_support_restriction hμ hcov2 S (fun _ hx => hx)).1, hsub,
    ← (distGamma2_support_restriction hμ hcov1 S (fun _ hx => hx)).1]

/-- Lemma 6.2 (`lem:radv-compact-restriction`): `relaxedAdv` can be restricted to the nonempty,
convex, compact set `relaxedTargetSetSupp f μ δ`, and the minimum is attained. -/
theorem radv_compact_restriction [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (f : Dom → Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (relaxedTargetSetSupp f μ δ).Nonempty ∧
    Convex ℝ (relaxedTargetSetSupp f μ δ) ∧
    IsCompact (relaxedTargetSetSupp f μ δ) ∧
    relaxedAdv inp f μ δ = sInf {v : ℝ | ∃ Ψ ∈ relaxedTargetSetSupp f μ δ,
      v = distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp)} ∧
    ∃ Ψ ∈ relaxedTargetSetSupp f μ δ,
      distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) = relaxedAdv inp f μ δ := by
  have hne : (relaxedTargetSetSupp f μ δ).Nonempty :=
    ⟨funcAgreeMat f, funcAgreeMat_mem_relaxedTargetSetSupp f μ hδ⟩
  have hconv := relaxedTargetSetSupp_convex f μ δ
  have hcomp := relaxedTargetSetSupp_isCompact f hμ δ
  have hnonneg : ∀ Ψ ∈ relaxedTargetSet f μ δ,
      0 ≤ distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) := fun Ψ hΨ => by
    have hdiag : ∀ x, (allOnes Dom - Ψ) x x = 0 := fun x => by
      have h1 := congr_fun (congr_fun hΨ.2.1 x) x
      simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
        mul_one] at h1
      simp [allOnes_apply, h1]
    exact distGamma2_nonneg hμ fun x y _ _ h =>
      filtersCover_disagreeMat_of_zeroDiag hinj hdiag x y h
  have hbdd_full : BddBelow {v : ℝ | ∃ Ψ ∈ relaxedTargetSet f μ δ,
      v = distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp)} :=
    ⟨0, by rintro _ ⟨Ψ, hΨ, rfl⟩; exact hnonneg Ψ hΨ⟩
  have hbdd_supp : BddBelow {v : ℝ | ∃ Ψ ∈ relaxedTargetSetSupp f μ δ,
      v = distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp)} :=
    ⟨0, by rintro _ ⟨Ψ, hΨ, rfl⟩; exact hnonneg Ψ hΨ.1⟩
  have heq_inf : relaxedAdv inp f μ δ = sInf {v : ℝ | ∃ Ψ ∈ relaxedTargetSetSupp f μ δ,
      v = distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp)} := by
    refine le_antisymm ?_ ?_
    · refine le_csInf ?_ ?_
      · obtain ⟨Ψ₀, hΨ₀⟩ := hne; exact ⟨_, Ψ₀, hΨ₀, rfl⟩
      · rintro _ ⟨Ψ, hΨ, rfl⟩
        exact csInf_le hbdd_full ⟨Ψ, hΨ.1, rfl⟩
    · refine le_csInf ?_ ?_
      · obtain ⟨Ψ₀, hΨ₀⟩ := hne; exact ⟨_, Ψ₀, hΨ₀.1, rfl⟩
      · rintro _ ⟨Ψ, hΨ, rfl⟩
        rw [← distGamma2_maskToSupp_eq hinj f hμ hΨ.2.1]
        exact csInf_le hbdd_supp ⟨maskToSupp f μ Ψ, maskToSupp_mem_supp f hμ hΨ, rfl⟩
  -- Continuity of Ψ ↦ distGamma2 μ (J - Ψ) (disagreeMat inp) on relaxedTargetSetSupp
  obtain ⟨_, _, _, hcont_all⟩ := equiv_avg_gamma2_query hinj
  let φ : Matrix Dom Dom ℂ → Matrix Dom Dom ℂ × (Dom → ℝ) := fun Ψ => (allOnes Dom - Ψ, μ)
  have hφ_cont : Continuous φ :=
    (continuous_const.sub continuous_id).prodMk continuous_const
  have hφ_maps : Set.MapsTo φ (relaxedTargetSetSupp f μ δ)
      ({B : Matrix Dom Dom ℂ | B.IsHermitian ∧ ∀ x : Dom, B x x = 0} ×ˢ
        {ν : Dom → ℝ | IsProbDist ν}) := by
    intro Ψ hΨ
    refine ⟨⟨allOnes_isHermitian.sub hΨ.1.1, fun x => ?_⟩, hμ⟩
    have h1 := congr_fun (congr_fun hΨ.1.2.1 x) x
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
      mul_one] at h1
    change (allOnes Dom - Ψ) x x = 0
    simp only [Matrix.sub_apply, allOnes_apply, h1, sub_self]
  have hcont_obj : ContinuousOn
      (fun Ψ => distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp))
      (relaxedTargetSetSupp f μ δ) := by
    have hcomp_c := hcont_all.comp hφ_cont.continuousOn hφ_maps
    exact hcomp_c
  obtain ⟨Ψopt, hΨopt_mem, hΨopt_min⟩ := hcomp.exists_isMinOn hne hcont_obj
  refine ⟨hne, hconv, hcomp, heq_inf, Ψopt, hΨopt_mem, ?_⟩
  rw [heq_inf]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, Ψopt, hΨopt_mem, rfl⟩ ?_
    rintro _ ⟨Ψ, hΨ, rfl⟩
    exact hΨopt_min hΨ
  · exact csInf_le hbdd_supp ⟨Ψopt, hΨopt_mem, rfl⟩

lemma relaxedAdv_le_of_mem [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {δ : ℝ}
    {Ψ : Matrix Dom Dom ℂ} (hΨ : Ψ ∈ relaxedTargetSet f μ δ) :
    relaxedAdv inp f μ δ ≤ distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) := by
  have hbdd : BddBelow {v : ℝ | ∃ Ψ' ∈ relaxedTargetSet f μ δ,
      v = distGamma2 μ (allOnes Dom - Ψ') (disagreeMat inp)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Ψ', hΨ', rfl⟩
    have hdiag : ∀ x, (allOnes Dom - Ψ') x x = 0 := fun x => by
      have h1 := congr_fun (congr_fun hΨ'.2.1 x) x
      simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
        mul_one] at h1
      simp [allOnes_apply, h1]
    exact distGamma2_nonneg hμ fun x y _ _ h =>
      filtersCover_disagreeMat_of_zeroDiag hinj hdiag x y h
  exact csInf_le hbdd ⟨Ψ, hΨ, rfl⟩

end DefAndCompact

/-! ### Universal hardness certificates (`lem:radv-universal-hardness-cert`) -/

section UniversalCert

variable {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Proposition 6.3, part 1 (`lem:radv-universal-hardness-cert`): minimax characterization of
`relaxedAdv` for general functional problems, with attainment of the outer maximum. -/
theorem radv_universal_hardness_cert [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (f : Dom → Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    let hval : Matrix Dom Dom ℂ → ℝ := fun Γ =>
      sInf {w : ℝ | ∃ Ψ ∈ relaxedTargetSet f μ δ,
        w = hsInnerRe Γ ((allOnes Dom - Ψ) ⊙ distProj μ)}
    relaxedAdv inp f μ δ = sSup {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hval Γ} ∧
    ∃ Γ ∈ queryAdvSet inp, hval Γ = relaxedAdv inp f μ δ := by
  intro hval
  obtain ⟨hL_comp, hL_conv, hL_eq, _⟩ := equiv_avg_gamma2_query hinj
  obtain ⟨hK_ne, hK_conv, hK_comp, hradv_eq, _⟩ := radv_compact_restriction hinj f hμ hδ
  have hL_ne : (queryAdvSet inp).Nonempty := ⟨0, zero_mem_queryAdvSet inp⟩
  let g : Matrix Dom Dom ℂ → Matrix Dom Dom ℂ → ℝ := fun Γ Ψ =>
    hsInnerRe Γ ((allOnes Dom - Ψ) ⊙ distProj μ)
  have hg_cont_left : ∀ Ψ, Continuous (fun Γ => g Γ Ψ) := fun Ψ => by
    have hEq : (fun Γ => g Γ Ψ) = fun Γ =>
        (∑ x : Dom, ∑ y : Dom,
          star (Γ x y) * ((allOnes Dom - Ψ) ⊙ distProj μ) x y).re := by
      ext Γ; simp [g, hsInnerRe_def, hsInner_eq_sum]
    rw [hEq]; fun_prop
  have hg_cont_right : ∀ Γ, Continuous (fun Ψ => g Γ Ψ) := fun Γ => by
    have hEq : (fun Ψ => g Γ Ψ) = fun Ψ =>
        (∑ x : Dom, ∑ y : Dom,
          star (Γ x y) * ((allOnes Dom x y - Ψ x y) * distProj μ x y)).re := by
      ext Ψ; simp [g, hsInnerRe_def, hsInner_eq_sum, Matrix.hadamard_apply]
    rw [hEq]; fun_prop
  have hg_lin_left : ∀ Ψ Γ₁ Γ₂ (a b : ℝ),
      g (a • Γ₁ + b • Γ₂) Ψ = a * g Γ₁ Ψ + b * g Γ₂ Ψ := fun Ψ Γ₁ Γ₂ a b => by
    have hsmul : ∀ (c : ℝ) (M : Matrix Dom Dom ℂ), c • M = (c : ℂ) • M := fun c M => by
      ext i j; simp [Complex.real_smul]
    simp only [g, hsmul, hsInnerRe_def, hsInner_add_left, hsInner_smul_left, Complex.star_def,
      Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hg_aff_right : ∀ Γ Ψ₁ Ψ₂ (a b : ℝ), a + b = 1 →
      g Γ (a • Ψ₁ + b • Ψ₂) = a * g Γ Ψ₁ + b * g Γ Ψ₂ := fun Γ Ψ₁ Ψ₂ a b hab => by
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have hsplit : (allOnes Dom - (a • Ψ₁ + b • Ψ₂)) ⊙ distProj μ =
        (a : ℂ) • ((allOnes Dom - Ψ₁) ⊙ distProj μ) +
        (b : ℂ) • ((allOnes Dom - Ψ₂) ⊙ distProj μ) := by
      ext x y
      simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul]
      calc (allOnes Dom x y - ((a : ℂ) * Ψ₁ x y + (b : ℂ) * Ψ₂ x y)) * distProj μ x y
          = (((a : ℂ) + (b : ℂ)) * allOnes Dom x y -
              ((a : ℂ) * Ψ₁ x y + (b : ℂ) * Ψ₂ x y)) * distProj μ x y := by rw [hab_c, one_mul]
        _ = (a : ℂ) * ((allOnes Dom x y - Ψ₁ x y) * distProj μ x y) +
            (b : ℂ) * ((allOnes Dom x y - Ψ₂ x y) * distProj μ x y) := by ring
    simp only [g, hsplit, hsInnerRe_def, hsInner_add_right, hsInner_smul_right, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Apply Sion's minimax on L = queryAdvSet inp and K = relaxedTargetSetSupp f μ δ
  obtain ⟨⟨Γopt, hΓopt_mem, hΓopt_max_img⟩, hsion⟩ :=
    sion_minimax_real hL_ne hL_conv hL_comp hK_ne hK_conv (f := g)
      (fun Ψ _ => (hg_cont_left Ψ).continuousOn.upperSemicontinuousOn)
      (fun Ψ _ => fun r => by
        intro Γ₁ hΓ₁ Γ₂ hΓ₂ a b ha hb hab
        refine ⟨hL_conv hΓ₁.1 hΓ₂.1 ha hb hab, ?_⟩
        dsimp only; rw [hg_lin_left Ψ Γ₁ Γ₂ a b]
        have h1 : a * r ≤ a * g Γ₁ Ψ := mul_le_mul_of_nonneg_left hΓ₁.2 ha
        have h2 : b * r ≤ b * g Γ₂ Ψ := mul_le_mul_of_nonneg_left hΓ₂.2 hb
        have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
        linarith)
      (fun Γ _ => (hg_cont_right Γ).continuousOn.lowerSemicontinuousOn)
      (fun Γ _ => fun r => by
        intro Ψ₁ hΨ₁ Ψ₂ hΨ₂ a b ha hb hab
        refine ⟨hK_conv hΨ₁.1 hΨ₂.1 ha hb hab, ?_⟩
        dsimp only; rw [hg_aff_right Γ Ψ₁ Ψ₂ a b hab]
        have h1 : a * g Γ Ψ₁ ≤ a * r := mul_le_mul_of_nonneg_left hΨ₁.2 ha
        have h2 : b * g Γ Ψ₂ ≤ b * r := mul_le_mul_of_nonneg_left hΨ₂.2 hb
        have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
        linarith)
      (fun Γ _ => by
        obtain ⟨Ψ₀, _, hΨ₀_min⟩ := hK_comp.exists_isMinOn hK_ne (hg_cont_right Γ).continuousOn
        refine ⟨g Γ Ψ₀, ?_⟩
        rintro _ ⟨Ψ, hΨ, rfl⟩; exact hΨ₀_min hΨ)
  -- Enlarging K = relaxedTargetSetSupp back to relaxedTargetSet preserves the inner infimum
  have hinner_eq_full : ∀ Γ : Matrix Dom Dom ℂ,
      sInf (g Γ '' relaxedTargetSetSupp f μ δ) = hval Γ := fun Γ => by
    have hmask_g : ∀ Ψ ∈ relaxedTargetSet f μ δ, g Γ (maskToSupp f μ Ψ) = g Γ Ψ := fun Ψ _ => by
      have heq : (allOnes Dom - maskToSupp f μ Ψ) ⊙ distProj μ =
          (allOnes Dom - Ψ) ⊙ distProj μ := by
        ext x y
        simp only [Matrix.hadamard_apply, Matrix.sub_apply, maskToSupp, distProj_apply,
          Matrix.of_apply]
        by_cases hpos : 0 < μ x ∧ 0 < μ y
        · simp [hpos]
        · by_cases hx : 0 < μ x
          · have hy : μ y = 0 := le_antisymm (not_lt.mp fun hy => hpos ⟨hx, hy⟩) (hμ.1 y)
            simp [hy]
          · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
            simp [hx0]
      simp [g, heq]
    obtain ⟨Ψ₀, _, hΨ₀_min⟩ := hK_comp.exists_isMinOn hK_ne (hg_cont_right Γ).continuousOn
    have hbdd_supp : BddBelow (g Γ '' relaxedTargetSetSupp f μ δ) :=
      ⟨g Γ Ψ₀, by rintro _ ⟨Ψ, hΨ, rfl⟩; exact hΨ₀_min hΨ⟩
    have hbdd_full : BddBelow {w : ℝ | ∃ Ψ ∈ relaxedTargetSet f μ δ, w = g Γ Ψ} :=
      ⟨g Γ Ψ₀, by
        rintro _ ⟨Ψ, hΨ, rfl⟩
        rw [← hmask_g Ψ hΨ]
        exact hΨ₀_min (maskToSupp_mem_supp f hμ hΨ)⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf ?_ ?_
      · obtain ⟨Ψ₁, hΨ₁⟩ := hK_ne; exact ⟨_, Ψ₁, hΨ₁.1, rfl⟩
      · rintro _ ⟨Ψ, hΨ, rfl⟩
        change sInf (g Γ '' relaxedTargetSetSupp f μ δ) ≤ g Γ Ψ
        rw [← hmask_g Ψ hΨ]
        exact csInf_le hbdd_supp ⟨maskToSupp f μ Ψ, maskToSupp_mem_supp f hμ hΨ, rfl⟩
    · refine le_csInf ?_ ?_
      · obtain ⟨Ψ₁, hΨ₁⟩ := hK_ne; exact ⟨_, Ψ₁, hΨ₁, rfl⟩
      · rintro _ ⟨Ψ, hΨ, rfl⟩
        exact csInf_le hbdd_full ⟨Ψ, hΨ.1, rfl⟩
  have hinner_sup : ∀ Ψ ∈ relaxedTargetSetSupp f μ δ,
      sSup ((fun Γ => g Γ Ψ) '' queryAdvSet inp) =
        distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) := fun Ψ hΨ => by
    have hB_herm : (allOnes Dom - Ψ).IsHermitian := allOnes_isHermitian.sub hΨ.1.1
    have hB_diag : ∀ x : Dom, (allOnes Dom - Ψ) x x = 0 := fun x => by
      have h1 := congr_fun (congr_fun hΨ.1.2.1 x) x
      simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
        mul_one] at h1
      simp [allOnes_apply, h1]
    rw [(hL_eq μ hμ (allOnes Dom - Ψ) hB_herm hB_diag).1]
    congr 1; ext w; simp [Set.mem_image, g, eq_comm]
  have hRHS_eq : sInf ((fun Ψ => sSup ((fun Γ => g Γ Ψ) '' queryAdvSet inp)) ''
      relaxedTargetSetSupp f μ δ) = relaxedAdv inp f μ δ := by
    rw [hradv_eq]
    congr 1; ext v
    constructor
    · rintro ⟨Ψ, hΨ, rfl⟩; exact ⟨Ψ, hΨ, hinner_sup Ψ hΨ⟩
    · rintro ⟨Ψ, hΨ, rfl⟩; exact ⟨Ψ, hΨ, hinner_sup Ψ hΨ⟩
  have hLHS_eq : sSup ((fun Γ => sInf (g Γ '' relaxedTargetSetSupp f μ δ)) '' queryAdvSet inp) =
      sSup {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hval Γ} := by
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, hinner_eq_full, eq_comm]
  have hminimax : relaxedAdv inp f μ δ = sSup {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hval Γ} := by
    rw [← hRHS_eq, ← hsion, hLHS_eq]
  have hΓopt_max : ∀ Γ ∈ queryAdvSet inp, hval Γ ≤ hval Γopt := fun Γ hΓ => by
    simpa only [hinner_eq_full] using hΓopt_max_img Γ hΓ
  have hΓopt_val : hval Γopt = relaxedAdv inp f μ δ := by
    rw [hminimax]
    refine le_antisymm ?_ ?_
    · exact le_csSup ⟨hval Γopt, by rintro _ ⟨Γ, hΓ, rfl⟩; exact hΓopt_max Γ hΓ⟩
        ⟨Γopt, hΓopt_mem, rfl⟩
    · refine csSup_le ⟨hval Γopt, Γopt, hΓopt_mem, rfl⟩ ?_
      rintro _ ⟨Γ, hΓ, rfl⟩; exact hΓopt_max Γ hΓ
  exact ⟨hminimax, Γopt, hΓopt_mem, hΓopt_val⟩

/-- Proposition 6.3, part 2 (`lem:radv-universal-hardness-cert`, decision case):
for a decision problem `g : Dom → Bool`,
`rAdv_δ^μ(g) = max_{Γ = Γ†, Γ ⊙ Δ_g = Γ, max_i ‖Γ ⊙ Δ_i‖ ≤ 1} (⟨Γ, Δ_g ⊙ |μ⟩⟨μ|⟩ - δ ‖Γ‖)`,
with attainment of the maximum. -/
theorem radv_decision_dual
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (g : Dom → Bool) {μ : Dom → ℝ} (hμ : IsProbDist μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    let obj : Matrix Dom Dom ℂ → ℝ := fun Γ =>
      hsInnerRe Γ (funcDisagreeMat g ⊙ distProj μ) - δ * opNorm Γ
    let Dset : Set (Matrix Dom Dom ℂ) :=
      {Γ : Matrix Dom Dom ℂ | Γ.IsHermitian ∧ Γ ⊙ funcDisagreeMat g = Γ ∧
        ∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1}
    relaxedAdv inp g μ δ = sSup {v : ℝ | ∃ Γ ∈ Dset, v = obj Γ} ∧
    ∃ Γ ∈ Dset, obj Γ = relaxedAdv inp g μ δ := by
  classical
  intro obj Dset
  let S : Set Dom := {x : Dom | 0 < μ x}
  let hval : Matrix Dom Dom ℂ → ℝ := fun Γ =>
    sInf {w : ℝ | ∃ Ψ ∈ relaxedTargetSet g μ δ,
      w = hsInnerRe Γ ((allOnes Dom - Ψ) ⊙ distProj μ)}
  obtain ⟨hminimax, Γ₀, hΓ₀_mem, hΓ₀_val⟩ := radv_universal_hardness_cert hinj g hμ hδ
  have hΓ₀_hval : hval Γ₀ = relaxedAdv inp g μ δ := hΓ₀_val
  -- Helper: for any Γ ∈ Dset with Γ = Γ ⊙ J_S, hval Γ = obj Γ
  have hhval_eq_obj : ∀ Γ : Matrix Dom Dom ℂ,
      Γ.IsHermitian → Γ ⊙ funcDisagreeMat g = Γ → Γ ⊙ subIndicator S = Γ →
      hval Γ = obj Γ := by
    intro Γ hΓ_herm hΓ_dis hΓ_S
    let Kset : Set (Matrix Dom Dom ℂ) :=
      {K : Matrix Dom Dom ℂ | K.IsHermitian ∧ K ⊙ funcDisagreeMat g = K ∧
        K ⊙ subIndicator S = K ∧ K.traceNorm ≤ δ}
    have hK_bij : ∀ K ∈ Kset, ∃ Ψ ∈ relaxedTargetSet g μ δ,
        Ψ ⊙ funcDisagreeMat g ⊙ distProj μ = K := by
      intro K hK
      let Ψ : Matrix Dom Dom ℂ := Matrix.of fun x y =>
        if g x = g y then 1
        else if 0 < μ x ∧ 0 < μ y then K x y / (distProj μ x y) else 0
      have hΨ_dis : Ψ ⊙ funcDisagreeMat g ⊙ distProj μ = K := by
        ext x y
        simp only [Matrix.hadamard_apply, Ψ, funcDisagreeMat_apply, Matrix.of_apply]
        by_cases hgf : g x = g y
        · have h0 := congr_fun (congr_fun hK.2.1 x) y
          simp only [Matrix.hadamard_apply, funcDisagreeMat_apply] at h0
          rw [hgf] at h0 ⊢
          simp only [↓reduceIte, ne_eq, not_true_eq_false, mul_zero, zero_mul] at h0 ⊢
          exact h0
        · by_cases hpos : 0 < μ x ∧ 0 < μ y
          · have hdp_ne : distProj μ x y ≠ 0 := by
              rw [distProj_apply]
              exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos.1)))
                (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos.2)))
            simp only [hgf, hpos, ↓reduceIte, mul_one, ne_eq, not_false_eq_true]
            exact div_mul_cancel₀ _ hdp_ne
          · have h0 := congr_fun (congr_fun hK.2.2.1 x) y
            simp only [Matrix.hadamard_apply, subIndicator_apply, S,
              Set.mem_ofPred_eq] at h0
            have hK0 : K x y = 0 := by
              by_cases hx : 0 < μ x
              · have hy : ¬ 0 < μ y := fun hy => hpos ⟨hx, hy⟩
                simpa [hx, hy] using h0.symm
              · simpa [hx] using h0.symm
            simp [hgf, hpos, hK0]
      refine ⟨Ψ, ⟨?_, ?_, ?_⟩, hΨ_dis⟩
      · ext x y
        have hKh := congr_fun (congr_fun hK.1.eq x) y
        simp only [Matrix.conjTranspose_apply, Ψ, Matrix.of_apply] at hKh ⊢
        by_cases hgf : g y = g x
        · rw [hgf]; simp
        · have hgf' : g x ≠ g y := Ne.symm hgf
          by_cases hpos : 0 < μ y ∧ 0 < μ x
          · simp only [hgf, hpos, hgf', and_self, ↓reduceIte, star_div₀]
            rw [hKh]
            have hdp_star : star (distProj μ y x) = distProj μ x y := by
              simp [distProj_apply, mul_comm]
            rw [hdp_star]
          · have hpos' : ¬ (0 < μ x ∧ 0 < μ y) := fun ⟨h1, h2⟩ => hpos ⟨h2, h1⟩
            simp only [hgf, hpos, hgf', hpos', ↓reduceIte, star_zero]
      · ext x y
        simp only [Matrix.hadamard_apply, Ψ, funcAgreeMat_apply, Matrix.of_apply]
        by_cases hgf : g x = g y <;> simp [hgf]
      · rw [hΨ_dis]; exact hK.2.2.2
    have hrewrite : ∀ Ψ ∈ relaxedTargetSet g μ δ,
        hsInnerRe Γ ((allOnes Dom - Ψ) ⊙ distProj μ) =
          hsInnerRe Γ (funcDisagreeMat g ⊙ distProj μ) -
            hsInnerRe Γ (Ψ ⊙ funcDisagreeMat g ⊙ distProj μ) := fun Ψ hΨ => by
      have hdecomp : (allOnes Dom - Ψ) ⊙ distProj μ =
          funcDisagreeMat g ⊙ distProj μ - Ψ ⊙ funcDisagreeMat g ⊙ distProj μ := by
        ext x y
        have h1 := congr_fun (congr_fun hΨ.2.1 x) y
        simp only [Matrix.hadamard_apply, Matrix.sub_apply, allOnes_apply, funcAgreeMat_apply,
          funcDisagreeMat_apply] at h1 ⊢
        by_cases hgf : g x = g y
        · simp only [hgf, ↓reduceIte, mul_one] at h1
          simp [hgf, h1]
        · simp [hgf]; ring
      rw [hdecomp, hsInnerRe_def, hsInner_sub_right, Complex.sub_re]
      rfl
    have hsupK : sSup {u : ℝ | ∃ K ∈ Kset, u = hsInnerRe Γ K} = δ * opNorm Γ := by
      rw [← sup_hsInnerRe_hermitian_traceNorm_le hΓ_herm hδ]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨0, 0, ⟨Matrix.isHermitian_zero, by ext; simp, by ext; simp, by simp [hδ]⟩,
            by simp [hsInnerRe_def, hsInner_def]⟩ ?_
        rintro _ ⟨K, hK, rfl⟩
        refine le_csSup ?_ ⟨K, hK.1, hK.2.2.2, rfl⟩
        refine ⟨δ * opNorm Γ, ?_⟩
        rintro _ ⟨K', _, hK'_tn, rfl⟩
        calc hsInnerRe Γ K' ≤ ‖hsInner Γ K'‖ := Complex.re_le_norm _
          _ ≤ opNorm Γ * K'.traceNorm := norm_hsInner_le_opNorm_mul_traceNorm Γ K'
          _ ≤ opNorm Γ * δ := mul_le_mul_of_nonneg_left hK'_tn (opNorm_nonneg Γ)
          _ = δ * opNorm Γ := mul_comm _ _
      · refine csSup_le ⟨0, 0, Matrix.isHermitian_zero, by simp [hδ],
            by simp [hsInnerRe_def, hsInner_def]⟩ ?_
        rintro _ ⟨K, hK_herm, hK_tn, rfl⟩
        let K' : Matrix Dom Dom ℂ := K ⊙ funcDisagreeMat g ⊙ subIndicator S
        have hK'_mem : K' ∈ Kset := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · ext x y
            have hKh := congr_fun (congr_fun hK_herm.eq x) y
            simp only [Matrix.conjTranspose_apply, K', Matrix.hadamard_apply, funcDisagreeMat_apply,
              subIndicator_apply, S, Set.mem_ofPred_eq] at hKh ⊢
            by_cases hgf : g x = g y
            · rw [hgf]; simp
            · have hgf' : g y ≠ g x := Ne.symm hgf
              by_cases hx : 0 < μ x <;> by_cases hy : 0 < μ y <;> simp [hgf, hgf', hx, hy, hKh]
          · ext x y
            simp only [K', Matrix.hadamard_apply, funcDisagreeMat_apply]
            by_cases hgf : g x = g y <;> simp [hgf]
          · ext x y
            simp only [K', Matrix.hadamard_apply, subIndicator_apply]
            by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
          · exact (traceNorm_hadamard_subIndicator_le S _).trans
              ((traceNorm_hadamard_decision_disagree_le g K).trans hK_tn)
        have hinner_eq : hsInnerRe Γ K = hsInnerRe Γ K' := by
          have hΓ_mask : Γ = Γ ⊙ funcDisagreeMat g ⊙ subIndicator S := by
            rw [hΓ_dis, hΓ_S]
          conv_lhs => rw [hΓ_mask]
          simp only [hsInnerRe_def, hsInner_eq_sum, K']
          congr 1
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [Matrix.hadamard_apply, funcDisagreeMat_apply, subIndicator_apply
            ]
          by_cases hgf : g x = g y <;> by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
            simp [hgf, hx, hy]
        rw [hinner_eq]
        refine le_csSup ?_ ⟨K', hK'_mem, rfl⟩
        refine ⟨δ * opNorm Γ, ?_⟩
        rintro _ ⟨K'', hK'', rfl⟩
        calc hsInnerRe Γ K'' ≤ ‖hsInner Γ K''‖ := Complex.re_le_norm _
          _ ≤ opNorm Γ * K''.traceNorm := norm_hsInner_le_opNorm_mul_traceNorm Γ K''
          _ ≤ opNorm Γ * δ := mul_le_mul_of_nonneg_left hK''.2.2.2 (opNorm_nonneg Γ)
          _ = δ * opNorm Γ := mul_comm _ _
    refine le_antisymm ?_ ?_
    · have hsub_le : δ * opNorm Γ ≤ hsInnerRe Γ (funcDisagreeMat g ⊙ distProj μ) - hval Γ := by
        rw [← hsupK]
        refine csSup_le ⟨0, 0, ⟨Matrix.isHermitian_zero, by ext; simp, by ext; simp, by simp [hδ]⟩,
            by simp [hsInnerRe_def, hsInner_def]⟩ ?_
        rintro _ ⟨K, hK, rfl⟩
        obtain ⟨Ψ, hΨ, hΨK⟩ := hK_bij K hK
        have hbdd : BddBelow {w : ℝ | ∃ Ψ' ∈ relaxedTargetSet g μ δ,
            w = hsInnerRe Γ ((allOnes Dom - Ψ') ⊙ distProj μ)} := by
          refine ⟨hsInnerRe Γ (funcDisagreeMat g ⊙ distProj μ) - δ * opNorm Γ, ?_⟩
          rintro _ ⟨Ψ', hΨ', rfl⟩
          rw [hrewrite Ψ' hΨ']
          have hle : hsInnerRe Γ (Ψ' ⊙ funcDisagreeMat g ⊙ distProj μ) ≤ δ * opNorm Γ := by
            calc hsInnerRe Γ (Ψ' ⊙ funcDisagreeMat g ⊙ distProj μ)
                ≤ ‖hsInner Γ (Ψ' ⊙ funcDisagreeMat g ⊙ distProj μ)‖ := Complex.re_le_norm _
              _ ≤ opNorm Γ * (Ψ' ⊙ funcDisagreeMat g ⊙ distProj μ).traceNorm :=
                  norm_hsInner_le_opNorm_mul_traceNorm _ _
              _ ≤ opNorm Γ * δ := mul_le_mul_of_nonneg_left hΨ'.2.2 (opNorm_nonneg Γ)
              _ = δ * opNorm Γ := mul_comm _ _
          linarith
        have hle := csInf_le hbdd ⟨Ψ, hΨ, rfl⟩
        rw [hrewrite Ψ hΨ, hΨK] at hle
        linarith
      dsimp only [obj]; linarith
    · refine le_csInf ⟨_, funcAgreeMat g, (funcAgreeMat_mem_relaxedTargetSetSupp g μ hδ).1, rfl⟩ ?_
      rintro _ ⟨Ψ, hΨ, rfl⟩
      rw [hrewrite Ψ hΨ]
      have hle : hsInnerRe Γ (Ψ ⊙ funcDisagreeMat g ⊙ distProj μ) ≤ δ * opNorm Γ := by
        calc hsInnerRe Γ (Ψ ⊙ funcDisagreeMat g ⊙ distProj μ)
            ≤ ‖hsInner Γ (Ψ ⊙ funcDisagreeMat g ⊙ distProj μ)‖ := Complex.re_le_norm _
          _ ≤ opNorm Γ * (Ψ ⊙ funcDisagreeMat g ⊙ distProj μ).traceNorm :=
              norm_hsInner_le_opNorm_mul_traceNorm _ _
          _ ≤ opNorm Γ * δ := mul_le_mul_of_nonneg_left hΨ.2.2 (opNorm_nonneg Γ)
          _ = δ * opNorm Γ := mul_comm _ _
      dsimp only [obj]; linarith
  -- Construct optimal Γ' = Γ₀ ⊙ Δ_g ⊙ J_S ∈ Dset
  let Γ' : Matrix Dom Dom ℂ := Γ₀ ⊙ funcDisagreeMat g ⊙ subIndicator S
  have hΓ'_herm : Γ'.IsHermitian := by
    ext x y
    have h0 := congr_fun (congr_fun hΓ₀_mem.1.eq x) y
    simp only [Matrix.conjTranspose_apply, Γ', Matrix.hadamard_apply, funcDisagreeMat_apply,
      subIndicator_apply] at h0 ⊢
    by_cases hgf : g x = g y
    · rw [hgf]; simp
    · have hgf' : g y ≠ g x := Ne.symm hgf
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hgf, hgf', hx, hy, h0]
  have hΓ'_dis : Γ' ⊙ funcDisagreeMat g = Γ' := by
    ext x y
    simp only [Γ', Matrix.hadamard_apply, funcDisagreeMat_apply]
    by_cases hgf : g x = g y <;> simp [hgf]
  have hΓ'_S : Γ' ⊙ subIndicator S = Γ' := by
    ext x y
    simp only [Γ', Matrix.hadamard_apply, subIndicator_apply]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
  have hΓ'_filt : ∀ i : ι, opNorm (Γ' ⊙ disagreeMat inp i) ≤ 1 := fun i => by
    have hassoc : Γ' ⊙ disagreeMat inp i =
        ((Γ₀ ⊙ disagreeMat inp i) ⊙ funcDisagreeMat g) ⊙ subIndicator S := by
      ext x y; simp only [Γ', Matrix.hadamard_apply]; ring
    rw [hassoc]
    calc opNorm (((Γ₀ ⊙ disagreeMat inp i) ⊙ funcDisagreeMat g) ⊙ subIndicator S)
        ≤ gamma2 (subIndicator S) * opNorm ((Γ₀ ⊙ disagreeMat inp i) ⊙ funcDisagreeMat g) :=
          opNorm_hadamard_le_gamma2_mul_opNorm _ _
      _ ≤ 1 * opNorm ((Γ₀ ⊙ disagreeMat inp i) ⊙ funcDisagreeMat g) :=
          mul_le_mul_of_nonneg_right (gamma2_subIndicator_le_one S) (opNorm_nonneg _)
      _ = opNorm ((Γ₀ ⊙ disagreeMat inp i) ⊙ funcDisagreeMat g) := one_mul _
      _ ≤ gamma2 (funcDisagreeMat g) * opNorm (Γ₀ ⊙ disagreeMat inp i) :=
          opNorm_hadamard_le_gamma2_mul_opNorm _ _
      _ ≤ 1 * opNorm (Γ₀ ⊙ disagreeMat inp i) :=
          mul_le_mul_of_nonneg_right (gamma2_decision_disagreeMat_le_one g) (opNorm_nonneg _)
      _ = opNorm (Γ₀ ⊙ disagreeMat inp i) := one_mul _
      _ ≤ 1 := hΓ₀_mem.2.2 i
  have hΓ'_Dset : Γ' ∈ Dset := ⟨hΓ'_herm, hΓ'_dis, hΓ'_filt⟩
  have hΓ'_hval : hval Γ' = hval Γ₀ := by
    dsimp only [hval]
    congr 1; ext w
    have hinner : ∀ Ψ ∈ relaxedTargetSet g μ δ,
        hsInnerRe Γ' ((allOnes Dom - Ψ) ⊙ distProj μ) =
          hsInnerRe Γ₀ ((allOnes Dom - Ψ) ⊙ distProj μ) := fun Ψ hΨ => by
      simp only [hsInnerRe_def, hsInner_eq_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hgf : g x = g y
      · have h1 := congr_fun (congr_fun hΨ.2.1 x) y
        simp only [Matrix.hadamard_apply, funcAgreeMat_apply, hgf, ↓reduceIte,
          mul_one] at h1
        simp [Matrix.hadamard_apply, allOnes_apply, h1]
      · by_cases hpos : 0 < μ x ∧ 0 < μ y
        · simp [Γ', Matrix.hadamard_apply, funcDisagreeMat_apply, subIndicator_apply, S, hgf,
          hpos.1, hpos.2]
        · by_cases hx : 0 < μ x
          · have hy0 : μ y = 0 := le_antisymm (not_lt.mp fun hy => hpos ⟨hx, hy⟩) (hμ.1 y)
            simp [Matrix.hadamard_apply, distProj_apply, hy0]
          · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
            simp [Matrix.hadamard_apply, distProj_apply, hx0]
    constructor
    · rintro ⟨Ψ, hΨ, rfl⟩; exact ⟨Ψ, hΨ, hinner Ψ hΨ⟩
    · rintro ⟨Ψ, hΨ, rfl⟩; exact ⟨Ψ, hΨ, (hinner Ψ hΨ).symm⟩
  have hΓ'_obj : obj Γ' = relaxedAdv inp g μ δ := by
    rw [← hhval_eq_obj Γ' hΓ'_herm hΓ'_dis hΓ'_S, hΓ'_hval, hΓ₀_hval]
  -- Every Γ ∈ Dset satisfies obj Γ ≤ relaxedAdv inp g μ δ
  have hDset_le : ∀ Γ ∈ Dset, obj Γ ≤ relaxedAdv inp g μ δ := by
    intro Γ hΓ
    let ΓS : Matrix Dom Dom ℂ := Γ ⊙ subIndicator S
    have hΓS_herm : ΓS.IsHermitian := by
      ext x y
      have h0 := congr_fun (congr_fun hΓ.1.eq x) y
      simp only [Matrix.conjTranspose_apply, ΓS, Matrix.hadamard_apply, subIndicator_apply,
        ] at h0 ⊢
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy, h0]
    have hΓS_dis : ΓS ⊙ funcDisagreeMat g = ΓS := by
      ext x y
      have h0 := congr_fun (congr_fun hΓ.2.1 x) y
      simp only [Matrix.hadamard_apply] at h0
      simp only [ΓS, Matrix.hadamard_apply]
      calc Γ x y * subIndicator S x y * funcDisagreeMat g x y
          = (Γ x y * funcDisagreeMat g x y) * subIndicator S x y := by ring
        _ = Γ x y * subIndicator S x y := by rw [h0]
    have hΓS_S : ΓS ⊙ subIndicator S = ΓS := by
      ext x y
      simp only [ΓS, Matrix.hadamard_apply, subIndicator_apply]
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
    have hΓS_q : ΓS ∈ queryAdvSet inp := by
      refine ⟨hΓS_herm, fun x => ?_, fun i => ?_⟩
      · have h0 := congr_fun (congr_fun hΓ.2.1 x) x
        simp only [Matrix.hadamard_apply, funcDisagreeMat_apply] at h0
        simp at h0
        simp [ΓS, Matrix.hadamard_apply, h0.symm]
      · have hassoc : ΓS ⊙ disagreeMat inp i = (Γ ⊙ disagreeMat inp i) ⊙ subIndicator S := by
          ext x y; simp only [ΓS, Matrix.hadamard_apply]; ring
        rw [hassoc]
        calc opNorm ((Γ ⊙ disagreeMat inp i) ⊙ subIndicator S)
            ≤ gamma2 (subIndicator S) * opNorm (Γ ⊙ disagreeMat inp i) :=
              opNorm_hadamard_le_gamma2_mul_opNorm _ _
          _ ≤ 1 * opNorm (Γ ⊙ disagreeMat inp i) :=
              mul_le_mul_of_nonneg_right (gamma2_subIndicator_le_one S) (opNorm_nonneg _)
          _ = opNorm (Γ ⊙ disagreeMat inp i) := one_mul _
          _ ≤ 1 := hΓ.2.2 i
    have hobj_le : obj Γ ≤ obj ΓS := by
      have h1 : hsInnerRe Γ (funcDisagreeMat g ⊙ distProj μ) =
          hsInnerRe ΓS (funcDisagreeMat g ⊙ distProj μ) := by
        simp only [hsInnerRe_def, hsInner_eq_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : 0 < μ x <;> by_cases hy : 0 < μ y
        · simp [ΓS, Matrix.hadamard_apply, subIndicator_apply, S, hx, hy]
        · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ.1 y)
          simp [Matrix.hadamard_apply, distProj_apply, hy0]
        · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
          simp [Matrix.hadamard_apply, distProj_apply, hx0]
        · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
          simp [Matrix.hadamard_apply, distProj_apply, hx0]
      have h2 : opNorm ΓS ≤ opNorm Γ := by
        calc opNorm (Γ ⊙ subIndicator S)
            ≤ gamma2 (subIndicator S) * opNorm Γ := opNorm_hadamard_le_gamma2_mul_opNorm _ _
          _ ≤ 1 * opNorm Γ :=
              mul_le_mul_of_nonneg_right (gamma2_subIndicator_le_one S) (opNorm_nonneg _)
          _ = opNorm Γ := one_mul _
      dsimp only [obj]
      rw [h1]
      nlinarith
    have hbdd_q' : BddAbove {v : ℝ | ∃ Γq ∈ queryAdvSet inp, v = hval Γq} := by
      refine ⟨distGamma2 μ (allOnes Dom - funcAgreeMat g) (disagreeMat inp), ?_⟩
      rintro _ ⟨Γq, hΓq, rfl⟩
      obtain ⟨hL_comp, _, hL_eq, _⟩ := equiv_avg_gamma2_query hinj
      have hBg_herm : (allOnes Dom - funcAgreeMat g).IsHermitian :=
        allOnes_isHermitian.sub (funcAgreeMat_isGramMatrix g).1.isHermitian
      have hBg_diag : ∀ x, (allOnes Dom - funcAgreeMat g) x x = 0 := fun x => by
        simp [allOnes_apply, (funcAgreeMat_isGramMatrix g).2 x]
      have hle_ag : hval Γq ≤ hsInnerRe Γq ((allOnes Dom - funcAgreeMat g) ⊙ distProj μ) := by
        have hcontΨ : Continuous (fun Ψ : Matrix Dom Dom ℂ =>
            hsInnerRe Γq ((allOnes Dom - Ψ) ⊙ distProj μ)) := by
          have hEq : (fun Ψ : Matrix Dom Dom ℂ =>
              hsInnerRe Γq ((allOnes Dom - Ψ) ⊙ distProj μ)) = fun Ψ =>
              (∑ x, ∑ y, star (Γq x y) * ((allOnes Dom x y - Ψ x y) * distProj μ x y)).re := by
            ext Ψ; simp [hsInnerRe_def, hsInner_eq_sum, Matrix.hadamard_apply]
          rw [hEq]; fun_prop
        obtain ⟨Ψ₁, _, hΨ₁_min⟩ := (relaxedTargetSetSupp_isCompact g hμ δ).exists_isMinOn
          ⟨funcAgreeMat g, funcAgreeMat_mem_relaxedTargetSetSupp g μ hδ⟩ hcontΨ.continuousOn
        have hbdd_w : BddBelow {w : ℝ | ∃ Ψ ∈ relaxedTargetSet g μ δ,
            w = hsInnerRe Γq ((allOnes Dom - Ψ) ⊙ distProj μ)} := by
          refine ⟨hsInnerRe Γq ((allOnes Dom - Ψ₁) ⊙ distProj μ), ?_⟩
          rintro _ ⟨Ψ, hΨ, rfl⟩
          have hmask : hsInnerRe Γq ((allOnes Dom - maskToSupp g μ Ψ) ⊙ distProj μ) =
              hsInnerRe Γq ((allOnes Dom - Ψ) ⊙ distProj μ) := by
            congr 1; ext x y
            simp only [Matrix.hadamard_apply, Matrix.sub_apply, maskToSupp, distProj_apply,
              Matrix.of_apply]
            by_cases hpos : 0 < μ x ∧ 0 < μ y
            · simp [hpos]
            · by_cases hx : 0 < μ x
              · have hy0 : μ y = 0 := le_antisymm (not_lt.mp fun hy => hpos ⟨hx, hy⟩) (hμ.1 y)
                simp [hy0]
              · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
                simp [hx0]
          rw [← hmask]
          exact hΨ₁_min (maskToSupp_mem_supp g hμ hΨ)
        exact csInf_le hbdd_w ⟨funcAgreeMat g, (funcAgreeMat_mem_relaxedTargetSetSupp g μ hδ).1,
          rfl⟩
      rw [(hL_eq μ hμ _ hBg_herm hBg_diag).1]
      have hcont : Continuous (fun Γ' : Matrix Dom Dom ℂ =>
          hsInnerRe Γ' ((allOnes Dom - funcAgreeMat g) ⊙ distProj μ)) := by
        have hEq : (fun Γ' : Matrix Dom Dom ℂ =>
            hsInnerRe Γ' ((allOnes Dom - funcAgreeMat g) ⊙ distProj μ)) = fun Γ' =>
            (∑ x, ∑ y, star (Γ' x y) *
              ((allOnes Dom - funcAgreeMat g) ⊙ distProj μ) x y).re := by
          ext Γ'; simp [hsInnerRe_def, hsInner_eq_sum]
        rw [hEq]; fun_prop
      obtain ⟨Γ₁, _, hΓ₁_max⟩ :=
        hL_comp.exists_isMaxOn ⟨0, zero_mem_queryAdvSet inp⟩ hcont.continuousOn
      exact hle_ag.trans (le_csSup ⟨hsInnerRe Γ₁ _, by rintro _ ⟨Γ', hΓ', rfl⟩; exact hΓ₁_max hΓ'⟩
        ⟨Γq, hΓq, rfl⟩)
    calc obj Γ ≤ obj ΓS := hobj_le
      _ = hval ΓS := (hhval_eq_obj ΓS hΓS_herm hΓS_dis hΓS_S).symm
      _ ≤ sSup {v : ℝ | ∃ Γq ∈ queryAdvSet inp, v = hval Γq} :=
          le_csSup hbdd_q' ⟨ΓS, hΓS_q, rfl⟩
      _ = relaxedAdv inp g μ δ := hminimax.symm
  refine ⟨le_antisymm ?_ ?_, Γ', hΓ'_Dset, hΓ'_obj⟩
  · rw [← hΓ'_obj]
    exact le_csSup ⟨relaxedAdv inp g μ δ, by rintro _ ⟨Γ, hΓ, rfl⟩; exact hDset_le Γ hΓ⟩
      ⟨Γ', hΓ'_Dset, rfl⟩
  · refine csSup_le ⟨obj Γ', Γ', hΓ'_Dset, rfl⟩ ?_
    rintro _ ⟨Γ, hΓ, rfl⟩; exact hDset_le Γ hΓ

end UniversalCert

end

end Papers.arxiv_2610_06835
