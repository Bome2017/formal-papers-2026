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

public import Papers.arxiv_2610_33422.Defs
public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Characterizations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Distance Lower Bounds for the Self-Adjoint Strong Numerical Radius Orthograph (`arXiv:2610.33422`)

This module formalizes the Hilbert-space, spectral-concentration, and rank-one/projection helpers
together with Proposition 5.1 of Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi,
*Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra*
(`arXiv:2610.33422`), establishing distance lower bounds in `saStrongNINumRadiusGraph H` and
`saStrongNumRadiusGraph H`.

## Main declarations

- `Papers.arxiv_2610_33422.basisWitnessSelfAdjoint`,
  `Papers.arxiv_2610_33422.basisWitnessVertex`: the witness self-adjoint operator
  `e₀ ⊗ e₀^* + (1/2) e₂ ⊗ e₂^*` and its projective vertex in `NI(ℬ_s(H))`.
- `Papers.arxiv_2610_33422.claim_5_1_1`, `Papers.arxiv_2610_33422.claim_5_1_2`,
  `Papers.arxiv_2610_33422.claim_5_1_3`: path-obstruction claims of lengths 1, 2, and 3 for
  witness operators attached to orthonormal bases with nonzero transition matrix.
- `Papers.arxiv_2610_33422.prop_5_1_rank_ge_three`,
  `Papers.arxiv_2610_33422.prop_5_1_rank_eq_three`: distance lower bounds `> 2` for
  `Module.rank ℂ H ≥ 3` and `> 3` for `Module.rank ℂ H = 3`.

## Source correspondence

- `orthograph-SQH.tex`, Section 5, `\label{prop5.1}` (lines
  844–888).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization ComplexConjugate Topology
open Filter ContinuousLinearMap

namespace Papers.arxiv_2610_33422

/-! ### Hilbert-Space, Spectral, Projection, and Graph-Walk Helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normalization of a nonzero vector has norm `1`. -/
lemma unitNormalize_norm {v : H} (hv : v ≠ 0) : ‖((‖v‖ : ℂ)⁻¹) • v‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- The quadratic form `⟪x, A x⟫_ℂ` of a self-adjoint operator is real. -/
lemma sa_inner_self_real [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (x : H) :
    ((⟪x, A x⟫_ℂ).re : ℂ) = ⟪x, A x⟫_ℂ := by
  refine RCLike.conj_eq_iff_re.mp ?_
  calc (starRingEnd ℂ) ⟪x, A x⟫_ℂ = ⟪A x, x⟫_ℂ := inner_conj_symm (A x) x
    _ = ⟪x, A.adjoint x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right A x x).symm
    _ = ⟪x, A x⟫_ℂ := by rw [hA.adjoint_eq]

/-- Orthogonality symmetry `⟪x, y⟫_ℂ = 0 → ⟪y, x⟫_ℂ = 0`. -/
private lemma inner_conj_eq_zero {x y : H} (h : ⟪x, y⟫_ℂ = 0) : ⟪y, x⟫_ℂ = 0 := by
  rw [← inner_conj_symm, h, map_zero]

private lemma pythagoras_unit_proj {e u : H} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    ‖⟪e, u⟫_ℂ‖ ^ 2 + ‖u - ⟪e, u⟫_ℂ • e‖ ^ 2 = 1 := by
  set d : H := u - ⟪e, u⟫_ℂ • e
  have ho : ⟪⟪e, u⟫_ℂ • e, d⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]; simp
  have h1 : ‖u‖ ^ 2 = ‖⟪e, u⟫_ℂ • e + d‖ ^ 2 := by simp [d]
  rw [hu, one_pow, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
    norm_smul, he, mul_one] at h1; linarith

private lemma tendsto_sqrt_of_sq {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hsq : Filter.Tendsto (fun n ↦ f n ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  simpa [Real.sqrt_sq (hf _)] using hsq.sqrt

private lemma tendsto_norm_inner_of_sq_le {u : H} {v : ℕ → H} {g : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hg : Filter.Tendsto g Filter.atTop (nhds 0))
    (hle : ∀ n, c * ‖⟪u, v n⟫_ℂ‖ ^ 2 ≤ g n) :
    Filter.Tendsto (fun n ↦ ‖⟪u, v n⟫_ℂ‖) Filter.atTop (nhds 0) :=
  tendsto_sqrt_of_sq (fun _ ↦ norm_nonneg _)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ g n / c) (by simpa using hg.div_const c) (fun _ ↦ sq_nonneg _)
      fun n ↦ (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hle n))

/-- Membership in `(Submodule.span ℂ s)ᗮ` characterized pointwise on `s`. -/
lemma mem_orthogonal_span_iff {s : Set H} {w : H} :
    w ∈ (Submodule.span ℂ s)ᗮ ↔ ∀ x ∈ s, ⟪x, w⟫_ℂ = 0 := by
  refine ⟨fun hw x hx ↦ (Submodule.mem_orthogonal _ _).mp hw x (Submodule.subset_span hx),
    fun h ↦ (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add _ _ _ _ ha hb => simp [inner_add_left, ha, hb]
  | smul c _ _ ha => simp [inner_smul_left, ha]

/-- A vector orthogonal to `a` and `b` lies in `(Submodule.span ℂ {a, b})ᗮ`. -/
lemma mem_orthogonal_pair {a b w : H} (ha : ⟪a, w⟫_ℂ = 0) (hb : ⟪b, w⟫_ℂ = 0) :
    w ∈ (Submodule.span ℂ ({a, b} : Set H))ᗮ :=
  mem_orthogonal_span_iff.mpr fun x hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h <;> rw [h] <;> assumption

private lemma subset_orthogonal_span_of_mem {s : Set H} {x : H} (hx : x ∈ s) :
    x ∈ ((Submodule.span ℂ s)ᗮ)ᗮ :=
  Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span hx)

/-- Orthogonality to `U ⊔ V` is equivalent to orthogonality to both `U` and `V`. -/
lemma mem_orthogonal_sup_iff {U V : Submodule ℂ H} {w : H} :
    w ∈ (U ⊔ V)ᗮ ↔ w ∈ Uᗮ ∧ w ∈ Vᗮ := by
  refine ⟨fun hw ↦ ⟨fun u hu ↦ hw u (Submodule.mem_sup_left hu),
    fun v hv ↦ hw v (Submodule.mem_sup_right hv)⟩, fun ⟨hu, hv⟩ z hz ↦ ?_⟩
  rw [Submodule.mem_sup] at hz; rcases hz with ⟨u, hu', v, hv', rfl⟩
  simp [inner_add_left, hu u hu', hv v hv']

/-- The span of two vectors has dimension at most `2`. -/
lemma finrank_span_pair_le (a b : H) :
    Module.finrank ℂ (Submodule.span ℂ ({a, b} : Set H)) ≤ 2 := by
  classical
  refine (finrank_span_le_card ({a, b} : Set H)).trans ?_
  have h1 := Finset.card_insert_le a ({b} : Finset H); simp only [Finset.card_singleton] at h1
  simpa [Set.toFinset_insert] using h1

/-- The span of three vectors has dimension at most `3`. -/
lemma finrank_span_triple_le (a b c : H) :
    Module.finrank ℂ (Submodule.span ℂ ({a, b, c} : Set H)) ≤ 3 := by
  classical
  refine (finrank_span_le_card ({a, b, c} : Set H)).trans ?_
  have h1 := Finset.card_insert_le a ({b, c} : Finset H)
  have h2 := Finset.card_insert_le b ({c} : Finset H); simp only [Finset.card_singleton] at h2
  have h3 : ({a, b, c} : Finset H).card ≤ 3 := by omega
  simpa [Set.toFinset_insert] using h3

/-- An operator killing a unit vector is not invertible. -/
lemma not_isUnit_of_apply_eq_zero {T : H →L[ℂ] H} {z : H} (hz : ‖z‖ = 1) (hTz : T z = 0) :
    ¬ IsUnit T := by
  rintro ⟨u, hu⟩; rw [← hu] at hTz
  have h1 : z = 0 := by
    have hinv := congrArg (fun S : H →L[ℂ] H ↦ S z) u.inv_mul
    change (((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ((u : H →L[ℂ] H) z)) = z at hinv
    rw [hTz, map_zero] at hinv
    exact hinv.symm
  rw [h1, norm_zero] at hz; exact zero_ne_one hz

/-- The orthogonal projection onto `K` vanishes on `Kᗮ`. -/
lemma starProjection_eq_zero_of_mem_orthogonal (K : Submodule ℂ H)
    [CompleteSpace K] {x : H} (hx : x ∈ Kᗮ) : K.starProjection x = 0 := by
  have h2 := (Submodule.mem_orthogonal K x).mp hx _ (K.starProjection_apply_mem x)
  have h3 := K.starProjection_inner_eq_zero x _ (K.starProjection_apply_mem x)
  rw [inner_sub_left] at h3
  exact inner_self_eq_zero.mp (by linear_combination -h3 + inner_conj_eq_zero h2)

/-- Zero belongs to the spectrum of any non-invertible operator. -/
lemma zero_mem_spectrum_of_not_isUnit (A : H →L[ℂ] H) (hnot : ¬ IsUnit A) :
    (0 : ℂ) ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff]
  exact hnot

/-- A non-invertible self-adjoint operator has a spectral value of modulus `‖A‖`. -/
lemma sa_exists_spectral_norm_of_not_isUnit [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hnot : ¬ IsUnit A) : ∃ μ : ℂ, μ ∈ spectrum ℂ A ∧ ‖μ‖ = ‖A‖ := by
  obtain ⟨μ, hμ, hmax⟩ := IsCompact.exists_isMaxOn (spectrum.isCompact A)
    ⟨0, zero_mem_spectrum_of_not_isUnit A hnot⟩ continuous_norm.continuousOn
  refine ⟨μ, hμ, le_antisymm ((A.norm_le_numericalRadius_of_mem_spectrum hμ).trans
    A.numericalRadius_le_opNorm) ?_⟩
  have hsr : spectralRadius ℂ A ≤ ENNReal.ofReal ‖μ‖ := by
    rw [spectralRadius_eq_of_unital]; exact iSup₂_le fun z hz ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal (hmax hz)
  rw [A.spectralRadius_eq_nnNorm hA, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hsr
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg μ)).mp hsr

/-- A non-invertible operator on a finite-dimensional Hilbert space kills a unit vector. -/
lemma sa_exists_unit_ker_of_finiteDimensional [FiniteDimensional ℂ H]
    {A : H →L[ℂ] H} (hnot : ¬ IsUnit A) : ∃ x : H, ‖x‖ = 1 ∧ A x = 0 := by
  have hninj : ¬ Function.Injective A := fun hinj ↦ by
    let e := (LinearEquiv.ofBijective A.toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
    exact hnot ⟨⟨A, (e.symm : H →L[ℂ] H), by ext x; exact e.apply_symm_apply x,
      by ext x; exact e.symm_apply_apply x⟩, rfl⟩
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hninj
  exact ⟨((‖u - v‖ : ℂ)⁻¹) • (u - v), unitNormalize_norm (sub_ne_zero.mpr hne),
    by rw [map_smul, map_sub, huv, sub_self, smul_zero]⟩

/-- On a nontrivial finite-dimensional space, some unit vector attains the numerical radius. -/
lemma sa_exists_unit_attains_numericalRadius_of_finiteDimensional [FiniteDimensional ℂ H]
    [Nontrivial H] (A : H →L[ℂ] H) : ∃ x : H, ‖x‖ = 1 ∧ ‖⟪x, A x⟫_ℂ‖ = A.numericalRadius := by
  have := FiniteDimensional.proper ℂ H
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H); let x₀ : H := ((‖u₀‖ : ℂ)⁻¹) • u₀
  have hx₀ : x₀ ∈ Metric.sphere (0 : H) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; exact unitNormalize_norm hu₀
  obtain ⟨x, hx_mem, hx_max⟩ := (isCompact_sphere (0 : H) 1).exists_isMaxOn ⟨x₀, hx₀⟩
    (by fun_prop : Continuous fun y : H ↦ ‖⟪y, A y⟫_ℂ‖).continuousOn
  rw [Metric.mem_sphere, dist_zero_right] at hx_mem
  refine ⟨x, hx_mem, le_antisymm ?_ ?_⟩
  · simpa [hx_mem] using A.norm_inner_apply_self_le_numericalRadius x
  rw [numericalRadius_def, norm_image_numericalRange_eq]
  exact csSup_le ⟨‖⟪x₀, A x₀⟫_ℂ‖, ⟨x₀, hx₀, rfl⟩⟩ fun _ ⟨y, hy, hy_eq⟩ ↦
    hy_eq ▸ hx_max hy

/-- A unit vector attaining the numerical radius of a nonzero self-adjoint operator is orthogonal
to its kernel. -/
lemma sa_inner_eq_zero_of_attains_numericalRadius_of_ker [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hAne : A ≠ 0) {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (hmax : ‖⟪e₁, A e₁⟫_ℂ‖ = A.numericalRadius) (hker : A e₂ = 0) :
    ⟪e₁, e₂⟫_ℂ = 0 := by
  set r : H := e₁ - ⟪e₂, e₁⟫_ℂ • e₂
  have hpyth := pythagoras_unit_proj he₂ he₁
  have hAr : A r = A e₁ := by simp [r, map_sub, map_smul, hker]
  have hinner_eq : ⟪e₁, A e₁⟫_ℂ = ⟪r, A r⟫_ℂ := by
    have horth : ⟪e₂, A r⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hA.adjoint_eq, hker, inner_zero_left]
    have he₁_eq : e₁ = ⟪e₂, e₁⟫_ℂ • e₂ + r := by simp [r]
    rw [← hAr]; conv_lhs => rw [he₁_eq]; simp [inner_add_left, inner_smul_left, horth]
  have hbound : ‖⟪r, A r⟫_ℂ‖ ≤ A.numericalRadius * ‖r‖ ^ 2 := by
    simpa [mul_comm] using A.norm_inner_apply_self_le_numericalRadius r
  rw [← hinner_eq, hmax] at hbound
  have hw_pos : 0 < A.numericalRadius :=
    lt_of_le_of_ne A.numericalRadius_nonneg (Ne.symm (mt (numericalRadius_eq_zero_iff A).mp hAne))
  have hmul : A.numericalRadius * ‖⟪e₂, e₁⟫_ℂ‖ ^ 2 ≤ 0 := by nlinarith
  have hsq0 : ‖⟪e₂, e₁⟫_ℂ‖ ^ 2 ≤ 0 := (mul_le_mul_iff_right₀ hw_pos).mp (by simpa using hmul)
  exact inner_conj_eq_zero (norm_eq_zero.mp (by nlinarith [norm_nonneg ⟪e₂, e₁⟫_ℂ]))

/-- Any finite-dimensional subspace strictly smaller than `H` admits an orthogonal unit vector. -/
lemma exists_unit_orthogonal_of_finrank_lt (F : Submodule ℂ H)
    [FiniteDimensional ℂ F] (hlt : (Module.finrank ℂ F : Cardinal) < Module.rank ℂ H) :
    ∃ y : H, ‖y‖ = 1 ∧ y ∈ Fᗮ := by
  have hne_top : F ≠ ⊤ := fun htop ↦ by
    rw [← rank_top ℂ H, ← htop, Module.finrank_eq_rank] at hlt; exact lt_irrefl _ hlt
  obtain ⟨v, hv⟩ : ∃ v : H, v ∉ F := by
    by_contra hall; push Not at hall; exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  let r : H := v - F.starProjection v
  have hr_ne : r ≠ 0 := fun hr0 ↦ hv (F.starProjection_eq_self_iff.mp (sub_eq_zero.mp hr0).symm)
  exact ⟨((‖r‖ : ℂ)⁻¹) • r, unitNormalize_norm hr_ne,
    Fᗮ.smul_mem _ (F.sub_starProjection_mem_orthogonal v)⟩

private lemma exists_orthonormal_triple_of_three_le_rank
    (hdim : (3 : Cardinal) ≤ Module.rank ℂ H) :
    ∃ e₁ e₂ e₃ : H, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧
      ⟪e₁, e₂⟫_ℂ = 0 ∧ ⟪e₁, e₃⟫_ℂ = 0 ∧ ⟪e₂, e₃⟫_ℂ = 0 := by
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂⟩ :=
    exists_orthonormal_pair_of_two_le_rank (le_trans (by norm_num) hdim)
  let F : Submodule ℂ H := Submodule.span ℂ ({e₁, e₂} : Set H)
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (by simp)
  obtain ⟨e₃, he₃, he₃_orth⟩ := exists_unit_orthogonal_of_finrank_lt F
    (lt_of_le_of_lt (Nat.cast_le.mpr (finrank_span_pair_le e₁ e₂))
      (lt_of_lt_of_le (by norm_num) hdim))
  rw [mem_orthogonal_span_iff] at he₃_orth
  exact ⟨e₁, e₂, e₃, he₁, he₂, he₃, he₁₂, he₃_orth e₁ (by simp), he₃_orth e₂ (by simp)⟩

/-! #### Vector-Sequence Concentration and Rank-One Helpers -/

private lemma tendsto_norm_inner_of_tendsto_sub_inner_smul {e : H} (he : ‖e‖ = 1) {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1)
    (hdiff : Filter.Tendsto (fun n ↦ ‖u n - ⟪e, u n⟫_ℂ • e‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ‖⟪e, u n⟫_ℂ‖) Filter.atTop (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have h1 : ‖⟪e, u n⟫_ℂ‖ = ‖⟪e, u n⟫_ℂ • e‖ := by rw [norm_smul, he, mul_one]
  rw [h1, ← hu n]; exact (abs_norm_sub_norm_le _ _).trans (by rw [norm_sub_rev])

private lemma tendsto_sub_inner_smul_of_tendsto_norm_inner {e : H} (he : ‖e‖ = 1) {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1)
    (hcoeff : Filter.Tendsto (fun n ↦ ‖⟪e, u n⟫_ℂ‖) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n ↦ ‖u n - ⟪e, u n⟫_ℂ • e‖) Filter.atTop (nhds 0) := by
  refine tendsto_sqrt_of_sq (fun _ ↦ norm_nonneg _) ?_
  have heq : (fun n ↦ ‖u n - ⟪e, u n⟫_ℂ • e‖ ^ 2) = (fun n ↦ 1 - ‖⟪e, u n⟫_ℂ‖ ^ 2) := by
    ext n; linarith [pythagoras_unit_proj he (hu n)]
  rw [heq]; convert tendsto_const_nhds.sub (hcoeff.pow 2); norm_num

private lemma apply_eq_zero_of_tendsto_apply_tendsto_sub (B : H →L[ℂ] H) {e : H} (he : ‖e‖ = 1)
    {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1)
    (hBu : Filter.Tendsto (fun n ↦ ‖B (u n)‖) Filter.atTop (nhds 0))
    (hdiff : Filter.Tendsto (fun n ↦ ‖u n - ⟪e, u n⟫_ℂ • e‖) Filter.atTop (nhds 0)) :
    B e = 0 := by
  have hcoeff := tendsto_norm_inner_of_tendsto_sub_inner_smul he hu hdiff
  have hlim0 : Filter.Tendsto (fun n ↦ ‖⟪e, u n⟫_ℂ‖ * ‖B e‖) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ ‖B (u n)‖ + ‖B‖ * ‖u n - ⟪e, u n⟫_ℂ • e‖)
      (by simpa using hBu.add (tendsto_const_nhds.mul hdiff))
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n ↦ ?_
    have hsplit : ⟪e, u n⟫_ℂ • B e = B (u n) - B (u n - ⟪e, u n⟫_ℂ • e) := by
      rw [map_sub, map_smul, sub_sub_cancel]
    calc ‖⟪e, u n⟫_ℂ‖ * ‖B e‖ = ‖⟪e, u n⟫_ℂ • B e‖ := (norm_smul _ _).symm
      _ = ‖B (u n) - B (u n - ⟪e, u n⟫_ℂ • e)‖ := by rw [hsplit]
      _ ≤ ‖B (u n)‖ + ‖B (u n - ⟪e, u n⟫_ℂ • e)‖ := norm_sub_le _ _
      _ ≤ ‖B (u n)‖ + ‖B‖ * ‖u n - ⟪e, u n⟫_ℂ • e‖ := by gcongr; exact B.le_opNorm _
  have hlim_eq : (1 : ℝ) * ‖B e‖ = 0 := tendsto_nhds_unique (hcoeff.mul tendsto_const_nhds) hlim0
  rwa [one_mul, norm_eq_zero] at hlim_eq

private lemma norm_inner_apply_self_eq_opNorm_of_tendsto_sub [CompleteSpace H] {C : H →L[ℂ] H}
    (hC : IsSelfAdjoint C) {e : H} (he : ‖e‖ = 1) {v : ℕ → H} (hv : ∀ n, ‖v n‖ = 1)
    (hCv : Filter.Tendsto (fun n ↦ ‖⟪v n, C (v n)⟫_ℂ‖) Filter.atTop (nhds C.numericalRadius))
    (hdiff : Filter.Tendsto (fun n ↦ ‖v n - ⟪e, v n⟫_ℂ • e‖) Filter.atTop (nhds 0)) :
    ‖⟪e, C e⟫_ℂ‖ = ‖C‖ := by
  have hcoeff := tendsto_norm_inner_of_tendsto_sub_inner_smul he hv hdiff
  have hbase : Filter.Tendsto (fun n ↦ ‖⟪e, v n⟫_ℂ‖ ^ 2 * ‖⟪e, C e⟫_ℂ‖) Filter.atTop
      (nhds (1 ^ 2 * ‖⟪e, C e⟫_ℂ‖)) := (hcoeff.pow 2).mul tendsto_const_nhds
  have hdiff0 : Filter.Tendsto
      (fun n ↦ ‖⟪v n, C (v n)⟫_ℂ‖ - ‖⟪e, v n⟫_ℂ‖ ^ 2 * ‖⟪e, C e⟫_ℂ‖) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ (1 + ‖⟪e, v n⟫_ℂ‖) * ‖C‖ * ‖v n - ⟪e, v n⟫_ℂ • e‖) ?_
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    · simpa using (((tendsto_const_nhds.add hcoeff).mul tendsto_const_nhds).mul hdiff)
    · set d : H := v n - ⟪e, v n⟫_ℂ • e
      have hv_eq : v n = ⟪e, v n⟫_ℂ • e + d := by simp [d]
      have hquad : ⟪v n, C (v n)⟫_ℂ - ((‖⟪e, v n⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ⟪e, C e⟫_ℂ =
          ⟪d, C (v n)⟫_ℂ + ⟪⟪e, v n⟫_ℂ • e, C d⟫_ℂ := by
        have ht1 : ⟪v n, C (v n)⟫_ℂ = ⟪⟪e, v n⟫_ℂ • e, C (v n)⟫_ℂ + ⟪d, C (v n)⟫_ℂ := by
          nth_rw 1 [hv_eq]
          exact inner_add_left _ _ _
        have ht2 : ⟪⟪e, v n⟫_ℂ • e, C (v n)⟫_ℂ =
            ((‖⟪e, v n⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ⟪e, C e⟫_ℂ + ⟪⟪e, v n⟫_ℂ • e, C d⟫_ℂ := by
          have hv2 : C (v n) = ⟪e, v n⟫_ℂ • C e + C d := by
            nth_rw 1 [hv_eq]
            rw [map_add, map_smul]
          rw [hv2, inner_add_right, inner_smul_left, inner_smul_right, ← mul_assoc,
            RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal]
          push_cast; ring
        rw [ht1, ht2]; ring
      have hnorm_eq : ‖((‖⟪e, v n⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ⟪e, C e⟫_ℂ‖ =
          ‖⟪e, v n⟫_ℂ‖ ^ 2 * ‖⟪e, C e⟫_ℂ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖(‖⟪v n, C (v n)⟫_ℂ‖ - ‖⟪e, v n⟫_ℂ‖ ^ 2 * ‖⟪e, C e⟫_ℂ‖ : ℝ)‖
          ≤ ‖⟪v n, C (v n)⟫_ℂ - ((‖⟪e, v n⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ⟪e, C e⟫_ℂ‖ := by
            rw [← hnorm_eq]; exact abs_norm_sub_norm_le _ _
        _ = ‖⟪d, C (v n)⟫_ℂ + ⟪⟪e, v n⟫_ℂ • e, C d⟫_ℂ‖ := by rw [hquad]
        _ ≤ ‖⟪d, C (v n)⟫_ℂ‖ + ‖⟪⟪e, v n⟫_ℂ • e, C d⟫_ℂ‖ := norm_add_le _ _
        _ ≤ ‖d‖ * ‖C (v n)‖ + ‖⟪e, v n⟫_ℂ • e‖ * ‖C d‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ ‖d‖ * (‖C‖ * ‖v n‖) + (‖⟪e, v n⟫_ℂ‖ * ‖e‖) * (‖C‖ * ‖d‖) := by
            rw [norm_smul]; gcongr <;> exact C.le_opNorm _
        _ = (1 + ‖⟪e, v n⟫_ℂ‖) * ‖C‖ * ‖d‖ := by rw [hv n, he]; ring
  rw [hC.numericalRadius_eq_opNorm] at hCv
  have hlim := tendsto_nhds_unique hCv (by simpa using hbase.add hdiff0); linarith

/-- Strong orthogonality `A ⊥_w^s B` from a unit vector attaining `w(A)` in `ker B` for
self-adjoint `B`. -/
lemma isStrongNumericalRadiusOrthogonal_of_unit_ker [CompleteSpace H] {A B : H →L[ℂ] H}
    (hB : IsSelfAdjoint B) {x : H} (hx : ‖x‖ = 1)
    (hAx : ‖⟪x, A x⟫_ℂ‖ = A.numericalRadius) (hBx : B x = 0) :
    IsStrongNumericalRadiusOrthogonal A B :=
  IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint
    (x := fun _ ↦ x) (fun _ ↦ hx) (by simp [hAx]) (by simp [hB.adjoint_eq, hBx])

/-- Strong orthogonality `A ⊥_w^s B` from a common approximate-eigenvector/null sequence. -/
lemma isStrongNumericalRadiusOrthogonal_of_tendsto_sub_smul [CompleteSpace H]
    {A B : H →L[ℂ] H} {μ : ℂ} (hμ : ‖μ‖ = A.numericalRadius) {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1)
    (hAu : Filter.Tendsto (fun n ↦ ‖(A - μ • 1) (u n)‖) Filter.atTop (nhds 0))
    (hBu : Filter.Tendsto (fun n ↦ ‖B.adjoint (u n)‖) Filter.atTop (nhds 0)) :
    IsStrongNumericalRadiusOrthogonal A B := by
  refine IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint hu ?_ hBu
  rw [← hμ, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAu
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  calc ‖(‖⟪u n, A (u n)⟫_ℂ‖ : ℝ) - ‖μ‖‖
      ≤ ‖⟪u n, A (u n)⟫_ℂ - μ‖ := abs_norm_sub_norm_le _ _
    _ = ‖⟪u n, (A - μ • 1) (u n)⟫_ℂ‖ := by
        congr 1; simp [sub_apply, inner_sub_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hu n]
    _ ≤ ‖(A - μ • 1) (u n)‖ := by
        simpa [hu n] using norm_inner_le_norm (u n) ((A - μ • 1) (u n))

/-- A symmetric rank-one operator `u ⊗ u^*` is self-adjoint. -/
lemma rankOne_isSelfAdjoint [CompleteSpace H] (u : H) :
    IsSelfAdjoint (InnerProductSpace.rankOne ℂ u u) := by
  change Star.star _ = _; rw [ContinuousLinearMap.star_eq_adjoint]
  exact InnerProductSpace.adjoint_rankOne u u

/-- A rank-one operator `u ⊗ u^*` attached to a unit vector is nonzero. -/
lemma rankOne_ne_zero {u : H} (hu : ‖u‖ = 1) : InnerProductSpace.rankOne ℂ u u ≠ 0 := by
  intro h0
  have h1 : u = 0 := by
    have := congrArg (fun T : H →L[ℂ] H ↦ T u) h0
    simpa [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hu] using this
  rw [h1, norm_zero] at hu; exact zero_ne_one hu

private lemma rankOne_unit_numericalRadius {u : H} (hu : ‖u‖ = 1) :
    (InnerProductSpace.rankOne ℂ u u).numericalRadius = 1 := by
  simp [numericalRadius_rankOne, hu, inner_self_eq_norm_sq_to_K, norm_one]

/-- A unit vector `u` attains the numerical radius of `u ⊗ u^*`. -/
lemma rankOne_unit_numericalRadius_self {u : H} (hu : ‖u‖ = 1) :
    ‖⟪u, InnerProductSpace.rankOne ℂ u u u⟫_ℂ‖ =
      (InnerProductSpace.rankOne ℂ u u).numericalRadius := by
  rw [rankOne_unit_numericalRadius hu]
  simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hu]

/-- Strong numerical radius orthogonality between unit rank-one operators implies orthogonality of
their underlying unit vectors. -/
lemma rankOne_orth_imp_inner_eq_zero [CompleteSpace H] {u w : H} (hu : ‖u‖ = 1)
    (hw : ‖w‖ = 1)
    (horth : IsStrongNumericalRadiusOrthogonal
      (InnerProductSpace.rankOne ℂ u u) (InnerProductSpace.rankOne ℂ w w)) :
    ⟪u, w⟫_ℂ = 0 := by
  obtain ⟨z, hz, h1z, h2z⟩ :=
    (isStrongNumericalRadiusOrthogonal_iff_of_normaloid
      (rankOne_ne_zero hu) (rankOne_isSelfAdjoint u).numericalRadius_eq_opNorm
      (InnerProductSpace.rankOne ℂ w w)).mp horth
  rw [rankOne_unit_numericalRadius hu] at h1z
  rw [InnerProductSpace.adjoint_rankOne (𝕜 := ℂ)] at h2z
  have hu_tendsto : Filter.Tendsto (fun n ↦ ‖⟪u, z n⟫_ℂ‖) Filter.atTop (nhds 1) := by
    have heq : (fun n ↦ ‖⟪z n, InnerProductSpace.rankOne ℂ u u (z n)⟫_ℂ‖) =
        (fun n ↦ ‖⟪u, z n⟫_ℂ‖ ^ 2) := by
      ext n; rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm,
        mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), RCLike.norm_conj]
    rw [heq] at h1z; simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using h1z.sqrt
  have h0 : InnerProductSpace.rankOne ℂ w w u = 0 :=
    apply_eq_zero_of_tendsto_apply_tendsto_sub _ hu hz h2z
      (tendsto_sub_inner_smul_of_tendsto_norm_inner hu hz hu_tendsto)
  have hwu : ⟪w, u⟫_ℂ = 0 := by
    have := congrArg (fun v : H ↦ ⟪w, v⟫_ℂ) h0
    simpa [InnerProductSpace.rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hw]
      using this
  exact inner_conj_eq_zero hwu

/-- The orthogonal projection onto a subspace containing a unit vector has numerical radius `1`. -/
lemma starProjection_op_numericalRadius_eq_one (K : Submodule ℂ H)
    [CompleteSpace K] {y : H} (hy : ‖y‖ = 1) (hyK : y ∈ K) :
    K.starProjection.numericalRadius = 1 := by
  refine le_antisymm (K.starProjection.numericalRadius_le_opNorm.trans K.starProjection_norm_le) ?_
  have hle := K.starProjection.norm_inner_apply_self_le_numericalRadius y
  rw [hy, one_pow, mul_one, Submodule.starProjection_eq_self_iff.mpr hyK,
    inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow, norm_one] at hle
  exact hle

/-- A unit vector in `K` attains the numerical radius of `K.starProjection`. -/
lemma starProjection_unit_numericalRadius_self (K : Submodule ℂ H)
    [CompleteSpace K] {y : H} (hy : ‖y‖ = 1) (hyK : y ∈ K) :
    ‖⟪y, K.starProjection y⟫_ℂ‖ = K.starProjection.numericalRadius := by
  rw [starProjection_op_numericalRadius_eq_one K hy hyK,
    Submodule.starProjection_eq_self_iff.mpr hyK, inner_self_eq_norm_sq_to_K, hy,
    RCLike.ofReal_one, one_pow, norm_one]

/-- The orthogonal projection onto a subspace containing a unit vector is nonzero. -/
lemma starProjection_op_ne_zero (K : Submodule ℂ H) [CompleteSpace K]
    {y : H} (hy : ‖y‖ = 1) (hyK : y ∈ K) : K.starProjection ≠ 0 := by
  intro h0
  have h1 : y = 0 := by
    have := congrArg (fun T : H →L[ℂ] H ↦ T y) h0
    simpa [Submodule.starProjection_eq_self_iff.mpr hyK] using this
  rw [h1, norm_zero] at hy; exact zero_ne_one hy

/-- Mutual strong numerical radius orthogonality with `K.starProjection` from unit vectors in `K`
and `Kᗮ`. -/
lemma isStrongNumericalRadiusOrthogonal_starProjection_of_unit_ker [CompleteSpace H]
    (K : Submodule ℂ H) [CompleteSpace K] {y z : H} (hy : ‖y‖ = 1) (hyK : y ∈ K)
    (hz : ‖z‖ = 1) (hzK : z ∈ Kᗮ)
    {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) (hCz : ‖⟪z, C z⟫_ℂ‖ = C.numericalRadius)
    (hCy : C y = 0) :
    IsStrongNumericalRadiusOrthogonal C K.starProjection ∧
      IsStrongNumericalRadiusOrthogonal K.starProjection C :=
  ⟨isStrongNumericalRadiusOrthogonal_of_unit_ker (isSelfAdjoint_starProjection K) hz hCz
      (starProjection_eq_zero_of_mem_orthogonal K hzK),
    isStrongNumericalRadiusOrthogonal_of_unit_ker hC hy
      (starProjection_unit_numericalRadius_self K hy hyK) hCy⟩

/-- The bounded operator underlying a projective representative of a self-adjoint ray is
nonzero. -/
lemma op_ne_zero_of_rep [CompleteSpace H] (p : ℙ ℝ (SelfAdjointOp H)) :
    (p.rep : H →L[ℂ] H) ≠ 0 := fun h0 ↦ p.rep_ne_zero (Subtype.ext h0)

/-- Rewrites a vertex in `nonInvertibleSelfAdjointProjSet H` via `Projectivization.mk` of its
representative. -/
lemma proj_mk_rep_eq_self [CompleteSpace H]
    (p : ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H)
    (hnot : ¬ IsUnit (p.1.rep : H →L[ℂ] H)) :
    p = ⟨Projectivization.mk ℝ p.1.rep p.1.rep_ne_zero,
      (ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk _).mpr hnot⟩ :=
  Subtype.ext p.1.mk_rep.symm

/-- Two mutually strongly orthogonal non-invertible self-adjoint operators yield equal or adjacent
vertices in `saStrongNINumRadiusGraph H`. -/
lemma saNI_eq_or_adj_of_ops [CompleteSpace H] {A B : SelfAdjointOp H}
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hAnot : ¬ IsUnit (A : H →L[ℂ] H)) (hBnot : ¬ IsUnit (B : H →L[ℂ] H))
    (h1 : IsStrongNumericalRadiusOrthogonal (A : H →L[ℂ] H) B)
    (h2 : IsStrongNumericalRadiusOrthogonal (B : H →L[ℂ] H) A) :
    (⟨Projectivization.mk ℝ A hA,
      (ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk _).mpr hAnot⟩ :
        ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H) =
      ⟨Projectivization.mk ℝ B hB,
        (ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk _).mpr hBnot⟩ ∨
    (saStrongNINumRadiusGraph H).Adj
      ⟨Projectivization.mk ℝ A hA,
        (ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk _).mpr hAnot⟩
      ⟨Projectivization.mk ℝ B hB,
        (ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk _).mpr hBnot⟩ := by
  by_cases heq : Projectivization.mk ℝ A hA = Projectivization.mk ℝ B hB
  · exact Or.inl (Subtype.ext heq)
  · right
    rw [saStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint_adj_mk]
    exact ⟨heq, h1, h2⟩

/-- A three-step reflexive-or-adjacent chain bounds extended graph distance by `3`. -/
lemma edist_le_three_of_refl_adj3 {V : Type*} {G : SimpleGraph V}
    {u w₁ w₂ v : V} (h1 : u = w₁ ∨ G.Adj u w₁) (h2 : w₁ = w₂ ∨ G.Adj w₁ w₂)
    (h3 : w₂ = v ∨ G.Adj w₂ v) : G.edist u v ≤ 3 := by
  have step : ∀ {a b : V}, a = b ∨ G.Adj a b → G.edist a b ≤ 1 := by
    rintro a b (rfl | h); · simp
    · simpa using G.edist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  calc G.edist u v ≤ G.edist u w₁ + G.edist w₁ v := G.edist_triangle
    _ ≤ G.edist u w₁ + (G.edist w₁ w₂ + G.edist w₂ v) := by gcongr; exact G.edist_triangle
    _ ≤ (1 : ℕ∞) + ((1 : ℕ∞) + 1) := add_le_add (step h1) (add_le_add (step h2) (step h3))
    _ = 3 := by norm_num

/-- A vertex reachable from an isolated vertex equals it. -/
lemma eq_of_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hiso : ∀ w : V, ¬ G.Adj u w) (hr : G.Reachable u v) : u = v := by
  obtain ⟨w⟩ := hr; rcases w with _ | ⟨hadj, _⟩; · rfl
  · exact False.elim (hiso _ hadj)

end Helpers

/-! ### Spectral Concentration for `e₁ ⊗ e₁^* + (1/2) P_K` -/

section RankOnePlusHalf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def rankOnePlusHalfProj (e₁ : H) (K : Submodule ℂ H) [CompleteSpace K] :
    H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ e₁ e₁ + ((1 / 2 : ℝ) : ℂ) • K.starProjection

private lemma rankOnePlusHalfProj_isSelfAdjoint (e₁ : H) (K : Submodule ℂ H) [CompleteSpace K] :
    IsSelfAdjoint (rankOnePlusHalfProj e₁ K) := by
  rw [IsSelfAdjoint, rankOnePlusHalfProj, star_add, star_smul,
    ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne,
    (isSelfAdjoint_starProjection K).star_eq, Complex.star_def, Complex.conj_ofReal]

omit [CompleteSpace H] in
private lemma rankOnePlusHalfProj_apply_left {e₁ : H} (he₁ : ‖e₁‖ = 1)
    {K : Submodule ℂ H} [CompleteSpace K] (he₁K : e₁ ∈ Kᗮ) :
    rankOnePlusHalfProj e₁ K e₁ = e₁ := by
  simp [rankOnePlusHalfProj, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he₁,
    starProjection_eq_zero_of_mem_orthogonal K he₁K]

omit [CompleteSpace H] in
private lemma rankOnePlusHalfProj_ne_zero {e₁ : H} (he₁ : ‖e₁‖ = 1)
    {K : Submodule ℂ H} [CompleteSpace K] (he₁K : e₁ ∈ Kᗮ) :
    rankOnePlusHalfProj e₁ K ≠ 0 := by
  intro h0
  have h1 : e₁ = 0 := by
    have := congrArg (fun T : H →L[ℂ] H ↦ T e₁) h0
    simpa [rankOnePlusHalfProj_apply_left he₁ he₁K] using this
  rw [h1, norm_zero] at he₁; exact zero_ne_one he₁

omit [CompleteSpace H] in
private lemma rankOnePlusHalfProj_not_isUnit {e₁ e₂ : H} (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) {K : Submodule ℂ H} [CompleteSpace K] (he₂K : e₂ ∈ Kᗮ) :
    ¬ IsUnit (rankOnePlusHalfProj e₁ K) :=
  not_isUnit_of_apply_eq_zero he₂ (by
    simp [rankOnePlusHalfProj, InnerProductSpace.rankOne_apply, he₁₂,
      starProjection_eq_zero_of_mem_orthogonal K he₂K])

private lemma rankOnePlusHalfProj_inner_self {e₁ : H}
    {K : Submodule ℂ H} [CompleteSpace K] (he₁K : e₁ ∈ Kᗮ) (u : H) :
    ⟪u, rankOnePlusHalfProj e₁ K u⟫_ℂ =
      ((‖⟪e₁, u⟫_ℂ‖ ^ 2 + (1 / 2) * ‖K.starProjection (u - ⟪e₁, u⟫_ℂ • e₁)‖ ^ 2 : ℝ) : ℂ) := by
  set u₀ : H := u - ⟪e₁, u⟫_ℂ • e₁
  have hu : u = ⟪e₁, u⟫_ℂ • e₁ + u₀ := by simp [u₀]
  have hPu : K.starProjection u = K.starProjection u₀ := by
    conv_lhs => rw [hu]; simp [map_add, map_smul, starProjection_eq_zero_of_mem_orthogonal K he₁K]
  have hinner_proj : ⟪u, K.starProjection u₀⟫_ℂ = ((‖K.starProjection u₀‖ ^ 2 : ℝ) : ℂ) := by
    have horth_e₁ : ⟪e₁, K.starProjection u₀⟫_ℂ = 0 :=
      inner_conj_eq_zero ((Submodule.mem_orthogonal K e₁).mp he₁K _ (K.starProjection_apply_mem u₀))
    have hsplit : ⟪u, K.starProjection u₀⟫_ℂ = ⟪u₀, K.starProjection u₀⟫_ℂ := by
      conv_lhs => rw [hu]; simp [inner_add_left, inner_smul_left, horth_e₁]
    rw [hsplit]
    calc ⟪u₀, K.starProjection u₀⟫_ℂ
        = ⟪u₀, K.starProjection (K.starProjection u₀)⟫_ℂ := by
            rw [Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem u₀)]
      _ = ⟪K.starProjection.adjoint u₀, K.starProjection u₀⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪K.starProjection u₀, K.starProjection u₀⟫_ℂ := by
            rw [(isSelfAdjoint_starProjection K).adjoint_eq]
      _ = ((‖K.starProjection u₀‖ ^ 2 : ℝ) : ℂ) :=
            (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ 2).symm
  have hinner_r1 : ⟪u, ⟪e₁, u⟫_ℂ • e₁⟫_ℂ = ((‖⟪e₁, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm e₁ u, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]; push_cast; rw [RCLike.norm_conj]
  simp only [rankOnePlusHalfProj, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
    inner_add_right, inner_smul_right, hPu, hinner_r1, hinner_proj]; push_cast; ring

private lemma rankOnePlusHalfProj_numericalRadius {e₁ : H} (he₁ : ‖e₁‖ = 1)
    {K : Submodule ℂ H} [CompleteSpace K] (he₁K : e₁ ∈ Kᗮ) :
    (rankOnePlusHalfProj e₁ K).numericalRadius = 1 := by
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff zero_le_one]; intro u hu
    set u₀ : H := u - ⟪e₁, u⟫_ℂ • e₁
    have hpyth := pythagoras_unit_proj he₁ hu
    have hproj_le : ‖K.starProjection u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le u₀) 2
    rw [rankOnePlusHalfProj_inner_self he₁K u, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]; linarith [sq_nonneg ‖u₀‖]
  · have hle := (rankOnePlusHalfProj e₁ K).norm_inner_apply_self_le_numericalRadius e₁
    rw [he₁, one_pow, mul_one, rankOnePlusHalfProj_apply_left he₁ he₁K,
      inner_self_eq_norm_sq_to_K, he₁, RCLike.ofReal_one, one_pow, norm_one] at hle
    exact hle

private lemma rankOnePlusHalfProj_orth_left_imp_apply_eq_zero {e₁ : H} (he₁ : ‖e₁‖ = 1)
    {K : Submodule ℂ H} [CompleteSpace K] (he₁K : e₁ ∈ Kᗮ)
    {C : H →L[ℂ] H} (hC : IsSelfAdjoint C)
    (horth : IsStrongNumericalRadiusOrthogonal (rankOnePlusHalfProj e₁ K) C) :
    C e₁ = 0 := by
  let A := rankOnePlusHalfProj e₁ K
  obtain ⟨u, hu, hAu, hCu⟩ :=
    (isStrongNumericalRadiusOrthogonal_iff_of_normaloid (rankOnePlusHalfProj_ne_zero he₁ he₁K)
      (rankOnePlusHalfProj_isSelfAdjoint e₁ K).numericalRadius_eq_opNorm C).mp horth
  rw [rankOnePlusHalfProj_numericalRadius he₁ he₁K] at hAu; rw [hC.adjoint_eq] at hCu
  have hdiff_sq : ∀ n, ‖u n - ⟪e₁, u n⟫_ℂ • e₁‖ ^ 2 ≤ 2 * (1 - ‖⟪u n, A (u n)⟫_ℂ‖) := by
    intro n; set u₀ : H := u n - ⟪e₁, u n⟫_ℂ • e₁
    have hpyth : ‖⟪e₁, u n⟫_ℂ‖ ^ 2 + ‖u₀‖ ^ 2 = 1 := pythagoras_unit_proj he₁ (hu n)
    have hval : ‖⟪u n, A (u n)⟫_ℂ‖ =
        ‖⟪e₁, u n⟫_ℂ‖ ^ 2 + (1 / 2 : ℝ) * ‖K.starProjection u₀‖ ^ 2 := by
      rw [rankOnePlusHalfProj_inner_self he₁K (u n), Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    calc ‖u₀‖ ^ 2 = 2 * (1 - (‖⟪e₁, u n⟫_ℂ‖ ^ 2 + (1 / 2 : ℝ) * ‖u₀‖ ^ 2)) := by linarith [hpyth]
      _ ≤ 2 * (1 - (‖⟪e₁, u n⟫_ℂ‖ ^ 2 + (1 / 2 : ℝ) * ‖K.starProjection u₀‖ ^ 2)) := by
          have := pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le u₀) 2; linarith
      _ = 2 * (1 - ‖⟪u n, A (u n)⟫_ℂ‖) := by rw [hval]
  have hdiff_tendsto : Filter.Tendsto (fun n ↦ ‖u n - ⟪e₁, u n⟫_ℂ • e₁‖) Filter.atTop (nhds 0) := by
    refine tendsto_sqrt_of_sq (fun _ ↦ norm_nonneg _) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ 2 * (1 - ‖⟪u n, A (u n)⟫_ℂ‖)) ?_ (fun _ ↦ sq_nonneg _) hdiff_sq
    convert (tendsto_const_nhds.sub hAu).const_mul (2 : ℝ); norm_num
  exact apply_eq_zero_of_tendsto_apply_tendsto_sub C he₁ hu hCu hdiff_tendsto

private lemma rankOnePlusHalfProj_orth_right_imp_eigenvector {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) {C : H →L[ℂ] H} (hC : IsSelfAdjoint C)
    (hCne : C ≠ 0)
    (horth : IsStrongNumericalRadiusOrthogonal C
      (rankOnePlusHalfProj e₁ (Submodule.span ℂ ({e₁, e₂} : Set H))ᗮ)) :
    ∃ r : ℝ, r ≠ 0 ∧ C e₂ = (r : ℂ) • e₂ := by
  let K : Submodule ℂ H := (Submodule.span ℂ ({e₁, e₂} : Set H))ᗮ
  let A := rankOnePlusHalfProj e₁ K
  obtain ⟨v, hv, hCv, hAv⟩ :=
    (isStrongNumericalRadiusOrthogonal_iff_of_normaloid hCne hC.numericalRadius_eq_opNorm A).mp
      horth
  rw [(rankOnePlusHalfProj_isSelfAdjoint e₁ K).adjoint_eq] at hAv
  have he₁K : e₁ ∈ Kᗮ := subset_orthogonal_span_of_mem (by simp)
  have he₂K : e₂ ∈ Kᗮ := subset_orthogonal_span_of_mem (by simp)
  have hAv_sq : ∀ n, ‖A (v n)‖ ^ 2 =
      ‖⟪e₁, v n⟫_ℂ‖ ^ 2 + (1 / 4) * ‖K.starProjection (v n)‖ ^ 2 := by
    intro n
    have horth_terms : ⟪⟪e₁, v n⟫_ℂ • e₁, ((1 / 2 : ℝ) : ℂ) • K.starProjection (v n)⟫_ℂ = 0 := by
      have hp : ⟪e₁, K.starProjection (v n)⟫_ℂ = 0 := inner_conj_eq_zero
        ((Submodule.mem_orthogonal _ e₁).mp he₁K _ (K.starProjection_apply_mem (v n)))
      simp [inner_smul_left, inner_smul_right, hp]
    simp only [A, rankOnePlusHalfProj, add_apply, smul_apply, InnerProductSpace.rankOne_apply, sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_terms,
      norm_smul, he₁, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have hAv_sq_tendsto : Filter.Tendsto (fun n ↦ ‖A (v n)‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa using hAv.pow 2
  have he₁v_tendsto := tendsto_norm_inner_of_sq_le (u := e₁) (v := v) one_pos hAv_sq_tendsto
    fun n ↦ by rw [hAv_sq n]; linarith [sq_nonneg ‖K.starProjection (v n)‖]
  have hPv_tendsto : Filter.Tendsto (fun n ↦ ‖K.starProjection (v n)‖) Filter.atTop (nhds 0) :=
    tendsto_sqrt_of_sq (fun _ ↦ norm_nonneg _)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n ↦ 4 * ‖A (v n)‖ ^ 2) (by simpa using hAv_sq_tendsto.const_mul (4 : ℝ))
        (fun _ ↦ sq_nonneg _) fun n ↦ by
          dsimp only; rw [hAv_sq n]; linarith [sq_nonneg ‖⟪e₁, v n⟫_ℂ‖])
  have hv_decomp : ∀ n, v n - ⟪e₂, v n⟫_ℂ • e₂ =
      ⟪e₁, v n⟫_ℂ • e₁ + K.starProjection (v n) := by
    intro n; let r : H := v n - ⟪e₁, v n⟫_ℂ • e₁ - ⟪e₂, v n⟫_ℂ • e₂
    have hrK : r ∈ K := mem_orthogonal_pair
      (by simp [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₁, he₁₂])
      (by simp [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₂,
        inner_conj_eq_zero he₁₂])
    have hPv_eq : K.starProjection (v n) = r := by
      have hv_eq : v n = r + ⟪e₁, v n⟫_ℂ • e₁ + ⟪e₂, v n⟫_ℂ • e₂ := by simp [r]; abel
      conv_lhs => rw [hv_eq]
      simp [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr hrK,
        starProjection_eq_zero_of_mem_orthogonal K he₁K,
        starProjection_eq_zero_of_mem_orthogonal K he₂K]
    rw [hPv_eq]; simp [r]; abel
  have hdiff_tendsto :
      Filter.Tendsto (fun n ↦ ‖v n - ⟪e₂, v n⟫_ℂ • e₂‖) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ ‖⟪e₁, v n⟫_ℂ‖ + ‖K.starProjection (v n)‖)
      (by simpa using he₁v_tendsto.add hPv_tendsto) (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [hv_decomp n]; refine (norm_add_le _ _).trans ?_; rw [norm_smul, he₁, mul_one]
  have hinner_eq_norm :=
    norm_inner_apply_self_eq_opNorm_of_tendsto_sub hC he₂ hv hCv hdiff_tendsto
  have hCe₂_norm_le : ‖C e₂‖ ≤ ‖C‖ := by simpa [he₂] using C.le_opNorm e₂
  have horth_e₂ : ‖C e₂ - ⟪e₂, C e₂⟫_ℂ • e₂‖ ^ 2 = 0 := by
    set d : H := C e₂ - ⟪e₂, C e₂⟫_ℂ • e₂
    have ho : ⟪⟪e₂, C e₂⟫_ℂ • e₂, d⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₂]
      simp
    have h1 : ‖C e₂‖ ^ 2 = ‖⟪e₂, C e₂⟫_ℂ • e₂ + d‖ ^ 2 := by simp [d]
    nth_rw 2 [sq] at h1
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, norm_smul, he₂,
      mul_one] at h1
    simp only [← sq] at h1
    have hsq_le : ‖C e₂‖ ^ 2 ≤ ‖C‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hCe₂_norm_le 2
    have hsq_eq : ‖⟪e₂, C e₂⟫_ℂ‖ ^ 2 = ‖C‖ ^ 2 := by rw [hinner_eq_norm]
    nlinarith [sq_nonneg ‖d‖]
  have hCe₂_eq : C e₂ = ⟪e₂, C e₂⟫_ℂ • e₂ :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (C e₂ - ⟪e₂, C e₂⟫_ℂ • e₂)]))
  let r : ℝ := (⟪e₂, C e₂⟫_ℂ).re
  have hr_coe : (r : ℂ) = ⟪e₂, C e₂⟫_ℂ := sa_inner_self_real hC e₂
  refine ⟨r, fun hr0 ↦ ?_, by rwa [hr_coe]⟩
  have hz0 : ⟪e₂, C e₂⟫_ℂ = 0 := by rw [← hr_coe, hr0, Complex.ofReal_zero]
  rw [hz0, norm_zero] at hinner_eq_norm
  exact hCne (norm_le_zero_iff.mp hinner_eq_norm.symm.le)

private lemma rankOnePlusHalfProj_no_common_neighbor {e₁ e₂ x₁ x₂ : H}
    (he₁ : ‖e₁‖ = 1) (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1) (hx₁₂ : ⟪x₁, x₂⟫_ℂ = 0)
    (he₁x₂ : ⟪e₁, x₂⟫_ℂ ≠ 0) {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) (hCne : C ≠ 0)
    (h1 : IsStrongNumericalRadiusOrthogonal
      (rankOnePlusHalfProj e₁ (Submodule.span ℂ ({e₁, e₂} : Set H))ᗮ) C)
    (h2 : IsStrongNumericalRadiusOrthogonal C
      (rankOnePlusHalfProj x₁ (Submodule.span ℂ ({x₁, x₂} : Set H))ᗮ)) : False := by
  have hCe₁ : C e₁ = 0 := rankOnePlusHalfProj_orth_left_imp_apply_eq_zero he₁
    (subset_orthogonal_span_of_mem (by simp)) hC h1
  obtain ⟨s, hs, hCx₂⟩ := rankOnePlusHalfProj_orth_right_imp_eigenvector hx₁ hx₂ hx₁₂ hC hCne h2
  have h0 : (s : ℂ) * ⟪e₁, x₂⟫_ℂ = 0 := by
    calc (s : ℂ) * ⟪e₁, x₂⟫_ℂ = ⟪e₁, (s : ℂ) • x₂⟫_ℂ := (inner_smul_right _ _ _).symm
      _ = ⟪e₁, C x₂⟫_ℂ := by rw [hCx₂]
      _ = ⟪C.adjoint e₁, x₂⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪C e₁, x₂⟫_ℂ := by rw [hC.adjoint_eq]
      _ = 0 := by rw [hCe₁, inner_zero_left]
  rcases mul_eq_zero.mp h0 with hs0 | hinner0
  · exact hs (Complex.ofReal_eq_zero.mp hs0)
  · exact he₁x₂ hinner0

end RankOnePlusHalf

/-! ### Proposition 5.1: Distance Lower Bounds -/

section Prop5_1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The witness self-adjoint operator `e₀ ⊗ e₀^* + (1/2) e₂ ⊗ e₂^*` attached to a
3-element orthonormal basis `e`. -/
noncomputable def basisWitnessSelfAdjoint (e : OrthonormalBasis (Fin 3) ℂ H) :
    SelfAdjointOp H :=
  ⟨rankOnePlusHalfProj (e 0) (Submodule.span ℂ ({e 0, e 1} : Set H))ᗮ,
    rankOnePlusHalfProj_isSelfAdjoint _ _⟩

private lemma basisWitnessSelfAdjoint_ne_zero (e : OrthonormalBasis (Fin 3) ℂ H) :
    basisWitnessSelfAdjoint e ≠ 0 := fun h0 ↦
  rankOnePlusHalfProj_ne_zero (e.orthonormal.1 0)
    (subset_orthogonal_span_of_mem (by simp)) (congrArg Subtype.val h0)

/-- The projective vertex of `basisWitnessSelfAdjoint e` in `NI(ℬ_s(H))`. -/
noncomputable def basisWitnessVertex (e : OrthonormalBasis (Fin 3) ℂ H) :
    ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H :=
  ⟨Projectivization.mk ℝ (basisWitnessSelfAdjoint e) (basisWitnessSelfAdjoint_ne_zero e),
    (ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk _).mpr
      (rankOnePlusHalfProj_not_isUnit (e.orthonormal.1 1) (e.orthonormal.2 (by decide))
        (subset_orthogonal_span_of_mem (by simp)))⟩

/-- Evaluation formula for `basisWitnessSelfAdjoint e`. -/
theorem basisWitnessSelfAdjoint_apply (e : OrthonormalBasis (Fin 3) ℂ H) (z : H) :
    (basisWitnessSelfAdjoint e : H →L[ℂ] H) z =
      ⟪e 0, z⟫_ℂ • e 0 + ((1 / 2 : ℝ) : ℂ) • (⟪e 2, z⟫_ℂ • e 2) := by
  let F : Submodule ℂ H := Submodule.span ℂ ({e 0, e 1} : Set H)
  have hz : z = (⟪e 0, z⟫_ℂ • e 0 + ⟪e 1, z⟫_ℂ • e 1) + ⟪e 2, z⟫_ℂ • e 2 := by
    have hs := e.sum_repr z; simp only [e.repr_apply_apply, Fin.sum_univ_three] at hs
    simpa [add_assoc] using hs.symm
  have h1F : ⟪e 0, z⟫_ℂ • e 0 + ⟪e 1, z⟫_ℂ • e 1 ∈ F :=
    F.add_mem (F.smul_mem _ (Submodule.subset_span (by simp)))
      (F.smul_mem _ (Submodule.subset_span (by simp)))
  have h2F : ⟪e 2, z⟫_ℂ • e 2 ∈ Fᗮ := mem_orthogonal_pair
    (by simp [inner_smul_right, e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)])
    (by simp [inner_smul_right, e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)])
  have hPz : Fᗮ.starProjection z = ⟪e 2, z⟫_ℂ • e 2 := by
    conv_lhs => rw [hz]
    rw [map_add, starProjection_eq_zero_of_mem_orthogonal Fᗮ
      ((Submodule.le_orthogonal_orthogonal F) h1F), Submodule.starProjection_eq_self_iff.mpr h2F,
      zero_add]
  dsimp only [F] at hPz
  simp [basisWitnessSelfAdjoint, rankOnePlusHalfProj, InnerProductSpace.rankOne_apply, hPz]

private lemma basisWitnessVertex_ne_of_trans (e x : OrthonormalBasis (Fin 3) ℂ H)
    (htrans : ∀ i j : Fin 3, ⟪e i, x j⟫_ℂ ≠ 0) :
    (basisWitnessVertex e).1 ≠ (basisWitnessVertex x).1 := by
  intro heq
  dsimp only [basisWitnessVertex] at heq
  rw [Projectivization.mk_eq_mk_iff] at heq
  obtain ⟨c, hcx⟩ := heq
  have hA : (basisWitnessSelfAdjoint e : H →L[ℂ] H) (e 1) = 0 := by
    rw [basisWitnessSelfAdjoint_apply, e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
      e.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
    simp
  have hB0 : (basisWitnessSelfAdjoint x : H →L[ℂ] H) (e 1) = 0 := by
    have h1 := congrArg (fun T : SelfAdjointOp H ↦ (T : H →L[ℂ] H) (e 1)) hcx
    simp only [Units.smul_def, selfAdjoint.val_smul, smul_apply, hA] at h1
    exact (smul_eq_zero.mp h1).resolve_left c.ne_zero
  have hinner : ⟪x 0, (basisWitnessSelfAdjoint x : H →L[ℂ] H) (e 1)⟫_ℂ = 0 := by
    rw [hB0, inner_zero_right]
  rw [basisWitnessSelfAdjoint_apply, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, x.orthonormal.1 0, RCLike.ofReal_one, one_pow,
    mul_one, x.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2), mul_zero, mul_zero, add_zero] at hinner
  exact htrans 1 0 (inner_conj_eq_zero hinner)

/-- **Claim 1 of Proposition 5.1**: for two orthonormal bases `e` and `x` of a
3-dimensional complex Hilbert space with nonzero transition coefficients `⟪e i, x j⟫_ℂ ≠ 0`,
the witness operators `A = e₀ ⊗ e₀^* + (1/2) e₂ ⊗ e₂^*` and `B = x₀ ⊗ x₀^* + (1/2) x₂ ⊗ x₂^*`
are not adjacent in `saStrongNumRadiusGraph H`. -/
theorem claim_5_1_1 (e x : OrthonormalBasis (Fin 3) ℂ H)
    (htrans : ∀ i j : Fin 3, ⟪e i, x j⟫_ℂ ≠ 0) :
    ¬ (saStrongNumRadiusGraph H).Adj (basisWitnessVertex e).1 (basisWitnessVertex x).1 := by
  dsimp only [basisWitnessVertex]
  rw [saStrongNumRadiusGraph_eq, ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint_adj_mk]
  rintro ⟨_, hAB, _⟩
  have hBe0 : (basisWitnessSelfAdjoint x : H →L[ℂ] H) (e 0) = 0 :=
    rankOnePlusHalfProj_orth_left_imp_apply_eq_zero (e.orthonormal.1 0)
      (subset_orthogonal_span_of_mem (by simp)) (basisWitnessSelfAdjoint x).2 hAB
  have hinner : ⟪x 0, (basisWitnessSelfAdjoint x : H →L[ℂ] H) (e 0)⟫_ℂ = 0 := by
    rw [hBe0, inner_zero_right]
  rw [basisWitnessSelfAdjoint_apply, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, x.orthonormal.1 0, RCLike.ofReal_one, one_pow,
    mul_one, x.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2), mul_zero, mul_zero, add_zero] at hinner
  exact htrans 0 0 (inner_conj_eq_zero hinner)

/-- **Claim 2 of Proposition 5.1**: under the hypotheses of Claim 1, there is
no vertex `r` of `saStrongNumRadiusGraph H` adjacent to both `basisWitnessVertex e` and
`basisWitnessVertex x`. -/
theorem claim_5_1_2 (e x : OrthonormalBasis (Fin 3) ℂ H)
    (htrans : ∀ i j : Fin 3, ⟪e i, x j⟫_ℂ ≠ 0) (r : ℙ ℝ (SelfAdjointOp H)) :
    ¬ ((saStrongNumRadiusGraph H).Adj (basisWitnessVertex e).1 r ∧
      (saStrongNumRadiusGraph H).Adj r (basisWitnessVertex x).1) := by
  rintro ⟨her, hrx⟩
  dsimp only [basisWitnessVertex] at her hrx
  rw [saStrongNumRadiusGraph_eq, ← r.mk_rep,
    ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint_adj_mk] at her hrx
  exact rankOnePlusHalfProj_no_common_neighbor (e.orthonormal.1 0) (x.orthonormal.1 0)
    (x.orthonormal.1 1) (x.orthonormal.2 (by decide)) (htrans 0 1) r.rep.2
    (op_ne_zero_of_rep r) her.2.1 hrx.2.1

private lemma basis_diagonal_form_of_adj (e : OrthonormalBasis (Fin 3) ℂ H)
    {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) (hCne : C ≠ 0)
    (h1 : IsStrongNumericalRadiusOrthogonal (basisWitnessSelfAdjoint e : H →L[ℂ] H) C)
    (h2 : IsStrongNumericalRadiusOrthogonal C (basisWitnessSelfAdjoint e : H →L[ℂ] H)) :
    ∃ s t : ℝ, s ≠ 0 ∧ ∀ z : H,
      C z = ((s : ℂ) * ⟪e 1, z⟫_ℂ) • e 1 + ((t : ℂ) * ⟪e 2, z⟫_ℂ) • e 2 := by
  have hCe0 : C (e 0) = 0 :=
    rankOnePlusHalfProj_orth_left_imp_apply_eq_zero (e.orthonormal.1 0)
      (subset_orthogonal_span_of_mem (by simp)) hC h1
  obtain ⟨s, hs_ne, hCe1⟩ :=
    rankOnePlusHalfProj_orth_right_imp_eigenvector (e.orthonormal.1 0) (e.orthonormal.1 1)
      (e.orthonormal.2 (by decide)) hC hCne h2
  let t : ℝ := (⟪e 2, C (e 2)⟫_ℂ).re
  have ht_coe : (t : ℂ) = ⟪e 2, C (e 2)⟫_ℂ := sa_inner_self_real hC (e 2)
  have hCe2 : C (e 2) = (t : ℂ) • e 2 := by
    have h0 : ⟪e 0, C (e 2)⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hC.adjoint_eq, hCe0, inner_zero_left]
    have h1' : ⟪e 1, C (e 2)⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hC.adjoint_eq, hCe1,
        inner_smul_left, e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2), mul_zero]
    have hs := e.sum_repr (C (e 2)); simp only [e.repr_apply_apply, Fin.sum_univ_three] at hs
    rw [← hs, h0, h1', ← ht_coe]; simp
  refine ⟨s, t, hs_ne, fun z ↦ ?_⟩
  have hz := e.sum_repr z; simp only [e.repr_apply_apply, Fin.sum_univ_three] at hz
  conv_lhs => rw [← hz]
  simp only [map_add, map_smul, hCe0, hCe1, hCe2, smul_zero, zero_add, smul_smul, mul_comm]

omit [CompleteSpace H] in
private lemma diag3_norm_sq {y₁ y₂ : H} (hy₁ : ‖y₁‖ = 1) (hy₂ : ‖y₂‖ = 1) (hy₁₂ : ⟪y₁, y₂⟫_ℂ = 0)
    (a b : ℝ) (z : H) :
    ‖((a : ℂ) * ⟪y₁, z⟫_ℂ) • y₁ + ((b : ℂ) * ⟪y₂, z⟫_ℂ) • y₂‖ ^ 2 =
      a ^ 2 * ‖⟪y₁, z⟫_ℂ‖ ^ 2 + b ^ 2 * ‖⟪y₂, z⟫_ℂ‖ ^ 2 := by
  have ho : ⟪((a : ℂ) * ⟪y₁, z⟫_ℂ) • y₁, ((b : ℂ) * ⟪y₂, z⟫_ℂ) • y₂⟫_ℂ = 0 := by
    simp [inner_smul_left, inner_smul_right, hy₁₂]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, norm_smul, norm_smul,
    hy₁, hy₂, mul_one, mul_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [sq_abs a, sq_abs b]

/-- **Claim 3 of Proposition 5.1**: under the hypotheses of Claim 1, there are
no vertices `r₁, r₂` of `saStrongNumRadiusGraph H` forming a path of length 3 between
`basisWitnessVertex e` and `basisWitnessVertex x`. -/
theorem claim_5_1_3 (e x : OrthonormalBasis (Fin 3) ℂ H)
    (htrans : ∀ i j : Fin 3, ⟪e i, x j⟫_ℂ ≠ 0) (r₁ r₂ : ℙ ℝ (SelfAdjointOp H)) :
    ¬ ((saStrongNumRadiusGraph H).Adj (basisWitnessVertex e).1 r₁ ∧
      (saStrongNumRadiusGraph H).Adj r₁ r₂ ∧
      (saStrongNumRadiusGraph H).Adj r₂ (basisWitnessVertex x).1) := by
  rintro ⟨h1, h12, h2⟩
  dsimp only [basisWitnessVertex] at h1 h2
  rw [saStrongNumRadiusGraph_eq] at h1 h12 h2
  rw [← r₁.mk_rep] at h1 h12; rw [← r₂.mk_rep] at h12 h2
  rw [ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint_adj_mk] at h1 h12 h2
  set C₁ : H →L[ℂ] H := (r₁.rep : H →L[ℂ] H)
  set C₂ : H →L[ℂ] H := (r₂.rep : H →L[ℂ] H)
  obtain ⟨s₁, t₁, hs₁, hC₁_form⟩ :=
    basis_diagonal_form_of_adj e r₁.rep.2 (op_ne_zero_of_rep r₁) h1.2.1 h1.2.2
  obtain ⟨s₂, t₂, hs₂, hC₂_form⟩ :=
    basis_diagonal_form_of_adj x r₂.rep.2 (op_ne_zero_of_rep r₂) h2.2.2 h2.2.1
  have h_not_nonzero_coeff :
      ∀ (b y : OrthonormalBasis (Fin 3) ℂ H) {D₁ D₂ : H →L[ℂ] H} {a₁ b₁ a₂ b₂ : ℝ},
        IsSelfAdjoint D₁ → D₁ ≠ 0 → IsSelfAdjoint D₂ →
        a₁ ≠ 0 → a₂ ≠ 0 → b₂ ≠ 0 → ⟪b 0, y 0⟫_ℂ ≠ 0 →
        (∀ z : H, D₁ z = ((a₁ : ℂ) * ⟪b 1, z⟫_ℂ) • b 1 + ((b₁ : ℂ) * ⟪b 2, z⟫_ℂ) • b 2) →
        (∀ z : H, D₂ z = ((a₂ : ℂ) * ⟪y 1, z⟫_ℂ) • y 1 + ((b₂ : ℂ) * ⟪y 2, z⟫_ℂ) • y 2) →
        ¬ IsStrongNumericalRadiusOrthogonal D₁ D₂ := by
    intro b y D₁ D₂ a₁ b₁ a₂ b₂ hD₁sa hD₁ne hD₂sa ha₁ ha₂ hb₂ hby0 hD₁f hD₂f horth
    obtain ⟨u, hu, hD₁u, hD₂u⟩ :=
      (isStrongNumericalRadiusOrthogonal_iff_of_normaloid hD₁ne hD₁sa.numericalRadius_eq_opNorm
        D₂).mp horth
    rw [hD₂sa.adjoint_eq] at hD₂u
    have hD₂u_sq : ∀ n, ‖D₂ (u n)‖ ^ 2 =
        a₂ ^ 2 * ‖⟪y 1, u n⟫_ℂ‖ ^ 2 + b₂ ^ 2 * ‖⟪y 2, u n⟫_ℂ‖ ^ 2 := fun n ↦ by
      rw [hD₂f (u n)]
      exact diag3_norm_sq (y.orthonormal.1 1) (y.orthonormal.1 2)
        (y.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)) a₂ b₂ (u n)
    have hy1_tendsto := tendsto_norm_inner_of_sq_le (u := y 1) (v := u) (sq_pos_of_ne_zero ha₂)
      (by simpa using hD₂u.pow 2) fun n ↦ by
        rw [hD₂u_sq n]; nlinarith [sq_nonneg b₂, sq_nonneg ‖⟪y 2, u n⟫_ℂ‖]
    have hy2_tendsto := tendsto_norm_inner_of_sq_le (u := y 2) (v := u) (sq_pos_of_ne_zero hb₂)
      (by simpa using hD₂u.pow 2) fun n ↦ by
        rw [hD₂u_sq n]; nlinarith [sq_nonneg a₂, sq_nonneg ‖⟪y 1, u n⟫_ℂ‖]
    have hu_diff : Filter.Tendsto (fun n ↦ ‖u n - ⟪y 0, u n⟫_ℂ • y 0‖) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n ↦ ‖⟪y 1, u n⟫_ℂ‖ + ‖⟪y 2, u n⟫_ℂ‖)
        (by simpa using hy1_tendsto.add hy2_tendsto) (fun _ ↦ norm_nonneg _) fun n ↦ by
          have hsum := y.sum_repr (u n); simp only [y.repr_apply_apply, Fin.sum_univ_three] at hsum
          have heq : u n - ⟪y 0, u n⟫_ℂ • y 0 = ⟪y 1, u n⟫_ℂ • y 1 + ⟪y 2, u n⟫_ℂ • y 2 := by
            nth_rw 1 [← hsum]; abel
          rw [heq]; refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, y.orthonormal.1 1, y.orthonormal.1 2, mul_one, mul_one]
    have hnorm_eq :=
      norm_inner_apply_self_eq_opNorm_of_tendsto_sub hD₁sa (y.orthonormal.1 0) hu hD₁u hu_diff
    have ha₁_le : |a₁| ≤ ‖D₁‖ := by
      have h := D₁.le_opNorm (b 1)
      rw [hD₁f (b 1), b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1),
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 1, RCLike.ofReal_one, one_pow, mul_one,
        mul_zero, zero_smul, add_zero, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        b.orthonormal.1 1, mul_one] at h; simpa using h
    have hb₁_le : |b₁| ≤ ‖D₁‖ := by
      have h := D₁.le_opNorm (b 2)
      rw [hD₁f (b 2), b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2),
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 2, RCLike.ofReal_one, one_pow, mul_one,
        mul_zero, zero_smul, zero_add, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        b.orthonormal.1 2, mul_one] at h; simpa using h
    have hparseval : ‖⟪b 0, y 0⟫_ℂ‖ ^ 2 + ‖⟪b 1, y 0⟫_ℂ‖ ^ 2 + ‖⟪b 2, y 0⟫_ℂ‖ ^ 2 = 1 := by
      have hy0_norm := b.sum_repr (y 0)
      simp only [b.repr_apply_apply, Fin.sum_univ_three] at hy0_norm
      have ho1 : ⟪⟪b 0, y 0⟫_ℂ • b 0 + ⟪b 1, y 0⟫_ℂ • b 1, ⟪b 2, y 0⟫_ℂ • b 2⟫_ℂ = 0 := by
        simp [inner_add_left, inner_smul_left, inner_smul_right,
          b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
          b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)]
      have ho2 : ⟪⟪b 0, y 0⟫_ℂ • b 0, ⟪b 1, y 0⟫_ℂ • b 1⟫_ℂ = 0 := by
        simp [inner_smul_left, inner_smul_right, b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
      have h1 : ‖y 0‖ ^ 2 = ‖⟪b 0, y 0⟫_ℂ • b 0 + ⟪b 1, y 0⟫_ℂ • b 1 + ⟪b 2, y 0⟫_ℂ • b 2‖ ^ 2 := by
        rw [hy0_norm]
      rw [y.orthonormal.1 0, one_pow, sq,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho1,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho2,
        norm_smul, norm_smul, norm_smul, b.orthonormal.1 0, b.orthonormal.1 1,
        b.orthonormal.1 2, mul_one, mul_one, mul_one] at h1; linarith
    have hD₁y0_sq : ‖D₁ (y 0)‖ ^ 2 =
        a₁ ^ 2 * ‖⟪b 1, y 0⟫_ℂ‖ ^ 2 + b₁ ^ 2 * ‖⟪b 2, y 0⟫_ℂ‖ ^ 2 := by
      rw [hD₁f (y 0)]
      exact diag3_norm_sq (b.orthonormal.1 1) (b.orthonormal.1 2)
        (b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)) a₁ b₁ (y 0)
    have hinner_le : ‖⟪y 0, D₁ (y 0)⟫_ℂ‖ ≤ ‖D₁ (y 0)‖ := by
      simpa [y.orthonormal.1 0] using norm_inner_le_norm (y 0) (D₁ (y 0))
    have hD₁_pos : 0 < ‖D₁‖ := lt_of_lt_of_le (abs_pos.mpr ha₁) ha₁_le
    have hby0_pos : 0 < ‖⟪b 0, y 0⟫_ℂ‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hby0)
    have hsq1 : a₁ ^ 2 ≤ ‖D₁‖ ^ 2 := by nlinarith [sq_abs a₁, abs_nonneg a₁]
    have hsq2 : b₁ ^ 2 ≤ ‖D₁‖ ^ 2 := by nlinarith [sq_abs b₁, abs_nonneg b₁]
    have hsq3 : ‖D₁‖ ^ 2 ≤ ‖D₁ (y 0)‖ ^ 2 := by
      rw [← hnorm_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hinner_le 2
    have hlt : ‖D₁ (y 0)‖ ^ 2 < ‖D₁‖ ^ 2 := calc
      ‖D₁ (y 0)‖ ^ 2 = a₁ ^ 2 * ‖⟪b 1, y 0⟫_ℂ‖ ^ 2 + b₁ ^ 2 * ‖⟪b 2, y 0⟫_ℂ‖ ^ 2 := hD₁y0_sq
      _ ≤ ‖D₁‖ ^ 2 * ‖⟪b 1, y 0⟫_ℂ‖ ^ 2 + ‖D₁‖ ^ 2 * ‖⟪b 2, y 0⟫_ℂ‖ ^ 2 := by gcongr
      _ = ‖D₁‖ ^ 2 * (‖⟪b 1, y 0⟫_ℂ‖ ^ 2 + ‖⟪b 2, y 0⟫_ℂ‖ ^ 2) := (mul_add _ _ _).symm
      _ = ‖D₁‖ ^ 2 * (1 - ‖⟪b 0, y 0⟫_ℂ‖ ^ 2) := by congr 1; linarith
      _ < ‖D₁‖ ^ 2 * 1 := mul_lt_mul_of_pos_left (sub_lt_self 1 hby0_pos) (sq_pos_of_pos hD₁_pos)
      _ = ‖D₁‖ ^ 2 := mul_one _
    linarith
  by_cases ht₂ : t₂ ≠ 0
  · exact h_not_nonzero_coeff e x r₁.rep.2 (op_ne_zero_of_rep r₁) r₂.rep.2 hs₁ hs₂ ht₂
      (htrans 0 0) hC₁_form hC₂_form h12.2.1
  · by_cases ht₁ : t₁ ≠ 0
    · exact h_not_nonzero_coeff x e r₂.rep.2 (op_ne_zero_of_rep r₂) r₁.rep.2 hs₂ hs₁ ht₁
        (fun h0 ↦ htrans 0 0 (inner_conj_eq_zero h0)) hC₂_form hC₁_form h12.2.2
    · push Not at ht₁ ht₂
      have hC₁_r1 : C₁ = (s₁ : ℂ) • InnerProductSpace.rankOne ℂ (e 1) (e 1) := by
        ext z; change (r₁.rep : H →L[ℂ] H) z = _
        rw [hC₁_form z, ht₁, Complex.ofReal_zero, zero_mul, zero_smul, add_zero,
          smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
      have hC₂_r1 : C₂ = (s₂ : ℂ) • InnerProductSpace.rankOne ℂ (x 1) (x 1) := by
        ext z; change (r₂.rep : H →L[ℂ] H) z = _
        rw [hC₂_form z, ht₂, Complex.ofReal_zero, zero_mul, zero_smul, add_zero,
          smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
      have horth_r1 : IsStrongNumericalRadiusOrthogonal
          (InnerProductSpace.rankOne ℂ (e 1) (e 1))
          (InnerProductSpace.rankOne ℂ (x 1) (x 1)) := by
        have h := h12.2.1
        rwa [hC₁_r1, hC₂_r1,
          isStrongNumericalRadiusOrthogonal_smul_left_iff (Complex.ofReal_ne_zero.mpr hs₁),
          isStrongNumericalRadiusOrthogonal_smul_right_iff (Complex.ofReal_ne_zero.mpr hs₂)] at h
      exact htrans 1 1
        (rankOne_orth_imp_inner_eq_zero (e.orthonormal.1 1) (x.orthonormal.1 1) horth_r1)

/-- **Proposition 5.1 (first part)**: whenever `3 ≤ Module.rank ℂ H`, there
exist two vertices `p, q` of `saStrongNINumRadiusGraph H` at distance strictly greater than `2`. -/
theorem prop_5_1_rank_ge_three (hdim : (3 : Cardinal) ≤ Module.rank ℂ H) :
    ∃ p q : ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H,
      2 < (saStrongNINumRadiusGraph H).edist p q := by
  obtain ⟨e₁, e₂, x₁, he₁, he₂, hx₁, he₁₂, he₁x₁, he₂x₁⟩ :=
    exists_orthonormal_triple_of_three_le_rank hdim
  let x₂ : H := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (e₁ + e₂)
  have hx₂ : ‖x₂‖ = 1 := by
    have hsum : ‖e₁ + e₂‖ ^ 2 = 2 := by
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he₁₂, he₁, he₂]; norm_num
    have hsq : ‖x₂‖ ^ 2 = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        inv_pow, Real.sq_sqrt zero_le_two, hsum]; norm_num
    nlinarith [norm_nonneg x₂]
  have hx₁₂ : ⟪x₁, x₂⟫_ℂ = 0 := by
    simp [x₂, inner_smul_right, inner_add_right, inner_conj_eq_zero he₁x₁, inner_conj_eq_zero he₂x₁]
  have he₁x₂ : ⟪e₁, x₂⟫_ℂ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [x₂, inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K, he₁, he₁₂]
  have he₂x₂ : ⟪e₂, x₂⟫_ℂ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [x₂, inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K, he₂,
      inner_conj_eq_zero he₁₂]
  let K₁ : Submodule ℂ H := (Submodule.span ℂ ({e₁, e₂} : Set H))ᗮ
  let K₂ : Submodule ℂ H := (Submodule.span ℂ ({x₁, x₂} : Set H))ᗮ
  let A : SelfAdjointOp H := ⟨rankOnePlusHalfProj e₁ K₁, rankOnePlusHalfProj_isSelfAdjoint e₁ K₁⟩
  let B : SelfAdjointOp H := ⟨rankOnePlusHalfProj x₁ K₂, rankOnePlusHalfProj_isSelfAdjoint x₁ K₂⟩
  have hAne : A ≠ 0 := fun h0 ↦ rankOnePlusHalfProj_ne_zero he₁
    (subset_orthogonal_span_of_mem (by simp)) (congrArg Subtype.val h0)
  have hBne : B ≠ 0 := fun h0 ↦ rankOnePlusHalfProj_ne_zero hx₁
    (subset_orthogonal_span_of_mem (by simp)) (congrArg Subtype.val h0)
  let p : ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H :=
    ⟨Projectivization.mk ℝ A hAne,
      (ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk _).mpr
        (rankOnePlusHalfProj_not_isUnit he₂ he₁₂ (subset_orthogonal_span_of_mem (by simp)))⟩
  let q : ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H :=
    ⟨Projectivization.mk ℝ B hBne,
      (ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk _).mpr
        (rankOnePlusHalfProj_not_isUnit hx₂ hx₁₂ (subset_orthogonal_span_of_mem (by simp)))⟩
  refine ⟨p, q, ?_⟩; rw [two_lt_edist_iff_no_path2]
  have hdiff_K₂ : e₁ - e₂ ∈ K₂ := mem_orthogonal_pair
    (by simp [inner_sub_right, inner_conj_eq_zero he₁x₁, inner_conj_eq_zero he₂x₁])
    (by rw [inner_sub_right, ← inner_conj_symm x₂ e₁, ← inner_conj_symm x₂ e₂,
      he₁x₂, he₂x₂, sub_self])
  have hPe₁ : K₂.starProjection e₁ = (1 / 2 : ℂ) • (e₁ - e₂) := by
    have he₁_eq : e₁ = (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) • x₂ + (1 / 2 : ℂ) • (e₁ - e₂) := by
      simp only [x₂, smul_smul, smul_add, smul_sub]
      have hsq2 : (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
        have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        push_cast; field_simp [hne]
      rw [hsq2]; module
    have hPx₂ : K₂.starProjection x₂ = 0 := starProjection_eq_zero_of_mem_orthogonal K₂
      (subset_orthogonal_span_of_mem (by simp : x₂ ∈ ({x₁, x₂} : Set H)))
    have hP1 : K₂.starProjection ((((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) • x₂) = 0 :=
      (K₂.starProjection.map_smul (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) x₂).trans
        (by rw [hPx₂, smul_zero])
    have hP2 : K₂.starProjection ((1 / 2 : ℂ) • (e₁ - e₂)) = (1 / 2 : ℂ) • (e₁ - e₂) :=
      (K₂.starProjection.map_smul (1 / 2 : ℂ) (e₁ - e₂)).trans
        (by rw [Submodule.starProjection_eq_self_iff.mpr hdiff_K₂])
    conv_lhs => rw [he₁_eq]
    rw [map_add, hP1, hP2, zero_add]
  have hBe₁_ne : (B : H →L[ℂ] H) e₁ ≠ 0 := fun h0 ↦ by
    have hinner : ⟪e₁, (B : H →L[ℂ] H) e₁⟫_ℂ = 0 := by rw [h0, inner_zero_right]
    simp only [B, rankOnePlusHalfProj, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      inner_conj_eq_zero he₁x₁, zero_smul, zero_add, hPe₁, inner_smul_right, inner_sub_right,
      inner_self_eq_norm_sq_to_K, he₁, he₁₂] at hinner
    norm_num at hinner
  have hBe₂_ne : (B : H →L[ℂ] H) e₂ ≠ 0 := fun h0 ↦ by
    have hP_diff : K₂.starProjection (e₁ - e₂) = e₁ - e₂ :=
      Submodule.starProjection_eq_self_iff.mpr hdiff_K₂
    rw [map_sub] at hP_diff
    have hPe₂ : K₂.starProjection e₂ = -(1 / 2 : ℂ) • (e₁ - e₂) := by
      calc K₂.starProjection e₂
          = K₂.starProjection e₁ - (K₂.starProjection e₁ - K₂.starProjection e₂) := by abel
        _ = K₂.starProjection e₁ - (e₁ - e₂) := by rw [hP_diff]
        _ = -(1 / 2 : ℂ) • (e₁ - e₂) := by rw [hPe₁]; module
    have hinner : ⟪e₂, (B : H →L[ℂ] H) e₂⟫_ℂ = 0 := by rw [h0, inner_zero_right]
    simp only [B, rankOnePlusHalfProj, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      inner_conj_eq_zero he₂x₁, zero_smul, zero_add, hPe₂, inner_smul_right, inner_sub_right,
      inner_self_eq_norm_sq_to_K, he₂, inner_conj_eq_zero he₁₂] at hinner
    norm_num at hinner
  have hAe₂ : (A : H →L[ℂ] H) e₂ = 0 := by
    simp [A, rankOnePlusHalfProj, InnerProductSpace.rankOne_apply, he₁₂,
      starProjection_eq_zero_of_mem_orthogonal K₁
        (subset_orthogonal_span_of_mem (by simp : e₂ ∈ ({e₁, e₂} : Set H)))]
  have hne_sqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  refine ⟨fun hpq ↦ ?_, fun hadj ↦ ?_, fun r ⟨hpr, hrq⟩ ↦ ?_⟩
  · have hray : Projectivization.mk ℝ A hAne = Projectivization.mk ℝ B hBne :=
      congrArg Subtype.val hpq
    rw [Projectivization.mk_eq_mk_iff] at hray; obtain ⟨c, hB_eq⟩ := hray
    have h0 : (c : ℝ) • (B : H →L[ℂ] H) e₂ = 0 := by
      have := congrArg (fun T : SelfAdjointOp H ↦ (T : H →L[ℂ] H) e₂) hB_eq
      simpa [Units.smul_def, selfAdjoint.val_smul, hAe₂] using this
    exact hBe₂_ne ((smul_eq_zero.mp h0).resolve_left c.ne_zero)
  · rw [saStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint_adj_mk] at hadj
    exact hBe₁_ne (rankOnePlusHalfProj_orth_left_imp_apply_eq_zero he₁
      (subset_orthogonal_span_of_mem (by simp)) B.2 hadj.2.1)
  · rw [saStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      ← r.1.mk_rep,
      ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint_adj_mk] at hpr hrq
    exact rankOnePlusHalfProj_no_common_neighbor he₁ hx₁ hx₂ hx₁₂
      (by rw [he₁x₂]; exact hne_sqrt2) r.1.rep.2 (op_ne_zero_of_rep r.1) hpr.2.1 hrq.2.1

omit [CompleteSpace H] in
private lemma inner_linComb3 (e : OrthonormalBasis (Fin 3) ℂ H) (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ) :
    ⟪a₀ • e 0 + a₁ • e 1 + a₂ • e 2, b₀ • e 0 + b₁ • e 1 + b₂ • e 2⟫_ℂ =
      star a₀ * b₀ + star a₁ * b₁ + star a₂ * b₂ := by
  have hn : ∀ i : Fin 3, ⟪e i, e i⟫_ℂ = 1 := fun i ↦ by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i, RCLike.ofReal_one, one_pow]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hn,
    e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1), e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
    e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2),
    e.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), e.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1),
    Complex.star_def]
  ring

omit [CompleteSpace H] in
private lemma inner_basis_linComb3 (e : OrthonormalBasis (Fin 3) ℂ H) (i : Fin 3)
    (b₀ b₁ b₂ : ℂ) :
    ⟪e i, b₀ • e 0 + b₁ • e 1 + b₂ • e 2⟫_ℂ =
      if i = 0 then b₀ else if i = 1 then b₁ else b₂ := by
  have hi : e i = (if i = 0 then (1 : ℂ) else 0) • e 0 +
      (if i = 1 then (1 : ℂ) else 0) • e 1 + (if i = 2 then (1 : ℂ) else 0) • e 2 := by
    fin_cases i <;> simp
  rw [hi, inner_linComb3 e]; fin_cases i <;> simp

/-- **Proposition 5.1 (second part)**: when `Module.rank ℂ H = 3`, there exist
two vertices `p, q` of `saStrongNINumRadiusGraph H` at distance strictly greater than `3` in both
`saStrongNINumRadiusGraph H` and `saStrongNumRadiusGraph H`. -/
theorem prop_5_1_rank_eq_three (hdim : Module.rank ℂ H = 3) :
    ∃ p q : ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H,
      3 < (saStrongNINumRadiusGraph H).edist p q ∧
        3 < (saStrongNumRadiusGraph H).edist p.1 q.1 := by
  have : FiniteDimensional ℂ H := Module.finite_of_rank_eq_nat (by exact_mod_cast hdim)
  have hfin : Module.finrank ℂ H = 3 := by
    have hr := Module.finrank_eq_rank ℂ H; rw [hdim] at hr; exact Nat.cast_injective hr
  let e : OrthonormalBasis (Fin 3) ℂ H := (stdOrthonormalBasis ℂ H).reindex (finCongr hfin)
  let v : Fin 3 → H
    | 0 => (2 / 3 : ℂ) • e 0 + (2 / 3 : ℂ) • e 1 + (1 / 3 : ℂ) • e 2
    | 1 => (2 / 3 : ℂ) • e 0 + (-1 / 3 : ℂ) • e 1 + (-2 / 3 : ℂ) • e 2
    | 2 => (1 / 3 : ℂ) • e 0 + (-2 / 3 : ℂ) • e 1 + (2 / 3 : ℂ) • e 2
  have hv_inner : ∀ i j : Fin 3, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0 := by
    intro i j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      dsimp only [v] <;> rw [inner_linComb3 e] <;> norm_num
  have hv_orth : Orthonormal ℂ v := by rw [orthonormal_iff_ite]; exact hv_inner
  let x : OrthonormalBasis (Fin 3) ℂ H :=
    (basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent
      (by simp [hfin])).toOrthonormalBasis (by simpa using hv_orth)
  have htrans : ∀ i j : Fin 3, ⟪e i, x j⟫_ℂ ≠ 0 := by
    intro i j
    have hxj : x j = v j := by simp [x]
    rw [hxj]
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      dsimp only [v] <;> rw [inner_basis_linComb3 e] <;> norm_num
  have h3 : 3 < (saStrongNumRadiusGraph H).edist
      (basisWitnessVertex e).1 (basisWitnessVertex x).1 := by
    rw [three_lt_edist_iff_no_path3, two_lt_edist_iff_no_path2]
    refine ⟨⟨basisWitnessVertex_ne_of_trans e x htrans,
      claim_5_1_1 e x htrans, fun r h ↦ claim_5_1_2 e x htrans r h⟩,
      fun r₁ r₂ h ↦ claim_5_1_3 e x htrans r₁ r₂ h⟩
  refine ⟨basisWitnessVertex e, basisWitnessVertex x, ?_, h3⟩
  let f : saStrongNINumRadiusGraph H →g saStrongNumRadiusGraph H :=
    { toFun := Subtype.val, map_rel' := fun h ↦ by
        rw [saStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj] at h; exact h }
  exact lt_of_lt_of_le h3 (f.edist_le (basisWitnessVertex e) (basisWitnessVertex x))

end Prop5_1

end Papers.arxiv_2610_33422
