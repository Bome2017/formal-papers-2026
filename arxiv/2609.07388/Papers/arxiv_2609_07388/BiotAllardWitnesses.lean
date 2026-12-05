module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morten Jakobsen, Jakob Seierstad Stokke,
   Kundan Kumar, Florin Adrian Radu, "Frequency Domain Biot--Allard Equations for Isotropic and
   Anisotropic Poroelastic Media: Two-field formulations and iterative splitting",
   arXiv:2609.07388, https://arxiv.org/abs/2609.07388. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07388.BiotAllardSynthesis

/-! # Genuine-Carrier Counterexamples and Joint Splitting Witnesses

Step 3 real-mobility counterexample, Theorem 1 Schur-threshold contraction failure counterexample,
and joint non-vacuity witnesses for both skew-Hermitian (`B = i I`) and general complex
(`B = (1 + i) I`) Biot--Allard Galerkin splitting on `B(0, 1) ⊆ ℝ¹` in `arXiv:2609.07388` (`v2`),
proved under standard Lean axioms.

## Source correspondence
- Step 3 counterexample (`SplittingarXivV2.tex` L946–958, L1018):
  `exists_counterexample_instCouplingTheta_real_re_ne_zero`.
- Theorem 1 Schur-threshold contraction failure (`SplittingarXivV2.tex` L808–820, L1018):
  `exists_counterexample_theorem1_contraction_fails_realMobility`.
- Joint non-vacuity witnesses on `B(0, 1) ⊆ ℝ¹` for `existsUnique_biotGalerkin_*` and
  `tendsto_biotGalerkin_splittingIterSeq_*`:
  `exists_jointWitness_biot_skewHermitian_splitting`,
  `exists_jointWitness_biot_general_splitting`.

## Formalization Notes
- Step 3 (`Expression_Theta`, L946–958, L1018): for Hermitian `B_R`, `instCouplingTheta` equals
  `2 Re(iωρ_f ⟨B_R v, ∇q⟩)`, which is purely real and attains strictly positive values on
  `H¹₀(B(0, 1))` (`exists_counterexample_instCouplingTheta_real_re_ne_zero`), invalidating
  `Re(Θ_R) = 0` and breaking Theorem 1's `√(L / (L + α₁₁))` contraction when `B_R` violates the
  Schur threshold `η_c² < 4 α₁₁^H1 α₂₂^H1`
  (`exists_counterexample_theorem1_contraction_fails_realMobility`). -/

public section
noncomputable section
namespace Papers.arxiv_2609_07388

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### Step 3 / Theorem 1 Counterexamples & Joint Non-Vacuity on `B(0, 1) ⊆ ℝ¹` -/

section CounterexamplesAndWitnesses

private abbrev c1Ω : Opens (Euclid 1) := ⟨ball (0 : Euclid 1) 1, isOpen_ball⟩
private abbrev c1V : Submodule ℂ (ComplexH10Vec 1 c1Ω) := ⊤
private abbrev c1Q : Submodule ℂ (ComplexH10 c1Ω) := ⊤

private theorem span1_complete {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x : X) : CompleteSpace (Submodule.span ℂ {x}) :=
  have _ : FiniteDimensional ℂ (Submodule.span ℂ {x}) :=
    .span_of_finite ℂ (Set.finite_singleton x)
  FiniteDimensional.completeSpace ℂ _

private def c1C (c : ℝ) : Euclid 1 → Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ _ _ ↦ c
private def c1B (b_R : ℝ) : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ ↦ ((b_R : ℂ) + Complex.I) • 1
private def c1α (a : ℝ) : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ (a : ℂ) • 1
private def c1M (β : ℝ) : Euclid 1 → ℂ := fun _ ↦ (β : ℂ)
private theorem c1hC (c : ℝ) : ∀ i j k l, MemLp (fun x ↦ c1C c x i j k l) ∞
    (volume.restrict ↑c1Ω) := fun _ _ _ _ ↦ memLp_top_const (c : ℂ)
private theorem c1hB (b_R : ℝ) : ∀ i j, MemLp (fun x ↦ c1B b_R x i j) ∞
    (volume.restrict ↑c1Ω) := fun _ _ ↦ memLp_top_const _
private theorem c1hα (a : ℝ) : ∀ i j, MemLp (fun x ↦ c1α a x i j) ∞
    (volume.restrict ↑c1Ω) := fun _ _ ↦ memLp_top_const _
private theorem c1h0 : ∀ i, MemLp (fun x ↦ (0 : Euclid 1 → Fin 1 → ℂ) x i) ∞
    (volume.restrict ↑c1Ω) := fun _ ↦ memLp_top_const 0
private theorem c1hM (β : ℝ) : MemLp (c1M β) ∞ (volume.restrict ↑c1Ω) := memLp_top_const (β : ℂ)
private theorem c1hρ (ω ρ ρ_f b_R : ℝ) : ∀ i j, MemLp (fun x ↦
    effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f (c1B b_R) x i j) ∞ (volume.restrict ↑c1Ω) :=
  fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j, show (fun x : Euclid 1 ↦ effectiveDensityTensor ω
      (fun _ ↦ ρ) ρ_f (c1B b_R) x 0 0) = fun _ ↦ (ρ : ℂ) - Complex.I * (ω : ℂ) * (ρ_f : ℂ) ^ 2
      * c1B b_R 0 0 0 from funext fun _ ↦ by simp [effectiveDensityTensor_apply, c1B]]
    exact memLp_top_const _
private theorem c1hP : IsPoincareConstant c1Ω 2 := by
  simpa only [mul_one] using isPoincareConstant_of_subset_ball (Ω := c1Ω) zero_lt_one Subset.rfl
private theorem c1ell (Ω : Opens (Euclid 1)) (c : ℝ) : IsUniformlyEllipticStiffness Ω (c1C c) c :=
  isUniformlyEllipticStiffness_iff.mpr <| Filter.Eventually.of_forall fun _ X ↦ by
    simp only [Fin.sum_univ_one, c1C, mul_assoc, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re, le_refl]
private theorem c1hαS : ∀ᵐ x ∂volume.restrict ↑c1Ω,
    (∀ i j, (c1α 1 x i j).im = 0) ∧ (c1α 1 x).IsSymm := Filter.Eventually.of_forall fun _ ↦
  ⟨fun i j ↦ by simp [c1α, Matrix.one_apply]; split_ifs <;> simp, Matrix.isSymm_one.smul _⟩
private theorem c1hMr (β : ℝ) {β_star : ℝ} (hβ : β_star ≤ β) :
    ∀ᵐ x ∂volume.restrict ↑c1Ω, β_star ≤ (c1M β x).re :=
  Filter.Eventually.of_forall fun _ ↦ by simpa [c1M] using hβ
private theorem c1α11 : 0 < poroelasticAlpha11 10 2 1 (1 / 4) 1 (-1) := by
  rw [poroelasticAlpha11_apply]; norm_num
private theorem c1C_symR : ∀ᵐ x ∂volume.restrict ↑c1Ω, ∀ i j k l, c1C 10 x i j k l =
    c1C 10 x i j l k := Filter.Eventually.of_forall fun _ _ _ _ _ ↦ rfl
private theorem c1C_symL : ∀ᵐ x ∂volume.restrict ↑c1Ω, ∀ i j k l, c1C 10 x i j k l =
    c1C 10 x j i k l := Filter.Eventually.of_forall fun _ _ _ _ _ ↦ rfl

private theorem c1im_re (Ω : Opens (Euclid 1)) (b_R : ℝ) : ∀ᵐ x ∂volume.restrict ↑Ω,
    ∀ q : Fin 1 → ℂ, (∑ i, ∑ j, mobilityImagHermitian (c1B b_R) x i j * q j * star (q i)).re =
      ∑ i, ‖q i‖ ^ 2 := Filter.Eventually.of_forall fun x q ↦ by
  have h00 : mobilityImagHermitian (c1B b_R) x 0 0 = 1 := by
    simp [mobilityImagHermitian_apply, c1B]; field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  simp only [Fin.sum_univ_one, h00, one_mul, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
private theorem c1diss (Ω : Opens (Euclid 1)) (b_R : ℝ) : ∀ᵐ x ∂volume.restrict ↑Ω,
    ∀ q : Fin 1 → ℂ, (-1 : ℝ) * (∑ i, ‖q i‖ ^ 2) ≤ -(∑ i, ∑ j, mobilityImagHermitian (c1B b_R)
      x i j * q j * star (q i)).re := (c1im_re Ω b_R).mono fun _ hx q ↦ by rw [hx q]; linarith
private theorem c1pos (Ω : Opens (Euclid 1)) (b_R : ℝ) : ∀ᵐ x ∂volume.restrict ↑Ω,
    ∀ q : Fin 1 → ℂ, (1 : ℝ) * (∑ i, ‖q i‖ ^ 2) ≤ (∑ i, ∑ j, mobilityImagHermitian (c1B b_R)
      x i j * q j * star (q i)).re := (c1im_re Ω b_R).mono fun _ hx q ↦ by rw [hx q, one_mul]
private theorem frob1 (Ω : Opens (Euclid 1)) (hΩ : (Ω : Set (Euclid 1)).Nonempty) (r : ℝ)
    (hr : 0 ≤ r) : matrixFrobEssSup Ω (fun _ ↦ (r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = r := by
  have hμ : volume.restrict (Ω : Set (Euclid 1)) ≠ 0 := fun h0 ↦
    (Ω.isOpen.measure_pos volume hΩ).ne' <| by simpa using congrArg (· Set.univ) h0
  rw [matrixFrobEssSup_def, show (fun _ : Euclid 1 ↦ Real.sqrt (∑ i : Fin 1, ∑ j : Fin 1,
    ‖((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) i j‖ ^ 2)) = fun _ ↦ r from funext fun _ ↦ by
      simp [Real.norm_of_nonneg hr, Real.sqrt_sq hr], eLpNorm_const r ENNReal.top_ne_zero hμ]
  simp [Real.eNorm_eq_ofReal_abs, hr]
private theorem reHerm1 (b_R : ℝ) :
    mobilityRealHermitian (c1B b_R) = fun _ ↦ (b_R : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext x i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [mobilityRealHermitian_apply, c1B]; ring
private theorem span1Eig {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {x₀ : W} (hx₀ : x₀ ≠ 0) (y : Submodule.span ℂ {x₀}) {c : ℂ} (hc_eq : sesqInner y
      (⟨x₀, Submodule.subset_span (Set.mem_singleton x₀)⟩ : Submodule.span ℂ {x₀}) = c) :
    y = (c / ((‖x₀‖ ^ 2 : ℝ) : ℂ)) •
      (⟨x₀, Submodule.subset_span (Set.mem_singleton x₀)⟩ : Submodule.span ℂ {x₀}) := by
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp y.2
  let u : Submodule.span ℂ {x₀} := ⟨x₀, Submodule.subset_span (Set.mem_singleton x₀)⟩
  have hi := congrArg (fun z : Submodule.span ℂ {x₀} ↦ sesqInner z u)
    (Subtype.ext hk.symm : y = k • u)
  rw [hc_eq, sesqInner_smul_left, sesqInner_self, ← Complex.ofReal_pow,
    show ‖u‖ = ‖x₀‖ from rfl] at hi
  exact (eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2
    (norm_ne_zero_iff.mpr hx₀))) hi.symm) ▸ Subtype.ext hk.symm
private theorem ceRatRe (b : ℝ) :
    (((b : ℂ) + Complex.I) ^ 2 / (((b + 1 : ℝ) : ℂ) - Complex.I * (b : ℂ))).re =
      (b ^ 3 - b ^ 2 - b - 1) / (2 * b ^ 2 + 2 * b + 1) := by
  rw [Complex.div_re, Complex.normSq_apply, pow_two]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, mul_one, one_mul, sub_zero, add_zero, zero_add, zero_sub]
  field_simp [show (b + 1) * (b + 1) + -b * -b ≠ 0 by nlinarith]; ring
private theorem ceZEq {a12 a21 a22 : ℂ} (b N v2 : ℝ) (hN : N ≠ 0) (hv2 : v2 ≠ 0)
    (hnum : a12 * a21 = ((b : ℂ) + Complex.I) ^ 2 * (N : ℂ) ^ 2)
    (ha22 : a22 = (((b + 1 : ℝ) : ℂ) - Complex.I * (b : ℂ)) * (N : ℂ)) :
    a12 * a21 / (v2 : ℂ) / a22 = (((b : ℂ) + Complex.I) ^ 2 /
      (((b + 1 : ℝ) : ℂ) - Complex.I * (b : ℂ))) * ((N / v2 : ℝ) : ℂ) := by
  rw [hnum, ha22, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hN, Complex.ofReal_ne_zero.mpr hv2]
private theorem ceParams (r₁ N M_p v₂ : ℝ) (hN : 0 < N) (hMp : 0 < M_p) (hv₂ : 0 < v₂) :
    ∃ b_R β : ℝ, 4 ≤ b_R ∧ 1 ≤ β ∧ β * M_p = b_R * N ∧
      r₁ / v₂ < ((b_R ^ 3 - b_R ^ 2 - b_R - 1) / (2 * b_R ^ 2 + 2 * b_R + 1)) * (N / v₂) ∧
      4 * (16 / 5 : ℝ) * 1 ≤ (2 * |(1 : ℝ)| * 1 * b_R) ^ 2 := by
  let b_R := max 4 (max (8 * (|r₁ / v₂| * v₂ / N) + 1) (M_p / N))
  have hb4 : 4 ≤ b_R := le_max_left _ _
  have hb_big : 8 * (|r₁ / v₂| * v₂ / N) + 1 ≤ b_R := (le_max_left _ _).trans (le_max_right _ _)
  have hβ1 : 1 ≤ b_R * (N / M_p) := by
    rw [← mul_div_assoc, one_le_div hMp]
    exact (div_le_iff₀ hN).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hpoly : b_R / 8 ≤ (b_R ^ 3 - b_R ^ 2 - b_R - 1) / (2 * b_R ^ 2 + 2 * b_R + 1) :=
    (le_div_iff₀ (by nlinarith)).mpr (by nlinarith [sq_nonneg (b_R - 4)])
  have hlt : r₁ / v₂ < (b_R / 8) * (N / v₂) := (le_abs_self _).trans_lt <| by
    simpa [show (|r₁ / v₂| * v₂ / N) * (N / v₂) = |r₁ / v₂| by field_simp [hN.ne', hv₂.ne']] using
      mul_lt_mul_of_pos_right (by linarith : |r₁ / v₂| * v₂ / N < b_R / 8) (div_pos hN hv₂)
  refine ⟨b_R, b_R * (N / M_p), hb4, hβ1, by field_simp [hMp.ne'],
    hlt.trans_le (mul_le_mul_of_nonneg_right hpoly (div_nonneg hN.le hv₂.le)), ?_⟩
  rw [abs_one]; nlinarith only [hb4]

/-- Genuine-carrier counterexample on `B(0, 1) ⊆ ℝ¹`: for real symmetric `B = B_R = I`,
`Re(instCouplingTheta B v q) > 0` for explicit nonzero `(v, q) ∈ H¹₀`, refuting `Re(Θ_R) = 0` in
Step 3 (`SplittingarXivV2.tex` lines 946–958 and 1018). -/
theorem exists_counterexample_instCouplingTheta_real_re_ne_zero :
    let Ω1 : Opens (Euclid 1) := ⟨ball (0 : Euclid 1) 1, isOpen_ball⟩
    ∃ (B : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ) (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞
        (volume.restrict ↑Ω1)) (v : ComplexH10Vec 1 Ω1) (q : ComplexH10 Ω1),
      (∀ x, (∀ i j, (B x i j).im = 0) ∧ (B x).IsSymm) ∧ complexH10VecToL2L v ≠ 0 ∧
      complexH10ToL2L q ≠ 0 ∧ 0 < (instCouplingTheta 1 1 hB v q).re ∧
      (instCouplingTheta 1 1 hB v q).re ≠ 0 := by
  intro Ω1; let B : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  have hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω1) := fun _ _ ↦ memLp_top_const _
  obtain ⟨p₀, q₀, hp0, hq0, hderiv⟩ :=
    exists_h10_testFunction_deriv_pair (nonempty_ball.mpr zero_lt_one) c1hP
  let v : ComplexH10Vec 1 Ω1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ q₀)
  let q : ComplexH10 Ω1 := Complex.I • p₀
  have hgrad : complexGradL (complexH10InclL q) =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ Complex.I • complexH10ToL2L q₀) := PiLp.ext fun j ↦ by
    rw [Fin.eq_zero j, complexGradL_apply, PiLp.toLp_apply, map_smul, map_smul, hderiv]
  have hBv : matrixVecMulL hB (complexH10VecToL2L v) =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ complexH10ToL2L q₀) := PiLp.ext fun i ↦ Lp.ext <| by
    rw [Fin.eq_zero i, matrixVecMulL_apply, Fin.sum_univ_one]
    filter_upwards [scalarMulL_apply_ae (hB 0 0) (complexH10VecToL2L v 0)] with x hx
    rw [hx, show B x 0 0 = 1 from rfl, one_mul, complexH10VecToL2L_apply]
  have hmul : Complex.I * 1 * (-Complex.I * ((‖complexH10ToL2L q₀‖ : ℂ) ^ 2)) =
      ((‖complexH10ToL2L q₀‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -((‖complexH10ToL2L q₀‖ : ℂ) ^ 2) * Complex.I_mul_I
  have hpos : 0 < (instCouplingTheta 1 1 hB v q).re := by
    rw [instCouplingTheta_eq_two_re_of_isHermitian 1 1 hB
      (Filter.Eventually.of_forall fun _ ↦ Matrix.isHermitian_one) v q, hBv, hgrad,
      sesqInner_piLp, Fin.sum_univ_one, PiLp.toLp_apply, PiLp.toLp_apply, sesqInner_smul_right,
      sesqInner_self, Complex.ofReal_re, Complex.ofReal_one, mul_one, Complex.star_def,
      Complex.conj_I, hmul, Complex.ofReal_re]
    exact mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hq0))
  exact ⟨B, hB, v, q, fun _ ↦ ⟨fun i j ↦ by simp [B, Fin.eq_zero i, Fin.eq_zero j],
    Matrix.isSymm_one⟩, fun h ↦ hq0 <| by simpa [v] using congrArg (fun u ↦ u 0) h,
    fun h ↦ hp0 <| by
      rw [show complexH10ToL2L q = Complex.I • complexH10ToL2L p₀ from map_smul _ _ _] at h
      simpa [smul_smul] using congrArg (fun u : ComplexL2 Ω1 ↦ (-Complex.I) • u) h,
    hpos, hpos.ne'⟩

private theorem s1dStep {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    {A₁₁ : V →L[ℂ] V} {A₁₂ : Q →L[ℂ] V} {A₂₁ : V →L[ℂ] Q} {A₂₂ : Q →L[ℂ] Q}
    {α₁₁ α₂₂ v₂ p₂ b_R N : ℝ} (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂) (u₁ : V) (u₂ : Q) (hu₁ : u₁ ≠ 0) (hv₂ : 0 < v₂)
    (hN : 0 < N) (hbR4 : 4 ≤ b_R) (a₁₁ a₁₂ a₂₁ a₂₂ : ℂ) (h11 : A₁₁ u₁ = (a₁₁ / (v₂ : ℂ)) • u₁)
    (h12 : A₁₂ u₂ = (a₁₂ / (v₂ : ℂ)) • u₁) (h21 : A₂₁ u₁ = (a₂₁ / (p₂ : ℂ)) • u₂)
    (h22 : A₂₂ u₂ = (a₂₂ / (p₂ : ℂ)) • u₂) (hr1_pos : 0 < a₁₁.re / v₂)
    (hlt : a₁₁.re / v₂ < ((b_R ^ 3 - b_R ^ 2 - b_R - 1) / (2 * b_R ^ 2 + 2 * b_R + 1)) * (N / v₂))
    (ha12_21 : a₁₂ * a₂₁ = ((b_R : ℂ) + Complex.I) ^ 2 * (N : ℂ) ^ 2)
    (ha22_eq : a₂₂ = (((b_R + 1 : ℝ) : ℂ) - Complex.I * (b_R : ℂ)) * (N : ℂ)) :
    ∃ (L : ℝ) (e₁₀ e₁₁ : V) (e₂₀ e₂₁ : Q), splittingLMin A₁₂ A₂₁ α₁₁ α₂₂ < L ∧
      IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L 0 0 e₁₀ e₂₀ e₁₁ e₂₁ ∧ A₂₂ e₂₀ + A₂₁ e₁₀ = 0 ∧
      e₁₀ ≠ 0 ∧ splittingContractionFactor L α₁₁ * ‖e₁₀‖ < ‖e₁₁‖ ∧
      L * ‖e₁₀‖ ^ 2 < (L + α₁₁) * ‖e₁₁‖ ^ 2 := by
  have ha22_ne : a₂₂ ≠ 0 := ha22_eq ▸ mul_ne_zero (fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith only [hbR4, hre])
    (Complex.ofReal_ne_zero.mpr hN.ne')
  set z_c := a₁₂ * a₂₁ / (v₂ : ℂ) / a₂₂
  have hx'_gt : a₁₁.re / v₂ < z_c.re := by
    rw [show z_c.re = ((b_R ^ 3 - b_R ^ 2 - b_R - 1) / (2 * b_R ^ 2 + 2 * b_R + 1)) * (N / v₂) by
      dsimp [z_c]; rw [ceZEq b_R N v₂ hN.ne' hv₂.ne' ha12_21 ha22_eq]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        ceRatRe b_R]]; exact hlt
  let Lmin := splittingLMin A₁₂ A₂₁ α₁₁ α₂₂
  let K : ℝ := (a₁₁.re / v₂) ^ 2 + (a₁₁.im / v₂) ^ 2 - (z_c.re ^ 2 + z_c.im ^ 2)
  let L : ℝ := max (Lmin + 1) (max K 0 / (z_c.re - a₁₁.re / v₂) + 1)
  have hL_gt : Lmin < L := lt_of_lt_of_le (lt_add_one Lmin) (le_max_left _ _)
  have hL0 : 0 ≤ L := (splittingLMin_nonneg _ _ hA₁₁.pos.le).trans hL_gt.le
  have hK : K < 2 * (z_c.re - a₁₁.re / v₂) * L := by
    have hsub := sub_pos.mpr hx'_gt
    have hm := mul_le_mul_of_nonneg_left
      (show max K 0 / (z_c.re - a₁₁.re / v₂) + 1 ≤ L from le_max_right _ _) hsub.le
    rw [mul_add, mul_div_cancel₀ _ hsub.ne', mul_one] at hm
    linarith only [hm, hsub, le_max_left K 0, le_max_right K 0]
  let e₁₀ := u₁; let e₂₀ := -(a₂₁ / a₂₂) • u₂
  let step := splittingStep A₁₂ A₂₁ hA₁₁ hA₂₂ hL0 0 0 (e₁₀, e₂₀)
  have hcurr : A₂₂ e₂₀ + A₂₁ e₁₀ = 0 := by
    dsimp [e₁₀, e₂₀]; rw [map_smul, h22, h21, smul_smul, ← add_smul, show -(a₂₁ / a₂₂) *
      (a₂₂ / (p₂ : ℂ)) + a₂₁ / (p₂ : ℂ) = 0 by field_simp [ha22_ne]; ring, zero_smul]
  set z₁ := (L : ℂ) + z_c; set z₂ := (L : ℂ) + a₁₁ / (v₂ : ℂ)
  have ha11_re : (a₁₁ / (v₂ : ℂ)).re = a₁₁.re / v₂ := Complex.div_ofReal_re _ _
  have ha11_im : (a₁₁ / (v₂ : ℂ)).im = a₁₁.im / v₂ := Complex.div_ofReal_im _ _
  have hz2_ne : z₂ ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [z₂, ha11_re] at hre; linarith
  have he11_eq : step.1 = (z₁ / z₂) • u₁ := by
    have hsr := (isSplittingStep_iff.mp
      (isSplittingStep_splittingStep A₁₂ A₂₁ hA₁₁ hA₂₂ hL0 0 0 (e₁₀, e₂₀))).1
    have hL_lhs : (A₁₁ + (L : ℂ) • ContinuousLinearMap.id ℂ V) step.1 =
        (L : ℂ) • e₁₀ - A₁₂ e₂₀ := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]; rw [smul_sub] at hsr
      exact sub_eq_zero.mp ((by abel : A₁₁ step.1 + (L : ℂ) • step.1 - ((L : ℂ) • e₁₀ - A₁₂ e₂₀)
        = A₁₁ step.1 + A₁₂ e₂₀ + ((L : ℂ) • step.1 - (L : ℂ) • e₁₀)).trans hsr)
    have hL_rhs : (A₁₁ + (L : ℂ) • ContinuousLinearMap.id ℂ V) ((z₁ / z₂) • u₁) = z₁ • u₁ := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, h11, smul_smul,
        ← add_smul]; congr 1; rw [show a₁₁ / (v₂ : ℂ) + (L : ℂ) = z₂ by dsimp [z₂]; ring,
        div_mul_cancel₀ _ hz2_ne]
    have hrhs : (L : ℂ) • e₁₀ - A₁₂ e₂₀ = z₁ • u₁ := by
      dsimp [e₁₀, e₂₀, z₁, z_c]; rw [map_smul, h12, smul_smul, sub_eq_add_neg, ← neg_smul,
        ← Complex.coe_smul L u₁, ← add_smul]; congr 1; field_simp [ha22_ne]
    exact (isCoerciveOperator_add_smul_id hA₁₁ hL0).injective
      (hL_lhs.trans (hrhs.trans hL_rhs.symm))
  have he11_gt : ‖e₁₀‖ < ‖step.1‖ := by
    have hsq1 : ‖z₁‖ ^ 2 = (L + z_c.re) ^ 2 + z_c.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]; simp [z₁]
    have hsq2 : ‖z₂‖ ^ 2 = (L + a₁₁.re / v₂) ^ 2 + (a₁₁.im / v₂) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]; simp [z₂, ha11_re, ha11_im]
    rw [he11_eq, norm_smul, norm_div]; simpa [e₁₀] using mul_lt_mul_of_pos_right ((one_lt_div
      (norm_pos_iff.mpr hz2_ne)).mpr (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg z₁) (by
        rw [hsq1, hsq2]; linarith))) (norm_pos_iff.mpr hu₁)
  have hsc := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
    (splittingContractionFactor_lt_one hL0 hA₁₁.pos).le) he11_gt
  have hesq : ‖e₁₀‖ ^ 2 < ‖step.1‖ ^ 2 := pow_lt_pow_left₀ he11_gt (norm_nonneg _) two_ne_zero
  exact ⟨L, e₁₀, step.1, e₂₀, step.2, hL_gt, isSplittingStep_splittingStep A₁₂ A₂₁ hA₁₁ hA₂₂ hL0
    0 0 (e₁₀, e₂₀), hcurr, hu₁, hsc, by nlinarith [hA₁₁.pos, norm_pos_iff.mpr hu₁]⟩

private theorem c1A11Re (b_R : ℝ) (v₀ : ComplexH10Vec 1 c1Ω) :
    (poroelasticA11Sesq 1 1 1 (c1hC 24) (c1hB b_R) v₀ v₀).re =
      (poroelasticA11Sesq 1 1 1 (c1hC 24) (c1hB 0) v₀ v₀).re := by
  have hM : matrixVecMulL (memLp_mobilityImagHermitian (c1hB b_R)) (complexH10VecToL2L v₀) =
      matrixVecMulL (memLp_mobilityImagHermitian (c1hB 0)) (complexH10VecToL2L v₀) :=
    PiLp.ext fun i ↦ Lp.ext <| by
      filter_upwards [matrixVecMulL_apply_ae (memLp_mobilityImagHermitian (c1hB b_R)) _,
        matrixVecMulL_apply_ae (memLp_mobilityImagHermitian (c1hB 0)) _] with x h1 h2
      rw [h1 i, h2 i, Fin.eq_zero i]; simp [mobilityImagHermitian_apply, c1B]
  rw [poroelasticA11Sesq_apply, poroelasticA11Sesq_apply, Complex.add_re, Complex.add_re,
    re_sesqInner_mobilityA11_eq, re_sesqInner_mobilityA11_eq, hM]

private theorem c1Offdiag (p₀ q₀ : ComplexH10 c1Ω)
    (hderiv : complexPartialDerivL (0 : Fin 1) (complexH10InclL p₀) = complexH10ToL2L q₀)
    (b_R β : ℝ) (hβ : β * ‖complexH10ToL2L p₀‖ ^ 2 = b_R * ‖complexH10ToL2L q₀‖ ^ 2) :
    let v₀ : ComplexH10Vec 1 c1Ω := WithLp.toLp 2 (fun _ : Fin 1 ↦ q₀)
    let N : ℝ := ‖complexH10ToL2L q₀‖ ^ 2
    weakFormA12Sesq 1 1 (c1hα 0) c1h0 (c1hB b_R) p₀ v₀ =
        (-Complex.I * ((b_R : ℂ) + Complex.I)) * (N : ℂ) ∧
      weakFormA21Sesq 1 1 (c1hα 0) (c1hB b_R) v₀ p₀ =
        (Complex.I * ((b_R : ℂ) + Complex.I)) * (N : ℂ) ∧
      poroelasticA22Sesq 1 (c1hM β) (c1hB b_R) p₀ p₀ =
        (((b_R + 1 : ℝ) : ℂ) - Complex.I * (b_R : ℂ)) * (N : ℂ) := by
  intro v₀ N; let e₀ : ComplexL2Vec 1 c1Ω := WithLp.toLp 2 (fun _ : Fin 1 ↦ complexH10ToL2L q₀)
  have hgrad : complexGradL (complexH10InclL p₀) = e₀ :=
    PiLp.ext fun j ↦ by rw [Fin.eq_zero j, complexGradL_apply, hderiv]
  have hv0 : complexH10VecToL2L v₀ = e₀ :=
    PiLp.ext fun i ↦ by rw [Fin.eq_zero i, complexH10VecToL2L_apply]
  have hBq : matrixVecMulL (c1hB b_R) e₀ = ((b_R : ℂ) + Complex.I) • e₀ := PiLp.ext fun i ↦
    Lp.ext <| by
      rw [Fin.eq_zero i, matrixVecMulL_apply, Fin.sum_univ_one]
      filter_upwards [scalarMulL_apply_ae (c1hB b_R 0 0) (complexH10ToL2L q₀),
        Lp.coeFn_smul ((b_R : ℂ) + Complex.I) (complexH10ToL2L q₀)] with x hx hs
      rw [hx, show c1B b_R x 0 0 = (b_R : ℂ) + Complex.I by simp [c1B],
        PiLp.toLp_apply, PiLp.smul_apply, hs]; rfl
  have hBe0 : sesqInner (matrixVecMulL (c1hB b_R) e₀) e₀ = ((b_R : ℂ) + Complex.I) * (N : ℂ) := by
    rw [hBq, sesqInner_smul_left, sesqInner_piLp, Fin.sum_univ_one, PiLp.toLp_apply,
      sesqInner_self, Complex.ofReal_pow]
  have h12α : couplingA12Alpha (c1hα 0) c1h0 (complexH10InclL p₀) = 0 :=
    PiLp.ext fun i ↦ Lp.ext <| by
      filter_upwards [vecScalarMulL_apply_ae c1h0 _ i, matVecMulCouplingL_apply_ae (c1hα 0) _ i,
        Lp.coeFn_add (vecScalarMulL c1h0 (complexH1ToL2L (complexH10InclL p₀)) i)
          (matVecMulCouplingL (c1hα 0) (complexGradL (complexH10InclL p₀)) i),
        Lp.coeFn_zero ℂ 2 (volume.restrict (c1Ω : Set (Euclid 1)))] with x hv hm ha hz
      rw [couplingA12Alpha_apply, PiLp.add_apply, PiLp.zero_apply, ha, Pi.add_apply, hv, hm, hz]
      simp [c1α]
  have h21α : couplingA21Alpha (c1hα 0) (complexH10VecInclL v₀) = 0 := Lp.ext <| by
    filter_upwards [matDoubleContractL_apply_ae (c1hα 0) (complexSymmStrainL
      (complexH10VecInclL v₀)), Lp.coeFn_zero ℂ 2 (volume.restrict (c1Ω : Set (Euclid 1)))]
      with x hm hz; rw [couplingA21Alpha_apply, hm, hz]; simp [c1α]
  have hMp : scalarMulL (c1hM β) (complexH10ToL2L p₀) = (β : ℂ) • complexH10ToL2L p₀ :=
    Lp.ext <| by
      filter_upwards [scalarMulL_apply_ae (c1hM β) (complexH10ToL2L p₀),
        Lp.coeFn_smul (β : ℂ) (complexH10ToL2L p₀)] with x hx hs
      rw [hx, show c1M β x = (β : ℂ) from rfl, hs]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [weakFormA12Sesq_eq_alpha_sub_B, matVecMulCouplingL_eq_matrixVecMulL, h12α,
      sesqInner_zero_left, zero_sub, hgrad, hv0, hBe0, Complex.ofReal_one]; ring
  · rw [weakFormA21Sesq_apply, h21α, sesqInner_zero_left, zero_add, sesqInner_smul_left, hv0,
      hgrad, hBe0, Complex.ofReal_one]; ring
  · rw [poroelasticA22Sesq_apply, hMp, sesqInner_smul_left, sesqInner_self, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, hβ, hgrad, hBe0, Complex.ofReal_one, mul_one, Complex.inv_I]
    dsimp [N]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Genuine-carrier counterexample on `B(0, 1) ⊆ ℝ¹`: when real symmetric mobility `B_R` violates
`η_c² < 4 α₁₁ α₂₂`, Theorem 1's contraction factor `√(L / (L + α₁₁))` and Step 5 inequality fail
on a genuine conforming 1D `H¹₀` Biot--Allard Galerkin system. -/
theorem exists_counterexample_theorem1_contraction_fails_realMobility :
    let Ω1 : Opens (Euclid 1) := ⟨ball (0 : Euclid 1) 1, isOpen_ball⟩
    ∃ (V_h : Submodule ℂ (ComplexH10Vec 1 Ω1)) (Q_h : Submodule ℂ (ComplexH10 Ω1))
      (_ : CompleteSpace V_h) (_ : CompleteSpace Q_h)
      (c_min C_Ω ρ ω ρ_f b_min β_star γ_star L : ℝ) (C : Euclid 1 → Fin 1 → Fin 1 → Fin 1 →
        Fin 1 → ℂ) (B α : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ) (divα : Euclid 1 → Fin 1 → ℂ)
      (invM : Euclid 1 → ℂ) (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω1))
      (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω1)) (hα : ∀ i j, MemLp (fun x ↦
        α x i j) ∞ (volume.restrict ↑Ω1)) (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞
        (volume.restrict ↑Ω1)) (hM : MemLp invM ∞ (volume.restrict ↑Ω1))
      (e₁₀ e₁₁ : V_h) (e₂₀ e₂₁ : Q_h),
      0 < c_min ∧ 0 < ω ∧ 0 < ρ ∧ 0 ≤ ρ_f ∧ 0 < β_star ∧ 0 < γ_star ∧
      IsPoincareConstant Ω1 C_Ω ∧ IsUniformlyEllipticStiffness Ω1 C c_min ∧ (∀ x, (B x).IsSymm) ∧
      (∀ᵐ x ∂volume.restrict ↑Ω1, β_star ≤ (invM x).re ∧ (∀ q : Fin 1 → ℂ, b_min * (∑ i,
        ‖q i‖ ^ 2) ≤ -(∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re) ∧
        ∀ q : Fin 1 → ℂ, γ_star * (∑ i, ‖q i‖ ^ 2) ≤ (∑ i, ∑ j, mobilityImagHermitian B x i j *
          q j * star (q i)).re) ∧
      let α₁₁ := poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min; let α₂₂ := min β_star (γ_star / ω)
      let η_c := 2 * |ω| * ρ_f * matrixFrobEssSup Ω1 (mobilityRealHermitian B)
      0 < α₁₁ ∧ 0 < α₂₂ ∧ IsCoerciveOperator (biotRieszA11 V_h ρ ω ρ_f hC hB) α₁₁ ∧
      IsCoerciveOperator (biotRieszA22 Q_h ω hM hB) α₂₂ ∧
      splittingLMin (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB) (biotRieszA21 V_h Q_h ω ρ_f hα hB)
        α₁₁ α₂₂ < L ∧ 4 * α₁₁ * α₂₂ ≤ η_c ^ 2 ∧
      IsSplittingStep (biotRieszA11 V_h ρ ω ρ_f hC hB) (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB)
        (biotRieszA21 V_h Q_h ω ρ_f hα hB) (biotRieszA22 Q_h ω hM hB) L 0 0 e₁₀ e₂₀ e₁₁ e₂₁ ∧
      biotRieszA22 Q_h ω hM hB e₂₀ + biotRieszA21 V_h Q_h ω ρ_f hα hB e₁₀ = 0 ∧ e₁₀ ≠ 0 ∧
      splittingContractionFactor L α₁₁ * ‖e₁₀‖ < ‖e₁₁‖ ∧
      L * ‖e₁₀‖ ^ 2 < (L + α₁₁) * ‖e₁₁‖ ^ 2 := by
  obtain ⟨p₀, q₀, hp0, hq0, hderiv⟩ :=
    exists_h10_testFunction_deriv_pair (nonempty_ball.mpr zero_lt_one) c1hP
  let v₀ : ComplexH10Vec 1 c1Ω := WithLp.toLp 2 (fun _ : Fin 1 ↦ q₀)
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hq0 <| by
    simpa [v₀] using congrArg (fun z : ComplexH10Vec 1 c1Ω ↦ complexH10ToL2L (z 0)) h
  have hp₀_ne : p₀ ≠ 0 := fun h ↦ hp0 <| by simp [h]
  let V_h := Submodule.span ℂ {v₀}; let Q_h := Submodule.span ℂ {p₀}
  have hCV := span1_complete v₀; have hCQ := span1_complete p₀
  let u₁ : V_h := ⟨v₀, Submodule.subset_span (Set.mem_singleton v₀)⟩
  let u₂ : Q_h := ⟨p₀, Submodule.subset_span (Set.mem_singleton p₀)⟩
  have hN_pos : 0 < ‖complexH10ToL2L q₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq0)
  have hn1_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)
  obtain ⟨b_R, β, hbR4, hβ_ge1, hβ_eq, hlt_rat, hη_real⟩ := ceParams
    (poroelasticA11Sesq 1 1 1 (c1hC 24) (c1hB 0) v₀ v₀).re (‖complexH10ToL2L q₀‖ ^ 2)
    (‖complexH10ToL2L p₀‖ ^ 2) (‖v₀‖ ^ 2) hN_pos (sq_pos_of_pos (norm_pos_iff.mpr hp0)) hn1_pos
  have hell := c1ell c1Ω 24; have hdiss := c1diss c1Ω b_R; have hB_pos := c1pos c1Ω b_R
  have hα11_l2 : poroelasticAlpha11 24 2 1 1 1 (-1) = 4 := by
    rw [poroelasticAlpha11_apply]; norm_num
  have hα11_val : poroelasticAlpha11H1 24 2 1 1 1 (-1) = 16 / 5 := by
    rw [poroelasticAlpha11H1_def, hα11_l2]; norm_num
  have hA₁₁ := isCoerciveOperator_biotRieszA11 V_h 1 1 1 24 2 (-1) (c1hC 24) (c1hB b_R) c1hP
    (by norm_num) zero_le_one (by rw [hα11_l2]; norm_num) hell hdiss
  have hM_re := c1hMr β hβ_ge1
  have hA₂₂ := isCoerciveOperator_biotRieszA22 Q_h 1 1 1 one_pos one_pos one_pos (c1hM β) hM_re
    (c1hB b_R) hB_pos
  obtain ⟨ha12_eq, ha21_eq, ha22_eq⟩ := c1Offdiag p₀ q₀ hderiv b_R β hβ_eq
  have ha12_21 : weakFormA12Sesq 1 1 (c1hα 0) c1h0 (c1hB b_R) p₀ v₀ *
      weakFormA21Sesq 1 1 (c1hα 0) (c1hB b_R) v₀ p₀ =
      ((b_R : ℂ) + Complex.I) ^ 2 * ((‖complexH10ToL2L q₀‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    rw [ha12_eq, ha21_eq]; linear_combination -((b_R : ℂ) + Complex.I) ^ 2 *
      ((‖complexH10ToL2L q₀‖ ^ 2 : ℝ) : ℂ) ^ 2 * Complex.I_mul_I
  have hle := re_poroelasticA11Sesq_ge_h1 1 1 1 (c1hC 24) (c1hB b_R) c1hP (by norm_num)
    zero_le_one (by rw [hα11_l2]; norm_num) hell hdiss v₀
  have hr1_pos : 0 < (poroelasticA11Sesq 1 1 1 (c1hC 24) (c1hB b_R) v₀ v₀).re / ‖v₀‖ ^ 2 :=
    div_pos (lt_of_lt_of_le (mul_pos (by rw [hα11_val]; norm_num) hn1_pos) hle) hn1_pos
  obtain ⟨L, e₁₀, e₁₁, e₂₀, e₂₁, hL_gt, hstep, hcurr, he10_ne, hsc, hs5⟩ :=
    s1dStep hA₁₁ hA₂₂ u₁ u₂ (fun h ↦ hv₀_ne (congrArg Subtype.val h)) hn1_pos hN_pos hbR4
      (poroelasticA11Sesq 1 1 1 (c1hC 24) (c1hB b_R) v₀ v₀)
      (weakFormA12Sesq 1 1 (c1hα 0) c1h0 (c1hB b_R) p₀ v₀)
      (weakFormA21Sesq 1 1 (c1hα 0) (c1hB b_R) v₀ p₀)
      (poroelasticA22Sesq 1 (c1hM β) (c1hB b_R) p₀ p₀)
      (span1Eig hv₀_ne _ (by rw [sesqInner_biotRieszA11]))
      (span1Eig hv₀_ne _ (by rw [sesqInner_biotRieszA12]))
      (span1Eig hp₀_ne _ (by rw [sesqInner_biotRieszA21]))
      (span1Eig hp₀_ne _ (by rw [sesqInner_biotRieszA22]))
      hr1_pos (by rwa [c1A11Re b_R v₀]) ha12_21 ha22_eq
  have hη_fail : 4 * poroelasticAlpha11H1 24 2 1 1 1 (-1) * min (1 : ℝ) (1 / 1) ≤
      (2 * |(1 : ℝ)| * 1 * matrixFrobEssSup c1Ω (mobilityRealHermitian (c1B b_R))) ^ 2 := by
    rw [hα11_val, show min (1 : ℝ) (1 / 1) = 1 by norm_num, reHerm1 b_R,
      frob1 c1Ω (nonempty_ball.mpr zero_lt_one) b_R (by linarith)]; exact hη_real
  refine ⟨V_h, Q_h, hCV, hCQ, 24, 2, 1, 1, 1, -1, 1, 1, L, c1C 24, c1B b_R, c1α 0, 0, c1M β,
    c1hC 24, c1hB b_R, c1hα 0, c1h0, c1hM β, e₁₀, e₁₁, e₂₀, e₂₁, by norm_num, one_pos, one_pos,
    zero_le_one, one_pos, one_pos, c1hP, hell, fun _ ↦ Matrix.isSymm_one.smul _,
    hM_re.and (hdiss.and hB_pos), ?_, by norm_num, hA₁₁, hA₂₂, hL_gt, hη_fail, hstep, hcurr,
    he10_ne, hsc, hs5⟩
  rw [hα11_val]; norm_num

private theorem c1Core (b_R : ℝ) : ∃ (F_form : ComplexH10Vec 1 c1Ω →L⋆[ℂ] ℂ)
      (S_form : ComplexH10 c1Ω →L⋆[ℂ] ℂ) (v_star : ComplexH10Vec 1 c1Ω) (p_star : ComplexH10 c1Ω),
      v_star ≠ 0 ∧ p_star ≠ 0 ∧ IsWeakVPRSolution (1 / 4) 1 (c1hρ (1 / 4) 1 1 b_R) (c1hC 10)
        (c1hα 1) c1h0 (c1hB b_R) (c1hM 1) F_form S_form v_star p_star ∧
      IsCoerciveOperator (biotRieszA11 c1V 1 (1 / 4) 1 (c1hC 10) (c1hB b_R))
        (poroelasticAlpha11H1 10 2 1 (1 / 4) 1 (-1)) ∧
      IsCoerciveOperator (biotRieszA22 c1Q (1 / 4) (c1hM 1) (c1hB b_R)) (min 1 (1 / (1 / 4))) ∧
      IsGalerkinVPRSolution (1 / 4) 1 (c1hρ (1 / 4) 1 1 b_R) (c1hC 10) (c1hα 1) c1h0 (c1hB b_R)
        (c1hM 1) c1V c1Q F_form S_form v_star p_star := by
  obtain ⟨p₀, q₀, hp0, hq0, _⟩ :=
    exists_h10_testFunction_deriv_pair (nonempty_ball.mpr zero_lt_one) c1hP
  let v_star : ComplexH10Vec 1 c1Ω := WithLp.toLp 2 (fun _ : Fin 1 ↦ q₀)
  let F_form := weakFormA11CLM (1 / 4) (c1hρ (1 / 4) 1 1 b_R) (c1hC 10) v_star +
    weakFormA12CLM (1 / 4) 1 (c1hα 1) c1h0 (c1hB b_R) p₀
  let S_form := weakFormA21CLM (1 / 4) 1 (c1hα 1) (c1hB b_R) v_star +
    poroelasticA22CLM (1 / 4) (c1hM 1) (c1hB b_R) p₀
  have hweak : IsWeakVPRSolution (1 / 4) 1 (c1hρ (1 / 4) 1 1 b_R) (c1hC 10) (c1hα 1) c1h0
      (c1hB b_R) (c1hM 1) F_form S_form v_star p₀ :=
    (isWeakVPRSolution_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨fun _ ↦ by simp [F_form],
      fun _ ↦ by simp [S_form]⟩
  have hv_ne : v_star ≠ 0 := fun h ↦ hq0 <| by
    simpa [v_star] using congrArg (fun z : ComplexH10Vec 1 c1Ω ↦ complexH10ToL2L (z 0)) h
  exact ⟨F_form, S_form, v_star, p₀, hv_ne, fun h ↦ hp0 (by simp [h]), hweak,
    isCoerciveOperator_biotRieszA11 c1V 1 (1 / 4) 1 10 2 (-1) (c1hC 10) (c1hB b_R) c1hP
      (by norm_num) (by norm_num) c1α11 (c1ell c1Ω 10) (c1diss c1Ω b_R),
    isCoerciveOperator_biotRieszA22 c1Q (1 / 4) 1 1 (by norm_num) one_pos one_pos (c1hM 1)
      (c1hMr 1 le_rfl) (c1hB b_R) (c1pos c1Ω b_R),
    (isGalerkinVPRSolution_top_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr hweak⟩

/-- Joint non-vacuity witness on `B(0, 1) ⊆ ℝ¹` for the skew-Hermitian `B = i I` Biot--Allard
splitting theorem (`existsUnique_biotGalerkin_of_skewHermitian` &
`tendsto_biotGalerkin_splittingIterSeq_of_skewHermitian`) with `(v_star, p_star) ≠ (0, 0)`. -/
theorem exists_jointWitness_biot_skewHermitian_splitting :
    let Ω1 : Opens (Euclid 1) := ⟨ball (0 : Euclid 1) 1, isOpen_ball⟩
    ∃ (V_h : Submodule ℂ (ComplexH10Vec 1 Ω1)) (Q_h : Submodule ℂ (ComplexH10 Ω1))
      (_ : CompleteSpace V_h) (_ : CompleteSpace Q_h)
      (C : Euclid 1 → Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℂ) (hC : ∀ i j k l, MemLp (fun x ↦
        C x i j k l) ∞ (volume.restrict ↑Ω1)) (B α : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω1)) (hα : ∀ i j, MemLp (fun x ↦
        α x i j) ∞ (volume.restrict ↑Ω1)) (divα : Euclid 1 → Fin 1 → ℂ) (hdivα : ∀ i, MemLp
        (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω1)) (invM : Euclid 1 → ℂ) (hM : MemLp invM ∞
        (volume.restrict ↑Ω1)) (ω ρ_f ρ c_min C_Ω b_min β_star γ_star L : ℝ) (hρ_eff : ∀ i j,
        MemLp (fun x ↦ effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞ (volume.restrict ↑Ω1))
      (F_form : ComplexH10Vec 1 Ω1 →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω1 →L⋆[ℂ] ℂ)
      (v_star : ComplexH10Vec 1 Ω1) (p_star : ComplexH10 Ω1),
      v_star ≠ 0 ∧ p_star ≠ 0 ∧ 0 < ω ∧ 0 ≤ ρ_f ∧ 0 < c_min ∧ 0 < β_star ∧ 0 < γ_star ∧
      IsPoincareConstant Ω1 C_Ω ∧ IsUniformlyEllipticStiffness Ω1 C c_min ∧
      0 < poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min ∧
      (∀ᵐ x ∂volume.restrict ↑Ω1, (B x).conjTranspose = -(B x) ∧ β_star ≤ (invM x).re) ∧
      (∀ᵐ x ∂volume.restrict ↑Ω1, ∀ q : Fin 1 → ℂ, b_min * (∑ i, ‖q i‖ ^ 2) ≤
        -(∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re ∧
        γ_star * (∑ i, ‖q i‖ ^ 2) ≤ (∑ i, ∑ j, mobilityImagHermitian B x i j * q j *
          star (q i)).re) ∧
      IsWeakVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM F_form S_form v_star p_star ∧
      ∃ (hA₁₁ : IsCoerciveOperator (biotRieszA11 V_h ρ ω ρ_f hC hB)
          (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min))
        (hA₂₂ : IsCoerciveOperator (biotRieszA22 Q_h ω hM hB) (min β_star (γ_star / ω)))
        (hL0 : 0 ≤ L), splittingLMin (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB)
          (biotRieszA21 V_h Q_h ω ρ_f hα hB) (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min)
          (min β_star (γ_star / ω)) < L ∧ splittingContractionFactor L
          (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min) < 1 ∧ ∃! vp_star : V_h × Q_h,
          IsGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM V_h Q_h F_form S_form
            vp_star.1.1 vp_star.2.1 ∧ vp_star.1.1 = v_star ∧ vp_star.2.1 = p_star ∧
          let seq := splittingIterSeq (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB)
            (biotRieszA21 V_h Q_h ω ρ_f hα hB) hA₁₁ hA₂₂ hL0
            (rhsConjDualRep V_h F_form) (rhsConjDualRep Q_h S_form) 0
          let ρ_c := splittingContractionFactor L (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min)
          (∀ k : ℕ, 1 ≤ k → ‖(seq (k + 1)).1 - vp_star.1‖ ≤ ρ_c * ‖(seq k).1 - vp_star.1‖) ∧
            Tendsto (fun k ↦ (seq k).1) atTop (𝓝 vp_star.1) ∧
            Tendsto (fun k ↦ (seq k).2) atTop (𝓝 vp_star.2) := by
  obtain ⟨F_form, S_form, v_star, p_star, hv_ne, hp_ne, hweak, hA₁₁, hA₂₂, hgal_vp⟩ := c1Core 0
  have hB_skew : ∀ᵐ x ∂volume.restrict ↑c1Ω, (c1B 0 x).conjTranspose = -(c1B 0 x) :=
    Filter.Eventually.of_forall fun _ ↦ by ext i j; simp [c1B, Fin.eq_zero i, Fin.eq_zero j]
  obtain ⟨L, hL⟩ := exists_gt (splittingLMin (biotRieszA12 c1V c1Q (1 / 4) 1 (c1hα 1) c1h0
    (c1hB 0)) (biotRieszA21 c1V c1Q (1 / 4) 1 (c1hα 1) (c1hB 0))
    (poroelasticAlpha11H1 10 2 1 (1 / 4) 1 (-1)) (min 1 (1 / (1 / 4))))
  have hL0 : 0 ≤ L := (splittingLMin_nonneg _ _ hA₁₁.pos.le).trans hL.le
  obtain ⟨_, _, huniq⟩ := existsUnique_biotGalerkin_of_skewHermitian c1V c1Q (1 / 4) 1 1 10 2 (-1)
    1 1 (c1hρ (1 / 4) 1 1 0) (c1hC 10) c1C_symR c1C_symL (c1hα 1) c1h0 (hasWeakRowDivOn_const
    c1Ω ((1 : ℂ) • 1)) c1hαS (c1hB 0) hB_skew (c1hM 1) (c1hMr 1 le_rfl) c1hP (by norm_num)
    (by norm_num) one_pos one_pos c1α11 (c1ell c1Ω 10) (c1diss c1Ω 0) (c1pos c1Ω 0) F_form S_form
  let vp₀ : c1V × c1Q := (⟨v_star, trivial⟩, ⟨p_star, trivial⟩)
  obtain ⟨hstep, ht1, ht2⟩ := tendsto_biotGalerkin_splittingIterSeq_of_skewHermitian c1V c1Q
    (1 / 4) 1 1 10 2 (-1) 1 1 (c1hρ (1 / 4) 1 1 0) (c1hC 10) c1C_symR c1C_symL (c1hα 1) c1h0
    (hasWeakRowDivOn_const c1Ω ((1 : ℂ) • 1)) c1hαS (c1hB 0) hB_skew (c1hM 1) (c1hMr 1 le_rfl)
    c1hP (by norm_num) (by norm_num) one_pos one_pos c1α11 (c1ell c1Ω 10) (c1diss c1Ω 0)
    (c1pos c1Ω 0) F_form S_form hL (vp_star := vp₀) hgal_vp 0
  refine ⟨c1V, c1Q, inferInstance, inferInstance, c1C 10, c1hC 10, c1B 0, c1α 1, c1hB 0, c1hα 1,
    0, c1h0, c1M 1, c1hM 1, 1 / 4, 1, 1, 10, 2, -1, 1, 1, L, c1hρ (1 / 4) 1 1 0, F_form, S_form,
    v_star, p_star, hv_ne, hp_ne, by norm_num, zero_le_one, by norm_num, one_pos, one_pos, c1hP,
    c1ell c1Ω 10, c1α11, hB_skew.and (c1hMr 1 le_rfl),
    (c1diss c1Ω 0).and (c1pos c1Ω 0) |>.mono (fun _ hx q ↦ ⟨hx.1 q, hx.2 q⟩), hweak, hA₁₁, hA₂₂,
    hL0, hL, splittingContractionFactor_lt_one hL0 hA₁₁.pos, vp₀,
    ⟨hgal_vp, rfl, rfl, hstep, ht1, ht2⟩,
    fun y ⟨hy_gal, _⟩ ↦ (huniq y hy_gal).trans (huniq vp₀ hgal_vp).symm⟩

/-- Joint non-vacuity witness on `B(0, 1) ⊆ ℝ¹` for the general complex mobility `B = (1 + i) I`
(`B_R = I ≠ 0`) Biot--Allard splitting theorem (`existsUnique_biotGalerkin_general` &
`tendsto_biotGalerkin_splittingIterSeq_general`) with `η_c² < 4 α₁₁^H1 α₂₂^H1` and
`(v_star, p_star) ≠ (0, 0)`. -/
theorem exists_jointWitness_biot_general_splitting :
    let Ω1 : Opens (Euclid 1) := ⟨ball (0 : Euclid 1) 1, isOpen_ball⟩
    ∃ (V_h : Submodule ℂ (ComplexH10Vec 1 Ω1)) (Q_h : Submodule ℂ (ComplexH10 Ω1))
      (_ : CompleteSpace V_h) (_ : CompleteSpace Q_h)
      (ω ρ_f ρ c_min C_Ω b_min β_star γ_star η_c L : ℝ)
      (C : Euclid 1 → Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℂ) (hC : ∀ i j k l, MemLp (fun x ↦
        C x i j k l) ∞ (volume.restrict ↑Ω1)) (B α : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω1)) (hα : ∀ i j, MemLp (fun x ↦
        α x i j) ∞ (volume.restrict ↑Ω1)) (divα : Euclid 1 → Fin 1 → ℂ) (hdivα : ∀ i, MemLp
        (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω1)) (invM : Euclid 1 → ℂ) (hM : MemLp invM ∞
        (volume.restrict ↑Ω1)) (hρ_eff : ∀ i j, MemLp (fun x ↦
        effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞ (volume.restrict ↑Ω1))
      (F_form : ComplexH10Vec 1 Ω1 →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω1 →L⋆[ℂ] ℂ)
      (v_star : ComplexH10Vec 1 Ω1) (p_star : ComplexH10 Ω1),
      v_star ≠ 0 ∧ p_star ≠ 0 ∧ 0 < ω ∧ 0 ≤ ρ_f ∧ 0 < c_min ∧ 0 < β_star ∧ 0 < γ_star ∧
      IsPoincareConstant Ω1 C_Ω ∧ IsUniformlyEllipticStiffness Ω1 C c_min ∧
      0 < poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min ∧
      (∀ᵐ x ∂volume.restrict ↑Ω1, β_star ≤ (invM x).re) ∧
      (∀ᵐ x ∂volume.restrict ↑Ω1, ∀ q : Fin 1 → ℂ, b_min * (∑ i, ‖q i‖ ^ 2) ≤
        -(∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re) ∧
      (∀ᵐ x ∂volume.restrict ↑Ω1, ∀ q : Fin 1 → ℂ, γ_star * (∑ i, ‖q i‖ ^ 2) ≤
        (∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re) ∧
      mobilityRealHermitian B ≠ 0 ∧
      2 * |ω| * ρ_f * matrixFrobEssSup Ω1 (mobilityRealHermitian B) ≤ η_c ∧
      η_c ^ 2 < 4 * poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min * min β_star (γ_star / ω) ∧
      IsWeakVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM F_form S_form v_star p_star ∧
      ∃ (hA₁₁ : IsCoerciveOperator (biotRieszA11 V_h ρ ω ρ_f hC hB)
          (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min))
        (hA₂₂ : IsCoerciveOperator (biotRieszA22 Q_h ω hM hB) (min β_star (γ_star / ω)))
        (hL0 : 0 ≤ L), splittingLMin (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB)
          (biotRieszA21 V_h Q_h ω ρ_f hα hB) (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min -
            η_c ^ 2 / (4 * min β_star (γ_star / ω))) (min β_star (γ_star / ω)) < L ∧
        splittingContractionFactor L (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min -
          η_c ^ 2 / (4 * min β_star (γ_star / ω))) < 1 ∧ ∃! vp_star : V_h × Q_h,
          IsGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM V_h Q_h F_form S_form
            vp_star.1.1 vp_star.2.1 ∧ vp_star.1.1 = v_star ∧ vp_star.2.1 = p_star ∧
          let α₁₁_eff := poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min -
            η_c ^ 2 / (4 * min β_star (γ_star / ω))
          let seq := splittingIterSeq (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB)
            (biotRieszA21 V_h Q_h ω ρ_f hα hB) hA₁₁ hA₂₂ hL0
            (rhsConjDualRep V_h F_form) (rhsConjDualRep Q_h S_form) 0
          let ρ_c := splittingContractionFactor L α₁₁_eff
          (∀ k : ℕ, 1 ≤ k → ‖(seq (k + 1)).1 - vp_star.1‖ ≤ ρ_c * ‖(seq k).1 - vp_star.1‖) ∧
            Tendsto (fun k ↦ (seq k).1) atTop (𝓝 vp_star.1) ∧
            Tendsto (fun k ↦ (seq k).2) atTop (𝓝 vp_star.2) := by
  obtain ⟨F_form, S_form, v_star, p_star, hv_ne, hp_ne, hweak, hA₁₁, hA₂₂, hgal_vp⟩ := c1Core 1
  have hBR_eq := reHerm1 1
  have hBR_ne : mobilityRealHermitian (c1B 1) ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun (congrFun h 0) 0) 0; rw [hBR_eq] at h0; simp at h0
  have hη_ge : 2 * |(1 / 4 : ℝ)| * 1 * matrixFrobEssSup c1Ω (mobilityRealHermitian (c1B 1)) ≤
      1 / 2 := by rw [hBR_eq, frob1 c1Ω (nonempty_ball.mpr zero_lt_one) 1 zero_le_one]; norm_num
  have hη : (1 / 2 : ℝ) ^ 2 < 4 * poroelasticAlpha11H1 10 2 1 (1 / 4) 1 (-1) *
      min 1 (1 / (1 / 4)) := by rw [poroelasticAlpha11H1_def, poroelasticAlpha11_apply]; norm_num
  obtain ⟨L, hL⟩ := exists_gt (splittingLMin (biotRieszA12 c1V c1Q (1 / 4) 1 (c1hα 1) c1h0
    (c1hB 1)) (biotRieszA21 c1V c1Q (1 / 4) 1 (c1hα 1) (c1hB 1)) (poroelasticAlpha11H1 10 2 1
    (1 / 4) 1 (-1) - (1 / 2 : ℝ) ^ 2 / (4 * min 1 (1 / (1 / 4)))) (min 1 (1 / (1 / 4))))
  have hα_eff_pos := effectiveAlpha11_pos hA₂₂.pos hη
  have hL0 : 0 ≤ L := (splittingLMin_nonneg _ _ hα_eff_pos.le).trans hL.le
  obtain ⟨_, _, huniq⟩ := existsUnique_biotGalerkin_general c1V c1Q (1 / 4) 1 1 10 2 (-1) 1 1
    (1 / 2) (c1hρ (1 / 4) 1 1 1) (c1hC 10) c1C_symR c1C_symL (c1hα 1) c1h0 (hasWeakRowDivOn_const
    c1Ω ((1 : ℂ) • 1)) c1hαS (c1hB 1) (c1hM 1) (c1hMr 1 le_rfl) c1hP (by norm_num) (by norm_num)
    zero_le_one one_pos one_pos c1α11 (c1ell c1Ω 10) (c1diss c1Ω 1) (c1pos c1Ω 1) hη_ge hη F_form
    S_form
  let vp₀ : c1V × c1Q := (⟨v_star, trivial⟩, ⟨p_star, trivial⟩)
  obtain ⟨hstep, ht1, ht2⟩ := tendsto_biotGalerkin_splittingIterSeq_general c1V c1Q (1 / 4) 1 1 10
    2 (-1) 1 1 (1 / 2) (c1hρ (1 / 4) 1 1 1) (c1hC 10) c1C_symR c1C_symL (c1hα 1) c1h0
    (hasWeakRowDivOn_const c1Ω ((1 : ℂ) • 1)) c1hαS (c1hB 1) (c1hM 1) (c1hMr 1 le_rfl) c1hP
    (by norm_num) (by norm_num) zero_le_one one_pos one_pos c1α11 (c1ell c1Ω 10) (c1diss c1Ω 1)
    (c1pos c1Ω 1) hη_ge hη F_form S_form hL (vp_star := vp₀) hgal_vp 0
  refine ⟨c1V, c1Q, inferInstance, inferInstance, 1 / 4, 1, 1, 10, 2, -1, 1, 1, 1 / 2, L,
    c1C 10, c1hC 10, c1B 1, c1α 1, c1hB 1, c1hα 1, 0, c1h0, c1M 1, c1hM 1, c1hρ (1 / 4) 1 1 1,
    F_form, S_form, v_star, p_star, hv_ne, hp_ne, by norm_num, zero_le_one, by norm_num, one_pos,
    one_pos, c1hP, c1ell c1Ω 10, c1α11, c1hMr 1 le_rfl, c1diss c1Ω 1, c1pos c1Ω 1, hBR_ne,
    hη_ge, hη, hweak, hA₁₁, hA₂₂, hL0, hL, splittingContractionFactor_lt_one hL0 hα_eff_pos, vp₀,
    ⟨hgal_vp, rfl, rfl, hstep, ht1, ht2⟩,
    fun y ⟨hy_gal, _⟩ ↦ (huniq y hy_gal).trans (huniq vp₀ hgal_vp).symm⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2609_07388
end
