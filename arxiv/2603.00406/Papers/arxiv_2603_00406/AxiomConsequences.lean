module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bagherian, "Axiomatic Foundation of
   Quantum-Inspired Distance Metrics", arXiv:2603.00406 (v1), https://arxiv.org/abs/2603.00406.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00406.Axioms

/-!
# Immediate Consequences and Informational-Completeness Separation

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Subsection 3.3):

1. **Overlap dependence and monotonicity**: `overlap_dependence`, `overlap_dependence_ofNeZero`,
   `isSymmDist_of_isUnitaryInvariantDist`, and `overlap_monotone`.
2. **Metric classification and canonical examples**: `classification_quantum_inspired_metrics`,
   `ofOverlapProfile`, `ofOverlapProfile_isQuantumInspiredMetric`, `zeroProjDist_counterexample`,
   `buresDistPure_profile_and_not_geodesicAdditive`, and `canonical_examples_admissible`.
3. **Euclidean failure, entanglement awareness, and measurement pseudometrics**:
   `hilbertSpaceDist_not_ray_well_defined`, `entanglementDist_isEntanglementAware`,
   `measurementDistL2_pseudometric_and_contextual`, and
   `exists_ne_measurementDistL2_eq_zero_computationalBasis`.
4. **Informational completeness on density matrices vs. pure states**: equivalence in dimension
   `≤ 2` (`isInfoCompletePOVM_iff_isPureInfoCompletePOVM_of_le_one`) and strict separation in
   dimension `≥ 3` (`exists_not_isInfoCompletePOVM_and_isPureInfoCompletePOVM`,
   `not_literal_nonInfoComplete_implies_degenerate`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), Subsection 3.3
(lines 848–1113).

## Formalization notes

1. **Metric Classification (`main.tex`, `arXiv:2603.00406v1`, lines 935–962 and 986–1004)**: The
   forward implication requires Non-Degeneracy (`zeroProjDist_counterexample`) and `1 ≤ n`; the
   converse profile conditions yield an `IsQuantumInspiredMetric` without implying
   `IsTwoLevelGeodesicAdditive` (`buresDistPure_profile_and_not_geodesicAdditive`).
2. **Informational Completeness vs. Pure-State Informational Completeness (`main.tex`,
   `arXiv:2603.00406v1`, lines 787–809 and 1085–1113)**: Both Axiom III.8
   (`line 800`) and the proof of Theorem III.15 (*Measurement Pseudometrics*, `line 1111`)
   assert that any
   non-informationally-complete POVM fails non-degeneracy on pure rays (`∃ p ≠ q, d_M p q = 0`),
   whereas Remark III.6 (`lines 803–809`) defines informational completeness via injectivity on all
   density matrices (`IsInfoCompletePOVM`). These coincide for dimension `≤ 2`
   (`isInfoCompletePOVM_iff_isPureInfoCompletePOVM_of_le_one`), whereas for dimension `≥ 3` an
   explicit 8-outcome qutrit POVM fails `IsInfoCompletePOVM` (`diag(1/3,1/3,1/3)` vs.
   `diag(1/2,1/4,1/4)`) while satisfying `IsPureInfoCompletePOVM` and
   `IsNonDegenerateDist (measurementDistL2 E)`
   (`exists_not_isInfoCompletePOVM_and_isPureInfoCompletePOVM`,
   `not_literal_nonInfoComplete_implies_degenerate`).
-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2603_00406

/-! ### 3. Immediate Consequences -/

section ImmediateConsequences

/-- Hermitian overlap modulus on nonzero vectors via radial projection `ofNeZero`. -/
theorem innerNorm_ofNeZero {n : ℕ} {ψ φ : EuclideanSpace ℂ (Fin (n + 1))}
    (hψ : ψ ≠ 0) (hφ : φ ≠ 0) :
    TauCeti.ComplexProjectiveSpace.innerNorm
        (TauCeti.ComplexProjectiveSpace.ofNeZero ψ hψ)
        (TauCeti.ComplexProjectiveSpace.ofNeZero φ hφ) =
      ‖⟪ψ, φ⟫_ℂ‖ / (‖ψ‖ * ‖φ‖) := by
  rw [TauCeti.ComplexProjectiveSpace.ofNeZero_def, TauCeti.ComplexProjectiveSpace.ofNeZero_def,
    TauCeti.ComplexProjectiveSpace.innerNorm_mk]
  simp only [NormedSpace.normalize, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    inner_smul_right, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  ring

private lemma unitary_of_orthonormalBasis_map {k : ℕ}
    (b₁ b₂ : OrthonormalBasis (Fin (k + 2)) ℂ (EuclideanSpace ℂ (Fin (k + 2)))) :
    ∃ U : Matrix.unitaryGroup (Fin (k + 2)) ℂ,
      ∀ i, Matrix.UnitaryGroup.toLinearIsometryEquiv U (b₁ i) = b₂ i := by
  obtain ⟨U, hU⟩ :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (b₁.repr.trans b₂.repr.symm)
  exact ⟨U, fun i ↦ by
    rw [hU]; simp [OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single]⟩

private lemma exists_unitary_singleton_basis {k : ℕ} (v : EuclideanSpace ℂ (Fin (k + 2)))
    (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (k + 2)) ℂ (EuclideanSpace ℂ (Fin (k + 2))), b 0 = v := by
  let s : Set (Fin (k + 2)) := {0}
  let f : Fin (k + 2) → EuclideanSpace ℂ (Fin (k + 2)) := fun i ↦ if i = 0 then v else 0
  have hf : Orthonormal ℂ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha0 : a = 0 := by simpa [s] using ha
    have hb0 : b = 0 := by simpa [s] using hb
    subst ha0 hb0; simp [f, inner_self_eq_norm_sq_to_K, hv]
  obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, by simpa [f] using hb 0 (by simp [s])⟩

private lemma exists_unitary_pair_basis {k : ℕ} (v u : EuclideanSpace ℂ (Fin (k + 2)))
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hvu : ⟪v, u⟫_ℂ = 0) :
    ∃ b : OrthonormalBasis (Fin (k + 2)) ℂ (EuclideanSpace ℂ (Fin (k + 2))),
      b 0 = v ∧ b 1 = u := by
  let s : Set (Fin (k + 2)) := {0, 1}
  let f : Fin (k + 2) → EuclideanSpace ℂ (Fin (k + 2)) :=
    fun i ↦ if i = 0 then v else if i = 1 then u else 0
  have h01 : (0 : Fin (k + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hf : Orthonormal ℂ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    rcases (by simpa [s] using ha : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by simpa [s] using hb : b = 0 ∨ b = 1) with rfl | rfl
    · simp [f, inner_self_eq_norm_sq_to_K, hv]
    · have hne : (⟨0, ha⟩ : s) ≠ ⟨1, hb⟩ := fun h ↦ h01 (congrArg Subtype.val h)
      simp [f, h01.symm, hne, hvu]
    · have hne : (⟨1, ha⟩ : s) ≠ ⟨0, hb⟩ := fun h ↦ h01.symm (congrArg Subtype.val h)
      have huv : ⟪u, v⟫_ℂ = 0 := by rw [← inner_conj_symm, hvu, map_zero]
      simp [f, h01.symm, hne, huv]
    · simp [f, h01.symm, inner_self_eq_norm_sq_to_K, hu]
  obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, by simpa [f] using hb 0 (by simp [s]), by simpa [f, h01.symm] using hb 1 (by simp [s])⟩

private lemma exists_unitary_pair_eq {k : ℕ}
    {v₁ w₁ v₂ w₂ : EuclideanSpace ℂ (Fin (k + 2))}
    (hv₁ : ‖v₁‖ = 1) (hw₁ : ‖w₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (hinner : ⟪v₁, w₁⟫_ℂ = ⟪v₂, w₂⟫_ℂ) :
    ∃ U : Matrix.unitaryGroup (Fin (k + 2)) ℂ,
      Matrix.UnitaryGroup.toLinearIsometryEquiv U v₁ = v₂ ∧
        Matrix.UnitaryGroup.toLinearIsometryEquiv U w₁ = w₂ := by
  let z : ℂ := ⟪v₁, w₁⟫_ℂ
  have hz_le : ‖z‖ ≤ 1 := (norm_inner_le_norm v₁ w₁).trans_eq (by rw [hv₁, hw₁, one_mul])
  rcases hz_le.eq_or_lt with hz1 | hzlt
  · have hcol (v w : EuclideanSpace ℂ (Fin (k + 2))) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
        (hvw : ⟪v, w⟫_ℂ = z) : w = z • v := by
      have hre : RCLike.re ⟪z • v, w⟫_ℂ = 1 := by
        rw [inner_smul_left, hvw, RCLike.conj_mul, hz1]; norm_num
      have hsq : ‖z • v - w‖ ^ 2 = 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), hre, norm_smul, hz1, hv, hw]; ring
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
    obtain ⟨b₁, hb₁0⟩ := exists_unitary_singleton_basis v₁ hv₁
    obtain ⟨b₂, hb₂0⟩ := exists_unitary_singleton_basis v₂ hv₂
    obtain ⟨U, hU⟩ := unitary_of_orthonormalBasis_map b₁ b₂
    have hUv₁ : Matrix.UnitaryGroup.toLinearIsometryEquiv U v₁ = v₂ := by
      simpa [hb₁0, hb₂0] using hU 0
    exact ⟨U, hUv₁, by rw [hcol v₁ w₁ hv₁ hw₁ rfl, hcol v₂ w₂ hv₂ hw₂ hinner.symm, map_smul, hUv₁]⟩
  · let r : ℝ := ‖z‖
    have hr_pos : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg z]
    let c : ℝ := Real.sqrt (1 - r ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hr_pos
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have horth_step (v w : EuclideanSpace ℂ (Fin (k + 2))) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
        (hvw : ⟪v, w⟫_ℂ = z) :
        let u := ((c : ℂ)⁻¹) • (w - z • v)
        ‖u‖ = 1 ∧ ⟪v, u⟫_ℂ = 0 ∧ w = z • v + (c : ℂ) • u := by
      intro u
      have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
      have hre : RCLike.re ⟪z • v, w⟫_ℂ = r ^ 2 := by
        rw [inner_smul_left, hvw, RCLike.conj_mul]; norm_cast
      have hsq : ‖w - z • v‖ ^ 2 = c ^ 2 := by
        rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hre, norm_smul, hv, hw, Real.sq_sqrt hr_pos.le]
        dsimp [r]; ring
      refine ⟨?_, ?_, ?_⟩
      · simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
          (sq_eq_sq₀ (norm_nonneg _) hc_pos.le).mp hsq, inv_mul_cancel₀ hc_pos.ne']
      · simp only [u, inner_smul_right, inner_sub_right, hvw, hvv, mul_one, sub_self, mul_zero]
      · simp only [u, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, add_sub_cancel]
    obtain ⟨hu₁_norm, hvu₁, hw₁_eq⟩ := horth_step v₁ w₁ hv₁ hw₁ rfl
    obtain ⟨hu₂_norm, hvu₂, hw₂_eq⟩ := horth_step v₂ w₂ hv₂ hw₂ hinner.symm
    obtain ⟨b₁, hb₁0, hb₁1⟩ := exists_unitary_pair_basis v₁ _ hv₁ hu₁_norm hvu₁
    obtain ⟨b₂, hb₂0, hb₂1⟩ := exists_unitary_pair_basis v₂ _ hv₂ hu₂_norm hvu₂
    obtain ⟨U, hU⟩ := unitary_of_orthonormalBasis_map b₁ b₂
    have hUv₁ : Matrix.UnitaryGroup.toLinearIsometryEquiv U v₁ = v₂ := by
      simpa [hb₁0, hb₂0] using hU 0
    have hUu₁ : Matrix.UnitaryGroup.toLinearIsometryEquiv U (((c : ℂ)⁻¹) • (w₁ - z • v₁)) =
        ((c : ℂ)⁻¹) • (w₂ - z • v₂) := by simpa [hb₁1, hb₂1] using hU 1
    exact ⟨U, hUv₁, by rw [hw₁_eq, hw₂_eq, map_add, map_smul, map_smul, hUv₁, hUu₁]⟩

private lemma phase_align_inner {ι : Type*} [Fintype ι] (v w : EuclideanSpace ℂ ι) :
    ∃ c : sphere (0 : ℂ) 1, ⟪v, (c : ℂ) • w⟫_ℂ = (‖⟪v, w⟫_ℂ‖ : ℂ) := by
  by_cases h : ⟪v, w⟫_ℂ = 0
  · exact ⟨1, by simp [h]⟩
  · have hnorm : ‖⟪v, w⟫_ℂ‖ ≠ 0 := norm_ne_zero_iff.mpr h
    let c₀ : ℂ := (‖⟪v, w⟫_ℂ‖ : ℂ) / ⟪v, w⟫_ℂ
    have hc₀ : ‖c₀‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hnorm]
    refine ⟨⟨c₀, mem_sphere_zero_iff_norm.mpr hc₀⟩, ?_⟩
    rw [inner_smul_right]; exact div_mul_cancel₀ _ h

/-- Overlap dependence: any unitarily invariant function `d` on `ℂPⁿ` factors through the
Hermitian overlap modulus `innerNorm`. -/
theorem overlap_dependence {n : ℕ}
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    (hd : IsUnitaryInvariantDist d) :
    ∃ f : ℝ → ℝ, (IsNonnegDist d → ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f r) ∧
      ∀ p q : TauCeti.ComplexProjectiveSpace n,
        d p q = f (TauCeti.ComplexProjectiveSpace.innerNorm p q) := by
  cases n with
  | zero =>
    let p₀ := TauCeti.ComplexProjectiveSpace.basePoint 0
    refine ⟨fun _ ↦ d p₀ p₀, fun hd0 _ _ ↦ (isNonnegDist_def d).mp hd0 p₀ p₀, fun p q ↦ ?_⟩
    rw [Subsingleton.elim p p₀, Subsingleton.elim q p₀]
  | succ k =>
    let e₀ : EuclideanSpace ℂ (Fin (k + 2)) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin (k + 2)) := EuclideanSpace.single 1 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have horth : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
    let wVec (r : ℝ) : EuclideanSpace ℂ (Fin (k + 2)) :=
      (r : ℂ) • e₀ + (Real.sqrt (1 - r ^ 2) : ℂ) • e₁
    have hwVec_ne (r : ℝ) : wVec r ≠ 0 := by
      intro h0
      have h00 : (r : ℂ) = 0 := by
        simpa [wVec, e₀, e₁] using congrArg (fun v : EuclideanSpace ℂ (Fin (k + 2)) ↦ v 0) h0
      have h01 : (Real.sqrt (1 - r ^ 2) : ℂ) = 0 := by
        simpa [wVec, e₀, e₁] using congrArg (fun v : EuclideanSpace ℂ (Fin (k + 2)) ↦ v 1) h0
      rw [Complex.ofReal_eq_zero.mp h00] at h01; norm_num at h01
    let p₀ := TauCeti.ComplexProjectiveSpace.basePoint (k + 1)
    let f : ℝ → ℝ := fun r ↦ d p₀ (TauCeti.ComplexProjectiveSpace.ofNeZero (wVec r) (hwVec_ne r))
    refine ⟨f, fun hd0 _ _ ↦ (isNonnegDist_def d).mp hd0 _ _, fun p q ↦ ?_⟩
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
    induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
    rw [TauCeti.ComplexProjectiveSpace.innerNorm_mk]
    let r : ℝ := ‖⟪(v : EuclideanSpace ℂ (Fin (k + 2))), w⟫_ℂ‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr1 : r ≤ 1 := (norm_inner_le_norm _ _).trans_eq
      (by rw [norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere w, one_mul])
    have hwVec_norm : ‖wVec r‖ = 1 := by
      apply norm_superposition_eq_one he₀ he₁ horth
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by nlinarith)]; ring
    have he₀_wVec : ⟪e₀, wVec r⟫_ℂ = (r : ℂ) := by
      have he₀0 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num
      simp only [wVec, inner_add_right, inner_smul_right, he₀0, horth, mul_one, mul_zero, add_zero]
    obtain ⟨c, hc⟩ := phase_align_inner (v : EuclideanSpace ℂ (Fin (k + 2))) w
    let w' : sphere (0 : EuclideanSpace ℂ (Fin (k + 2))) 1 := c • w
    have hw'_inner : ⟪e₀, wVec r⟫_ℂ =
        ⟪(v : EuclideanSpace ℂ (Fin (k + 2))), (w' : EuclideanSpace ℂ (Fin (k + 2)))⟫_ℂ := by
      rw [he₀_wVec]; simpa [w', TauCeti.Sphere.coe_sphere_smul] using hc.symm
    obtain ⟨U, hUv, hUw⟩ := exists_unitary_pair_eq he₀ hwVec_norm
      (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere w') hw'_inner
    let wSphere : sphere (0 : EuclideanSpace ℂ (Fin (k + 2))) 1 :=
      ⟨wVec r, mem_sphere_zero_iff_norm.mpr hwVec_norm⟩
    have hUp : U • p₀ = TauCeti.ComplexProjectiveSpace.mk (k + 1) v := by
      dsimp [p₀]
      rw [TauCeti.ComplexProjectiveSpace.basePoint_def (k + 1),
        TauCeti.ComplexProjectiveSpace.smul_mk]
      refine congrArg (TauCeti.ComplexProjectiveSpace.mk (k + 1)) (Subtype.ext ?_)
      rw [LinearIsometryEquiv.coe_smul_unitSphere]; exact hUv
    have hUq : U • TauCeti.ComplexProjectiveSpace.ofNeZero (wVec r) (hwVec_ne r) =
        TauCeti.ComplexProjectiveSpace.mk (k + 1) w := by
      rw [TauCeti.ComplexProjectiveSpace.ofNeZero_coe_sphere wSphere,
        TauCeti.ComplexProjectiveSpace.smul_mk,
        show TauCeti.ComplexProjectiveSpace.mk (k + 1) w =
          TauCeti.ComplexProjectiveSpace.mk (k + 1) w' by
          dsimp [w']; rw [TauCeti.ComplexProjectiveSpace.mk_smul]]
      refine congrArg (TauCeti.ComplexProjectiveSpace.mk (k + 1)) (Subtype.ext ?_)
      rw [LinearIsometryEquiv.coe_smul_unitSphere]; exact hUw
    calc d (TauCeti.ComplexProjectiveSpace.mk (k + 1) v)
          (TauCeti.ComplexProjectiveSpace.mk (k + 1) w)
        = d (U • p₀) (U • TauCeti.ComplexProjectiveSpace.ofNeZero (wVec r) (hwVec_ne r)) := by
          rw [hUp, hUq]
      _ = d p₀ (TauCeti.ComplexProjectiveSpace.ofNeZero (wVec r) (hwVec_ne r)) :=
          (isUnitaryInvariantDist_def d).mp hd U _ _
      _ = f r := rfl

/-- Nonzero-vector form of overlap dependence (`d([ψ], [φ]) = f(|⟨ψ|φ⟩| / (‖ψ‖ ‖φ‖))`). -/
theorem overlap_dependence_ofNeZero {n : ℕ}
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    (hd : IsUnitaryInvariantDist d) :
    ∃ f : ℝ → ℝ, (IsNonnegDist d → ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f r) ∧
      ∀ {ψ φ : EuclideanSpace ℂ (Fin (n + 1))} (hψ : ψ ≠ 0) (hφ : φ ≠ 0),
        d (TauCeti.ComplexProjectiveSpace.ofNeZero ψ hψ)
          (TauCeti.ComplexProjectiveSpace.ofNeZero φ hφ) =
          f (‖⟪ψ, φ⟫_ℂ‖ / (‖ψ‖ * ‖φ‖)) := by
  obtain ⟨f, hf0, hf⟩ := overlap_dependence hd
  exact ⟨f, hf0, fun hψ hφ ↦ by rw [hf, innerNorm_ofNeZero hψ hφ]⟩

/-- Unitary invariance on `ℂPⁿ` implies symmetry. -/
theorem isSymmDist_of_isUnitaryInvariantDist {n : ℕ}
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    (hd : IsUnitaryInvariantDist d) : IsSymmDist d := by
  obtain ⟨f, _, hf⟩ := overlap_dependence hd
  exact (isSymmDist_def d).mpr fun p q ↦ by
    rw [hf p q, hf q p, TauCeti.ComplexProjectiveSpace.innerNorm_comm]

private lemma exists_standard_geodesic {n : ℕ} (hn : 1 ≤ n) :
    ∃ γ : ℝ → TauCeti.ComplexProjectiveSpace n,
      (∀ {θ₁ θ₂ : ℝ}, θ₁ ≤ θ₂ → θ₂ - θ₁ ≤ Real.pi / 2 →
        TauCeti.ComplexProjectiveSpace.innerNorm (γ θ₁) (γ θ₂) = Real.cos (θ₂ - θ₁)) ∧
      (∀ {θ₁ θ₂ : ℝ}, θ₁ ≤ θ₂ → θ₂ - θ₁ ≤ Real.pi / 2 →
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ θ₁) (γ θ₂) = θ₂ - θ₁) ∧
      (∀ {θ₁ θ₂ θ₃ : ℝ}, 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ θ₃ → θ₃ ≤ Real.pi / 2 →
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ θ₁) (γ θ₃) =
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ θ₁) (γ θ₂) +
            TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ θ₂) (γ θ₃)) := by
  let v₁ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let v₂ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single ⟨1, Nat.succ_lt_succ hn⟩ 1
  have hv₁ : ‖v₁‖ = 1 := by simp [v₁]
  have hv₂ : ‖v₂‖ = 1 := by simp [v₂]
  have horth : ⟪v₁, v₂⟫_ℂ = 0 := by simp [v₁, v₂, EuclideanSpace.inner_single_right]
  exact ⟨twoLevelGeodesicRay hv₁ hv₂ horth,
    fun h12 hpi ↦ innerNorm_twoLevelGeodesicRay hv₁ hv₂ horth h12 hpi,
    fun h12 hpi ↦ fubiniStudyDist_twoLevelGeodesicRay hv₁ hv₂ horth h12 hpi,
    fun h0 h12 h23 h3 ↦ fubiniStudyDist_twoLevelGeodesicRay_additive hv₁ hv₂ horth h0 h12 h23 h3⟩

/-- Overlap monotonicity: for `1 ≤ n`, if `d` is nonnegative, two-level geodesic additive, and
depends on overlap via `f`, then `f` is monotonically decreasing on `[0, 1]`. -/
theorem overlap_monotone {n : ℕ} (hn : 1 ≤ n)
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    (hd0 : IsNonnegDist d) (hgeo : IsTwoLevelGeodesicAdditive d)
    {f : ℝ → ℝ} (hf : ∀ p q, d p q = f (TauCeti.ComplexProjectiveSpace.innerNorm p q)) :
    AntitoneOn f (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨γ, hγ_in, _, hγ_add⟩ := exists_standard_geodesic hn
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  let θ₂ := Real.arccos r₂
  let θ₃ := Real.arccos r₁
  have hθ₂0 : 0 ≤ θ₂ := Real.arccos_nonneg r₂
  have hθ₂₃ : θ₂ ≤ θ₃ := Real.arccos_le_arccos hr₁₂
  have hθ₃pi : θ₃ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr₁.1
  have hadd := (isTwoLevelGeodesicAdditive_def d).mp hgeo (γ 0) (γ θ₂) (γ θ₃)
    (hγ_add le_rfl hθ₂0 hθ₂₃ hθ₃pi)
  rw [hf (γ 0) (γ θ₃), hf (γ 0) (γ θ₂),
    hγ_in (hθ₂0.trans hθ₂₃) (by linarith), sub_zero, Real.cos_arccos (by linarith [hr₁.1]) hr₁.2,
    hγ_in hθ₂0 (by linarith), sub_zero, Real.cos_arccos (by linarith [hr₂.1]) hr₂.2] at hadd
  linarith [(isNonnegDist_def d).mp hd0 (γ θ₂) (γ θ₃)]

/-- Classification of geodesic-additive quantum-inspired metrics (forward direction): for `1 ≤ n`,
a unitarily invariant, non-degenerate, two-level geodesic-additive distance satisfying the triangle
inequality has the form `d(p, q) = f(|⟨ψ|φ⟩|)` where `f(1) = 0`, `f(x) > 0` for `x ∈ [0, 1)`, `f`
is strictly decreasing on `[0, 1]`, and `θ ↦ f(cos θ)` is subadditive on `[0, π/2]`. -/
theorem classification_quantum_inspired_metrics {n : ℕ} (hn : 1 ≤ n)
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    (hunit : IsUnitaryInvariantDist d) (hnondeg : IsNonDegenerateDist d)
    (hgeo : IsTwoLevelGeodesicAdditive d) (htri : IsTriangleDist d) :
    ∃ f : ℝ → ℝ,
      (∀ p q, d p q = f (TauCeti.ComplexProjectiveSpace.innerNorm p q)) ∧
      f 1 = 0 ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, 0 < f x) ∧
      StrictAntiOn f (Set.Icc (0 : ℝ) 1) ∧
      (∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ ≤ Real.pi / 2 →
        f (Real.cos (θ₁ + θ₂)) ≤ f (Real.cos θ₁) + f (Real.cos θ₂)) := by
  obtain ⟨f, _, hf⟩ := overlap_dependence hunit
  obtain ⟨γ, hγ_in, hγ_fs, hγ_add⟩ := exists_standard_geodesic hn
  have hsymm : IsSymmDist d := isSymmDist_of_isUnitaryInvariantDist hunit
  have hd0 : IsNonnegDist d := (isNonnegDist_def d).mpr fun p q ↦ by
    have hpp : d p p = 0 := ((isNonDegenerateDist_def d).mp hnondeg p p).mpr rfl
    have htri' := (isTriangleDist_def d).mp htri p q p
    have hqp : d q p = d p q := (isSymmDist_def d).mp hsymm q p
    linarith
  have hf1 : f 1 = 0 := by
    have hpp : d (γ 0) (γ 0) = 0 := ((isNonDegenerateDist_def d).mp hnondeg _ _).mpr rfl
    rwa [hf (γ 0) (γ 0), TauCeti.ComplexProjectiveSpace.innerNorm_self] at hpp
  have hfpos : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 < f x := by
    intro x hx
    let θ := Real.arccos x
    have h0θ : TauCeti.ComplexProjectiveSpace.innerNorm (γ 0) (γ θ) = x := by
      rw [hγ_in (Real.arccos_nonneg x) (by linarith [Real.arccos_le_pi_div_two.mpr hx.1]),
        sub_zero]
      exact Real.cos_arccos (by linarith [hx.1]) hx.2.le
    have hne : γ 0 ≠ γ θ := fun heq ↦ by
      have h1 : TauCeti.ComplexProjectiveSpace.innerNorm (γ 0) (γ θ) = 1 := by
        rw [heq, TauCeti.ComplexProjectiveSpace.innerNorm_self]
      linarith [hx.2]
    have hdpos : 0 < d (γ 0) (γ θ) := lt_of_le_of_ne ((isNonnegDist_def d).mp hd0 _ _)
      (fun h0 ↦ hne (((isNonDegenerateDist_def d).mp hnondeg _ _).mp h0.symm))
    rwa [hf (γ 0) (γ θ), h0θ] at hdpos
  have hfstrict : StrictAntiOn f (Set.Icc (0 : ℝ) 1) := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    let θ₂ := Real.arccos r₂; let θ₃ := Real.arccos r₁
    have hθ₂0 : 0 ≤ θ₂ := Real.arccos_nonneg r₂
    have hθ₂₃ : θ₂ < θ₃ := Real.arccos_lt_arccos (by linarith [hr₁.1]) hr₁₂ hr₂.2
    have hθ₃pi : θ₃ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr₁.1
    have hadd := (isTwoLevelGeodesicAdditive_def d).mp hgeo (γ 0) (γ θ₂) (γ θ₃)
      (hγ_add le_rfl hθ₂0 hθ₂₃.le hθ₃pi)
    have hne : γ θ₂ ≠ γ θ₃ := fun heq ↦ by
      have h0 : TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ θ₂) (γ θ₃) = 0 := by
        rw [heq, TauCeti.ComplexProjectiveSpace.fubiniStudyDist_self]
      rw [hγ_fs hθ₂₃.le (by linarith)] at h0; linarith
    have hdpos : 0 < d (γ θ₂) (γ θ₃) := lt_of_le_of_ne ((isNonnegDist_def d).mp hd0 _ _)
      (fun h0 ↦ hne (((isNonDegenerateDist_def d).mp hnondeg _ _).mp h0.symm))
    rw [hf (γ 0) (γ θ₃), hf (γ 0) (γ θ₂), hγ_in (hθ₂0.trans hθ₂₃.le) (by linarith), sub_zero,
      Real.cos_arccos (by linarith [hr₁.1]) hr₁.2, hγ_in hθ₂0 (by linarith), sub_zero,
      Real.cos_arccos (by linarith [hr₂.1]) hr₂.2] at hadd
    linarith
  refine ⟨f, hf, hf1, hfpos, hfstrict, fun θ₁ θ₂ h1 h2 h12 ↦ ?_⟩
  have htri' := (isTriangleDist_def d).mp htri (γ 0) (γ θ₁) (γ (θ₁ + θ₂))
  rwa [hf (γ 0) (γ (θ₁ + θ₂)), hf (γ 0) (γ θ₁), hf (γ θ₁) (γ (θ₁ + θ₂)),
    hγ_in (by linarith) (by linarith), sub_zero, hγ_in h1 (by linarith), sub_zero,
    hγ_in (by linarith) (by linarith), add_sub_cancel_left] at htri'

/-- Candidate projective distance `d(p, q) = f(|⟨ψ|φ⟩|)` induced by an overlap profile `f`. -/
def ofOverlapProfile (n : ℕ) (f : ℝ → ℝ) (p q : TauCeti.ComplexProjectiveSpace n) : ℝ :=
  f (TauCeti.ComplexProjectiveSpace.innerNorm p q)

theorem ofOverlapProfile_def (n : ℕ) (f : ℝ → ℝ) (p q : TauCeti.ComplexProjectiveSpace n) :
    ofOverlapProfile n f p q = f (TauCeti.ComplexProjectiveSpace.innerNorm p q) := by
  unfold ofOverlapProfile; rfl

/-- Converse construction of quantum-inspired metrics from overlap profiles: any `f` satisfying
normalization `f(1) = 0`, positivity `f(x) > 0` for `x ∈ [0, 1)`, strict antitonicity on `[0, 1]`,
and cosine subadditivity induces a quantum-inspired metric on `ℂPⁿ`. -/
theorem ofOverlapProfile_isQuantumInspiredMetric {n : ℕ} {f : ℝ → ℝ}
    (hf1 : f 1 = 0)
    (hfpos : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 < f x)
    (hfanti : StrictAntiOn f (Set.Icc (0 : ℝ) 1))
    (hfsub : ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ ≤ Real.pi / 2 →
      f (Real.cos (θ₁ + θ₂)) ≤ f (Real.cos θ₁) + f (Real.cos θ₂)) :
    IsProjectiveMetric (ofOverlapProfile n f) ∧
      IsUnitaryInvariantDist (ofOverlapProfile n f) ∧
      IsSuperpositionSensitive (ofOverlapProfile n f) ∧
      IsQuantumInspiredMetric (ofOverlapProfile n f) := by
  have hnonneg : IsNonnegDist (ofOverlapProfile n f) := (isNonnegDist_def _).mpr fun p q ↦ by
    rw [ofOverlapProfile_def]
    rcases (TauCeti.ComplexProjectiveSpace.innerNorm_le_one p q).eq_or_lt with h1 | hlt
    · rw [h1, hf1]
    · exact (hfpos _ ⟨TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p q, hlt⟩).le
  have hsymm : IsSymmDist (ofOverlapProfile n f) := (isSymmDist_def _).mpr fun p q ↦ by
    rw [ofOverlapProfile_def, ofOverlapProfile_def, TauCeti.ComplexProjectiveSpace.innerNorm_comm]
  have hnondeg : IsNonDegenerateDist (ofOverlapProfile n f) :=
    (isNonDegenerateDist_def _).mpr fun p q ↦ by
      rw [ofOverlapProfile_def]
      refine ⟨fun h0 ↦ ?_,
        fun hpq ↦ by subst hpq; rw [TauCeti.ComplexProjectiveSpace.innerNorm_self, hf1]⟩
      by_contra hne
      linarith [hfpos _ ⟨TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p q,
        TauCeti.ComplexProjectiveSpace.innerNorm_lt_one_iff.mpr hne⟩]
  have htri : IsTriangleDist (ofOverlapProfile n f) := (isTriangleDist_def _).mpr fun p q r ↦ by
    rw [ofOverlapProfile_def, ofOverlapProfile_def, ofOverlapProfile_def]
    let θ₁ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q
    let θ₂ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist q r
    have hθ₁0 : 0 ≤ θ₁ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q
    have hθ₂0 : 0 ≤ θ₂ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg q r
    have hθ₂pi : θ₂ ≤ Real.pi / 2 :=
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two q r
    have hmem_pr : TauCeti.ComplexProjectiveSpace.innerNorm p r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p r,
        TauCeti.ComplexProjectiveSpace.innerNorm_le_one p r⟩
    rw [← TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist p q,
      ← TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist q r]
    rcases le_or_gt (θ₁ + θ₂) (Real.pi / 2) with hle | hgt
    · have hcos_le : Real.cos (θ₁ + θ₂) ≤ TauCeti.ComplexProjectiveSpace.innerNorm p r := by
        rw [← TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist p r]
        exact Real.cos_le_cos_of_nonneg_of_le_pi
          (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p r)
          (by linarith [Real.pi_pos])
          (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle p q r)
      exact (hfanti.antitoneOn
        ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩, Real.cos_le_one _⟩
        hmem_pr hcos_le).trans (hfsub θ₁ θ₂ hθ₁0 hθ₂0 hle)
    · let θ₂' : ℝ := Real.pi / 2 - θ₁
      have hθ₂'0 : 0 ≤ θ₂' :=
        sub_nonneg.mpr (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q)
      have hsum : θ₁ + θ₂' = Real.pi / 2 := by dsimp [θ₂']; ring
      have hsub' : f 0 ≤ f (Real.cos θ₁) + f (Real.cos θ₂') := by
        have h := hfsub θ₁ θ₂' hθ₁0 hθ₂'0 hsum.le; rwa [hsum, Real.cos_pi_div_two] at h
      have hf_c2 : f (Real.cos θ₂') ≤ f (Real.cos θ₂) :=
        hfanti.antitoneOn
          ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ₂pi⟩, Real.cos_le_one _⟩
          ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by dsimp [θ₂']; linarith⟩,
            Real.cos_le_one _⟩
          (Real.cos_le_cos_of_nonneg_of_le_pi hθ₂'0 (by linarith [Real.pi_pos])
            (by dsimp [θ₂']; linarith))
      have hf_pr : f (TauCeti.ComplexProjectiveSpace.innerNorm p r) ≤ f 0 :=
        hfanti.antitoneOn ⟨le_rfl, zero_le_one⟩ hmem_pr
          (TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p r)
      linarith
  have hunit : IsUnitaryInvariantDist (ofOverlapProfile n f) :=
    (isUnitaryInvariantDist_def _).mpr fun U p q ↦ by
      rw [ofOverlapProfile_def, ofOverlapProfile_def, TauCeti.ComplexProjectiveSpace.innerNorm_smul]
  have hsup : IsSuperpositionSensitive (ofOverlapProfile n f) :=
    isSuperpositionSensitive_of_isNonnegDist_isNonDegenerateDist _ hnonneg hnondeg
  exact ⟨(isProjectiveMetric_iff _).mpr ⟨hnonneg, hsymm, hnondeg, htri⟩, hunit, hsup,
    (isQuantumInspiredMetric_def _).mpr
      ⟨(isQuantumInspiredDist_def _).mpr ⟨hnonneg, hunit, hsup⟩, hnondeg, htri⟩⟩

/-- Identically zero projective distance `d(p, q) = 0`. -/
def zeroProjDist (n : ℕ) (_p _q : TauCeti.ComplexProjectiveSpace n) : ℝ := 0

theorem zeroProjDist_def (n : ℕ) (p q : TauCeti.ComplexProjectiveSpace n) :
    zeroProjDist n p q = 0 := by unfold zeroProjDist; rfl

/-- Counterexample to overlap-profile positivity without non-degeneracy: on `ℂP¹`, `zeroProjDist 1`
satisfies non-negativity, symmetry, unitary invariance, two-level geodesic additivity, and the
triangle inequality, yet violates non-degeneracy and any representing profile `f` satisfies
`f(0) = 0`, contradicting `f(x) > 0` for `x ∈ [0, 1)`. -/
theorem zeroProjDist_counterexample :
    IsNonnegDist (zeroProjDist 1) ∧ IsSymmDist (zeroProjDist 1) ∧
      IsUnitaryInvariantDist (zeroProjDist 1) ∧ IsTwoLevelGeodesicAdditive (zeroProjDist 1) ∧
      IsTriangleDist (zeroProjDist 1) ∧ ¬ IsNonDegenerateDist (zeroProjDist 1) ∧
      ∀ f : ℝ → ℝ, (∀ p q, zeroProjDist 1 p q = f (TauCeti.ComplexProjectiveSpace.innerNorm p q)) →
        ¬ (∀ x ∈ Set.Ico (0 : ℝ) 1, 0 < f x) := by
  refine ⟨(isNonnegDist_def _).mpr fun _ _ ↦ by rw [zeroProjDist_def],
    (isSymmDist_def _).mpr fun _ _ ↦ by rw [zeroProjDist_def, zeroProjDist_def],
    (isUnitaryInvariantDist_def _).mpr fun _ _ _ ↦ by rw [zeroProjDist_def, zeroProjDist_def],
    (isTwoLevelGeodesicAdditive_def _).mpr fun _ _ _ _ ↦ by simp [zeroProjDist_def],
    (isTriangleDist_def _).mpr fun _ _ _ ↦ by simp [zeroProjDist_def],
    fun hnd ↦ rayPlus_ne_rayMinus
      (((isNonDegenerateDist_def _).mp hnd rayPlus rayMinus).mp (zeroProjDist_def 1 _ _)), ?_⟩
  intro f hf hpos
  have h0 := hf rayPlus rayMinus
  rw [zeroProjDist_def, TauCeti.ComplexProjectiveSpace.isOrthogonal_iff.mp
    isOrthogonal_rayPlus_rayMinus] at h0
  linarith [hpos 0 ⟨le_rfl, zero_lt_one⟩]

/-- Pure-state Bures overlap profile `f_B(r) = √(2(1 - r))`. -/
def buresProfile (r : ℝ) : ℝ := Real.sqrt (2 * (1 - r))

theorem buresProfile_def (r : ℝ) : buresProfile r = Real.sqrt (2 * (1 - r)) := by
  unfold buresProfile; rfl

/-- Counterexample showing that subadditive strictly decreasing overlap profiles need not be
geodesic additive: `buresDistPure` on `ℂP¹` arises from `buresProfile r = √(2(1 - r))` satisfying
normalization, positivity on `[0, 1)`, strict antitonicity, and cosine subadditivity, yet fails
`IsTwoLevelGeodesicAdditive`. -/
theorem buresDistPure_profile_and_not_geodesicAdditive :
    (∀ p q : TauCeti.ComplexProjectiveSpace 1,
       buresDistPure p q = buresProfile (TauCeti.ComplexProjectiveSpace.innerNorm p q)) ∧
    buresProfile 1 = 0 ∧
    (∀ x ∈ Set.Ico (0 : ℝ) 1, 0 < buresProfile x) ∧
    StrictAntiOn buresProfile (Set.Icc (0 : ℝ) 1) ∧
    (∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ ≤ Real.pi / 2 →
      buresProfile (Real.cos (θ₁ + θ₂)) ≤ buresProfile (Real.cos θ₁) + buresProfile (Real.cos θ₂)) ∧
    ¬ IsTwoLevelGeodesicAdditive (buresDistPure (n := 1)) := by
  refine ⟨fun p q ↦ by rw [buresDistPure_def, buresProfile_def],
    by simp [buresProfile_def],
    fun x hx ↦ by rw [buresProfile_def]; exact Real.sqrt_pos.mpr (by linarith [hx.2]),
    fun x _ y hy hxy ↦ by
      rw [buresProfile_def, buresProfile_def]
      exact Real.sqrt_lt_sqrt (by linarith [hy.2]) (by linarith), ?_, ?_⟩
  · intro θ₁ θ₂ h1 h2 h12
    have hconv (θ : ℝ) (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
        buresProfile (Real.cos θ) = 2 * Real.sin (θ / 2) := by
      rw [buresProfile_def]
      have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have hc2 := Real.cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at hc2; linarith
      rw [hcos, show 2 * (2 * Real.sin (θ / 2) ^ 2) = (2 * Real.sin (θ / 2)) ^ 2 by ring]
      exact Real.sqrt_sq (mul_nonneg (by norm_num)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
    rw [hconv (θ₁ + θ₂) (by linarith) (by linarith [Real.pi_pos]),
      hconv θ₁ h1 (by linarith [Real.pi_pos]), hconv θ₂ h2 (by linarith [Real.pi_pos]),
      show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.sin_add]
    have hs1 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ θ₁ / 2)
      (by linarith [Real.pi_pos])
    have hs2 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ θ₂ / 2)
      (by linarith [Real.pi_pos])
    nlinarith [Real.cos_le_one (θ₁ / 2), Real.cos_le_one (θ₂ / 2)]
  · intro hgeo
    obtain ⟨γ, hγ_in, _, hγ_add⟩ := exists_standard_geodesic (le_refl 1)
    have hpi := Real.pi_pos
    have hadd := (isTwoLevelGeodesicAdditive_def _).mp hgeo (γ 0) (γ (Real.pi / 4))
      (γ (Real.pi / 2)) (hγ_add le_rfl (by linarith) (by linarith) le_rfl)
    rw [buresDistPure_def, buresDistPure_def, buresDistPure_def,
      hγ_in (by linarith) (by linarith), hγ_in (by linarith) (by linarith),
      hγ_in (by linarith) (by linarith), sub_zero, sub_zero,
      show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_two,
      Real.cos_pi_div_four, sub_zero, show 2 * (1 - Real.sqrt 2 / 2) = 2 - Real.sqrt 2 by ring,
      mul_one] at hadd
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hadd
    have h2 : 0 ≤ 2 - Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.sq_sqrt (by norm_num),
      show (Real.sqrt (2 - Real.sqrt 2) + Real.sqrt (2 - Real.sqrt 2)) ^ 2 =
        4 * Real.sqrt (2 - Real.sqrt 2) ^ 2 by ring, Real.sq_sqrt h2] at hsq
    have hrt_sq := congrArg (fun x : ℝ ↦ x ^ 2) (by linarith : 4 * Real.sqrt 2 = 6)
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hrt_sq
    norm_num at hrt_sq

/-- Canonical admissible examples: both the Fubini–Study distance and the pure-state Bures
distance are quantum-inspired metrics (satisfying projective metric axioms, unitary invariance,
and superposition sensitivity), and Fubini–Study additionally satisfies two-level geodesic
additivity. -/
theorem canonical_examples_admissible (n : ℕ) :
    (IsProjectiveMetric (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) ∧
      IsUnitaryInvariantDist (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) ∧
      IsSuperpositionSensitive (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) ∧
      IsQuantumInspiredMetric (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) ∧
      IsTwoLevelGeodesicAdditive (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n))) ∧
    (IsProjectiveMetric (buresDistPure (n := n)) ∧
      IsUnitaryInvariantDist (buresDistPure (n := n)) ∧
      IsSuperpositionSensitive (buresDistPure (n := n)) ∧
      IsQuantumInspiredMetric (buresDistPure (n := n))) := by
  have mk_qim (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ)
      (hm : IsProjectiveMetric d) (hu : IsUnitaryInvariantDist d) :
      IsProjectiveMetric d ∧ IsUnitaryInvariantDist d ∧
        IsSuperpositionSensitive d ∧ IsQuantumInspiredMetric d := by
    obtain ⟨h0, _, hnd, htr⟩ := (isProjectiveMetric_iff d).mp hm
    have hs : IsSuperpositionSensitive d :=
      isSuperpositionSensitive_of_isNonnegDist_isNonDegenerateDist d h0 hnd
    exact ⟨hm, hu, hs,
      (isQuantumInspiredMetric_def d).mpr
        ⟨(isQuantumInspiredDist_def d).mpr ⟨h0, hu, hs⟩, hnd, htr⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ :=
    mk_qim _ (isProjectiveMetric_fubiniStudyDist n) (isUnitaryInvariantDist_fubiniStudyDist n)
  exact ⟨⟨h1, h2, h3, h4, isTwoLevelGeodesicAdditive_fubiniStudyDist n⟩,
    mk_qim _ (isProjectiveMetric_buresDistPure n) (isUnitaryInvariantDist_buresDistPure n)⟩

/-- Failure of projective invariance for Euclidean vector distance: the Hilbert-space distance
`‖ψ - φ‖` is not invariant under global phase changes `ψ ↦ -ψ`. -/
theorem hilbertSpaceDist_not_ray_well_defined (n : ℕ) :
    ¬ IsRayWellDefinedOnVec (hilbertSpaceDist (ι := Fin (n + 1))) := fun h ↦ by
  have heq := (isRayWellDefinedOnVec_def _).mp h (-1) 1 (by simp) (by simp)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  rw [neg_one_smul, one_smul, hilbertSpaceDist_neg_unit (by simp), hilbertSpaceDist_def,
    sub_self, norm_zero] at heq
  norm_num at heq

theorem hilbertSpaceDist_not_ray_well_defined_neZero (n : ℕ) :
    ¬ IsRayWellDefinedOnNeZero
      (fun ψ φ : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} ↦ hilbertSpaceDist ψ.1 φ.1) :=
  fun h ↦ by
    have heq := (isRayWellDefinedOnNeZero_def _).mp h (-1) 1 (by simp) (by simp)
      ⟨EuclideanSpace.single 0 1, by simp⟩ ⟨EuclideanSpace.single 0 1, by simp⟩
    dsimp only at heq
    rw [neg_one_smul, one_smul, hilbertSpaceDist_neg_unit (by simp), hilbertSpaceDist_def,
      sub_self, norm_zero] at heq
    norm_num at heq

private def embedBellVec {m n : ℕ} (i₀ i₁ : Fin (m + 1)) (j₀ j₁ : Fin (n + 1)) (s : ℂ) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (ketProd (EuclideanSpace.single i₀ 1) (EuclideanSpace.single j₀ 1) +
      s • ketProd (EuclideanSpace.single i₁ 1) (EuclideanSpace.single j₁ 1))

private lemma inv_sqrt_two_norm_sq :
    ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 + ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

private lemma norm_embedBellVec {m n : ℕ} {i₀ i₁ : Fin (m + 1)} {j₀ j₁ : Fin (n + 1)}
    (hi : i₀ ≠ i₁) {s : ℂ} (hs : ‖s‖ = 1) : ‖embedBellVec i₀ i₁ j₀ j₁ s‖ = 1 := by
  have heq : embedBellVec i₀ i₁ j₀ j₁ s =
      ((Real.sqrt 2 : ℂ)⁻¹) • ketProd (EuclideanSpace.single i₀ 1) (EuclideanSpace.single j₀ 1) +
        (((Real.sqrt 2 : ℂ)⁻¹) * s) •
          ketProd (EuclideanSpace.single i₁ 1) (EuclideanSpace.single j₁ 1) := by
    simp [embedBellVec, smul_add, mul_smul]
  rw [heq]
  exact norm_superposition_eq_one (by simp [norm_ketProd]) (by simp [norm_ketProd])
    (by simp [inner_ketProd, EuclideanSpace.inner_single_right, hi])
    (by rw [norm_mul, hs, mul_one]; exact inv_sqrt_two_norm_sq)

private lemma inner_embedBellVec_one_neg_one {m n : ℕ} {i₀ i₁ : Fin (m + 1)} {j₀ j₁ : Fin (n + 1)}
    (hi : i₀ ≠ i₁) : ⟪embedBellVec i₀ i₁ j₀ j₁ 1, embedBellVec i₀ i₁ j₀ j₁ (-1)⟫_ℂ = 0 := by
  let u := ketProd (EuclideanSpace.single i₀ (1 : ℂ)) (EuclideanSpace.single j₀ (1 : ℂ))
  let v := ketProd (EuclideanSpace.single i₁ (1 : ℂ)) (EuclideanSpace.single j₁ (1 : ℂ))
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K]; simp [u, norm_ketProd]
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K]; simp [v, norm_ketProd]
  have huv : ⟪u, v⟫_ℂ = 0 := by simp [u, v, inner_ketProd, EuclideanSpace.inner_single_right, hi]
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  change ⟪((Real.sqrt 2 : ℂ)⁻¹) • (u + (1 : ℂ) • v),
      ((Real.sqrt 2 : ℂ)⁻¹) • (u + (-1 : ℂ) • v)⟫_ℂ = 0
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, huu, huv, hvu, hvv]
  simp

/-- Entanglement awareness of `entanglementDist`: for `1 ≤ m` and `1 ≤ n` (`dim ℋ_A, dim ℋ_B ≥ 2`),
the entanglement-sensitive distance `d_E` satisfies `IsEntanglementAwareDist`. -/
theorem entanglementDist_isEntanglementAware {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsEntanglementAwareDist m n (entanglementDist m n) := by
  let i₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩; let i₁ : Fin (m + 1) := ⟨1, Nat.succ_lt_succ hm⟩
  let j₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩; let j₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
  have hi : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have hj : j₀ ≠ j₁ := Fin.ne_of_val_ne (by simp [j₀, j₁])
  let ψ₁ : sphere (0 : EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))) 1 :=
    ⟨embedBellVec i₀ i₁ j₀ j₁ 1, mem_sphere_zero_iff_norm.mpr (norm_embedBellVec hi (by simp))⟩
  let ψ₂ : sphere (0 : EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))) 1 :=
    ⟨embedBellVec i₀ i₁ j₀ j₁ (-1), mem_sphere_zero_iff_norm.mpr (norm_embedBellVec hi (by simp))⟩
  refine (isEntanglementAwareDist_def m n _).mpr ⟨bipartiteRay ψ₁, bipartiteRay ψ₂, ?_, ?_, ?_⟩
  · rw [reducedDensityLeft_def, reducedDensityLeft_def,
      bipartiteDensity_bipartiteRay, bipartiteDensity_bipartiteRay]
    ext a b; simp only [Matrix.partialTraceRight_apply, pureStateMat_apply]; dsimp [ψ₁, ψ₂]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = j₀
    · subst hk; simp [embedBellVec, ketProd_apply, EuclideanSpace.single, hj.symm]
    · simp [embedBellVec, ketProd_apply, EuclideanSpace.single, hk]
  · rw [reducedDensityRight_def, reducedDensityRight_def,
      bipartiteDensity_bipartiteRay, bipartiteDensity_bipartiteRay]
    ext a b; simp only [Matrix.partialTraceLeft_apply, pureStateMat_apply]; dsimp [ψ₁, ψ₂]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = i₀
    · subst hk; simp [embedBellVec, ketProd_apply, EuclideanSpace.single, hi.symm]
    · simp [embedBellVec, ketProd_apply, EuclideanSpace.single, hk]
  · have hpq : bipartiteRay ψ₁ ≠ bipartiteRay ψ₂ := fun heq ↦ by
      have hmul : pureStateMat ψ₁.1 * pureStateMat ψ₂.1 = 0 := by
        rw [pureStateMat_mul_pureStateMat, inner_embedBellVec_one_neg_one hi, zero_smul]
      rw [← show pureStateMat ψ₁.1 = pureStateMat ψ₂.1 by
          rw [← bipartiteDensity_bipartiteRay ψ₁, ← bipartiteDensity_bipartiteRay ψ₂, heq],
        pureStateMat_sq_of_norm_eq_one (norm_eq_of_mem_sphere ψ₁)] at hmul
      have htr := congrArg Matrix.trace hmul
      rw [trace_pureStateMat, norm_eq_of_mem_sphere ψ₁, Matrix.trace_zero] at htr; norm_num at htr
    have hfs := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_pos_iff.mpr hpq
    rw [entanglementDist_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- Born probability vector `p_E(ψ) ∈ ℝ^α` associated with a POVM `E` and pure state `p`. -/
def bornProbVec {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p : TauCeti.ComplexProjectiveSpace n) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (bornProbPure E p)

theorem bornProbVec_def {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p : TauCeti.ComplexProjectiveSpace n) :
    bornProbVec E p = WithLp.toLp 2 (bornProbPure E p) := by unfold bornProbVec; rfl

theorem measurementDistL2_eq_norm_sub {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    measurementDistL2 E p q = ‖bornProbVec E p - bornProbVec E q‖ := by
  rw [measurementDistL2_def, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun m _ ↦ by
    simp [bornProbVec_def, Real.norm_eq_abs, sq_abs])

theorem measurementDistL2_nonneg {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    0 ≤ measurementDistL2 E p q := by rw [measurementDistL2_def]; exact Real.sqrt_nonneg _

@[simp, grind =]
theorem measurementDistL2_self {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p : TauCeti.ComplexProjectiveSpace n) :
    measurementDistL2 E p p = 0 := by simp [measurementDistL2_def]

theorem measurementDistL2_comm {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    measurementDistL2 E p q = measurementDistL2 E q p := by
  simp only [measurementDistL2_eq_norm_sub, norm_sub_rev]

theorem measurementDistL2_triangle {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q r : TauCeti.ComplexProjectiveSpace n) :
    measurementDistL2 E p r ≤ measurementDistL2 E p q + measurementDistL2 E q r := by
  simp only [measurementDistL2_eq_norm_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem measurementDistL2_eq_zero_iff {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    measurementDistL2 E p q = 0 ↔ ∀ m, bornProbPure E p m = bornProbPure E q m := by
  rw [measurementDistL2_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

theorem isMeasurementContextualDist_measurementDistL2 {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) : IsMeasurementContextualDist E (measurementDistL2 E) := by
  refine (isMeasurementContextualDist_def E _).mpr ⟨fun p q p' q' hp hq ↦ ?_,
    measurementDistL2_eq_zero_iff E⟩
  rw [measurementDistL2_def, measurementDistL2_def]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun m _ ↦ by rw [hp m, hq m])

/-- Measurement pseudometrics: for any POVM `E`, `measurementDistL2 E` is a nonnegative, symmetric,
triangle-inequality-satisfying pseudometric that satisfies Measurement Contextuality
(`IsMeasurementContextualDist E`), and fails positive-definiteness whenever `E` is not pure-state
informationally complete. -/
theorem measurementDistL2_pseudometric_and_contextual {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) :
    IsNonnegDist (measurementDistL2 E) ∧ IsSymmDist (measurementDistL2 E) ∧
      IsTriangleDist (measurementDistL2 E) ∧ IsMeasurementContextualDist E (measurementDistL2 E) ∧
      (¬ IsPureInfoCompletePOVM E →
        ∃ p q : TauCeti.ComplexProjectiveSpace n, p ≠ q ∧ measurementDistL2 E p q = 0) := by
  refine ⟨(isNonnegDist_def _).mpr (measurementDistL2_nonneg E),
    (isSymmDist_def _).mpr (measurementDistL2_comm E),
    (isTriangleDist_def _).mpr (measurementDistL2_triangle E),
    isMeasurementContextualDist_measurementDistL2 E, fun hnot ↦ ?_⟩
  rw [isPureInfoCompletePOVM_def] at hnot; push Not at hnot
  obtain ⟨p, q, hpq, hne⟩ := hnot
  exact ⟨p, q, hne, (measurementDistL2_eq_zero_iff E p q).mpr hpq⟩

/-- Non-informationally-complete POVM witness on `Fin 2`: the computational-basis projective
measurement fails informational completeness, and `rayPlus ≠ rayMinus` satisfy
`measurementDistL2 (computationalBasisPOVM 1) rayPlus rayMinus = 0`. -/
theorem exists_ne_measurementDistL2_eq_zero_computationalBasis :
    ¬ IsInfoCompletePOVM (computationalBasisPOVM 1) ∧
      ¬ IsPureInfoCompletePOVM (computationalBasisPOVM 1) ∧
      ∃ p q : TauCeti.ComplexProjectiveSpace 1,
        p ≠ q ∧ measurementDistL2 (computationalBasisPOVM 1) p q = 0 := by
  have heq : ∀ m : Fin 2, bornProbPure (computationalBasisPOVM 1) rayPlus m =
      bornProbPure (computationalBasisPOVM 1) rayMinus m := fun m ↦ by
    rw [bornProbPure_computationalBasisPOVM_rayPlus, bornProbPure_computationalBasisPOVM_rayMinus]
  have hnot_pure : ¬ IsPureInfoCompletePOVM (computationalBasisPOVM 1) := fun hpure ↦
    rayPlus_ne_rayMinus ((isPureInfoCompletePOVM_def _).mp hpure rayPlus rayMinus heq)
  exact ⟨fun hic ↦ hnot_pure (isPureInfoCompletePOVM_of_isInfoCompletePOVM hic),
    hnot_pure, rayPlus, rayMinus, rayPlus_ne_rayMinus,
    (measurementDistL2_eq_zero_iff _ _ _).mpr heq⟩


theorem isNonDegenerateDist_measurementDistL2_iff {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) :
    IsNonDegenerateDist (measurementDistL2 E) ↔ IsPureInfoCompletePOVM E := by
  rw [isNonDegenerateDist_def, isPureInfoCompletePOVM_def]
  refine ⟨fun hnd p q hpq ↦ (hnd p q).mp ((measurementDistL2_eq_zero_iff E p q).mpr hpq),
    fun hpure p q ↦ ⟨fun h0 ↦ hpure p q ((measurementDistL2_eq_zero_iff E p q).mp h0),
      fun hpq ↦ hpq ▸ measurementDistL2_self E p⟩⟩

end ImmediateConsequences

/-! ### 4. Informational Completeness: Density Matrices vs. Pure States -/

section InformationalCompletenessSeparation

private lemma pureStateMat_mulVec_ofLp {ι : Type*} [Fintype ι]
    (v x : EuclideanSpace ℂ ι) :
    pureStateMat v *ᵥ x.ofLp = ⟪v, x⟫_ℂ • v.ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, pureStateMat_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Finset.sum_mul, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- In Hilbert-space dimension `≤ 2` (`n ≤ 1`), density-matrix informational completeness and
pure-state informational completeness coincide for every POVM. -/
theorem isInfoCompletePOVM_iff_isPureInfoCompletePOVM_of_le_one {n : ℕ} {α : Type*} [Fintype α]
    (hn : n ≤ 1) (E : POVM (Fin (n + 1)) α) :
    IsInfoCompletePOVM E ↔ IsPureInfoCompletePOVM E := by
  refine ⟨isPureInfoCompletePOVM_of_isInfoCompletePOVM, fun hPure ↦ ?_⟩
  rw [isInfoCompletePOVM_def]
  intro ρ σ hρ hσ hborn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · ext i j
    fin_cases i; fin_cases j
    have htr : ρ.trace = σ.trace := hρ.trace.trans hσ.trace.symm
    simpa [Matrix.trace, Matrix.diag_apply] using htr
  · let D : Matrix (Fin 2) (Fin 2) ℂ := ρ - σ
    have hD : D.IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    let b := hD.eigenvectorBasis
    let μ := hD.eigenvalues
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      (μ 0 : ℂ) • pureStateMat (b 0) + (μ 1 : ℂ) • pureStateMat (b 1)
    have hDM_basis (k : Fin 2) : (D - M) *ᵥ (b k).ofLp = 0 := by
      have hDk : D *ᵥ (b k).ofLp = (μ k : ℂ) • (b k).ofLp := by
        simpa [Complex.real_smul] using hD.mulVec_eigenvectorBasis k
      have h01 := orthonormal_iff_ite.mp b.orthonormal
      have hMk : M *ᵥ (b k).ofLp = (μ k : ℂ) • (b k).ofLp := by
        simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, pureStateMat_mulVec_ofLp]
        fin_cases k
        · simp [h01 1 0]
        · simp [h01 0 1]
      rw [Matrix.sub_mulVec, hDk, hMk, sub_self]
    have hD_eq_M : D = M := by
      rw [← sub_eq_zero]
      ext i j
      let ej : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single j 1
      have hrepr : ej.ofLp = ∑ k : Fin 2, ⟪b k, ej⟫_ℂ • (b k).ofLp := by
        have h := congrArg WithLp.ofLp (b.sum_repr' ej).symm
        simpa [WithLp.ofLp_sum, WithLp.ofLp_smul] using h
      have hmul0 : (D - M) *ᵥ ej.ofLp = 0 := by
        rw [hrepr, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.mulVec_smul, hDM_basis k, smul_zero]
      have hentry := congrFun hmul0 i
      simpa [Matrix.mulVec, dotProduct, ej, EuclideanSpace.single] using hentry
    have hb0 : ‖b 0‖ = 1 := b.orthonormal.1 0
    have hb1 : ‖b 1‖ = 1 := b.orthonormal.1 1
    have htrD : D.trace = 0 := by
      rw [Matrix.trace_sub, hρ.trace, hσ.trace, sub_self]
    have htrM : M.trace = (μ 0 : ℂ) + (μ 1 : ℂ) := by
      simp [M, Matrix.trace_add, Matrix.trace_smul, trace_pureStateMat, hb0, hb1]
    have hμ_sum : μ 0 + μ 1 = 0 := by
      have hc : ((μ 0 + μ 1 : ℝ) : ℂ) = 0 := by
        push_cast; rw [← htrM, ← hD_eq_M, htrD]
      exact Complex.ofReal_eq_zero.mp hc
    have hμ1 : μ 1 = -μ 0 := eq_neg_of_add_eq_zero_right hμ_sum
    by_cases hμ0 : μ 0 = 0
    · have hM0 : M = 0 := by simp [M, hμ0, hμ1]
      exact sub_eq_zero.mp (hD_eq_M.trans hM0)
    · exfalso
      let p : TauCeti.ComplexProjectiveSpace 1 :=
        TauCeti.ComplexProjectiveSpace.mk 1 ⟨b 0, mem_sphere_zero_iff_norm.mpr hb0⟩
      let q : TauCeti.ComplexProjectiveSpace 1 :=
        TauCeti.ComplexProjectiveSpace.mk 1 ⟨b 1, mem_sphere_zero_iff_norm.mpr hb1⟩
      have horth : TauCeti.ComplexProjectiveSpace.IsOrthogonal p q := by
        rw [TauCeti.ComplexProjectiveSpace.isOrthogonal_mk_iff]
        exact (orthonormal_iff_ite.mp b.orthonormal) 0 1 |>.trans (by simp)
      have hpq_ne : p ≠ q := horth.ne
      have hD_diff : D = (μ 0 : ℂ) • (pureDensityMatrix p - pureDensityMatrix q) := by
        dsimp only [p, q]
        rw [hD_eq_M, pureDensityMatrix_mk, pureDensityMatrix_mk]
        dsimp only [M]
        rw [hμ1, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub]
      have hborn_pq : ∀ m : α, bornProbPure E p m = bornProbPure E q m := by
        intro m
        have hm0 : RCLike.re (E.effect m * D).trace = 0 := by
          rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, sub_eq_zero]
          simpa only [bornProb_def] using hborn m
        rw [hD_diff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          RCLike.re_to_complex, Complex.re_ofReal_mul, mul_eq_zero] at hm0
        rcases hm0 with hm0 | hdiff0
        · exact absurd hm0 hμ0
        · rw [bornProbPure_def, bornProbPure_def, bornProb_def, bornProb_def, ← sub_eq_zero,
            ← map_sub, ← Matrix.trace_sub, ← Matrix.mul_sub]
          simpa only [RCLike.re_to_complex] using hdiff0
      exact hpq_ne ((isPureInfoCompletePOVM_def E).mp hPure p q hborn_pq)

private lemma posSemidef_one_sub_sum_pureStateMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {u : Fin m → EuclideanSpace ℂ ι} (hu : ∑ k, ‖u k‖ ^ 2 ≤ 1) :
    (1 - ∑ k, pureStateMat (u k)).PosSemidef := by
  have hH : (1 - ∑ k, pureStateMat (u k)).IsHermitian := by
    refine Matrix.isHermitian_one.sub ?_
    ext i j
    simp only [Matrix.conjTranspose_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦
      congrFun (congrFun (isHermitian_pureStateMat (u k)).eq i) j
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  let xv : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ x = ((‖xv‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [xv, dotProduct, RCLike.conj_mul]
  have hk_term (k : Fin m) :
      star x ⬝ᵥ (pureStateMat (u k)) *ᵥ x = ((‖⟪u k, xv⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hs : star x ⬝ᵥ (pureStateMat (u k)) *ᵥ x = ⟪xv, u k⟫_ℂ * ⟪u k, xv⟫_ℂ := by
      simp only [dotProduct, Matrix.mulVec, pureStateMat_apply, Pi.star_apply,
        EuclideanSpace.inner_eq_star_dotProduct, xv, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs, ← inner_conj_symm xv (u k), RCLike.conj_mul]
    norm_cast
  have h2 : star x ⬝ᵥ (∑ k, pureStateMat (u k)) *ᵥ x =
      ((∑ k, ‖⟪u k, xv⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.sum_mulVec, dotProduct_sum, hk_term, Complex.ofReal_sum]
  have hsum_le : ∑ k, ‖⟪u k, xv⟫_ℂ‖ ^ 2 ≤ ‖xv‖ ^ 2 := by
    have hcs : ∑ k, ‖⟪u k, xv⟫_ℂ‖ ^ 2 ≤ (∑ k, ‖u k‖ ^ 2) * ‖xv‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (u k) xv) 2
    exact hcs.trans (mul_le_of_le_one_left (sq_nonneg _) hu)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, h1, h2, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr hsum_le)

private def qutritCeRawFun : Fin 7 → Fin 3 → ℂ
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => -1
  | 3, 0 => 1 | 3, 1 => Complex.I | 3, 2 => 1
  | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => Complex.I
  | 5, 0 => 1 | 5, 1 => Complex.I | 5, 2 => -Complex.I
  | 6, 0 => 5 | 6, 1 => 7 | 6, 2 => 1

private def qutritCeRawVec (k : Fin 7) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (qutritCeRawFun k)

private def qutritCeVec (k : Fin 7) : EuclideanSpace ℂ (Fin 3) :=
  (1 / 10 : ℂ) • qutritCeRawVec k

private lemma qutritCeVec_norm_sq_sum_le : ∑ k : Fin 7, ‖qutritCeVec k‖ ^ 2 ≤ 1 := by
  have hk (k : Fin 7) : ‖qutritCeVec k‖ ^ 2 = (1 / 100 : ℝ) * ‖qutritCeRawVec k‖ ^ 2 := by
    rw [qutritCeVec, norm_smul, mul_pow]; norm_num
  simp_rw [hk, ← Finset.mul_sum, Fin.sum_univ_seven, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp [qutritCeRawVec, qutritCeRawFun]
  norm_num

private def qutritCePOVM : POVM (Fin 3) (Fin 8) where
  effect m :=
    if h : m.val < 7 then pureStateMat (qutritCeVec ⟨m.val, h⟩)
    else 1 - ∑ k : Fin 7, pureStateMat (qutritCeVec k)
  posSemidef m := by
    split_ifs with h
    · exact posSemidef_pureStateMat _
    · exact posSemidef_one_sub_sum_pureStateMat qutritCeVec_norm_sq_sum_le
  sum_eq_one := by
    rw [Fin.sum_univ_eight]
    simp [Fin.sum_univ_seven]

private lemma not_isInfoCompletePOVM_qutritCePOVM : ¬ IsInfoCompletePOVM qutritCePOVM := by
  intro hic
  let ρ₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 / 3 : ℂ), 1 / 3, 1 / 3]
  let ρ₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 / 2 : ℂ), 1 / 4, 1 / 4]
  have hρ₁ : ρ₁.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff, Matrix.posSemidef_diagonal_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp, ?_⟩
    simp [ρ₁, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
  have hρ₂ : ρ₂.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff, Matrix.posSemidef_diagonal_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp, ?_⟩
    simp [ρ₂, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
  have hdiff_k (k : Fin 7) : (pureStateMat (qutritCeVec k) * (ρ₁ - ρ₂)).trace = 0 := by
    have hraw (k : Fin 7) : (pureStateMat (qutritCeRawVec k) * (ρ₁ - ρ₂)).trace = 0 := by
      fin_cases k <;>
        · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
            qutritCeRawVec, qutritCeRawFun, ρ₁, ρ₂, Complex.conj_ofNat]
          norm_num
    have hvec : pureStateMat (qutritCeVec k) =
        ((1 / 100 : ℝ) : ℂ) • pureStateMat (qutritCeRawVec k) := by
      rw [qutritCeVec, pureStateMat_smul]; norm_num
    rw [hvec, Matrix.smul_mul, Matrix.trace_smul, hraw k, smul_zero]
  have hborn : ∀ m : Fin 8, bornProb qutritCePOVM ρ₁ m = bornProb qutritCePOVM ρ₂ m := by
    intro m
    rw [bornProb_def, bornProb_def]
    have htr : (qutritCePOVM.effect m * (ρ₁ - ρ₂)).trace = 0 := by
      dsimp [qutritCePOVM]
      split_ifs with hm
      · exact hdiff_k ⟨m.val, hm⟩
      · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.trace_sub,
          Matrix.trace_sub, hρ₁.trace, hρ₂.trace, sub_self, Matrix.trace_sum]
        simp [hdiff_k]
    rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at htr
    rw [htr]
  have heq := (isInfoCompletePOVM_def qutritCePOVM).mp hic ρ₁ ρ₂ hρ₁ hρ₂ hborn
  have h00 := congrFun (congrFun heq 0) 0
  simp only [ρ₁, ρ₂, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  norm_num at h00

private lemma isPureInfoCompletePOVM_qutritCePOVM : IsPureInfoCompletePOVM qutritCePOVM := by
  rw [isPureInfoCompletePOVM_def]
  intro p q hpq
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h u => ?_
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  let Δ : Matrix (Fin 3) (Fin 3) ℂ := pureStateMat u.1 - pureStateMat v.1
  have hH : Δ.IsHermitian := (isHermitian_pureStateMat u.1).sub (isHermitian_pureStateMat v.1)
  have hconj (i j : Fin 3) : Δ j i = star (Δ i j) := by
    have h := (congrFun (congrFun hH.eq j) i).symm
    simpa [Matrix.conjTranspose_apply] using h
  have him (i : Fin 3) : (Δ i i).im = 0 := by
    have h := congrArg Complex.im (hconj i i)
    simp only [RCLike.star_def, Complex.conj_im] at h
    linarith
  have hre_sym (i j : Fin 3) : (Δ j i).re = (Δ i j).re := by
    have h := congrArg Complex.re (hconj i j)
    simpa [RCLike.star_def, Complex.conj_re] using h
  have him_skew (i j : Fin 3) : (Δ j i).im = -(Δ i j).im := by
    have h := congrArg Complex.im (hconj i j)
    simpa [RCLike.star_def, Complex.conj_im] using h
  have htr_re : (Δ 0 0).re + (Δ 1 1).re + (Δ 2 2).re = 0 := by
    have htr0 : Δ.trace = 0 := by
      rw [Matrix.trace_sub, trace_pureStateMat, trace_pureStateMat,
        norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, sub_self]
    have h := congrArg Complex.re htr0
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, add_assoc] using h
  have hraw_zero (k : Fin 7) :
      RCLike.re (pureStateMat (qutritCeRawVec k) * Δ).trace = 0 := by
    let m : Fin 8 := ⟨k.val, k.isLt.trans (by decide)⟩
    have hm : bornProbPure qutritCePOVM (TauCeti.ComplexProjectiveSpace.mk 2 u) m =
        bornProbPure qutritCePOVM (TauCeti.ComplexProjectiveSpace.mk 2 v) m := hpq m
    rw [bornProbPure_def, bornProbPure_def, pureDensityMatrix_mk, pureDensityMatrix_mk,
      bornProb_def, bornProb_def] at hm
    have hsub0 : RCLike.re (qutritCePOVM.effect m * Δ).trace = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, sub_eq_zero]; exact hm
    have hm_lt : m.val < 7 := k.isLt
    have heff : qutritCePOVM.effect m =
        ((1 / 100 : ℝ) : ℂ) • pureStateMat (qutritCeRawVec k) := by
      simp [qutritCePOVM, m, hm_lt, qutritCeVec, pureStateMat_smul]; norm_num
    rw [heff, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, RCLike.re_to_complex,
      Complex.re_ofReal_mul, mul_eq_zero] at hsub0
    rcases hsub0 with h0 | h0
    · norm_num at h0
    · simpa [RCLike.re_to_complex] using h0
  have hlin_sys :
      (Δ 0 1).re = 0 ∧ (Δ 0 2).re = 0 ∧ (Δ 1 2).re = 0 ∧
      (Δ 0 1).im = 0 ∧ (Δ 0 2).im = 0 ∧ (Δ 1 2).im = 0 ∧
      (Δ 0 0).re = -2 * (Δ 1 1).re ∧ (Δ 2 2).re = (Δ 1 1).re := by
    have h0 := hraw_zero 0
    have h1 := hraw_zero 1
    have h2 := hraw_zero 2
    have h3 := hraw_zero 3
    have h4 := hraw_zero 4
    have h5 := hraw_zero 5
    have h6 := hraw_zero 6
    simp only [RCLike.re_to_complex, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_three, pureStateMat_apply, qutritCeRawVec, qutritCeRawFun]
      at h0 h1 h2 h3 h4 h5 h6
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, RCLike.star_def, hre_sym 0 1, hre_sym 0 2, hre_sym 1 2,
      him_skew 0 1, him_skew 0 2, him_skew 1 2, him 0, him 1, him 2] at h0 h1 h2 h3 h4 h5 h6
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  obtain ⟨ha01, ha02, ha12, hb01, hb02, hb12, hd0, hd2⟩ := hlin_sys
  have h12_eq : u.1 1 * star (u.1 2) = v.1 1 * star (v.1 2) := by
    have hΔ12 : Δ 1 2 = 0 := Complex.ext ha12 hb12
    exact sub_eq_zero.mp (by simpa [Δ, pureStateMat_apply] using hΔ12)
  have hprod : ‖u.1 1‖ ^ 2 * ‖u.1 2‖ ^ 2 = ‖v.1 1‖ ^ 2 * ‖v.1 2‖ ^ 2 := by
    have h := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h12_eq
    simpa [norm_mul, RCLike.norm_conj, mul_pow] using h
  have hd_diag (i : Fin 3) : ‖u.1 i‖ ^ 2 - ‖v.1 i‖ ^ 2 = (Δ i i).re := by
    simp [Δ, pureStateMat_apply, RCLike.star_def, RCLike.mul_conj, ← Complex.ofReal_pow]
  have hd1_eq : ‖u.1 1‖ ^ 2 - ‖v.1 1‖ ^ 2 = (Δ 1 1).re := hd_diag 1
  have hd2_eq : ‖u.1 2‖ ^ 2 - ‖v.1 2‖ ^ 2 = (Δ 1 1).re := by rw [← hd2]; exact hd_diag 2
  have hfac : (Δ 1 1).re * (‖v.1 1‖ ^ 2 + ‖u.1 2‖ ^ 2) = 0 := by nlinarith
  have hd1_zero : (Δ 1 1).re = 0 := by
    rcases mul_eq_zero.mp hfac with hzero | hsum0
    · exact hzero
    · have h_nonneg1 : 0 ≤ ‖v.1 1‖ ^ 2 := sq_nonneg _
      have h_nonneg2 : 0 ≤ ‖u.1 2‖ ^ 2 := sq_nonneg _
      have hv1_zero : ‖v.1 1‖ ^ 2 = 0 := by linarith
      have hu2_zero : ‖u.1 2‖ ^ 2 = 0 := by linarith
      have h_ge : 0 ≤ (Δ 1 1).re := by nlinarith [sq_nonneg ‖u.1 1‖]
      have h_le : (Δ 1 1).re ≤ 0 := by nlinarith [sq_nonneg ‖v.1 2‖]
      linarith
  have hd0_zero : (Δ 0 0).re = 0 := by rw [hd0, hd1_zero, mul_zero]
  have hd2_zero : (Δ 2 2).re = 0 := by rw [hd2, hd1_zero]
  have hΔ_zero : Δ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [hre_sym 0 1, hre_sym 0 2, hre_sym 1 2, him_skew 0 1, him_skew 0 2, him_skew 1 2,
        him 0, him 1, him 2, ha01, hb01, ha02, hb02, ha12, hb12, hd0_zero, hd1_zero, hd2_zero]
  rw [← pureDensityMatrix_eq_iff, pureDensityMatrix_mk, pureDensityMatrix_mk]
  exact sub_eq_zero.mp hΔ_zero

/-- Strict separation in dimension `3` (`n = 2`): there exists an 8-outcome qutrit POVM failing
density-matrix informational completeness (`IsInfoCompletePOVM`), yet satisfying
`IsPureInfoCompletePOVM` and inducing a non-degenerate projective metric `measurementDistL2`. -/
theorem exists_not_isInfoCompletePOVM_and_isPureInfoCompletePOVM :
    ∃ E : POVM (Fin 3) (Fin 8),
      ¬ IsInfoCompletePOVM E ∧ IsPureInfoCompletePOVM E ∧
        IsNonDegenerateDist (measurementDistL2 E) :=
  ⟨qutritCePOVM, not_isInfoCompletePOVM_qutritCePOVM, isPureInfoCompletePOVM_qutritCePOVM,
    (isNonDegenerateDist_measurementDistL2_iff qutritCePOVM).mpr
      isPureInfoCompletePOVM_qutritCePOVM⟩

/-- Refutation of the literal non-informational-completeness claim in dimension `3` (`ℂP²`):
it is false that every non-informationally-complete POVM fails non-degeneracy on pure rays. -/
theorem not_literal_nonInfoComplete_implies_degenerate :
    ¬ (∀ E : POVM (Fin 3) (Fin 8), ¬ IsInfoCompletePOVM E →
      ∃ p q : TauCeti.ComplexProjectiveSpace 2, p ≠ q ∧ measurementDistL2 E p q = 0) := by
  intro h
  obtain ⟨E, hnot, _, hnd⟩ := exists_not_isInfoCompletePOVM_and_isPureInfoCompletePOVM
  obtain ⟨p, q, hpq, h0⟩ := h E hnot
  exact hpq (((isNonDegenerateDist_def _).mp hnd p q).mp h0)

end InformationalCompletenessSeparation

end Papers.arxiv_2603_00406
