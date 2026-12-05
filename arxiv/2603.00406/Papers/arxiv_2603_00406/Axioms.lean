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

public import Papers.arxiv_2603_00406.Distances

/-!
# Fundamental Axioms and Hierarchy for Quantum-Inspired Distances

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Subsection 3.2):

1. **Fundamental axioms**: ray well-definedness (`IsRayWellDefinedOnVec`,
   `IsRayWellDefinedOnNeZero`, `proj_mk_phase_invariant`), unitary invariance
   (`IsUnitaryInvariantDist`), superposition sensitivity (`IsSuperpositionSensitive`), two-level
   geodesic additivity (`IsTwoLevelGeodesicAdditive`), entanglement awareness
   (`IsEntanglementAwareDist`), measurement contextuality (`measurementDistL2`,
   `IsMeasurementContextualDist`), and informational completeness (`IsInfoCompletePOVM`,
   `IsPureInfoCompletePOVM`).
2. **Quantum-inspired distance hierarchy**: `IsQuantumInspiredDist`, `IsQuantumInspiredMetric`,
   `IsEntanglementAwareQuantumDist`, and `IsMeasurementContextualQuantumDist`.

Immediate consequences, metric classification, and the dimension `≥ 3` informational-completeness
separation (Subsection 3.3) live in `Papers.«arxiv-2603.00406».AxiomConsequences`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), Subsection 3.2
(lines 652–847).

## Formalization notes

1. **Two-Level Geodesic Additivity (`main.tex`, `arXiv:2603.00406v1`, lines 710–719)**: The
   multiplicative overlap condition $|\langle\psi_1|\psi_3\rangle| =
   |\langle\psi_1|\psi_2\rangle|\,|\langle\psi_2|\psi_3\rangle|$ neither holds along
   Fubini–Study geodesics (`innerNorm_not_multiplicative_along_geodesic`) nor implies geodesic
   additivity of $d_{\mathrm{FS}}$ (`not_isLiteralOverlapMultiplicative_fubiniStudyDist`). The
   geometric condition along two-level geodesics is `IsTwoLevelGeodesicAdditive`.
2. **Informational completeness on density matrices vs. pure states (`main.tex`,
   `arXiv:2603.00406v1`, lines 787–809)**: Remark III.6 (`lines 803–809`) defines informational
   completeness (`IsInfoCompletePOVM`) via injectivity on all density matrices, whereas
   Axiom III.8 (`line 800`) states that non-informationally-complete
   POVMs fail non-degeneracy on pure rays (`∃ p ≠ q, d_M p q = 0`). These notions coincide for
   dimension `≤ 2` but diverge for dimension `≥ 3`, where pure-state informational completeness
   (`IsPureInfoCompletePOVM`) is the exact condition governing non-degeneracy of `measurementDistL2`
   (see `AxiomConsequences.lean`).
-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2603_00406

/-! ### 1. Fundamental Axioms -/

section FundamentalAxioms

/-- Ray well-definedness on Hilbert-space vectors: a distance on vectors is invariant under
independent global unit-modulus phase factors `c₁, c₂` (`‖c₁‖ = ‖c₂‖ = 1`). -/
def IsRayWellDefinedOnVec {ι : Type*}
    (d : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι → ℝ) : Prop :=
  ∀ (c₁ c₂ : ℂ), ‖c₁‖ = 1 → ‖c₂‖ = 1 → ∀ (ψ φ : EuclideanSpace ℂ ι),
    d (c₁ • ψ) (c₂ • φ) = d ψ φ

theorem isRayWellDefinedOnVec_def {ι : Type*}
    (d : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι → ℝ) :
    IsRayWellDefinedOnVec d ↔
      ∀ (c₁ c₂ : ℂ), ‖c₁‖ = 1 → ‖c₂‖ = 1 → ∀ (ψ φ : EuclideanSpace ℂ ι),
        d (c₁ • ψ) (c₂ • φ) = d ψ φ := by unfold IsRayWellDefinedOnVec; exact Iff.rfl

/-- Ray well-definedness on nonzero vectors: a distance on nonzero Hilbert-space vectors is
invariant under independent nonzero complex rescalings `c₁, c₂ ≠ 0`. -/
def IsRayWellDefinedOnNeZero {ι : Type*}
    (d : {ψ : EuclideanSpace ℂ ι // ψ ≠ 0} → {φ : EuclideanSpace ℂ ι // φ ≠ 0} → ℝ) : Prop :=
  ∀ (c₁ c₂ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (ψ φ : {v : EuclideanSpace ℂ ι // v ≠ 0}),
    d ⟨c₁ • ψ.1, smul_ne_zero hc₁ ψ.2⟩ ⟨c₂ • φ.1, smul_ne_zero hc₂ φ.2⟩ = d ψ φ

theorem isRayWellDefinedOnNeZero_def {ι : Type*}
    (d : {ψ : EuclideanSpace ℂ ι // ψ ≠ 0} → {φ : EuclideanSpace ℂ ι // φ ≠ 0} → ℝ) :
    IsRayWellDefinedOnNeZero d ↔
      ∀ (c₁ c₂ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
        (ψ φ : {v : EuclideanSpace ℂ ι // v ≠ 0}),
        d ⟨c₁ • ψ.1, smul_ne_zero hc₁ ψ.2⟩ ⟨c₂ • φ.1, smul_ne_zero hc₂ φ.2⟩ = d ψ φ := by
  unfold IsRayWellDefinedOnNeZero; exact Iff.rfl

theorem proj_mk_phase_invariant {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ)
    (c₁ c₂ : sphere (0 : ℂ) 1) (v w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    d (TauCeti.ComplexProjectiveSpace.mk n (c₁ • v))
        (TauCeti.ComplexProjectiveSpace.mk n (c₂ • w)) =
      d (TauCeti.ComplexProjectiveSpace.mk n v) (TauCeti.ComplexProjectiveSpace.mk n w) := by
  rw [TauCeti.ComplexProjectiveSpace.mk_smul, TauCeti.ComplexProjectiveSpace.mk_smul]

theorem proj_ofNeZero_scale_invariant {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {ψ φ : EuclideanSpace ℂ (Fin (n + 1))} (hψ : ψ ≠ 0) (hφ : φ ≠ 0) :
    d (TauCeti.ComplexProjectiveSpace.ofNeZero (c₁ • ψ) (smul_ne_zero hc₁ hψ))
        (TauCeti.ComplexProjectiveSpace.ofNeZero (c₂ • φ) (smul_ne_zero hc₂ hφ)) =
      d (TauCeti.ComplexProjectiveSpace.ofNeZero ψ hψ)
        (TauCeti.ComplexProjectiveSpace.ofNeZero φ hφ) := by
  rw [TauCeti.ComplexProjectiveSpace.ofNeZero_smul hc₁ hψ,
    TauCeti.ComplexProjectiveSpace.ofNeZero_smul hc₂ hφ]

theorem isRayWellDefinedOnNeZero_comp_ofNeZero {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) :
    IsRayWellDefinedOnNeZero (fun ψ φ : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} ↦
      d (TauCeti.ComplexProjectiveSpace.ofNeZero ψ.1 ψ.2)
        (TauCeti.ComplexProjectiveSpace.ofNeZero φ.1 φ.2)) :=
  fun _ _ hc₁ hc₂ ψ φ ↦ proj_ofNeZero_scale_invariant d hc₁ hc₂ ψ.2 φ.2

theorem isRayWellDefinedOnVec_transitionProb {ι : Type*} [Fintype ι] :
    IsRayWellDefinedOnVec (transitionProb (ι := ι)) := by
  intro c₁ c₂ hc₁ hc₂ ψ φ
  rw [transitionProb_def, transitionProb_def, inner_smul_left, inner_smul_right,
    norm_mul, norm_mul, RCLike.norm_conj, hc₁, hc₂, one_mul, one_mul]

/-- Unitary invariance on projective space: a projective distance `d` is invariant under the
diagonal action of the unitary group `U(n + 1)`. -/
def IsUnitaryInvariantDist {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (p q : TauCeti.ComplexProjectiveSpace n),
    d (U • p) (U • q) = d p q

theorem isUnitaryInvariantDist_def {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) :
    IsUnitaryInvariantDist d ↔
      ∀ (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (p q : TauCeti.ComplexProjectiveSpace n),
        d (U • p) (U • q) = d p q := by
  unfold IsUnitaryInvariantDist; exact Iff.rfl

theorem isUnitaryInvariantDist_fubiniStudyDist (n : ℕ) :
    IsUnitaryInvariantDist (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) :=
  TauCeti.ComplexProjectiveSpace.fubiniStudyDist_smul

theorem isUnitaryInvariantDist_chordalDist (n : ℕ) :
    IsUnitaryInvariantDist (TauCeti.ComplexProjectiveSpace.chordalDist (n := n)) :=
  TauCeti.ComplexProjectiveSpace.chordalDist_smul

theorem isUnitaryInvariantDist_buresDistPure (n : ℕ) :
    IsUnitaryInvariantDist (buresDistPure (n := n)) :=
  buresDistPure_smul

/-- A normalized superposition `α • v₁ + β • v₂` of orthogonal unit vectors has unit norm. -/
theorem norm_superposition_eq_one {ι : Type*} [Fintype ι] {v₁ v₂ : EuclideanSpace ℂ ι}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) {α β : ℂ}
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ‖α • v₁ + β • v₂‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  have hinner : ⟪α • v₁, β • v₂⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  rw [norm_add_sq (𝕜 := ℂ), hinner, map_zero, norm_smul, norm_smul, hv₁, hv₂]
  linarith

/-- A normalized superposition `α • v₁ + β • v₂` of orthogonal unit vectors is nonzero. -/
theorem superposition_ne_zero {ι : Type*} [Fintype ι] {v₁ v₂ : EuclideanSpace ℂ ι}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) {α β : ℂ}
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    α • v₁ + β • v₂ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_superposition_eq_one hv₁ hv₂ horth hnorm]; exact one_ne_zero)

/-- Superposition sensitivity: for orthogonal unit vectors `v₁, v₂` and normalized complex
combinations `α • v₁ + β • v₂` and `α' • v₁ + β' • v₂` (`‖α‖² + ‖β‖² = 1`,
`‖α'‖² + ‖β'‖² = 1`) representing distinct projective rays, `0 < d p q`. -/
def IsSuperpositionSensitive {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) : Prop :=
  ∀ {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (horth : ⟪v₁, v₂⟫_ℂ = 0) {α β α' β' : ℂ}
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (hnorm' : ‖α'‖ ^ 2 + ‖β'‖ ^ 2 = 1),
    TauCeti.ComplexProjectiveSpace.ofNeZero (α • v₁ + β • v₂)
        (superposition_ne_zero hv₁ hv₂ horth hnorm) ≠
      TauCeti.ComplexProjectiveSpace.ofNeZero (α' • v₁ + β' • v₂)
        (superposition_ne_zero hv₁ hv₂ horth hnorm') →
    0 < d
      (TauCeti.ComplexProjectiveSpace.ofNeZero (α • v₁ + β • v₂)
        (superposition_ne_zero hv₁ hv₂ horth hnorm))
      (TauCeti.ComplexProjectiveSpace.ofNeZero (α' • v₁ + β' • v₂)
        (superposition_ne_zero hv₁ hv₂ horth hnorm'))

theorem isSuperpositionSensitive_def {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) :
    IsSuperpositionSensitive d ↔
      ∀ {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
        (horth : ⟪v₁, v₂⟫_ℂ = 0) {α β α' β' : ℂ}
        (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (hnorm' : ‖α'‖ ^ 2 + ‖β'‖ ^ 2 = 1),
        TauCeti.ComplexProjectiveSpace.ofNeZero (α • v₁ + β • v₂)
            (superposition_ne_zero hv₁ hv₂ horth hnorm) ≠
          TauCeti.ComplexProjectiveSpace.ofNeZero (α' • v₁ + β' • v₂)
            (superposition_ne_zero hv₁ hv₂ horth hnorm') →
        0 < d
          (TauCeti.ComplexProjectiveSpace.ofNeZero (α • v₁ + β • v₂)
            (superposition_ne_zero hv₁ hv₂ horth hnorm))
          (TauCeti.ComplexProjectiveSpace.ofNeZero (α' • v₁ + β' • v₂)
            (superposition_ne_zero hv₁ hv₂ horth hnorm')) := by
  unfold IsSuperpositionSensitive; exact Iff.rfl

theorem isSuperpositionSensitive_of_isNonnegDist_isNonDegenerateDist {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ)
    (hnonneg : IsNonnegDist d) (hnondeg : IsNonDegenerateDist d) :
    IsSuperpositionSensitive d := by
  intro _ _ hv₁ hv₂ horth _ _ _ _ hnorm hnorm' hne
  exact lt_of_le_of_ne ((isNonnegDist_def d).mp hnonneg _ _)
    (fun h0 ↦ hne (((isNonDegenerateDist_def d).mp hnondeg _ _).mp h0.symm))

/-- Computational-basis projective POVM `{|m⟩⟨m|}` on `Fin (n + 1)`. -/
def computationalBasisPOVM (n : ℕ) : POVM (Fin (n + 1)) (Fin (n + 1)) where
  effect m := pureStateMat (EuclideanSpace.single m 1)
  posSemidef m := posSemidef_pureStateMat _
  sum_eq_one := by
    ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [pureStateMat_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro m _ hm; simp [hm.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp, grind =]
theorem computationalBasisPOVM_effect (n : ℕ) (m : Fin (n + 1)) :
    (computationalBasisPOVM n).effect m = pureStateMat (EuclideanSpace.single m 1) := by
  unfold computationalBasisPOVM; rfl

theorem bornProbPure_computationalBasisPOVM (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (m : Fin (n + 1)) :
    bornProbPure (computationalBasisPOVM n) (TauCeti.ComplexProjectiveSpace.mk n v) m =
      ‖v.1 m‖ ^ 2 := by
  rw [bornProbPure_def, pureDensityMatrix_mk, bornProb_pureStateMat]
  have hlin : ((computationalBasisPOVM n).effect m).toEuclideanLin v.1 =
      ⟪EuclideanSpace.single m (1 : ℂ), v.1⟫_ℂ • EuclideanSpace.single m (1 : ℂ) := by
    rw [computationalBasisPOVM_effect]; exact pureStateMat_mulVec _ _
  rw [hlin, inner_smul_right, ← inner_conj_symm (EuclideanSpace.single m (1 : ℂ)) v.1,
    EuclideanSpace.inner_single_right]
  dsimp only; rw [one_mul, RCLike.conj_mul, RCLike.norm_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Single-qubit plus state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
def ketPlus : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

theorem ketPlus_def : ketPlus =
    ((Real.sqrt 2 : ℂ)⁻¹) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
  unfold ketPlus; rfl

/-- Single-qubit minus state `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
def ketMinus : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)

theorem ketMinus_def : ketMinus =
    ((Real.sqrt 2 : ℂ)⁻¹) • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1) := by
  unfold ketMinus; rfl

private lemma inv_sqrt_two_norm_sq :
    ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 + ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

private lemma inv_sqrt_two_neg_norm_sq :
    ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 + ‖-((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = 1 := by
  rw [norm_neg]; exact inv_sqrt_two_norm_sq

theorem ketPlus_eq_superposition :
    ketPlus = ((Real.sqrt 2 : ℂ)⁻¹) • EuclideanSpace.single (0 : Fin 2) 1 +
      ((Real.sqrt 2 : ℂ)⁻¹) • EuclideanSpace.single (1 : Fin 2) 1 := by rw [ketPlus_def, smul_add]

theorem ketMinus_eq_superposition :
    ketMinus = ((Real.sqrt 2 : ℂ)⁻¹) • EuclideanSpace.single (0 : Fin 2) 1 +
      (-((Real.sqrt 2 : ℂ)⁻¹)) • EuclideanSpace.single (1 : Fin 2) 1 := by
  rw [ketMinus_def, smul_sub, sub_eq_add_neg, neg_smul]

theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [ketPlus_eq_superposition]
  exact norm_superposition_eq_one (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_right]) inv_sqrt_two_norm_sq

theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  rw [ketMinus_eq_superposition]
  exact norm_superposition_eq_one (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_right]) inv_sqrt_two_neg_norm_sq

theorem ketPlus_ne_zero : ketPlus ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_ketPlus]; exact one_ne_zero)

theorem ketMinus_ne_zero : ketMinus ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_ketMinus]; exact one_ne_zero)

/-- Projective ray `[+]` of `(|0⟩ + |1⟩) / √2` in `ComplexProjectiveSpace 1`. -/
def rayPlus : TauCeti.ComplexProjectiveSpace 1 :=
  TauCeti.ComplexProjectiveSpace.ofNeZero ketPlus ketPlus_ne_zero

theorem rayPlus_def :
    rayPlus = TauCeti.ComplexProjectiveSpace.ofNeZero ketPlus ketPlus_ne_zero := by
  unfold rayPlus; rfl

/-- Projective ray `[-]` of `(|0⟩ - |1⟩) / √2` in `ComplexProjectiveSpace 1`. -/
def rayMinus : TauCeti.ComplexProjectiveSpace 1 :=
  TauCeti.ComplexProjectiveSpace.ofNeZero ketMinus ketMinus_ne_zero

theorem rayMinus_def :
    rayMinus = TauCeti.ComplexProjectiveSpace.ofNeZero ketMinus ketMinus_ne_zero := by
  unfold rayMinus; rfl

theorem rayPlus_eq_mk :
    rayPlus = TauCeti.ComplexProjectiveSpace.mk 1
      ⟨ketPlus, mem_sphere_zero_iff_norm.mpr norm_ketPlus⟩ := by
  rw [rayPlus_def]
  exact TauCeti.ComplexProjectiveSpace.ofNeZero_coe_sphere
    ⟨ketPlus, mem_sphere_zero_iff_norm.mpr norm_ketPlus⟩

theorem rayMinus_eq_mk :
    rayMinus = TauCeti.ComplexProjectiveSpace.mk 1
      ⟨ketMinus, mem_sphere_zero_iff_norm.mpr norm_ketMinus⟩ := by
  rw [rayMinus_def]
  exact TauCeti.ComplexProjectiveSpace.ofNeZero_coe_sphere
    ⟨ketMinus, mem_sphere_zero_iff_norm.mpr norm_ketMinus⟩

theorem isOrthogonal_rayPlus_rayMinus :
    TauCeti.ComplexProjectiveSpace.IsOrthogonal rayPlus rayMinus := by
  rw [rayPlus_eq_mk, rayMinus_eq_mk, TauCeti.ComplexProjectiveSpace.isOrthogonal_mk_iff]
  simp [ketPlus, ketMinus, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    EuclideanSpace.single, PiLp.single_apply]

theorem rayPlus_ne_rayMinus : rayPlus ≠ rayMinus := isOrthogonal_rayPlus_rayMinus.ne

theorem bornProbPure_computationalBasisPOVM_rayPlus (m : Fin 2) :
    bornProbPure (computationalBasisPOVM 1) rayPlus m = 1 / 2 := by
  rw [rayPlus_eq_mk, bornProbPure_computationalBasisPOVM]
  fin_cases m <;> simp [ketPlus, EuclideanSpace.single,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem bornProbPure_computationalBasisPOVM_rayMinus (m : Fin 2) :
    bornProbPure (computationalBasisPOVM 1) rayMinus m = 1 / 2 := by
  rw [rayMinus_eq_mk, bornProbPure_computationalBasisPOVM]
  fin_cases m <;> simp [ketMinus, EuclideanSpace.single,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `|+⟩` and `|-⟩` produce identical computational-basis Born statistics `(1/2, 1/2)` yet are
strictly separated (`0 < d [+] [-]`) by every superposition-sensitive distance. -/
theorem superpositionSensitive_dist_rayPlus_rayMinus_pos
    {d : TauCeti.ComplexProjectiveSpace 1 → TauCeti.ComplexProjectiveSpace 1 → ℝ}
    (hd : IsSuperpositionSensitive d) :
    (∀ m : Fin 2, bornProbPure (computationalBasisPOVM 1) rayPlus m =
      bornProbPure (computationalBasisPOVM 1) rayMinus m) ∧
      0 < d rayPlus rayMinus := by
  refine ⟨fun m ↦ by
    rw [bornProbPure_computationalBasisPOVM_rayPlus, bornProbPure_computationalBasisPOVM_rayMinus],
    ?_⟩
  have horth : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ)⟫_ℂ = 0 := by
    simp [EuclideanSpace.inner_single_right]
  have hplus : rayPlus = TauCeti.ComplexProjectiveSpace.ofNeZero _
      (superposition_ne_zero (by simp) (by simp) horth inv_sqrt_two_norm_sq) := by
    rw [rayPlus_def]; congr 1; exact ketPlus_eq_superposition
  have hminus : rayMinus = TauCeti.ComplexProjectiveSpace.ofNeZero _
      (superposition_ne_zero (by simp) (by simp) horth inv_sqrt_two_neg_norm_sq) := by
    rw [rayMinus_def]; congr 1; exact ketMinus_eq_superposition
  rw [hplus, hminus]
  exact (isSuperpositionSensitive_def d).mp hd (by simp) (by simp) horth
    inv_sqrt_two_norm_sq inv_sqrt_two_neg_norm_sq
    (by rw [← hplus, ← hminus]; exact rayPlus_ne_rayMinus)

/-- Two-level geodesic additivity: a projective distance `d` is additive along every minimal
Fubini–Study geodesic segment (`d_FS(p, r) = d_FS(p, q) + d_FS(q, r)`). -/
def IsTwoLevelGeodesicAdditive {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) : Prop :=
  ∀ p q r : TauCeti.ComplexProjectiveSpace n,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist p r =
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q +
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist q r →
    d p r = d p q + d q r

theorem isTwoLevelGeodesicAdditive_def {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) :
    IsTwoLevelGeodesicAdditive d ↔
      ∀ p q r : TauCeti.ComplexProjectiveSpace n,
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p r =
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q +
            TauCeti.ComplexProjectiveSpace.fubiniStudyDist q r →
        d p r = d p q + d q r := by unfold IsTwoLevelGeodesicAdditive; exact Iff.rfl

theorem isTwoLevelGeodesicAdditive_fubiniStudyDist (n : ℕ) :
    IsTwoLevelGeodesicAdditive (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) :=
  fun _ _ _ h ↦ h

/-- Real-angle two-level geodesic vector `cos θ • v₁ + sin θ • v₂` in the span of orthogonal
unit vectors `v₁, v₂`. -/
def twoLevelGeodesicVec {n : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))) (θ : ℝ) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  (Real.cos θ : ℂ) • v₁ + (Real.sin θ : ℂ) • v₂

theorem twoLevelGeodesicVec_def {n : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))) (θ : ℝ) :
    twoLevelGeodesicVec v₁ v₂ θ = (Real.cos θ : ℂ) • v₁ + (Real.sin θ : ℂ) • v₂ := by
  unfold twoLevelGeodesicVec; rfl

private lemma cos_sin_norm_sq (θ : ℝ) :
    ‖(Real.cos θ : ℂ)‖ ^ 2 + ‖(Real.sin θ : ℂ)‖ ^ 2 = 1 := by
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq θ

theorem norm_twoLevelGeodesicVec_eq_one {n : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) (θ : ℝ) :
    ‖twoLevelGeodesicVec v₁ v₂ θ‖ = 1 := by
  rw [twoLevelGeodesicVec_def]
  exact norm_superposition_eq_one hv₁ hv₂ horth (cos_sin_norm_sq θ)

theorem twoLevelGeodesicVec_ne_zero {n : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) (θ : ℝ) :
    twoLevelGeodesicVec v₁ v₂ θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_twoLevelGeodesicVec_eq_one hv₁ hv₂ horth θ]; exact one_ne_zero)

/-- Projective ray `[cos θ • v₁ + sin θ • v₂]` tracing a two-level Fubini–Study geodesic. -/
def twoLevelGeodesicRay {n : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) (θ : ℝ) :
    TauCeti.ComplexProjectiveSpace n :=
  TauCeti.ComplexProjectiveSpace.mk n
    ⟨twoLevelGeodesicVec v₁ v₂ θ,
      mem_sphere_zero_iff_norm.mpr (norm_twoLevelGeodesicVec_eq_one hv₁ hv₂ horth θ)⟩

theorem twoLevelGeodesicRay_def {n : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) (θ : ℝ) :
    twoLevelGeodesicRay hv₁ hv₂ horth θ =
      TauCeti.ComplexProjectiveSpace.mk n
        ⟨twoLevelGeodesicVec v₁ v₂ θ,
          mem_sphere_zero_iff_norm.mpr (norm_twoLevelGeodesicVec_eq_one hv₁ hv₂ horth θ)⟩ := by
  unfold twoLevelGeodesicRay; rfl

theorem twoLevelGeodesicRay_eq_ofNeZero {n : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) (θ : ℝ) :
    twoLevelGeodesicRay hv₁ hv₂ horth θ =
      TauCeti.ComplexProjectiveSpace.ofNeZero (twoLevelGeodesicVec v₁ v₂ θ)
        (twoLevelGeodesicVec_ne_zero hv₁ hv₂ horth θ) := by
  rw [twoLevelGeodesicRay_def]
  exact (TauCeti.ComplexProjectiveSpace.ofNeZero_coe_sphere
    ⟨twoLevelGeodesicVec v₁ v₂ θ,
      mem_sphere_zero_iff_norm.mpr (norm_twoLevelGeodesicVec_eq_one hv₁ hv₂ horth θ)⟩).symm

theorem inner_twoLevelGeodesicVec {n : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) (θ₁ θ₂ : ℝ) :
    ⟪twoLevelGeodesicVec v₁ v₂ θ₁, twoLevelGeodesicVec v₁ v₂ θ₂⟫_ℂ =
      (Real.cos (θ₂ - θ₁) : ℂ) := by
  have h11 : ⟪v₁, v₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₁]; norm_num
  have h22 : ⟪v₂, v₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₂]; norm_num
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  rw [twoLevelGeodesicVec_def, twoLevelGeodesicVec_def, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    h11, horth, h21, h22]
  simp only [Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Real.cos_sub]
  congr 1; ring

theorem innerNorm_twoLevelGeodesicRay {n : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) {θ₁ θ₂ : ℝ}
    (h12 : θ₁ ≤ θ₂) (hpi : θ₂ - θ₁ ≤ Real.pi / 2) :
    TauCeti.ComplexProjectiveSpace.innerNorm
        (twoLevelGeodesicRay hv₁ hv₂ horth θ₁)
        (twoLevelGeodesicRay hv₁ hv₂ horth θ₂) =
      Real.cos (θ₂ - θ₁) := by
  rw [twoLevelGeodesicRay_def, twoLevelGeodesicRay_def,
    TauCeti.ComplexProjectiveSpace.innerNorm_mk, inner_twoLevelGeodesicVec hv₁ hv₂ horth,
    Complex.norm_real, Real.norm_of_nonneg]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩

theorem fubiniStudyDist_twoLevelGeodesicRay {n : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) {θ₁ θ₂ : ℝ}
    (h12 : θ₁ ≤ θ₂) (hpi : θ₂ - θ₁ ≤ Real.pi / 2) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist
        (twoLevelGeodesicRay hv₁ hv₂ horth θ₁)
        (twoLevelGeodesicRay hv₁ hv₂ horth θ₂) =
      θ₂ - θ₁ := by
  rw [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def,
    innerNorm_twoLevelGeodesicRay hv₁ hv₂ horth h12 hpi,
    Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]

theorem fubiniStudyDist_twoLevelGeodesicRay_additive {n : ℕ}
    {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0)
    {θ₁ θ₂ θ₃ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃) (h3 : θ₃ ≤ Real.pi / 2) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist
        (twoLevelGeodesicRay hv₁ hv₂ horth θ₁)
        (twoLevelGeodesicRay hv₁ hv₂ horth θ₃) =
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist
          (twoLevelGeodesicRay hv₁ hv₂ horth θ₁)
          (twoLevelGeodesicRay hv₁ hv₂ horth θ₂) +
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist
          (twoLevelGeodesicRay hv₁ hv₂ horth θ₂)
          (twoLevelGeodesicRay hv₁ hv₂ horth θ₃) := by
  rw [fubiniStudyDist_twoLevelGeodesicRay hv₁ hv₂ horth (h12.trans h23) (by linarith),
    fubiniStudyDist_twoLevelGeodesicRay hv₁ hv₂ horth h12 (by linarith),
    fubiniStudyDist_twoLevelGeodesicRay hv₁ hv₂ horth h23 (by linarith)]
  ring

/-- Literal multiplicative-overlap condition
`|⟨ψ₁|ψ₃⟩| = |⟨ψ₁|ψ₂⟩| · |⟨ψ₂|ψ₃⟩| ⟹ d(1, 3) = d(1, 2) + d(2, 3)`. -/
def IsLiteralOverlapMultiplicative {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) : Prop :=
  ∀ p q r : TauCeti.ComplexProjectiveSpace n,
    TauCeti.ComplexProjectiveSpace.innerNorm p r =
      TauCeti.ComplexProjectiveSpace.innerNorm p q *
        TauCeti.ComplexProjectiveSpace.innerNorm q r →
    d p r = d p q + d q r

theorem isLiteralOverlapMultiplicative_def {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) :
    IsLiteralOverlapMultiplicative d ↔
      ∀ p q r : TauCeti.ComplexProjectiveSpace n,
        TauCeti.ComplexProjectiveSpace.innerNorm p r =
          TauCeti.ComplexProjectiveSpace.innerNorm p q *
            TauCeti.ComplexProjectiveSpace.innerNorm q r →
        d p r = d p q + d q r := by
  unfold IsLiteralOverlapMultiplicative; exact Iff.rfl

/-- Erratum counterexample (part 1): along the Fubini–Study geodesic `γ(θ) = cos θ |0⟩ + sin θ |1⟩`
in `ℂP¹` at `θ₁ = 0`, `θ₂ = π/4`, `θ₃ = π/2`, `fubiniStudyDist` is additive whereas `innerNorm`
is not multiplicative (`0 ≠ 1/2`). -/
theorem innerNorm_not_multiplicative_along_geodesic :
    let hv₁ : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp
    let hv₂ : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ = 1 := by simp
    let horth : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ)⟫_ℂ = 0 := by
      simp [EuclideanSpace.inner_single_right]
    let p := twoLevelGeodesicRay hv₁ hv₂ horth 0
    let q := twoLevelGeodesicRay hv₁ hv₂ horth (Real.pi / 4)
    let r := twoLevelGeodesicRay hv₁ hv₂ horth (Real.pi / 2)
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist p r =
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q +
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist q r ∧
      TauCeti.ComplexProjectiveSpace.innerNorm p r ≠
        TauCeti.ComplexProjectiveSpace.innerNorm p q *
          TauCeti.ComplexProjectiveSpace.innerNorm q r := by
  intro hv₁ hv₂ horth p q r
  have hpi := Real.pi_pos
  refine ⟨fubiniStudyDist_twoLevelGeodesicRay_additive hv₁ hv₂ horth
    le_rfl (by linarith) (by linarith) le_rfl, ?_⟩
  rw [innerNorm_twoLevelGeodesicRay hv₁ hv₂ horth (by linarith) (by linarith),
    innerNorm_twoLevelGeodesicRay hv₁ hv₂ horth (by linarith) (by linarith),
    innerNorm_twoLevelGeodesicRay hv₁ hv₂ horth (by linarith) (by linarith),
    sub_zero, sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring,
    Real.cos_pi_div_two, Real.cos_pi_div_four]
  norm_num

/-- Erratum counterexample (part 2): `fubiniStudyDist` on `ℂP¹` fails
`IsLiteralOverlapMultiplicative` on `q = [e₀]`, `p = [(e₀ + e₁)/√2]`,
`r = [(e₀ + (-1/2 + i√3/2)e₁)/√2]`, where `|⟨p|r⟩| = |⟨p|q⟩|·|⟨q|r⟩| = 1/2` while
`d_FS(p, r) = π/3 ≠ π/2 = d_FS(p, q) + d_FS(q, r)`. -/
theorem not_isLiteralOverlapMultiplicative_fubiniStudyDist :
    ¬ IsLiteralOverlapMultiplicative (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := 1)) := by
  intro hmult
  let ω : ℂ := -1 / 2 + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  have hω_norm : ‖ω‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [ω, Complex.normSq_apply]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hω_norm1 : ‖ω‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hω_norm, one_pow])
  have h1ω_norm : ‖1 + ω‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← Complex.normSq_eq_norm_sq, one_pow]; simp [ω, Complex.normSq_apply]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let ψr : EuclideanSpace ℂ (Fin 2) :=
    ((Real.sqrt 2 : ℂ)⁻¹) • EuclideanSpace.single (0 : Fin 2) 1 +
      (((Real.sqrt 2 : ℂ)⁻¹) * ω) • EuclideanSpace.single (1 : Fin 2) 1
  have hψr_norm : ‖ψr‖ = 1 :=
    norm_superposition_eq_one (by simp) (by simp)
      (by simp [EuclideanSpace.inner_single_right])
      (by rw [norm_mul, hω_norm1, mul_one]; exact inv_sqrt_two_norm_sq)
  let q : TauCeti.ComplexProjectiveSpace 1 := TauCeti.ComplexProjectiveSpace.basePoint 1
  let p : TauCeti.ComplexProjectiveSpace 1 := rayPlus
  let r : TauCeti.ComplexProjectiveSpace 1 :=
    TauCeti.ComplexProjectiveSpace.mk 1 ⟨ψr, mem_sphere_zero_iff_norm.mpr hψr_norm⟩
  have hq : q = TauCeti.ComplexProjectiveSpace.mk 1 ⟨EuclideanSpace.single 0 1, by simp⟩ :=
    TauCeti.ComplexProjectiveSpace.basePoint_def 1
  have hpq_in : TauCeti.ComplexProjectiveSpace.innerNorm p q = (Real.sqrt 2)⁻¹ := by
    dsimp [p]; rw [rayPlus_eq_mk, hq, TauCeti.ComplexProjectiveSpace.innerNorm_mk]
    simp [ketPlus, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      EuclideanSpace.single, PiLp.single_apply, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hqr_in : TauCeti.ComplexProjectiveSpace.innerNorm q r = (Real.sqrt 2)⁻¹ := by
    rw [hq, TauCeti.ComplexProjectiveSpace.innerNorm_mk]
    simp [ψr, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.single, PiLp.single_apply, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hpr_in : TauCeti.ComplexProjectiveSpace.innerNorm p r = 1 / 2 := by
    dsimp [p]; rw [rayPlus_eq_mk, TauCeti.ComplexProjectiveSpace.innerNorm_mk]
    have hinner : ⟪ketPlus, ψr⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * (1 + ω) := by
      have h00 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single 0 1⟫_ℂ = 1 := by
        simp
      have h11 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single 1 1⟫_ℂ = 1 := by
        simp
      have h01 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single 1 1⟫_ℂ = 0 := by
        simp [EuclideanSpace.inner_single_right]
      have h10 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single 0 1⟫_ℂ = 0 := by
        simp [EuclideanSpace.inner_single_right]
      rw [ketPlus_eq_superposition]; dsimp [ψr]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_smul_right, h00, h01, h10, h11]
      simp only [map_inv₀, Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
      calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
            (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ω)
          = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (1 + ω) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) * (1 + ω) := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), h1ω_norm, mul_one]
  have hfs := (isLiteralOverlapMultiplicative_def _).mp hmult p q r (by
    rw [hpr_in, hpq_in, hqr_in, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num)
  have hcos4 : (Real.sqrt 2)⁻¹ = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sqrt_div_self]
  have hpq_fs : TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q = Real.pi / 4 := by
    rw [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def, hpq_in, hcos4,
      Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hqr_fs : TauCeti.ComplexProjectiveSpace.fubiniStudyDist q r = Real.pi / 4 := by
    rw [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def, hqr_in, hcos4,
      Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hcos := congrArg Real.cos hfs
  rw [TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist, hpr_in, hpq_fs, hqr_fs,
    show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two] at hcos
  norm_num at hcos

/-- Entanglement awareness: on a bipartite projective state space `ℂP^{(m+1)(n+1)-1}`, there
exist two states with identical reduced density matrices on both subsystems `A` and `B` yet
strictly positive distance `0 < d p q`. -/
def IsEntanglementAwareDist (m n : ℕ)
    (d : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1) →
      TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1) → ℝ) : Prop :=
  ∃ p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1),
    reducedDensityLeft m n p = reducedDensityLeft m n q ∧
      reducedDensityRight m n p = reducedDensityRight m n q ∧
      0 < d p q

theorem isEntanglementAwareDist_def (m n : ℕ)
    (d : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1) →
      TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1) → ℝ) :
    IsEntanglementAwareDist m n d ↔
      ∃ p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1),
        reducedDensityLeft m n p = reducedDensityLeft m n q ∧
          reducedDensityRight m n p = reducedDensityRight m n q ∧
          0 < d p q := by unfold IsEntanglementAwareDist; exact Iff.rfl

/-- Operational `L²` measurement distance `d_E(p, q) = √(∑ m, (p_E(p, m) - p_E(q, m))²)` induced
by a POVM `E`. -/
def measurementDistL2 {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) : ℝ :=
  Real.sqrt (∑ m : α, (bornProbPure E p m - bornProbPure E q m) ^ 2)

theorem measurementDistL2_def {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    measurementDistL2 E p q = Real.sqrt (∑ m : α, (bornProbPure E p m - bornProbPure E q m) ^ 2)
  := by unfold measurementDistL2; rfl

/-- Measurement contextuality: relative to a POVM `E`, the distance `d` depends only on the
induced Born probability distributions `m ↦ bornProbPure E p m`, and vanishes precisely when `p`
and `q` produce identical Born statistics under `E`. -/
def IsMeasurementContextualDist {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α)
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) : Prop :=
  (∀ p q p' q', (∀ m, bornProbPure E p m = bornProbPure E p' m) →
    (∀ m, bornProbPure E q m = bornProbPure E q' m) → d p q = d p' q') ∧
  (∀ p q, d p q = 0 ↔ ∀ m, bornProbPure E p m = bornProbPure E q m)

theorem isMeasurementContextualDist_def {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α)
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) :
    IsMeasurementContextualDist E d ↔
      (∀ p q p' q', (∀ m, bornProbPure E p m = bornProbPure E p' m) →
        (∀ m, bornProbPure E q m = bornProbPure E q' m) → d p q = d p' q') ∧
      (∀ p q, d p q = 0 ↔ ∀ m, bornProbPure E p m = bornProbPure E q m) := by
  unfold IsMeasurementContextualDist; exact Iff.rfl

/-- Informational completeness of a POVM `E` on density matrices. -/
def IsInfoCompletePOVM {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : POVM ι α) : Prop :=
  ∀ ρ σ : Matrix ι ι ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
    (∀ m, bornProb E ρ m = bornProb E σ m) → ρ = σ

theorem isInfoCompletePOVM_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : POVM ι α) :
    IsInfoCompletePOVM E ↔
      ∀ ρ σ : Matrix ι ι ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
        (∀ m, bornProb E ρ m = bornProb E σ m) → ρ = σ := by
  unfold IsInfoCompletePOVM; exact Iff.rfl

/-- Pure-state informational completeness of a POVM `E` on projective rays. -/
def IsPureInfoCompletePOVM {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) : Prop :=
  ∀ p q : TauCeti.ComplexProjectiveSpace n,
    (∀ m, bornProbPure E p m = bornProbPure E q m) → p = q

theorem isPureInfoCompletePOVM_def {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) :
    IsPureInfoCompletePOVM E ↔
      ∀ p q : TauCeti.ComplexProjectiveSpace n,
        (∀ m, bornProbPure E p m = bornProbPure E q m) → p = q := by
  unfold IsPureInfoCompletePOVM; exact Iff.rfl

theorem isPureInfoCompletePOVM_of_isInfoCompletePOVM {n : ℕ} {α : Type*} [Fintype α]
    {E : POVM (Fin (n + 1)) α} (hE : IsInfoCompletePOVM E) :
    IsPureInfoCompletePOVM E := by
  intro p q hpq
  exact pureDensityMatrix_eq_iff.mp
    ((isInfoCompletePOVM_def E).mp hE _ _ (isDensityMatrix_pureDensityMatrix p)
      (isDensityMatrix_pureDensityMatrix q) (fun m ↦ by simpa only [bornProbPure_def] using hpq m))

end FundamentalAxioms

/-! ### 2. Quantum-Inspired Distance Hierarchy -/

section QuantumInspiredHierarchy

/-- Quantum-inspired distance function: a nonnegative function on projective states
(automatically ray well-defined on `ComplexProjectiveSpace n`) satisfying unitary invariance and
superposition sensitivity. -/
def IsQuantumInspiredDist {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) : Prop :=
  IsNonnegDist d ∧ IsUnitaryInvariantDist d ∧ IsSuperpositionSensitive d

theorem isQuantumInspiredDist_def {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) :
    IsQuantumInspiredDist d ↔
      IsNonnegDist d ∧ IsUnitaryInvariantDist d ∧ IsSuperpositionSensitive d := by
  unfold IsQuantumInspiredDist; exact Iff.rfl

/-- Quantum-inspired metric: a quantum-inspired distance function satisfying non-degeneracy and
the triangle inequality. -/
def IsQuantumInspiredMetric {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) : Prop :=
  IsQuantumInspiredDist d ∧ IsNonDegenerateDist d ∧ IsTriangleDist d

theorem isQuantumInspiredMetric_def {n : ℕ}
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) :
    IsQuantumInspiredMetric d ↔
      IsQuantumInspiredDist d ∧ IsNonDegenerateDist d ∧ IsTriangleDist d := by
  unfold IsQuantumInspiredMetric; exact Iff.rfl

/-- Entanglement-aware quantum distance: a quantum-inspired distance on a bipartite state space
that is entanglement-aware. -/
def IsEntanglementAwareQuantumDist (m n : ℕ)
    (d : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1) →
      TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1) → ℝ) : Prop :=
  IsQuantumInspiredDist d ∧ IsEntanglementAwareDist m n d

theorem isEntanglementAwareQuantumDist_def (m n : ℕ)
    (d : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1) →
      TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1) → ℝ) :
    IsEntanglementAwareQuantumDist m n d ↔
      IsQuantumInspiredDist d ∧ IsEntanglementAwareDist m n d := by
  unfold IsEntanglementAwareQuantumDist; exact Iff.rfl

/-- Measurement-contextual quantum distance: a quantum-inspired distance that is
measurement-contextual relative to a POVM `E`. -/
def IsMeasurementContextualQuantumDist {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α)
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) : Prop :=
  IsQuantumInspiredDist d ∧ IsMeasurementContextualDist E d

theorem isMeasurementContextualQuantumDist_def {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α)
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) :
    IsMeasurementContextualQuantumDist E d ↔
      IsQuantumInspiredDist d ∧ IsMeasurementContextualDist E d := by
  unfold IsMeasurementContextualQuantumDist; exact Iff.rfl

end QuantumInspiredHierarchy

end Papers.arxiv_2603_00406
