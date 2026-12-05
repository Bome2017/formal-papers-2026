module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiheng Zhang and Jingwei Hu, "A Separable and Asymptotic-Preserving Dynamical Low-Rank Method
for the Vlasov-Poisson-Fokker-Planck System", arXiv:2601.11900, DOI 10.1051/m2an/2026047,
https://arxiv.org/abs/2601.11900. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2601_11900.ContinuousVPFP

/-!
# Concrete Continuous DLR Witness on [0, 1]

Concrete inhabitation witness under standard Lean axioms for the continuous dynamical low-rank
(DLR) and K--S--L evolution predicates from Section 2 of `revised.tex` (`arXiv:2601.11900v2`),
evaluated on `unitInterval1D` at a stationary spatially uniform local Maxwellian equilibrium.

## Main declarations

* `continuous_dlr_witness`: concrete `unitInterval1D` inhabitation of `IsProjectedDLR`,
  `IsContinuousKStep`, `IsContinuousSStep`, and `IsContinuousLStep`.
-/

public section

namespace Papers.arxiv_2601_11900

/-- **Concrete inhabitation of continuous DLR evolution predicates** (`IsProjectedDLR`,
`IsContinuousKStep`, `IsContinuousSStep`, `IsContinuousLStep`) on `unitInterval1D` for a
stationary spatially uniform Maxwellian state. -/
theorem continuous_dlr_witness (t : ℝ) :
    let E₁ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let V0 : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ localMaxwellian E₁
    let K0 : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 1
    let S0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let L0 : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ localMaxwellian E₁
    let f0 : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ _ ↦ localMaxwellian E₁
    IsProjectedDLR unitInterval1D f0 (fun _ ↦ K0 0) (fun _ ↦ V0) (fun _ _ ↦ E₁) 1 t ∧
      IsContinuousKStep K0 V0 (fun _ ↦ E₁) 1 t ∧
      IsContinuousSStep unitInterval1D (K0 0) S0 V0 (fun _ ↦ E₁) 1 t ∧
      IsContinuousLStep unitInterval1D (K0 0) L0 (fun _ ↦ E₁) 1 t := by
  intro E₁ V0 K0 S0 L0 f0
  have hL0 : ∀ w, fokkerPlanckMaxwellianOp (localMaxwellian E₁) (localMaxwellian E₁) w = 0 :=
    fun w ↦ by simpa using fokkerPlanckMaxwellianOp_mul_localMaxwellian E₁ 1 w
  have hAdv0 : ∀ y w, advectionOp (f0 t) y w = 0 := fun y w ↦ by
    rw [advectionOp_def]
    have hconst : (fun z : EuclideanSpace ℝ (Fin 1) ↦ f0 t z w) = fun _ ↦ localMaxwellian E₁ w :=
      rfl
    rw [hconst, gradient_fun_const', inner_zero_right, neg_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isProjectedDLR_def]
    intro y w
    rw [deriv_const t (localMaxwellian E₁ w)]
    have hrhs : (fun z u ↦ advectionOp (f0 t) z u +
        (1 : ℝ)⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian E₁) (f0 t z) u) =
        fun _ _ ↦ (0 : ℝ) := by
      ext z u
      rw [hAdv0 z u, hL0 u, mul_zero, add_zero]
    rw [hrhs, contTangentProj_def]
    simp [projVPhase_def, projBasisV_def, projXVPhase_def, projXPhase_def, projBasisX_def,
      velInner_def, phaseInner_def, spatialInner_def]
  · rw [isContinuousKStep_def]
    intro j y
    rw [deriv_const t (1 : ℝ)]
    have hkf : kFormExpansion (K0 t) V0 = f0 t := by
      ext z u
      simp [kFormExpansion_def, K0, V0, f0]
    rw [hkf]
    have hrhs : (fun u ↦ advectionOp (f0 t) y u +
        (1 : ℝ)⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian E₁) (f0 t y) u) =
        fun _ ↦ (0 : ℝ) := by
      ext u
      rw [hAdv0 y u, hL0 u, mul_zero, add_zero]
    rw [hrhs]
    simp [velInner_def]
  · rw [isContinuousSStep_def]
    intro i j
    rw [show (fun s ↦ S0 s i j) = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j from rfl,
      deriv_const t ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j)]
    have hlr : lowRankExpansion (K0 0) (S0 t) V0 = f0 t := by
      ext z u
      simp [lowRankExpansion_def, K0, S0, V0, f0]
    rw [hlr]
    have hrhs : (fun z u ↦ advectionOp (f0 t) z u +
        (1 : ℝ)⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian E₁) (f0 t z) u) =
        fun _ _ ↦ (0 : ℝ) := by
      ext z u
      rw [hAdv0 z u, hL0 u, mul_zero, add_zero]
    rw [hrhs]
    simp [phaseInner_def]
  · rw [isContinuousLStep_def]
    intro i w
    rw [deriv_const t (localMaxwellian E₁ w)]
    have hlf : lFormExpansion (K0 0) (L0 t) = f0 t := by
      ext z u
      simp [lFormExpansion_def, K0, L0, f0]
    rw [hlf]
    have hrhs : (fun z ↦ advectionOp (f0 t) z w +
        (1 : ℝ)⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian E₁) (f0 t z) w) =
        fun _ ↦ (0 : ℝ) := by
      ext z
      rw [hAdv0 z w, hL0 w, mul_zero, add_zero]
    rw [hrhs]
    simp [spatialInner_def]

end Papers.arxiv_2601_11900
