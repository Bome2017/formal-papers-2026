module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.MassIdentity
public import Papers.arxiv_2608_21053.PositivityCriterion
public import Papers.arxiv_2608_21053.TransportConstruction

/-!
# Counterexample to the Bounded Mass Property (`arXiv:2608.21053`)

Main theorem (`\cref{thm:main}`) showing that the compact Hopf threefold
`X = (ℂ³ \ {0}) / ⟨z ↦ e⁻¹ z⟩` carries a smooth Hermitian form `ω₀` and smooth test potentials
`φ_j ∈ C^∞(X, ℝ)` such that `ω₀ + dd^c φ_j > 0` and `∫_X (ω₀ + dd^c φ_j)^3 → +∞`, whence
`\overline{\mathrm{vol}}(ω₀) = +∞` and `X` does not satisfy the bounded mass property,
completing the formalization of Mingchen Xia and Kewei Zhang, *"A counterexample to the bounded
mass property"* (`arXiv:2608.21053`).

## Main declarations

- `exists_unbounded_mass_sequence_ω₀`: produces `φ : ℕ → C^∞(X, ℝ)` with
  `(ω₀.perturbedForm (φ j)).IsHermitian` and `∫_X (ω₀ + dd^c φ_j)^3 → +∞`.
- `upperVolume_ω₀_eq_top`: proof that `upperVolume (Module.finrank_fin_fun ℂ) ω₀ = ⊤`.
- `not_hasBoundedMassProperty_hopfThreefold`: proof that `HopfThreefold` fails
  `HasBoundedMassProperty`.
- `thm_main`: full statement of `\cref{thm:main}`.

## Source correspondence & errata

- Compiled source `main.tex` (`arXiv:2608.21053`), §§1, 4:
  `\cref{thm:main}`, `\eqref{eq:upper-volume}`. Errata: None.
-/

public section

noncomputable section

open Filter Projectivization Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace Papers.arxiv_2608_21053

/-- Sequence of smooth Hermitian-preserving test potentials on `HopfThreefold` whose
Monge–Ampère masses `∫_X (ω₀ + dd^c φ_j)^3` diverge to `+∞`. -/
theorem exists_unbounded_mass_sequence_ω₀ :
    ∃ φ : ℕ → C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ j : ℕ, (ω₀.perturbedForm (φ j)).IsHermitian (Fin 3 → ℂ)) ∧
      Tendsto (fun j : ℕ ↦
        integralTopForm hopfOrientation ((ω₀.perturbedForm (φ j)).wedgePow 3).1)
        atTop atTop := by
  classical
  obtain ⟨η₀, hη₀_mem, hV_prop, htend⟩ := prop_transport
  have hη₀_pos : 0 < η₀ := hη₀_mem.1
  let ηSeq : ℕ → ℝ := fun j ↦ (η₀ / 2) / ((j : ℝ) + 1)
  have hηSeq_mem (j : ℕ) : ηSeq j ∈ Set.Ioo 0 η₀ := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    refine ⟨div_pos (half_pos hη₀_pos) (by positivity), ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hηSeq_tendsto : Tendsto ηSeq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun j ↦ (hηSeq_mem j).1)
    have hden : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  let V_ext (j : ℕ) : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯ :=
    extendRadialFiberPotential (VTransport (ηSeq j))
      (hV_prop (ηSeq j) (hηSeq_mem j)).1
      (hV_prop (ηSeq j) (hηSeq_mem j)).2.1
      (hV_prop (ηSeq j) (hηSeq_mem j)).2.2.1
  have hHerm (j : ℕ) : (ω₀.perturbedForm (V_ext j)).IsHermitian (Fin 3 → ℂ) :=
    (isHermitian_perturbedForm_extendRadialFiberPotential (VTransport (ηSeq j))
      (hV_prop (ηSeq j) (hηSeq_mem j)).1
      (hV_prop (ηSeq j) (hηSeq_mem j)).2.1
      (hV_prop (ηSeq j) (hηSeq_mem j)).2.2.1).mpr (hV_prop (ηSeq j) (hηSeq_mem j)).2.2.2
  let E_low : ℝ → ℝ := fun η ↦ sInf {e : ℝ | ∃ x ≤ (-3 : ℝ),
    e = fiberIntegral fun w ↦ ‖fiberDel (VTransport η x) w‖ ^ 2}
  have hE_eq (j : ℕ) (ξ : Fin 2 → ℂ) (hξ_ball : ξ ∈ baseBall) :
      E_low (ηSeq j) = hopfFiberEnergy (V_ext j) ((affineChart (K := ℂ) 0).symm ξ) := by
    have hη_0 : 0 < ηSeq j := (hηSeq_mem j).1
    have hη_1 : ηSeq j < 1 / 10 := (hηSeq_mem j).2.trans hη₀_mem.2
    have hset : {e : ℝ | ∃ x ≤ (-3 : ℝ),
        e = fiberIntegral fun w ↦ ‖fiberDel (VTransport (ηSeq j) x) w‖ ^ 2} =
        {fiberIntegral fun w ↦ ‖fiberDel (fiberPotential (ηSeq j) (epsParam (ηSeq j))) w‖ ^ 2} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx3, rfl⟩
        congr 1; ext w
        have hfn : VTransport (ηSeq j) x = fiberPotential (ηSeq j) (epsParam (ηSeq j)) :=
          funext fun u ↦ VTransport_eq_fiberPotential_of_le_neg_two hη_0 hη_1 (by linarith) u
        rw [hfn]
      · rintro rfl
        refine ⟨-3, le_rfl, ?_⟩
        congr 1; ext w
        have hfn : VTransport (ηSeq j) (-3) = fiberPotential (ηSeq j) (epsParam (ηSeq j)) :=
          funext fun u ↦ VTransport_eq_fiberPotential_of_le_neg_two hη_0 hη_1 (by norm_num) u
        rw [hfn]
    have hE_val : E_low (ηSeq j) = fiberIntegral fun w ↦
        ‖fiberDel (fiberPotential (ηSeq j) (epsParam (ηSeq j))) w‖ ^ 2 := by
      dsimp only [E_low]; rw [hset, csInf_singleton]
    rw [hE_val, hopfFiberEnergy_affineChart_symm]
    congr 1; ext w
    have hfn : (fun u ↦ V_ext j (hopfTrivMap (ξ, u))) =
        fiberPotential (ηSeq j) (epsParam (ηSeq j)) := by
      ext u
      by_cases hξ0 : ξ = 0
      · subst hξ0
        have hx_neg2 : ∀ x ≤ (-2 : ℝ), ∀ w',
            VTransport (ηSeq j) x w' = VTransport (ηSeq j) (-2) w' := fun x hx w' ↦ by
          rw [VTransport_eq_fiberPotential_of_le_neg_two hη_0 hη_1 hx w',
            VTransport_eq_fiberPotential_of_le_neg_two hη_0 hη_1 le_rfl w']
        rw [extendRadialFiberPotential_apply_zero (VTransport (ηSeq j))
          (hV_prop (ηSeq j) (hηSeq_mem j)).1
          (hV_prop (ηSeq j) (hηSeq_mem j)).2.1
          (hV_prop (ηSeq j) (hηSeq_mem j)).2.2.1 hx_neg2 u,
          VTransport_eq_fiberPotential_of_le_neg_two hη_0 hη_1 le_rfl u]
      · have hpos : 0 < ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 := (xiNormSq_pos_iff ξ).mpr hξ0
        rw [baseBall_def] at hξ_ball
        have hx_lt : Real.log (‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2) < -3 :=
          (Real.log_lt_iff_lt_exp hpos).mpr hξ_ball
        rw [extendRadialFiberPotential_apply_ne (VTransport (ηSeq j))
          (hV_prop (ηSeq j) (hηSeq_mem j)).1
          (hV_prop (ηSeq j) (hηSeq_mem j)).2.1
          (hV_prop (ηSeq j) (hηSeq_mem j)).2.2.1 hξ0 u,
          VTransport_eq_fiberPotential_of_le_neg_two hη_0 hη_1 (by linarith) u]
    rw [hfn]
  have hmass_low (j : ℕ) :
      integralTopForm hopfOrientation (ω₀.wedgePow 3).1 +
          (12 * Real.pi * ∫ ξ in baseBall, fsAffineDensity ξ) * E_low (ηSeq j) ≤
        integralTopForm hopfOrientation ((ω₀.perturbedForm (V_ext j)).wedgePow 3).1 := by
    have hle := mul_setIntegral_baseBall_le_integralTopForm_perturbedForm_ω₀ (V_ext j)
      fun ξ hξ ↦ (hE_eq j ξ hξ).le
    calc integralTopForm hopfOrientation (ω₀.wedgePow 3).1 +
          (12 * Real.pi * ∫ ξ in baseBall, fsAffineDensity ξ) * E_low (ηSeq j)
        = integralTopForm hopfOrientation (ω₀.wedgePow 3).1 +
            12 * Real.pi * (E_low (ηSeq j) * ∫ ξ in baseBall, fsAffineDensity ξ) := by ring
      _ ≤ integralTopForm hopfOrientation ((ω₀.perturbedForm (V_ext j)).wedgePow 3).1 := hle
  have hcoef_pos : 0 < 12 * Real.pi * ∫ ξ in baseBall, fsAffineDensity ξ :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) setIntegral_baseBall_fsAffineDensity_pos
  have hlow_tendsto : Tendsto (fun j : ℕ ↦
      integralTopForm hopfOrientation (ω₀.wedgePow 3).1 +
        (12 * Real.pi * ∫ ξ in baseBall, fsAffineDensity ξ) * E_low (ηSeq j)) atTop atTop :=
    tendsto_const_nhds.add_atTop ((htend.comp hηSeq_tendsto).const_mul_atTop hcoef_pos)
  exact ⟨V_ext, hHerm, tendsto_atTop_mono hmass_low hlow_tendsto⟩

/-- The upper Monge–Ampère volume of `ω₀` on `HopfThreefold` equals `+∞`
(`\overline{\mathrm{vol}}(ω₀) = +∞`). -/
theorem upperVolume_ω₀_eq_top :
    upperVolume (Module.finrank_fin_fun ℂ) ω₀ = ⊤ := by
  obtain ⟨φ, hHerm, hmass⟩ := exists_unbounded_mass_sequence_ω₀
  have hor : (complexManifoldOrientation (Fin 3 → ℂ) HopfThreefold).reindex
      (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ))) = hopfOrientation :=
    hopfOrientation_def.symm
  rw [upperVolume_def, hor, iSup_eq_top]
  intro b hb
  induction b using EReal.rec with
  | bot =>
    refine ⟨φ 0, lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup (fun _ ↦ _) (hHerm 0))⟩
  | coe r =>
    obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp hmass (r + 1)).exists
    have hlt : (r : EReal) <
        ((integralTopForm hopfOrientation ((ω₀.perturbedForm (φ j)).wedgePow 3).1 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith [hj])
    exact ⟨φ j, lt_of_lt_of_le hlt (le_iSup (fun _ ↦ _) (hHerm j))⟩
  | top => exact False.elim (lt_irrefl (⊤ : EReal) hb)

/-- The compact Hopf threefold `HopfThreefold` does not satisfy the bounded mass property. -/
theorem not_hasBoundedMassProperty_hopfThreefold :
    ¬ HasBoundedMassProperty (Fin 3 → ℂ) HopfThreefold (Module.finrank_fin_fun ℂ) := by
  intro h
  rw [hasBoundedMassProperty_def] at h
  have hlt := h ω₀ isHermitian_ω₀
  rw [upperVolume_ω₀_eq_top] at hlt
  exact lt_irrefl (⊤ : EReal) hlt

/-- **Main theorem (`\cref{thm:main}`):** on `HopfThreefold`, there exist a smooth Hermitian form
`ω` and smooth potentials `φ_j` with `ω + dd^c φ_j > 0` and `∫_X (ω + dd^c φ_j)^3 → +∞`;
hence `upperVolume ω = ⊤` and `HopfThreefold` fails the bounded mass property. -/
theorem thm_main :
    ∃ σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold,
      σ.IsHermitian (Fin 3 → ℂ) ∧
      (∃ φ : ℕ → C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯,
        (∀ j : ℕ, (σ.perturbedForm (φ j)).IsHermitian (Fin 3 → ℂ)) ∧
        Tendsto (fun j : ℕ ↦
          integralTopForm hopfOrientation ((σ.perturbedForm (φ j)).wedgePow 3).1)
          atTop atTop) ∧
      upperVolume (Module.finrank_fin_fun ℂ) σ = ⊤ ∧
      ¬ HasBoundedMassProperty (Fin 3 → ℂ) HopfThreefold (Module.finrank_fin_fun ℂ) :=
  ⟨ω₀, isHermitian_ω₀, exists_unbounded_mass_sequence_ω₀, upperVolume_ω₀_eq_top,
    not_hasBoundedMassProperty_hopfThreefold⟩

end Papers.arxiv_2608_21053

end
