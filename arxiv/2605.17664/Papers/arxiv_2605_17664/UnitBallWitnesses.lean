module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664, https://arxiv.org/abs/2605.17664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17664.ContinuousNavierStokes
public import Papers.arxiv_2605_17664.DiscreteStokesDualNorm
public import Papers.arxiv_2605_17664.DiscreteNavierStokes

/-!
# Continuous Solenoidal and Mixed-FEM Unit-Ball Non-Vacuity Witnesses

Genuine 2D and 3D unit-ball (`B(0, 1) ⊂ ℝ², ℝ³`) non-vacuity witnesses certifying that all
hypotheses of the continuous solenoidal and discrete mixed-FEM `AAg(m)` Oseen–Picard convergence
theorems, mixed steady Navier–Stokes velocity–pressure recovery, and discrete Stokes dual-norm
identities hold jointly with explicit nonzero small-data forcing (`κ = 1 / 2 < 1`), all proved
under standard Lean axioms.

## Main declarations

- **Continuous solenoidal unit-ball witnesses**: `exists_unitBall_solenoidal_aaG_witness`,
  `exists_unitBall2D_solenoidal_aaG_witness`, `exists_unitBall3D_solenoidal_aaG_witness`.
- **Mixed-FEM unit-ball spaces, inf–sup stability, forcing & full witnesses**: `unitBallOpen`,
  `unitBallOpen_def`, `coe_unitBallOpen`, `isBounded_unitBallOpen`, `nonempty_unitBallOpen`,
  `unitBallNonDivFreeVel`, `unitBallNonDivFreeVel_def`,
  `sobolevDivH10L_unitBallNonDivFreeVel_ne_zero`, `unitBallNonDivFreeVel_ne_zero`,
  `unitBallDivFreeVel`, `unitBallDivFreeVel_def`, `unitBallDivFreeVel_spec`, `unitBallXh`,
  `unitBallXh_def`, `unitBallQh`, `unitBallQh_def`, `finiteDimensional_unitBallXh`,
  `finiteDimensional_unitBallQh`, `nontrivial_unitBallQh`, `unitBallDivFreeVel_mem_unitBallXh`,
  `unitBallDivFreeVel_mem_divFree`, `nontrivial_divFreeVelocitySubmodule_unitBall`,
  `exists_isGradBabuskaBrezziWith_unitBall`, `unitBallTemamConst`, `unitBallTemamConst_def`,
  `unitBallTemamConst_spec`, `unitBallForcing`, `unitBallForcing_def`, `unitBallForcing_apply`,
  `unitBallForcing_spec`, `unitBall_mixedFEM_witness`, `unitBall_mixedFEM_witness_2d`,
  `unitBall_mixedFEM_witness_3d`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664`):
  - Non-vacuity verification on `B(0, 1) ⊂ ℝ², ℝ³` of the continuous and discrete Oseen–Picard
    `AAg(m)` convergence theory (Sections 2–3), mixed steady Navier–Stokes velocity–pressure
    recovery under discrete inf–sup stability, and the discrete Stokes dual-norm identity
    (Section 4).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open Bornology Set TopologicalSpace TauCeti.PDE
open scoped InnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] instDNSNormedAddCommGroup instDNSInnerProductSpace
  instDNSNormedSpace instDNSAddCommGroup instDNSModule

/-! ### Genuine continuous 2D and 3D unit-ball non-vacuity witnesses -/

section UnitBallSolenoidalWitnesses

private theorem solenoidal_aaG_witness_of_data {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {M : ℝ} (hM_pos : 0 < M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (hf_norm : dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap =
      (2 * M)⁻¹) :
    oseenKappa M 1
        (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) = 1 / 2 ∧
      (∀ m : ℕ, ∃ (u : ℕ → solenoidalH10Submodule Ω) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
        u 0 = 0 ∧
        IsAAgConsDualTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
          (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
            (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap)
          (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) m u α ∧
        (∀ {k : ℕ} {αBar : ℝ}, m < k →
          (∀ j : Fin (min k m + 1), |α k j| ≤ αBar) →
          dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
              (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap
                (u (k + 1))) ≤
            min (aagTheta (galerkinGradForm (solenoidalH10Submodule Ω))
                    (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap)
                    (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) u m k (α k) *
                  oseenKappa M 1
                    (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap))
                (aagGamma (galerkinGradForm (solenoidalH10Submodule Ω))
                  (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                    (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap)
                  (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) u m k (α k)) *
              dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                  (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap
                  (u k)) +
              4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 *
                  oseenKappa M 1
                    (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                      f.toLinearMap) ^ 2 /
                  (1 ^ 2 * (1 - oseenKappa M 1
                    (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                      f.toLinearMap)) ^ 2) *
                ∑ i ∈ Finset.range (m + 1),
                  dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                    (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap
                      (u (k - i))) ^ 2)) ∧
      (∃! uStar : solenoidalH10Submodule Ω,
        IsWeakSteadyNSSolution (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap uStar) := by
  have hκ_eq : oseenKappa M 1
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) = 1 / 2 := by
    rw [hf_norm, oseenKappa_def]
    field_simp [hM_pos.ne']
  have hκ_lt : oseenKappa M 1
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1 := by
    rw [hκ_eq]; norm_num
  refine ⟨hκ_eq, fun m ↦ ?_, ?_⟩
  · exact (exists_isAAgConsDualTrajectory_solenoidalOseen hb hd1 hd3 one_pos f m 0).elim
      fun u hu ↦ hu.elim fun α hα ↦
        ⟨u, α, hα.1, hα.2, fun hmk hαBar ↦
          hα.2.dualFormNorm_nsNonlinearResidual_le_min_solenoidalOseen hb hd1 hd3 one_pos
            hM_pos.le hbBound hκ_lt hmk hαBar⟩
  · exact existsUnique_solenoidalSteadyNS_of_kappa_lt_one hb hd1 hd3 one_pos hM_pos.le
      hbBound f hκ_lt

private theorem exists_scaled_solenoidal_forcing {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    let hd1 : 1 ≤ d := Nat.le_trans (by decide) hd2
    ∃ (M : ℝ) (f : StrongDual ℝ (solenoidalH10Submodule Ω)),
      0 < M ∧
      (∀ x y z : solenoidalH10Submodule Ω,
        |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
          M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
            formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
            formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z) ∧
      f ≠ 0 ∧
      dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap = (2 * M)⁻¹ := by
  intro hd1
  have hA := isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω)
  exact (exists_ne_zero_mem_solenoidalH10Submodule (Ω := Ω) hd2 hΩ).elim
    fun w₀ ⟨hw₀_ne, hw₀_mem⟩ ↦
      (exists_solenoidalTemamBound hb hd1 hd3).elim fun M hM ↦ by
        let w : solenoidalH10Submodule Ω := ⟨w₀, hw₀_mem⟩
        have hw_ne : w ≠ 0 := fun h ↦ hw₀_ne (congrArg Subtype.val h)
        have hw_pos : 0 < formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) w :=
          (formNorm_pos_iff hA).mpr hw_ne
        have hM_pos : 0 < M := hM.1
        let c₀ : ℝ :=
          (2 * M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) w)⁻¹
        have hc₀_pos : 0 < c₀ := inv_pos.mpr (mul_pos (mul_pos two_pos hM_pos) hw_pos)
        let f : StrongDual ℝ (solenoidalH10Submodule Ω) := c₀ • solenoidalGradBilinL Ω w
        have hf_lin : f.toLinearMap =
            galerkinGradForm (solenoidalH10Submodule Ω) (c₀ • w) :=
          LinearMap.ext fun v ↦ by
            have h1 : f.toLinearMap v = c₀ * solenoidalGradBilinL Ω w v := rfl
            have h2 : solenoidalGradBilinL Ω w v =
                galerkinGradForm (solenoidalH10Submodule Ω) w v :=
              solenoidalGradBilinL_apply w v
            have h3 : galerkinGradForm (solenoidalH10Submodule Ω) (c₀ • w) v =
                c₀ * galerkinGradForm (solenoidalH10Submodule Ω) w v :=
              congrArg (· v) (map_smul (galerkinGradForm (solenoidalH10Submodule Ω)) c₀ w)
            exact h1.trans ((congrArg (c₀ * ·) h2).trans h3.symm)
        have hf_norm : dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap =
            (2 * M)⁻¹ := by
          rw [hf_lin, dualFormNorm_apply_left hA (c₀ • w), formNorm_smul, abs_of_pos hc₀_pos]
          dsimp only [c₀]
          field_simp [hM_pos.ne', hw_pos.ne']
        have hf_ne : f ≠ 0 := by
          intro hf0
          have h0 :
              dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap = 0 := by
            rw [hf0, ContinuousLinearMap.toLinearMap_zero, dualFormNorm_zero]
          rw [hf_norm] at h0
          have hpos : (0 : ℝ) < (2 * M)⁻¹ := inv_pos.mpr (mul_pos two_pos hM_pos)
          linarith
        exact ⟨M, f, hM_pos, hM.2, hf_ne, hf_norm⟩

/-- Genuine continuous non-vacuity witness on the open unit ball `B(0, 1) ⊂ ℝ^d` for `2 ≤ d ≤ 3`:
constructs nonzero `f : StrongDual ℝ (solenoidalH10Submodule Ω)` with `κ = 1 / 2 < 1`, an infinite
`AAg(m)` trajectory from `u 0 = 0` for every depth `m`, general-depth convergence bounds at every
`m < k`, and a unique weak steady Navier–Stokes solution. -/
theorem exists_unitBall_solenoidal_aaG_witness {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) := Metric.isBounded_ball
    let hd1 : 1 ≤ d := Nat.le_trans (by decide) hd2
    ∃ (M : ℝ) (f : StrongDual ℝ (solenoidalH10Submodule Ω)),
      0 < M ∧
      (∀ x y z : solenoidalH10Submodule Ω,
        |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
          M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
            formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
            formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z) ∧
      f ≠ 0 ∧
      dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap = (2 * M)⁻¹ ∧
      oseenKappa M 1
        (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) = 1 / 2 ∧
      (∀ m : ℕ, ∃ (u : ℕ → solenoidalH10Submodule Ω) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
        u 0 = 0 ∧
        IsAAgConsDualTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
          (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
            (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap)
          (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) m u α ∧
        (∀ {k : ℕ} {αBar : ℝ}, m < k →
          (∀ j : Fin (min k m + 1), |α k j| ≤ αBar) →
          dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
              (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap
                (u (k + 1))) ≤
            min (aagTheta (galerkinGradForm (solenoidalH10Submodule Ω))
                    (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap)
                    (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) u m k (α k) *
                  oseenKappa M 1
                    (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap))
                (aagGamma (galerkinGradForm (solenoidalH10Submodule Ω))
                  (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                    (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap)
                  (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) u m k (α k)) *
              dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                  (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap
                  (u k)) +
              4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 *
                  oseenKappa M 1
                    (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) ^ 2 /
                  (1 ^ 2 * (1 - oseenKappa M 1
                    (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                      f.toLinearMap)) ^ 2) *
                ∑ i ∈ Finset.range (m + 1),
                  dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                    (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap
                      (u (k - i))) ^ 2)) ∧
      (∃! uStar : solenoidalH10Submodule Ω,
        IsWeakSteadyNSSolution (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) 1 f.toLinearMap uStar) := by
  intro Ω hb hd1
  have hex := exists_scaled_solenoidal_forcing hd2 hd3 hb ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let M := hex.choose
  let f := hex.choose_spec.choose
  have hf := hex.choose_spec.choose_spec
  exact ⟨M, f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2,
    solenoidal_aaG_witness_of_data hd1 hd3 hb hf.1 hf.2.1 f hf.2.2.2⟩

/-- Explicit 2D unit-ball non-vacuity witness on `B(0, 1) ⊂ ℝ²` for `solenoidalH10Submodule Ω`.
-/
theorem exists_unitBall2D_solenoidal_aaG_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
    let hd1 : 1 ≤ 2 := by decide
    let hd3 : 2 ≤ 3 := by decide
    let A := galerkinGradForm (solenoidalH10Submodule Ω)
    let bStar := galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)
    ∃ (M : ℝ) (f : StrongDual ℝ (solenoidalH10Submodule Ω)),
      0 < M ∧
      (∀ x y z : solenoidalH10Submodule Ω,
        |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z) ∧
      f ≠ 0 ∧
      dualFormNorm A f.toLinearMap = (2 * M)⁻¹ ∧
      oseenKappa M 1 (dualFormNorm A f.toLinearMap) = 1 / 2 ∧
      (∀ m : ℕ, ∃ (u : ℕ → solenoidalH10Submodule Ω) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
        u 0 = 0 ∧
        IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar 1 f.toLinearMap)
          (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) m u α ∧
        (∀ {k : ℕ} {αBar : ℝ}, m < k →
          (∀ j : Fin (min k m + 1), |α k j| ≤ αBar) →
          dualFormNorm A (nsNonlinearResidual A bStar 1 f.toLinearMap (u (k + 1))) ≤
            min (aagTheta A (nsNonlinearResidual A bStar 1 f.toLinearMap)
                    (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) u m k (α k) *
                  oseenKappa M 1 (dualFormNorm A f.toLinearMap))
                (aagGamma A (nsNonlinearResidual A bStar 1 f.toLinearMap)
                  (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) u m k (α k)) *
                dualFormNorm A (nsNonlinearResidual A bStar 1 f.toLinearMap (u k)) +
              4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 *
                  oseenKappa M 1 (dualFormNorm A f.toLinearMap) ^ 2 /
                  (1 ^ 2 * (1 - oseenKappa M 1 (dualFormNorm A f.toLinearMap)) ^ 2) *
                ∑ i ∈ Finset.range (m + 1),
                  dualFormNorm A
                    (nsNonlinearResidual A bStar 1 f.toLinearMap (u (k - i))) ^ 2)) ∧
      (∃! uStar : solenoidalH10Submodule Ω,
        IsWeakSteadyNSSolution A bStar 1 f.toLinearMap uStar) :=
  exists_unitBall_solenoidal_aaG_witness (d := 2) (by decide) (by decide)

/-- Explicit 3D unit-ball non-vacuity witness on `B(0, 1) ⊂ ℝ³` for `solenoidalH10Submodule Ω`.
-/
theorem exists_unitBall3D_solenoidal_aaG_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))) := Metric.isBounded_ball
    let hd1 : 1 ≤ 3 := by decide
    let hd3 : 3 ≤ 3 := by decide
    let A := galerkinGradForm (solenoidalH10Submodule Ω)
    let bStar := galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)
    ∃ (M : ℝ) (f : StrongDual ℝ (solenoidalH10Submodule Ω)),
      0 < M ∧
      (∀ x y z : solenoidalH10Submodule Ω,
        |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z) ∧
      f ≠ 0 ∧
      dualFormNorm A f.toLinearMap = (2 * M)⁻¹ ∧
      oseenKappa M 1 (dualFormNorm A f.toLinearMap) = 1 / 2 ∧
      (∀ m : ℕ, ∃ (u : ℕ → solenoidalH10Submodule Ω) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
        u 0 = 0 ∧
        IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar 1 f.toLinearMap)
          (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) m u α ∧
        (∀ {k : ℕ} {αBar : ℝ}, m < k →
          (∀ j : Fin (min k m + 1), |α k j| ≤ αBar) →
          dualFormNorm A (nsNonlinearResidual A bStar 1 f.toLinearMap (u (k + 1))) ≤
            min (aagTheta A (nsNonlinearResidual A bStar 1 f.toLinearMap)
                    (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) u m k (α k) *
                  oseenKappa M 1 (dualFormNorm A f.toLinearMap))
                (aagGamma A (nsNonlinearResidual A bStar 1 f.toLinearMap)
                  (solenoidalOseenPicardMap hb hd1 hd3 one_pos f) u m k (α k)) *
                dualFormNorm A (nsNonlinearResidual A bStar 1 f.toLinearMap (u k)) +
              4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 *
                  oseenKappa M 1 (dualFormNorm A f.toLinearMap) ^ 2 /
                  (1 ^ 2 * (1 - oseenKappa M 1 (dualFormNorm A f.toLinearMap)) ^ 2) *
                ∑ i ∈ Finset.range (m + 1),
                  dualFormNorm A
                    (nsNonlinearResidual A bStar 1 f.toLinearMap (u (k - i))) ^ 2)) ∧
      (∃! uStar : solenoidalH10Submodule Ω,
        IsWeakSteadyNSSolution A bStar 1 f.toLinearMap uStar) :=
  exists_unitBall_solenoidal_aaG_witness (d := 3) (by decide) (by decide)

end UnitBallSolenoidalWitnesses

/-! ### Genuine mixed-FEM 2D and 3D unit-ball non-vacuity witnesses -/

section UnitBallMixedFEMWitnesses

/-- Open unit ball `B(0, 1) ⊆ ℝ^d`. -/
def unitBallOpen (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩

/-- Explicit formula unfolding `unitBallOpen`. -/
theorem unitBallOpen_def (d : ℕ) :
    unitBallOpen d = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩ := by
  rfl

/-- Carrier set of `unitBallOpen d`. -/
@[simp, grind =]
theorem coe_unitBallOpen (d : ℕ) :
    (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 1 := by
  rfl

/-- Boundedness of the open unit ball `unitBallOpen d`. -/
theorem isBounded_unitBallOpen (d : ℕ) :
    IsBounded (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))) :=
  Metric.isBounded_ball

/-- Nonemptiness of the open unit ball `unitBallOpen d`. -/
theorem nonempty_unitBallOpen (d : ℕ) :
    (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- Non-divergence-free velocity basis vector `u₀ ∈ H¹₀(B(0, 1); ℝ^d)` (`1 ≤ d`). -/
def unitBallNonDivFreeVel {d : ℕ} (hd1 : 1 ≤ d) : SobolevH10Vec (unitBallOpen d) :=
  Classical.choose (exists_not_mem_solenoidalH10Submodule (Ω := unitBallOpen d)
    hd1 (nonempty_unitBallOpen d))

/-- Explicit formula unfolding `unitBallNonDivFreeVel`. -/
theorem unitBallNonDivFreeVel_def {d : ℕ} (hd1 : 1 ≤ d) :
    unitBallNonDivFreeVel hd1 =
      Classical.choose (exists_not_mem_solenoidalH10Submodule (Ω := unitBallOpen d)
        hd1 (nonempty_unitBallOpen d)) := by
  rfl

/-- `unitBallNonDivFreeVel hd1` has nonzero weak divergence. -/
theorem sobolevDivH10L_unitBallNonDivFreeVel_ne_zero {d : ℕ} (hd1 : 1 ≤ d) :
    sobolevDivH10L (unitBallNonDivFreeVel hd1) ≠ 0 := by
  rw [ne_eq, ← mem_solenoidalH10Submodule_iff, unitBallNonDivFreeVel_def]
  exact Classical.choose_spec (exists_not_mem_solenoidalH10Submodule (Ω := unitBallOpen d)
    hd1 (nonempty_unitBallOpen d))

/-- `unitBallNonDivFreeVel hd1` is nonzero. -/
theorem unitBallNonDivFreeVel_ne_zero {d : ℕ} (hd1 : 1 ≤ d) :
    unitBallNonDivFreeVel hd1 ≠ 0 := fun h ↦
  sobolevDivH10L_unitBallNonDivFreeVel_ne_zero hd1 (by rw [h, map_zero])

/-- Nonzero divergence-free velocity basis vector `u_sol ∈ H¹₀(B(0, 1); ℝ^d)` (`2 ≤ d`). -/
def unitBallDivFreeVel {d : ℕ} (hd2 : 2 ≤ d) : SobolevH10Vec (unitBallOpen d) :=
  Classical.choose (exists_ne_zero_mem_solenoidalH10Submodule (Ω := unitBallOpen d)
    hd2 (nonempty_unitBallOpen d))

/-- Explicit formula unfolding `unitBallDivFreeVel`. -/
theorem unitBallDivFreeVel_def {d : ℕ} (hd2 : 2 ≤ d) :
    unitBallDivFreeVel hd2 =
      Classical.choose (exists_ne_zero_mem_solenoidalH10Submodule (Ω := unitBallOpen d)
        hd2 (nonempty_unitBallOpen d)) := by
  rfl

/-- `unitBallDivFreeVel hd2` is nonzero and divergence-free. -/
theorem unitBallDivFreeVel_spec {d : ℕ} (hd2 : 2 ≤ d) :
    unitBallDivFreeVel hd2 ≠ 0 ∧ sobolevDivH10L (unitBallDivFreeVel hd2) = 0 := by
  rw [unitBallDivFreeVel_def, ← mem_solenoidalH10Submodule_iff]
  exact Classical.choose_spec (exists_ne_zero_mem_solenoidalH10Submodule (Ω := unitBallOpen d)
    hd2 (nonempty_unitBallOpen d))

/-- Two-dimensional mixed FEM velocity witness subspace `(ℝ ∙ u₀) ⊔ (ℝ ∙ u_sol)` on the unit
ball `B(0, 1) ⊆ ℝ^d` (`2 ≤ d`). -/
def unitBallXh {d : ℕ} (hd2 : 2 ≤ d) : Submodule ℝ (SobolevH10Vec (unitBallOpen d)) :=
  (ℝ ∙ unitBallNonDivFreeVel (by omega : 1 ≤ d)) ⊔ (ℝ ∙ unitBallDivFreeVel hd2)

/-- Explicit formula unfolding `unitBallXh`. -/
theorem unitBallXh_def {d : ℕ} (hd2 : 2 ≤ d) :
    unitBallXh hd2 =
      (ℝ ∙ unitBallNonDivFreeVel (by omega : 1 ≤ d)) ⊔ (ℝ ∙ unitBallDivFreeVel hd2) := by
  rfl

/-- One-dimensional mixed FEM pressure witness subspace `ℝ ∙ (div u₀)` on `B(0, 1) ⊆ ℝ^d`
(`2 ≤ d`). -/
def unitBallQh {d : ℕ} (hd2 : 2 ≤ d) : Submodule ℝ (l2ZeroMeanSubmodule (unitBallOpen d)) :=
  ℝ ∙ ⟨sobolevDivH10L (unitBallNonDivFreeVel (by omega : 1 ≤ d)),
    sobolevDivH10L_mem_l2ZeroMeanSubmodule (isBounded_unitBallOpen d) _⟩

/-- Explicit formula unfolding `unitBallQh`. -/
theorem unitBallQh_def {d : ℕ} (hd2 : 2 ≤ d) :
    unitBallQh hd2 =
      ℝ ∙ ⟨sobolevDivH10L (unitBallNonDivFreeVel (by omega : 1 ≤ d)),
        sobolevDivH10L_mem_l2ZeroMeanSubmodule (isBounded_unitBallOpen d) _⟩ := by
  rfl

/-- `unitBallXh hd2` is finite-dimensional. -/
instance finiteDimensional_unitBallXh {d : ℕ} (hd2 : 2 ≤ d) :
    FiniteDimensional ℝ (unitBallXh hd2) := by
  rw [unitBallXh_def]
  exact Module.Finite.iff_fg.mpr
    (Submodule.FG.sup (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _))

/-- `unitBallQh hd2` is finite-dimensional. -/
instance finiteDimensional_unitBallQh {d : ℕ} (hd2 : 2 ≤ d) :
    FiniteDimensional ℝ (unitBallQh hd2) := by
  rw [unitBallQh_def]
  infer_instance

/-- `unitBallQh hd2` is nontrivial. -/
instance nontrivial_unitBallQh {d : ℕ} (hd2 : 2 ≤ d) : Nontrivial (unitBallQh hd2) := by
  rw [unitBallQh_def]
  exact Submodule.nontrivial_span_singleton
    (Subtype.coe_ne_coe.mp (sobolevDivH10L_unitBallNonDivFreeVel_ne_zero (by omega)))

/-- `unitBallDivFreeVel hd2` lies in `unitBallXh hd2`. -/
theorem unitBallDivFreeVel_mem_unitBallXh {d : ℕ} (hd2 : 2 ≤ d) :
    unitBallDivFreeVel hd2 ∈ unitBallXh hd2 := by
  rw [unitBallXh_def]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- `unitBallDivFreeVel hd2` lies in `divFreeVelocitySubmodule (unitBallXh hd2) (unitBallQh hd2)`.
-/
theorem unitBallDivFreeVel_mem_divFree {d : ℕ} (hd2 : 2 ≤ d) :
    unitBallDivFreeVel hd2 ∈ divFreeVelocitySubmodule (unitBallXh hd2) (unitBallQh hd2) :=
  (mem_divFreeVelocitySubmodule_iff _ _ _).mpr ⟨unitBallDivFreeVel_mem_unitBallXh hd2,
    fun q _ ↦ by rw [(unitBallDivFreeVel_spec hd2).2, inner_zero_left]⟩

/-- `divFreeVelocitySubmodule (unitBallXh hd2) (unitBallQh hd2)` is nontrivial. -/
instance nontrivial_divFreeVelocitySubmodule_unitBall {d : ℕ} (hd2 : 2 ≤ d) :
    Nontrivial (divFreeVelocitySubmodule (unitBallXh hd2) (unitBallQh hd2)) :=
  ⟨⟨⟨unitBallDivFreeVel hd2, unitBallDivFreeVel_mem_divFree hd2⟩, 0,
    Subtype.coe_ne_coe.mp (unitBallDivFreeVel_spec hd2).1⟩⟩

private theorem exists_two_span_babuskaBrezzi {V Q H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : V →L[ℝ] H} {iota : Q →L[ℝ] H} (hiota : ∀ q : Q, ‖iota q‖ = ‖q‖)
    {gNorm : V → ℝ} (hg_pos : ∀ {v : V}, v ≠ 0 → 0 < gNorm v)
    (hg_smul : ∀ (r : ℝ) (v : V), gNorm (r • v) = |r| * gNorm v)
    {Cd : ℝ} (hCd : 0 ≤ Cd) (hD_le : ∀ v : V, ‖D v‖ ≤ Cd * gNorm v)
    {u₀ uSol : V} {q₀ : Q} (hu₀ : u₀ ≠ 0) (hq₀ : q₀ ≠ 0) (hq_eq : iota q₀ = D u₀) :
    let Xh : Submodule ℝ V := (ℝ ∙ u₀) ⊔ (ℝ ∙ uSol)
    let Qh : Submodule ℝ Q := ℝ ∙ q₀
    ∃ β > 0, ∀ q : Qh, β * ‖q‖ ≤
      sSup {r : ℝ | ∃ v : Xh, gNorm v.1 ≤ 1 ∧ r = |⟪D v.1, iota q.1⟫_ℝ|} := by
  intro Xh Qh
  have hG : 0 < gNorm u₀ := hg_pos hu₀
  have hqn : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀
  have hu₀_mem : u₀ ∈ Xh := Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₀)
  let v₁ : Xh := (gNorm u₀)⁻¹ • ⟨u₀, hu₀_mem⟩
  have hv₁ : gNorm v₁.1 ≤ 1 := by
    change gNorm ((gNorm u₀)⁻¹ • u₀) ≤ 1
    rw [hg_smul, abs_of_pos (inv_pos.mpr hG), inv_mul_cancel₀ hG.ne']
  set β := ‖q₀‖ / gNorm u₀
  refine ⟨β, div_pos hqn hG, fun q ↦ ?_⟩
  have hbdd : BddAbove {r : ℝ | ∃ v : Xh, gNorm v.1 ≤ 1 ∧ r = |⟪D v.1, iota q.1⟫_ℝ|} := by
    refine ⟨Cd * ‖q‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    calc |⟪D v.1, iota q.1⟫_ℝ|
        ≤ ‖D v.1‖ * ‖iota q.1‖ := abs_real_inner_le_norm _ _
      _ ≤ (Cd * gNorm v.1) * ‖q‖ := by
          rw [hiota q.1, Submodule.norm_coe]
          exact mul_le_mul_of_nonneg_right (hD_le v.1) (norm_nonneg q)
      _ ≤ (Cd * 1) * ‖q‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv hCd) (norm_nonneg q)
      _ = Cd * ‖q‖ := by rw [mul_one]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp q.2
  have hval : |⟪D v₁.1, iota q.1⟫_ℝ| = β * ‖q‖ := by
    have hq_iota : iota q.1 = c • D u₀ := by
      have h1 : q.1 = c • q₀ := hc.symm
      rw [h1, map_smul, hq_eq]
    have hnorm_q : ‖q‖ = |c| * ‖q₀‖ := by
      rw [← Submodule.norm_coe, ← hc, norm_smul, Real.norm_eq_abs]
    have hDu_norm : ‖D u₀‖ = ‖q₀‖ := by rw [← hq_eq, hiota]
    change |⟪D ((gNorm u₀)⁻¹ • u₀), iota q.1⟫_ℝ| = _
    rw [map_smul, hq_iota, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hDu_norm, hnorm_q, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hG), abs_of_nonneg (sq_nonneg ‖q₀‖)]
    dsimp only [β]
    ring
  exact le_csSup_of_le hbdd ⟨v₁, hv₁, rfl⟩ hval.symm.le

/-- Gradient Babuška–Brezzi (LBB) inf–sup stability for `(unitBallXh hd2, unitBallQh hd2)` on the
open unit ball `B(0, 1) ⊆ ℝ^d` (`2 ≤ d`). -/
theorem exists_isGradBabuskaBrezziWith_unitBall {d : ℕ} (hd2 : 2 ≤ d) :
    ∃ β > 0, IsGradBabuskaBrezziWith (unitBallXh hd2) (unitBallQh hd2) β := by
  let Ω := unitBallOpen d
  let hb := isBounded_unitBallOpen d
  let u₀ := unitBallNonDivFreeVel (d := d) (by omega)
  let q₀ : l2ZeroMeanSubmodule Ω :=
    ⟨sobolevDivH10L u₀, sobolevDivH10L_mem_l2ZeroMeanSubmodule hb u₀⟩
  have hu₀ : u₀ ≠ 0 := unitBallNonDivFreeVel_ne_zero (by omega)
  have hq₀ : q₀ ≠ 0 := Subtype.coe_ne_coe.mp (sobolevDivH10L_unitBallNonDivFreeVel_ne_zero _)
  obtain ⟨β, hβ, hinf⟩ := exists_two_span_babuskaBrezzi
    (D := sobolevDivH10L (Ω := Ω)) (iota := (l2ZeroMeanSubmodule Ω).subtypeL)
    (fun q ↦ Submodule.norm_coe q)
    (fun {v} hv ↦ (formNorm_pos_iff (isInnerProductForm_velocityGradForm hb)).mpr hv)
    (fun r v ↦ formNorm_smul (velocityGradForm Ω) r v)
    (Real.sqrt_nonneg (d : ℝ)) norm_sobolevDivH10L_le_sqrt_dim_mul_grad
    (uSol := unitBallDivFreeVel hd2) hu₀ hq₀ rfl
  rw [unitBallXh_def, unitBallQh_def]
  exact ⟨β, hβ, (isGradBabuskaBrezziWith_iff _ _ _).mpr ⟨hβ, hinf⟩⟩

/-- Temam trilinear constant `M > 0` on `unitBallXh hd2` for `2 ≤ d ≤ 3`. -/
def unitBallTemamConst {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) : ℝ :=
  (exists_galerkinTemamBound (isBounded_unitBallOpen d) (by omega) hd3 (unitBallXh hd2)).choose

/-- Explicit formula unfolding `unitBallTemamConst`. -/
theorem unitBallTemamConst_def {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    unitBallTemamConst hd2 hd3 =
      (exists_galerkinTemamBound (isBounded_unitBallOpen d) (by omega) hd3
        (unitBallXh hd2)).choose := by
  rfl

/-- Positivity and trilinear bound of `unitBallTemamConst` on `unitBallXh hd2`. -/
theorem unitBallTemamConst_spec {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    0 < unitBallTemamConst hd2 hd3 ∧
      ∀ x y z : unitBallXh hd2,
        |galerkinTemamForm (isBounded_unitBallOpen d) (by omega) hd3 (unitBallXh hd2) x y z| ≤
          unitBallTemamConst hd2 hd3 * formNorm (galerkinGradForm (unitBallXh hd2)) x *
            formNorm (galerkinGradForm (unitBallXh hd2)) y *
            formNorm (galerkinGradForm (unitBallXh hd2)) z := by
  rw [unitBallTemamConst_def]
  exact (exists_galerkinTemamBound (isBounded_unitBallOpen d) (by omega) hd3
    (unitBallXh hd2)).choose_spec

/-- Explicit nonzero forcing functional `f : unitBallXh hd2 →ₗ[ℝ] ℝ` scaled so that
`oseenKappa M 1 ‖f_div‖_{V_h'} = 1 / 2 < 1`. -/
def unitBallForcing {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) : unitBallXh hd2 →ₗ[ℝ] ℝ :=
  let M := unitBallTemamConst hd2 hd3
  let uSol : unitBallXh hd2 := ⟨unitBallDivFreeVel hd2, unitBallDivFreeVel_mem_unitBallXh hd2⟩
  let c : ℝ := (2 * M * formNorm (galerkinGradForm (unitBallXh hd2)) uSol)⁻¹
  c • galerkinGradForm (unitBallXh hd2) uSol

/-- Explicit formula unfolding `unitBallForcing`. -/
theorem unitBallForcing_def {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    unitBallForcing hd2 hd3 =
      (2 * unitBallTemamConst hd2 hd3 * formNorm (galerkinGradForm (unitBallXh hd2))
          ⟨unitBallDivFreeVel hd2, unitBallDivFreeVel_mem_unitBallXh hd2⟩)⁻¹ •
        galerkinGradForm (unitBallXh hd2)
          ⟨unitBallDivFreeVel hd2, unitBallDivFreeVel_mem_unitBallXh hd2⟩ := by
  rfl

/-- Pointwise evaluation formula for `unitBallForcing`. -/
@[simp, grind =]
theorem unitBallForcing_apply {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) (v : unitBallXh hd2) :
    unitBallForcing hd2 hd3 v =
      (2 * unitBallTemamConst hd2 hd3 * formNorm (galerkinGradForm (unitBallXh hd2))
          ⟨unitBallDivFreeVel hd2, unitBallDivFreeVel_mem_unitBallXh hd2⟩)⁻¹ *
        galerkinGradForm (unitBallXh hd2)
          ⟨unitBallDivFreeVel hd2, unitBallDivFreeVel_mem_unitBallXh hd2⟩ v := by
  rw [unitBallForcing_def]
  rfl

private theorem scaledGradForm_comp_eq
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    (M : ℝ) {uSol : SobolevH10Vec Ω}
    (huXh : uSol ∈ Xh) (huV : uSol ∈ divFreeVelocitySubmodule Xh Qh) :
    let uSolXh : Xh := ⟨uSol, huXh⟩
    let Vh := divFreeVelocitySubmodule Xh Qh
    let uSolV : Vh := ⟨uSol, huV⟩
    let cXh := (2 * M * formNorm (galerkinGradForm Xh) uSolXh)⁻¹
    let cV := (2 * M * formNorm (galerkinGradForm Vh) uSolV)⁻¹
    (cXh • galerkinGradForm Xh uSolXh).comp (divFreeVelocityInclusion Xh Qh) =
      galerkinGradForm Vh (cV • uSolV) := by
  intro uSolXh Vh uSolV cXh cV
  ext v
  have hnorm : formNorm (galerkinGradForm Xh) uSolXh = formNorm (galerkinGradForm Vh) uSolV :=
    (formNorm_galerkinGradForm_eq Xh uSolXh).trans (formNorm_galerkinGradForm_eq Vh uSolV).symm
  have hc : cXh = cV := by simp only [cXh, cV, hnorm]
  have hL : ((cXh • galerkinGradForm Xh uSolXh).comp (divFreeVelocityInclusion Xh Qh)) v =
      cXh * velocityGradForm Ω uSol v.1 :=
    congrArg (cXh * ·) ((galerkinGradForm_apply Xh uSolXh _).trans
      (congrArg (velocityGradForm Ω uSolXh.1) (divFreeVelocityInclusion_apply Xh Qh v)))
  have hR : (galerkinGradForm Vh (cV • uSolV)) v = cV * velocityGradForm Ω uSol v.1 := by
    rw [map_smul]
    exact congrArg (cV * ·) (galerkinGradForm_apply Vh uSolV v)
  exact hL.trans ((congrArg (· * velocityGradForm Ω uSol v.1) hc).trans hR.symm)

private theorem scaledGradForm_spec
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    {M : ℝ} (hM : 0 < M) {uSol : SobolevH10Vec Ω} (hu_ne : uSol ≠ 0)
    (huXh : uSol ∈ Xh) (huV : uSol ∈ divFreeVelocitySubmodule Xh Qh)
    (f : Xh →ₗ[ℝ] ℝ)
    (hf : f = (2 * M * formNorm (galerkinGradForm Xh) ⟨uSol, huXh⟩)⁻¹ •
      galerkinGradForm Xh ⟨uSol, huXh⟩) :
    let Vh := divFreeVelocitySubmodule Xh Qh
    let f_div := f.comp (divFreeVelocityInclusion Xh Qh)
    f ≠ 0 ∧ f_div ≠ 0 ∧
      dualFormNorm (galerkinGradForm Vh) f_div = 1 / (2 * M) ∧
      oseenKappa M 1 (dualFormNorm (galerkinGradForm Vh) f_div) = 1 / 2 := by
  intro Vh f_div
  let uSolV : Vh := ⟨uSol, huV⟩
  have huSol_ne : uSolV ≠ 0 := Subtype.coe_ne_coe.mp hu_ne
  have hgrad_pos : 0 < formNorm (galerkinGradForm Vh) uSolV :=
    (formNorm_pos_iff (isInnerProductForm_galerkinGradForm hb Vh)).mpr huSol_ne
  let c : ℝ := (2 * M * formNorm (galerkinGradForm Vh) uSolV)⁻¹
  have hc_pos : 0 < c := by positivity
  have hcomp : f_div = galerkinGradForm Vh (c • uSolV) := by
    have h1 := congrArg (·.comp (divFreeVelocityInclusion Xh Qh)) hf
    exact h1.trans (scaledGradForm_comp_eq Xh Qh M huXh huV)
  have hf_div_ne : f_div ≠ 0 := fun h0 ↦ by
    have hv := DFunLike.congr_fun h0 uSolV
    rw [hcomp, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ← formNorm_sq (isInnerProductForm_galerkinGradForm hb Vh) uSolV,
      LinearMap.zero_apply] at hv
    have hpos : 0 < c * formNorm (galerkinGradForm Vh) uSolV ^ 2 := by positivity
    linarith only [hv, hpos]
  have hf_ne : f ≠ 0 := fun h0 ↦ hf_div_ne (by simp [f_div, h0])
  have hdual : dualFormNorm (galerkinGradForm Vh) f_div = 1 / (2 * M) := by
    rw [hcomp, dualFormNorm_apply_left (isInnerProductForm_galerkinGradForm hb Vh),
      formNorm_smul, abs_of_pos hc_pos]
    dsimp only [c]
    field_simp [hM.ne', hgrad_pos.ne']
  have hkappa : oseenKappa M 1 (dualFormNorm (galerkinGradForm Vh) f_div) = 1 / 2 := by
    rw [hdual, oseenKappa_def]
    field_simp [hM.ne']
  exact ⟨hf_ne, hf_div_ne, hdual, hkappa⟩

/-- Nonvanishing of `unitBallForcing` and its restriction to `divFreeVelocitySubmodule`, and exact
calculation `oseenKappa M 1 ‖f_div‖_{V_h'} = 1 / 2`. -/
theorem unitBallForcing_spec {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    let Vh := divFreeVelocitySubmodule (unitBallXh hd2) (unitBallQh hd2)
    let f_div := (unitBallForcing hd2 hd3).comp
      (divFreeVelocityInclusion (unitBallXh hd2) (unitBallQh hd2))
    unitBallForcing hd2 hd3 ≠ 0 ∧ f_div ≠ 0 ∧
      dualFormNorm (galerkinGradForm Vh) f_div = 1 / (2 * unitBallTemamConst hd2 hd3) ∧
      oseenKappa (unitBallTemamConst hd2 hd3) 1 (dualFormNorm (galerkinGradForm Vh) f_div) =
        1 / 2 :=
  scaledGradForm_spec (isBounded_unitBallOpen d) (unitBallXh hd2) (unitBallQh hd2)
    (unitBallTemamConst_spec hd2 hd3).1 (unitBallDivFreeVel_spec hd2).1
    (unitBallDivFreeVel_mem_unitBallXh hd2) (unitBallDivFreeVel_mem_divFree hd2)
    (unitBallForcing hd2 hd3) (unitBallForcing_def hd2 hd3)

/-- **Complete genuine mixed-FEM non-vacuity witness on the unit ball `B(0, 1) ⊆ ℝ^d`
(`2 ≤ d ≤ 3`)**: certifies finite-dimensionality, nontriviality of pressure and discretely
divergence-free velocity spaces, gradient Babuška–Brezzi inf–sup stability, explicit nonzero
small-data forcing with `κ = 1 / 2 < 1`, the discrete Stokes dual-norm identity, existence of an
`AAg(m)` trajectory from `0`, general-depth convergence, and unique mixed steady Navier–Stokes
velocity–pressure existence. -/
theorem unitBall_mixedFEM_witness {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    let hb := isBounded_unitBallOpen d
    let Xh := unitBallXh hd2
    let Qh := unitBallQh hd2
    let Vh := divFreeVelocitySubmodule Xh Qh
    let M := unitBallTemamConst hd2 hd3
    let f := unitBallForcing hd2 hd3
    let f_div := f.comp (divFreeVelocityInclusion Xh Qh)
    let A := galerkinGradForm Vh
    let g := nsNonlinearResidual A (galerkinTemamForm hb (by omega) hd3 Vh) 1 f_div
    let q := galerkinOseenPicardMap hb (by omega) hd3 Vh one_pos f_div
    FiniteDimensional ℝ Xh ∧ FiniteDimensional ℝ Qh ∧
      Nontrivial Qh ∧ Nontrivial Vh ∧
      (∃ β > 0, IsGradBabuskaBrezziWith Xh Qh β) ∧
      f ≠ 0 ∧ f_div ≠ 0 ∧ 0 < M ∧
      oseenKappa M 1 (dualFormNorm A f_div) = 1 / 2 ∧
      oseenKappa M 1 (dualFormNorm A f_div) < 1 ∧
      (∀ φ : Vh, dualFormNorm A (galerkinL2Form Vh φ) ^ 2 =
        galerkinL2Form Vh φ ((velocityDiscreteStokesEquiv hb Vh).symm φ)) ∧
      (∀ m : ℕ, ∃ (u : ℕ → Vh) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
        u 0 = 0 ∧ IsAAgConsDualTrajectory A g q m u α ∧
        (∀ {k : ℕ} {αBar : ℝ}, m < k →
          (∀ j : Fin (min k m + 1), |α k j| ≤ αBar) →
          dualFormNorm A (g (u (k + 1))) ≤
            min (aagTheta A g q u m k (α k) * oseenKappa M 1 (dualFormNorm A f_div))
                (aagGamma A g q u m k (α k)) * dualFormNorm A (g (u k)) +
              4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 *
                oseenKappa M 1 (dualFormNorm A f_div) ^ 2 /
                (1 ^ 2 * (1 - oseenKappa M 1 (dualFormNorm A f_div)) ^ 2) *
                ∑ i ∈ Finset.range (m + 1), dualFormNorm A (g (u (k - i))) ^ 2)) ∧
      (∃! up : Xh × Qh,
        (∀ v : Xh, 1 * galerkinGradForm Xh up.1 v +
          galerkinTemamForm hb (by omega) hd3 Xh up.1 up.1 v -
            ⟪sobolevDivH10L v.1, up.2.1.1⟫_ℝ = f v) ∧
        (∀ q ∈ Qh, ⟪sobolevDivH10L up.1.1, q.1⟫_ℝ = 0)) := by
  intro hb Xh Qh Vh M f f_div A g q
  have hFD_Xh : FiniteDimensional ℝ Xh := finiteDimensional_unitBallXh hd2
  have hFD_Qh : FiniteDimensional ℝ Qh := finiteDimensional_unitBallQh hd2
  have hNT_Qh : Nontrivial Qh := nontrivial_unitBallQh hd2
  have hNT_Vh : Nontrivial Vh := nontrivial_divFreeVelocitySubmodule_unitBall hd2
  have hfs := unitBallForcing_spec hd2 hd3
  have hκ_eq : oseenKappa M 1 (dualFormNorm A f_div) = 1 / 2 := hfs.2.2.2
  have hκ : oseenKappa M 1 (dualFormNorm A f_div) < 1 := by rw [hκ_eq]; norm_num
  have hMs := unitBallTemamConst_spec hd2 hd3
  have hBBs := exists_isGradBabuskaBrezziWith_unitBall hd2
  have hstokes : ∀ φ : Vh, dualFormNorm A (galerkinL2Form Vh φ) ^ 2 =
      galerkinL2Form Vh φ ((velocityDiscreteStokesEquiv hb Vh).symm φ) :=
    fun φ ↦ dualFormNorm_galerkinGradForm_sq_eq_velocityDiscreteStokesInv hb Vh φ
  have haag : ∀ m : ℕ, ∃ (u : ℕ → Vh) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
      u 0 = 0 ∧ IsAAgConsDualTrajectory A g q m u α ∧
      (∀ {k : ℕ} {αBar : ℝ}, m < k →
        (∀ j : Fin (min k m + 1), |α k j| ≤ αBar) →
        dualFormNorm A (g (u (k + 1))) ≤
          min (aagTheta A g q u m k (α k) * oseenKappa M 1 (dualFormNorm A f_div))
              (aagGamma A g q u m k (α k)) * dualFormNorm A (g (u k)) +
            4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 *
              oseenKappa M 1 (dualFormNorm A f_div) ^ 2 /
              (1 ^ 2 * (1 - oseenKappa M 1 (dualFormNorm A f_div)) ^ 2) *
              ∑ i ∈ Finset.range (m + 1), dualFormNorm A (g (u (k - i))) ^ 2) := fun m ↦
    (exists_isAAgConsDualTrajectory_divFreeOseen hb (by omega) hd3 Xh Qh one_pos f m 0).elim
      fun u hu ↦ hu.elim fun α ⟨hu0, htraj⟩ ↦ ⟨u, α, hu0, htraj, fun hmk hαBar ↦
        htraj.dualFormNorm_nsNonlinearResidual_divFree_le_min hb (by omega) hd3 Xh Qh
          one_pos hMs.1.le (galerkinTemamForm_divFree_le hb (by omega) hd3 Qh hMs.2)
          hκ hmk hαBar⟩
  have hns := existsUnique_mixedSteadyNS_of_kappa_lt_one hb (by omega) hd3 hBBs.choose_spec.2
    one_pos hMs.1.le hMs.2 f hκ
  exact ⟨hFD_Xh, hFD_Qh, hNT_Qh, hNT_Vh, hBBs, hfs.1, hfs.2.1, hMs.1,
    hκ_eq, hκ, hstokes, haag, hns⟩

/-- Explicit 2D (`d = 2`) unit-ball mixed-FEM non-vacuity corollary on `B(0, 1) ⊆ ℝ²`. -/
theorem unitBall_mixedFEM_witness_2d :
    let hb := isBounded_unitBallOpen 2
    let Xh := unitBallXh (d := 2) (by omega)
    let Qh := unitBallQh (d := 2) (by omega)
    let Vh := divFreeVelocitySubmodule Xh Qh
    let M := unitBallTemamConst (d := 2) (by omega) (by omega)
    let f := unitBallForcing (d := 2) (by omega) (by omega)
    let f_div := f.comp (divFreeVelocityInclusion Xh Qh)
    let A := galerkinGradForm Vh
    let g := nsNonlinearResidual A (galerkinTemamForm hb (by omega) (by omega) Vh) 1 f_div
    let q := galerkinOseenPicardMap hb (by omega) (by omega) Vh one_pos f_div
    FiniteDimensional ℝ Xh ∧ FiniteDimensional ℝ Qh ∧ Nontrivial Qh ∧ Nontrivial Vh ∧
      (∃ β > 0, IsGradBabuskaBrezziWith Xh Qh β) ∧ f ≠ 0 ∧ f_div ≠ 0 ∧ 0 < M ∧
      oseenKappa M 1 (dualFormNorm A f_div) = 1 / 2 ∧
      (∀ φ : Vh, dualFormNorm A (galerkinL2Form Vh φ) ^ 2 =
        galerkinL2Form Vh φ ((velocityDiscreteStokesEquiv hb Vh).symm φ)) ∧
      (∀ m : ℕ, ∃ (u : ℕ → Vh) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
        u 0 = 0 ∧ IsAAgConsDualTrajectory A g q m u α) ∧
      (∃! up : Xh × Qh,
        (∀ v : Xh, 1 * galerkinGradForm Xh up.1 v +
          galerkinTemamForm hb (by omega) (by omega) Xh up.1 up.1 v -
            ⟪sobolevDivH10L v.1, up.2.1.1⟫_ℝ = f v) ∧
        (∀ q ∈ Qh, ⟪sobolevDivH10L up.1.1, q.1⟫_ℝ = 0)) := by
  have hw := unitBall_mixedFEM_witness (d := 2) (by omega) (by omega)
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1,
    fun m ↦ (hw.2.2.2.2.2.2.2.2.2.2.2.1 m).elim fun u hu ↦
      hu.elim fun α ⟨hu0, htraj, _⟩ ↦ ⟨u, α, hu0, htraj⟩,
    hw.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Explicit 3D (`d = 3`) unit-ball mixed-FEM non-vacuity corollary on `B(0, 1) ⊆ ℝ³`. -/
theorem unitBall_mixedFEM_witness_3d :
    let hb := isBounded_unitBallOpen 3
    let Xh := unitBallXh (d := 3) (by omega)
    let Qh := unitBallQh (d := 3) (by omega)
    let Vh := divFreeVelocitySubmodule Xh Qh
    let M := unitBallTemamConst (d := 3) (by omega) (by omega)
    let f := unitBallForcing (d := 3) (by omega) (by omega)
    let f_div := f.comp (divFreeVelocityInclusion Xh Qh)
    let A := galerkinGradForm Vh
    let g := nsNonlinearResidual A (galerkinTemamForm hb (by omega) (by omega) Vh) 1 f_div
    let q := galerkinOseenPicardMap hb (by omega) (by omega) Vh one_pos f_div
    FiniteDimensional ℝ Xh ∧ FiniteDimensional ℝ Qh ∧ Nontrivial Qh ∧ Nontrivial Vh ∧
      (∃ β > 0, IsGradBabuskaBrezziWith Xh Qh β) ∧ f ≠ 0 ∧ f_div ≠ 0 ∧ 0 < M ∧
      oseenKappa M 1 (dualFormNorm A f_div) = 1 / 2 ∧
      (∀ φ : Vh, dualFormNorm A (galerkinL2Form Vh φ) ^ 2 =
        galerkinL2Form Vh φ ((velocityDiscreteStokesEquiv hb Vh).symm φ)) ∧
      (∀ m : ℕ, ∃ (u : ℕ → Vh) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
        u 0 = 0 ∧ IsAAgConsDualTrajectory A g q m u α) ∧
      (∃! up : Xh × Qh,
        (∀ v : Xh, 1 * galerkinGradForm Xh up.1 v +
          galerkinTemamForm hb (by omega) (by omega) Xh up.1 up.1 v -
            ⟪sobolevDivH10L v.1, up.2.1.1⟫_ℝ = f v) ∧
        (∀ q ∈ Qh, ⟪sobolevDivH10L up.1.1, q.1⟫_ℝ = 0)) := by
  have hw := unitBall_mixedFEM_witness (d := 3) (by omega) (by omega)
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1,
    fun m ↦ (hw.2.2.2.2.2.2.2.2.2.2.2.1 m).elim fun u hu ↦
      hu.elim fun α ⟨hu0, htraj, _⟩ ↦ ⟨u, α, hu0, htraj⟩,
    hw.2.2.2.2.2.2.2.2.2.2.2.2⟩

end UnitBallMixedFEMWitnesses

end Papers.arxiv_2605_17664

end
