module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_26065.BorelCantelliAssembly
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.DyadicAssembly
public import Papers.arxiv_2606_26065.DyadicSpaces
public import Papers.arxiv_2606_26065.FiniteShellRandom
public import Papers.arxiv_2606_26065.SecondChaosClosure
public import Papers.arxiv_2606_26065.TimeLiftPaths
public import Papers.arxiv_2606_26065.TimeLiftSetup

import Papers.arxiv_2606_26065.TimeLiftBlock
import Papers.arxiv_2606_26065.TimeLiftCutoffConv

/-!
# Concrete `L^p` Dyadic Assembly (`lem:measurable-assembly`, `thm:Lp-assembly`)

Specializes the generic dyadic assembly engine (`Papers.arxiv_2606_26065.DyadicAssembly`) to
both independent Gaussian legs (`decoupledAssembledOp`) and completely Wick-centered same-family
Gaussian legs (`wickAssembledOp`), formalizing Lemma `lem:measurable-assembly` (strong
measurability, measurability of `‖ℬ^∘_Λ‖`, `p`-independence, and `L^p` Cauchyness along
exhausting dyadic shells `ℱ_m ↗ 𝔇`), Theorem `thm:Lp-assembly` (`\eqref{eq:Lp-op}` and
`\eqref{eq:Lp-conv}`), and second Wiener chaos membership of scalar pairings.

## Main declarations

* `Papers.arxiv_2606_26065.decoupledAssembledOp`,
  `Papers.arxiv_2606_26065.wickAssembledOp`: canonical `(p)`-independent assembled localized
  second-chaos operators `ℬ^∘_Λ : 𝕏_T^σ → 𝕐_T^{β,ζ}` (`lem:measurable-assembly`).
* `Papers.arxiv_2606_26065.stronglyMeasurable_decoupledAssembledOp`,
  `Papers.arxiv_2606_26065.measurable_norm_decoupledAssembledOp`,
  `Papers.arxiv_2606_26065.stronglyMeasurable_wickAssembledOp`,
  `Papers.arxiv_2606_26065.measurable_norm_wickAssembledOp`: strong measurability and
  operator-norm measurability (`lem:measurable-assembly`).
* `Papers.arxiv_2606_26065.decoupledAssembledOp_Lp_assembly`,
  `Papers.arxiv_2606_26065.wickAssembledOp_Lp_assembly`: uniform `L^p` (`2 ≤ p`) bounds
  (`\eqref{eq:Lp-op}`), finite-shell `L^p` convergence, and Cauchyness along `ℱ_m ↗ 𝔇`.
* `Papers.arxiv_2606_26065.decoupledAssembledOp_tendsto_cutoff`,
  `Papers.arxiv_2606_26065.wickAssembledOp_tendsto_cutoff`: `L^p` cutoff convergence
  `ℬ^∘_Λ → ℬ^∘_∞` (`\eqref{eq:Lp-conv}`), independent of `GalerkinFiniteStateCondition`.
* `Papers.arxiv_2606_26065.decoupledAssembledOp_eval_mem_secondChaos`,
  `Papers.arxiv_2606_26065.wickAssembledOp_eval_mem_secondChaos`: second Wiener chaos
  membership of scalar pairings `ω ↦ ⟪(ℬ^∘_Λ(ω) w)_M(t), g⟫`.

## Source correspondence

Formalizes Section 3.2 (`\label{lem:measurable-assembly}`,
`\eqref{eq:Lp-op}`, `\eqref{eq:Lp-conv}`) of `zgq123456.tex`
(`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set
open TopologicalSpace (SeparableSpace)

namespace Papers.arxiv_2606_26065

local instance instSeparableL2FreqLA (d : ℕ) : SeparableSpace (L2Freq d) :=
  separableSpace_L2Freq d

private lemma model_const_nonneg {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ C * M.C_m * M.C_S ^ 2 * M.sk.const := by
  have hsk : 0 ≤ M.sk.const := by
    rw [SoftIncidenceKernel.const_def]
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
  exact mul_nonneg (mul_nonneg (mul_nonneg hC M.hC_m_nonneg) (sq_nonneg _)) hsk

/-! ### 1. Decoupled Assembled Operator (`lem:measurable-assembly`, `thm:Lp-assembly`) -/

section DecoupledAssembly

variable {d K : ℕ} {T σ β ζ eps : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
  [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
  [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
  [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}

private lemma decoupledBlockWitness (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Λ : GalerkinCutoff) {jN jQ jM : ℕ},
        IsAdmissibleTriad M.adm jN jQ jM →
        MemLp (decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM) (ENNReal.ofReal 2) P ∧
        (eLpNorm (fun ω ↦ ‖decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω‖)
          (ENNReal.ofReal 2) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM :=
  exists_decoupledBlock_eLpNorm_le (p := 2) (eps := eps) le_rfl heps hW1 hW2 hindep M ass

private noncomputable def decoupledBlockM2 (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M) : ℝ :=
  (decoupledBlockWitness heps hW1 hW2 hindep M ass).choose * M.C_m * M.C_S ^ 2 * M.sk.const

private lemma decoupledBlockM2_nonneg (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M) :
    0 ≤ decoupledBlockM2 heps hW1 hW2 hindep M ass :=
  model_const_nonneg M (decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.1

/-- Canonical `(p)`-independent assembled decoupled second-chaos operator `ℬ^∘_Λ(ω)`
(`\label{lem:measurable-assembly}`, `\eqref{eq:assembled}`). -/
def decoupledAssembledOp (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    (Λ : GalerkinCutoff) (ω : Ω) :
    DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ :=
  assembledChaosOp (σ := σ) (β := β) (ζ := ζ) M.hT M.adm M.gEnv eps hMaj
    (fun tr ↦ decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
    (decoupledBlockM2 heps hW1 hW2 hindep M ass)
    (decoupledBlockM2_nonneg heps hW1 hW2 hindep M ass)
    (fun tr ↦ aestronglyMeasurable_decoupledBlockPath hW1 hW2 hindep M ass Λ
      tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun tr ↦ ((decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.2 Λ tr.2).1)
    (fun tr ↦ ((decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.2 Λ tr.2).2) ω

/-- Strong measurability of `decoupledAssembledOp`. -/
theorem stronglyMeasurable_decoupledAssembledOp (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    (Λ : GalerkinCutoff) :
    StronglyMeasurable (decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ)
      heps hW1 hW2 hindep M ass hMaj Λ) :=
  stronglyMeasurable_assembledChaosOp M.hT M.adm M.gEnv eps hMaj _ _ _ _ _ _

/-- Measurability of `ω ↦ ‖decoupledAssembledOp ... Λ ω‖`. -/
theorem measurable_norm_decoupledAssembledOp (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    (Λ : GalerkinCutoff) :
    Measurable (fun ω ↦ ‖decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ)
      heps hW1 hW2 hindep M ass hMaj Λ ω‖) :=
  measurable_norm_assembledChaosOp M.hT M.adm M.gEnv eps hMaj _ _ _ _ _ _

/-- Theorem `thm:Lp-assembly` (`\eqref{eq:Lp-op}`) and Lemma `lem:measurable-assembly` (decoupled
case): uniform `L^p` (`2 ≤ p`) boundedness in `Λ`, `L^p` convergence of finite shells, and
Cauchyness along arbitrary exhausting dyadic sequences `ℱ_m ↗ 𝔇`. -/
theorem decoupledAssembledOp_Lp_assembly (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ := hW1.isProbabilityMeasure
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Λ : GalerkinCutoff),
        let B_Λ := decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ)
          heps hW1 hW2 hindep M ass hMaj Λ
        let B_blk := fun tr : Triads M.adm ↦
          decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2
        MemLp B_Λ (ENNReal.ofReal p) P ∧
        (eLpNorm (fun ω ↦ ‖B_Λ ω‖) (ENNReal.ofReal p) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const *
            (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
              T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal) ∧
        Tendsto (fun E : Finset (Triads M.adm) ↦
          (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
            M.hT E B_blk ω - B_Λ ω‖) (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) ∧
        ∀ (ℱ : ℕ → Finset (Triads M.adm)),
          (∀ tr : Triads M.adm, ∃ m : ℕ, ∀ n ≥ m, tr ∈ ℱ n) →
          ∀ (hmem : ∀ m, MemLp (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
            M.hT (ℱ m) B_blk) (ENNReal.ofReal p) P),
          CauchySeq fun m ↦ (hmem m).toLp
            (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) M.hT (ℱ m) B_blk) := by
  let _ := hW1.isProbabilityMeasure
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
  obtain ⟨C, hC, hbd⟩ := exists_decoupledBlock_eLpNorm_le hp heps hW1 hW2 hindep M ass
  refine ⟨C, hC, fun Λ ↦ ?_⟩
  let M_p := C * M.C_m * M.C_S ^ 2 * M.sk.const
  have hMp : 0 ≤ M_p := model_const_nonneg M hC
  have hprop := assembledChaosOp_Lp_properties (σ := σ) (β := β) (ζ := ζ) M.hT M.adm M.gEnv eps
    hMaj (fun tr ↦ decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
    (decoupledBlockM2 heps hW1 hW2 hindep M ass)
    (decoupledBlockM2_nonneg heps hW1 hW2 hindep M ass)
    (fun tr ↦ aestronglyMeasurable_decoupledBlockPath hW1 hW2 hindep M ass Λ
      tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun tr ↦ ((decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.2 Λ tr.2).1)
    (fun tr ↦ ((decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.2 Λ tr.2).2)
    hp hMp
    (fun tr ↦ (hbd Λ tr.2).1) (fun tr ↦ (hbd Λ tr.2).2)
  refine ⟨hprop.1, hprop.2.1, hprop.2.2.1, ?_⟩
  intro ℱ hℱ_exh hmem
  exact hprop.2.2.2 ℱ (tendsto_atTop_of_exhausting hℱ_exh)

/-- Theorem `thm:Lp-assembly` (`\eqref{eq:Lp-conv}`, decoupled case): `L^p` (`2 ≤ p`) convergence
of `decoupledAssembledOp ... jL` to `decoupledAssembledOp ... ⊤` as `jL → ∞`, independently of
`GalerkinFiniteStateCondition`. -/
theorem decoupledAssembledOp_tendsto_cutoff (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    {p : ℝ} (hp : 2 ≤ p) :
    Tendsto (fun jL : ℕ ↦
      (eLpNorm (fun ω ↦
        ‖decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ)
            heps hW1 hW2 hindep M ass hMaj (jL : GalerkinCutoff) ω -
          decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ)
            heps hW1 hW2 hindep M ass hMaj ⊤ ω‖)
        (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) := by
  let _ := hW1.isProbabilityMeasure
  obtain ⟨C, hC, hbd⟩ := exists_decoupledBlock_eLpNorm_le hp heps hW1 hW2 hindep M ass
  let M_p := C * M.C_m * M.C_S ^ 2 * M.sk.const
  have hMp : 0 ≤ M_p := model_const_nonneg M hC
  exact tendsto_assembledChaosOp_cutoff (σ := σ) (β := β) (ζ := ζ) M.hT M.adm M.gEnv eps hMaj
    (fun jL tr ↦ decoupledBlockPath hW1 hW2 hindep M ass (jL : GalerkinCutoff) tr.1.1 tr.1.2.1
      tr.1.2.2)
    (fun tr ↦ decoupledBlockPath hW1 hW2 hindep M ass ⊤ tr.1.1 tr.1.2.1 tr.1.2.2)
    (decoupledBlockM2 heps hW1 hW2 hindep M ass)
    (decoupledBlockM2_nonneg heps hW1 hW2 hindep M ass)
    (fun jL tr ↦ aestronglyMeasurable_decoupledBlockPath hW1 hW2 hindep M ass
      (jL : GalerkinCutoff) tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun tr ↦ aestronglyMeasurable_decoupledBlockPath hW1 hW2 hindep M ass ⊤
      tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun jL tr ↦ ((decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.2
      (jL : GalerkinCutoff) tr.2).1)
    (fun tr ↦ ((decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.2 ⊤ tr.2).1)
    (fun jL tr ↦ ((decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.2
      (jL : GalerkinCutoff) tr.2).2)
    (fun tr ↦ ((decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.2 ⊤ tr.2).2)
    hp hMp
    (fun jL tr ↦ (hbd (jL : GalerkinCutoff) tr.2).1)
    (fun tr ↦ (hbd ⊤ tr.2).1)
    (fun jL tr ↦ (hbd (jL : GalerkinCutoff) tr.2).2)
    (fun tr ↦ (hbd ⊤ tr.2).2)
    (fun tr ↦ tendsto_decoupledBlockPath_cutoff hp hW1 hW2 hindep M ass tr.1.1 tr.1.2.1 tr.1.2.2)

/-- Every scalar pairing of `decoupledAssembledOp` lies in `decoupledSecondChaosSubmodule`. -/
theorem decoupledAssembledOp_eval_mem_secondChaos (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    (Λ : GalerkinCutoff) (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (g : L2Freq d) :
    ∃ hInt : MemLp (fun ω ↦
        ⟪(decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ)
          heps hW1 hW2 hindep M ass hMaj Λ ω w).toSeq jM t, g⟫) 2 P,
      hInt.toLp _ ∈ decoupledSecondChaosSubmodule hW1 hW2 := by
  let _ := hW1.isProbabilityMeasure
  exact mem_secondChaos_assembledChaosOp (σ := σ) (β := β) (ζ := ζ) M.hT M.adm M.gEnv eps hMaj
    (fun tr ↦ decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
    (decoupledBlockM2 heps hW1 hW2 hindep M ass)
    (decoupledBlockM2_nonneg heps hW1 hW2 hindep M ass)
    (fun tr ↦ aestronglyMeasurable_decoupledBlockPath hW1 hW2 hindep M ass Λ
      tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun tr ↦ ((decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.2 Λ tr.2).1)
    (fun tr ↦ ((decoupledBlockWitness heps hW1 hW2 hindep M ass).choose_spec.2 Λ tr.2).2)
    (isClosed_decoupledSecondChaosSubmodule hW1 hW2) w jM ht g fun tr s hs ↦
      decoupledBlockPath_eval_mem_secondChaos hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2
        ⟨(t, s), mem_timeSimplex_iff.mpr ⟨hs.1, hs.2, ht.2⟩⟩ _ g

end DecoupledAssembly

/-! ### 2. Same-Family Wick-Centered Assembled Operator -/

section WickAssembly

variable {d K : ℕ} {T σ β ζ eps : ℝ} {ℋ Ω : Type*}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
  [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}

private lemma wickBlockWitness (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Λ : GalerkinCutoff) {jN jQ jM : ℕ},
        IsAdmissibleTriad M.adm jN jQ jM →
        MemLp (wickBlockPath hW M ass Λ jN jQ jM) (ENNReal.ofReal 2) P ∧
        (eLpNorm (fun ω ↦ ‖wickBlockPath hW M ass Λ jN jQ jM ω‖)
          (ENNReal.ofReal 2) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM :=
  exists_wickBlock_eLpNorm_le (p := 2) (eps := eps) le_rfl heps hW M ass

private noncomputable def wickBlockM2 (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M) : ℝ :=
  (wickBlockWitness heps hW M ass).choose * M.C_m * M.C_S ^ 2 * M.sk.const

private lemma wickBlockM2_nonneg (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M) :
    0 ≤ wickBlockM2 heps hW M ass :=
  model_const_nonneg M (wickBlockWitness heps hW M ass).choose_spec.1

/-- Canonical `(p)`-independent assembled Wick-centered second-chaos operator `ℬ^∘_Λ(ω)`
(`\label{lem:measurable-assembly}`, `\eqref{eq:assembled}`). -/
def wickAssembledOp (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    (Λ : GalerkinCutoff) (ω : Ω) :
    DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ :=
  assembledChaosOp (σ := σ) (β := β) (ζ := ζ) M.hT M.adm M.gEnv eps hMaj
    (fun tr ↦ wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
    (wickBlockM2 heps hW M ass) (wickBlockM2_nonneg heps hW M ass)
    (fun tr ↦ aestronglyMeasurable_wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun tr ↦ ((wickBlockWitness heps hW M ass).choose_spec.2 Λ tr.2).1)
    (fun tr ↦ ((wickBlockWitness heps hW M ass).choose_spec.2 Λ tr.2).2) ω

/-- Strong measurability of `wickAssembledOp`. -/
theorem stronglyMeasurable_wickAssembledOp (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    (Λ : GalerkinCutoff) :
    StronglyMeasurable (wickAssembledOp (σ := σ) (β := β) (ζ := ζ)
      heps hW M ass hMaj Λ) :=
  stronglyMeasurable_assembledChaosOp M.hT M.adm M.gEnv eps hMaj _ _ _ _ _ _

/-- Measurability of `ω ↦ ‖wickAssembledOp ... Λ ω‖`. -/
theorem measurable_norm_wickAssembledOp (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    (Λ : GalerkinCutoff) :
    Measurable (fun ω ↦ ‖wickAssembledOp (σ := σ) (β := β) (ζ := ζ)
      heps hW M ass hMaj Λ ω‖) :=
  measurable_norm_assembledChaosOp M.hT M.adm M.gEnv eps hMaj _ _ _ _ _ _

/-- Theorem `thm:Lp-assembly` (`\eqref{eq:Lp-op}`) and Lemma `lem:measurable-assembly`
(Wick-centered case): uniform `L^p` (`2 ≤ p`) boundedness in `Λ`, `L^p` convergence of finite
shells, and Cauchyness along arbitrary exhausting dyadic sequences `ℱ_m ↗ 𝔇`. -/
theorem wickAssembledOp_Lp_assembly (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ := hW.isProbabilityMeasure
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Λ : GalerkinCutoff),
        let B_Λ := wickAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW M ass hMaj Λ
        let B_blk := fun tr : Triads M.adm ↦
          wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2
        MemLp B_Λ (ENNReal.ofReal p) P ∧
        (eLpNorm (fun ω ↦ ‖B_Λ ω‖) (ENNReal.ofReal p) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const *
            (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
              T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal) ∧
        Tendsto (fun E : Finset (Triads M.adm) ↦
          (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
            M.hT E B_blk ω - B_Λ ω‖) (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) ∧
        ∀ (ℱ : ℕ → Finset (Triads M.adm)),
          (∀ tr : Triads M.adm, ∃ m : ℕ, ∀ n ≥ m, tr ∈ ℱ n) →
          ∀ (hmem : ∀ m, MemLp (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
            M.hT (ℱ m) B_blk) (ENNReal.ofReal p) P),
          CauchySeq fun m ↦ (hmem m).toLp
            (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) M.hT (ℱ m) B_blk) := by
  let _ := hW.isProbabilityMeasure
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
  obtain ⟨C, hC, hbd⟩ := exists_wickBlock_eLpNorm_le hp heps hW M ass
  refine ⟨C, hC, fun Λ ↦ ?_⟩
  let M_p := C * M.C_m * M.C_S ^ 2 * M.sk.const
  have hMp : 0 ≤ M_p := model_const_nonneg M hC
  have hprop := assembledChaosOp_Lp_properties (σ := σ) (β := β) (ζ := ζ) M.hT M.adm M.gEnv eps
    hMaj (fun tr ↦ wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
    (wickBlockM2 heps hW M ass) (wickBlockM2_nonneg heps hW M ass)
    (fun tr ↦ aestronglyMeasurable_wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun tr ↦ ((wickBlockWitness heps hW M ass).choose_spec.2 Λ tr.2).1)
    (fun tr ↦ ((wickBlockWitness heps hW M ass).choose_spec.2 Λ tr.2).2)
    hp hMp (fun tr ↦ (hbd Λ tr.2).1) (fun tr ↦ (hbd Λ tr.2).2)
  refine ⟨hprop.1, hprop.2.1, hprop.2.2.1, ?_⟩
  intro ℱ hℱ_exh hmem
  exact hprop.2.2.2 ℱ (tendsto_atTop_of_exhausting hℱ_exh)

/-- Theorem `thm:Lp-assembly` (`\eqref{eq:Lp-conv}`, Wick-centered case): `L^p` (`2 ≤ p`)
convergence of `wickAssembledOp ... jL` to `wickAssembledOp ... ⊤` as `jL → ∞`, independently of
`GalerkinFiniteStateCondition`. -/
theorem wickAssembledOp_tendsto_cutoff (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    {p : ℝ} (hp : 2 ≤ p) :
    Tendsto (fun jL : ℕ ↦
      (eLpNorm (fun ω ↦
        ‖wickAssembledOp (σ := σ) (β := β) (ζ := ζ)
            heps hW M ass hMaj (jL : GalerkinCutoff) ω -
          wickAssembledOp (σ := σ) (β := β) (ζ := ζ)
            heps hW M ass hMaj ⊤ ω‖)
        (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) := by
  let _ := hW.isProbabilityMeasure
  obtain ⟨C, hC, hbd⟩ := exists_wickBlock_eLpNorm_le hp heps hW M ass
  let M_p := C * M.C_m * M.C_S ^ 2 * M.sk.const
  have hMp : 0 ≤ M_p := model_const_nonneg M hC
  exact tendsto_assembledChaosOp_cutoff (σ := σ) (β := β) (ζ := ζ) M.hT M.adm M.gEnv eps hMaj
    (fun jL tr ↦ wickBlockPath hW M ass (jL : GalerkinCutoff) tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun tr ↦ wickBlockPath hW M ass ⊤ tr.1.1 tr.1.2.1 tr.1.2.2)
    (wickBlockM2 heps hW M ass) (wickBlockM2_nonneg heps hW M ass)
    (fun jL tr ↦ aestronglyMeasurable_wickBlockPath hW M ass (jL : GalerkinCutoff)
      tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun tr ↦ aestronglyMeasurable_wickBlockPath hW M ass ⊤ tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun jL tr ↦ ((wickBlockWitness heps hW M ass).choose_spec.2 (jL : GalerkinCutoff) tr.2).1)
    (fun tr ↦ ((wickBlockWitness heps hW M ass).choose_spec.2 ⊤ tr.2).1)
    (fun jL tr ↦ ((wickBlockWitness heps hW M ass).choose_spec.2 (jL : GalerkinCutoff) tr.2).2)
    (fun tr ↦ ((wickBlockWitness heps hW M ass).choose_spec.2 ⊤ tr.2).2)
    hp hMp
    (fun jL tr ↦ (hbd (jL : GalerkinCutoff) tr.2).1)
    (fun tr ↦ (hbd ⊤ tr.2).1)
    (fun jL tr ↦ (hbd (jL : GalerkinCutoff) tr.2).2)
    (fun tr ↦ (hbd ⊤ tr.2).2)
    (fun tr ↦ tendsto_wickBlockPath_cutoff hp hW M ass tr.1.1 tr.1.2.1 tr.1.2.2)

/-- Every scalar pairing of `wickAssembledOp` lies in `wickSecondChaosSubmodule`. -/
theorem wickAssembledOp_eval_mem_secondChaos (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    (Λ : GalerkinCutoff)
    (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (g : L2Freq d) :
    ∃ hInt : MemLp (fun ω ↦
        ⟪(wickAssembledOp (σ := σ) (β := β) (ζ := ζ)
          heps hW M ass hMaj Λ ω w).toSeq jM t, g⟫) 2 P,
      hInt.toLp _ ∈ wickSecondChaosSubmodule hW := by
  let _ := hW.isProbabilityMeasure
  exact mem_secondChaos_assembledChaosOp (σ := σ) (β := β) (ζ := ζ) M.hT M.adm M.gEnv eps hMaj
    (fun tr ↦ wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
    (wickBlockM2 heps hW M ass) (wickBlockM2_nonneg heps hW M ass)
    (fun tr ↦ aestronglyMeasurable_wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
    (fun tr ↦ ((wickBlockWitness heps hW M ass).choose_spec.2 Λ tr.2).1)
    (fun tr ↦ ((wickBlockWitness heps hW M ass).choose_spec.2 Λ tr.2).2)
    (isClosed_wickSecondChaosSubmodule hW) w jM ht g fun tr s hs ↦
      wickBlockPath_eval_mem_secondChaos hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2
        ⟨(t, s), mem_timeSimplex_iff.mpr ⟨hs.1, hs.2, ht.2⟩⟩ _ g

end WickAssembly

end Papers.arxiv_2606_26065
