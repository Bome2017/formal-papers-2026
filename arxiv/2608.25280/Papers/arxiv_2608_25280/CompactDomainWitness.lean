module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.CompactDomainContraction

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Genuine-ERGM Non-Vacuity Witness for Compact-Domain Algorithm 1 Contraction

Constructs a genuine $3$-node undirected edge-count ERGM witness (`SimpleGraph (Fin 3)`) on the
compact domain `Fin 3 → BoxChainState 1 1 (1 / 2) 2` satisfying all standing hypotheses of
**Proposition 2** and **Theorem 3** from Section 3 of
`arXiv:2608.25280v1`: a literal $1$-step Markov auxiliary kernel `K_aux` with
$\mathrm{tvDist}(K_{\theta'}^1(x_0(\theta')), \pi(\cdot \mid \theta')) \le 1/20$,
unconditional Dobrushin contraction $\tau(P_{\mathrm{box}}) < 1$, and stationary probability
measures `PiL`, `PiH` with
$0 < \mathrm{tvDist}(\Pi_L, \Pi_H) \le \frac{H\,\varepsilon_L}{1 - \tau(P_{\mathrm{box}})}$.
See `CompactDomainContraction.lean` and `Papers/arxiv_2608_25280/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_25280

/-! ### 4. Genuine-ERGM Non-Vacuity Witness -/

private noncomputable def boxTriEdgeStat (G : SimpleGraph (Fin 3)) : Fin 1 → ℝ :=
  fun _ ↦ edgeCountSimpleGraph G

private lemma boxTriEdgeStat_le_three (G : SimpleGraph (Fin 3)) : boxTriEdgeStat G 0 ≤ 3 := by
  classical
  have hc : (undirectedDyads (Fin 3)).card = 3 := by decide
  rw [boxTriEdgeStat, edgeCountSimpleGraph_def]
  exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans_eq
    (by simp [hc])

private lemma boxTriEdgeStat_bot : boxTriEdgeStat (⊥ : SimpleGraph (Fin 3)) 0 = 0 := by
  rw [boxTriEdgeStat, edgeCountSimpleGraph_def]; simp

private lemma boxTriEdgeStat_top : boxTriEdgeStat (⊤ : SimpleGraph (Fin 3)) 0 = 3 := by
  have hne : ∀ e ∈ undirectedDyads (Fin 3), e.1 ≠ e.2 := by decide
  have hc : (undirectedDyads (Fin 3)).card = 3 := by decide
  rw [boxTriEdgeStat, edgeCountSimpleGraph_def]
  exact (Finset.sum_congr rfl fun e he ↦
    by split_ifs with h <;> [rfl; exact absurd (hne e he) h]).trans (by simp [hc])

private lemma box_simpleGraph3_card_le : Fintype.card (SimpleGraph (Fin 3)) ≤ 8 := by
  classical
  let φ : SimpleGraph (Fin 3) → Bool × Bool × Bool :=
    fun G ↦ (decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 1 2))
  refine (Fintype.card_le_of_injective φ fun G₁ G₂ h ↦ ?_).trans (by decide)
  have h01 : G₁.Adj 0 1 ↔ G₂.Adj 0 1 := by simpa [φ] using congrArg Prod.fst h
  have h02 : G₁.Adj 0 2 ↔ G₂.Adj 0 2 := by simpa [φ] using congrArg (Prod.fst ∘ Prod.snd) h
  have h12 : G₁.Adj 1 2 ↔ G₂.Adj 1 2 := by simpa [φ] using congrArg (Prod.snd ∘ Prod.snd) h
  ext u v; fin_cases u <;> fin_cases v <;> first | exact h01 | exact h02 | exact h12 |
    (rw [G₁.adj_comm, G₂.adj_comm]; first | exact h01 | exact h02 | exact h12) | simp

private def boxDiagSigmaMat (σ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![σ ^ 2]]

private lemma posDef_boxDiagSigmaMat {σ : ℝ} (hσ : 0 < σ) : (boxDiagSigmaMat σ).PosDef := by
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp [boxDiagSigmaMat], fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (Finsupp.ext fun i ↦ Fin.eq_zero i ▸ h0)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_one,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_one]
  simp only [boxDiagSigmaMat, Matrix.of_apply, Matrix.cons_val_zero, star_trivial]
  nlinarith [mul_pos (sq_pos_of_pos hσ) (sq_pos_iff.mpr hx0)]

private lemma gaussianInnovationDensity_boxDiagSigmaMat {σ : ℝ} (hσ : 0 < σ) (u : Fin 1 → ℝ) :
    gaussianInnovationDensity (boxDiagSigmaMat σ) u = (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
      (σ ^ 2) ^ (-(1 : ℝ) / 2) * Real.exp (-(u 0) ^ 2 / (2 * σ ^ 2)) := by
  let invM : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(σ ^ 2)⁻¹]]
  have hinv : (boxDiagSigmaMat σ)⁻¹ = invM := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i; fin_cases j; simp [boxDiagSigmaMat, invM, Matrix.mul_apply, hσ.ne'])
  have hinner : inner ℝ (MeasurableEquiv.toLp 2 (Fin 1 → ℝ) u)
      (Matrix.toEuclideanLin (boxDiagSigmaMat σ)⁻¹ (MeasurableEquiv.toLp 2 (Fin 1 → ℝ) u)) =
      (u 0) ^ 2 / σ ^ 2 := by
    rw [hinv, PiLp.inner_apply, Fin.sum_univ_one]
    change (Matrix.mulVec invM u 0) * u 0 = _; simp [invM, Matrix.mulVec, dotProduct]; ring
  rw [gaussianInnovationDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; simp only [sub_zero, Fintype.card_fin, Nat.cast_one, hinner,
    show (boxDiagSigmaMat σ).det = σ ^ 2 by simp [boxDiagSigmaMat]]; congr 2; ring

private lemma acceptRejectKernel_of_mem {Θ : Type*} [MeasurableSpace Θ] (Q : Kernel Θ Θ)
    [IsSFiniteKernel Q] {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α))
    (hα_le : ∀ θ θ', α θ θ' ≤ 1) (θ : Θ) {A : Set Θ} (hA : MeasurableSet A) (hθ : θ ∈ A) :
    acceptRejectKernel Q α θ A = Q θ A + ∫⁻ θ' in Aᶜ, (1 - α θ θ') ∂(Q θ) := by
  rw [acceptRejectKernel_apply' Q hα θ hA, Set.indicator_of_mem hθ, Pi.one_apply, one_mul,
    ← lintegral_add_compl (fun θ' ↦ 1 - α θ θ') hA (μ := Q θ), ← add_assoc,
    ← lintegral_add_left hα.of_uncurry_left]
  congr 1; rw [← setLIntegral_one (μ := Q θ)]
  exact lintegral_congr fun θ' ↦ add_tsub_cancel_of_le (hα_le θ θ')

private lemma boxThetaVol1_Icc_eq {a b : ℝ} (_ha : -1 ≤ a) (_hab : a ≤ b) (_hb : b ≤ 1) :
    boxThetaVol 1 1 {θ : BoxTheta 1 1 | a ≤ θ.1 0 ∧ θ.1 0 ≤ b} = ENNReal.ofReal (b - a) := by
  have hval : Subtype.val '' {θ : BoxTheta 1 1 | a ≤ θ.1 0 ∧ θ.1 0 ≤ b} =
      Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b := by
    ext x; simp only [mem_image, Set.mem_ofPred_eq, Subtype.exists, mem_boxTheta, mem_univ_pi,
      mem_Icc]
    exact ⟨fun ⟨y, _, hy, h⟩ j ↦ by fin_cases j; exact h ▸ hy, fun h ↦ ⟨x, fun j ↦
      abs_le.mpr ⟨by linarith [(h j).1], by linarith [(h j).2]⟩, h 0, rfl⟩⟩
  rw [boxThetaVol_def, (MeasurableEmbedding.subtype_coe (measurableSet_boxTheta 1 1)).comap_apply,
    hval, volume_pi_pi, Fin.prod_univ_one, Real.volume_Icc]

private noncomputable def boxResetAuxLaw (θ' : Fin 1 → ℝ) (y' : SimpleGraph (Fin 3)) : ℝ :=
  (39 / 40 : ℝ) * ergmProb boxTriEdgeStat θ' y' +
    @ite ℝ (y' = ⊥) (Classical.propDecidable _) (1 / 40) 0

private lemma boxResetAuxLaw_eq_auxLaw (m : MeasurableSpace (SimpleGraph (Fin 3)))
    (hs : @MeasurableSingletonClass (SimpleGraph (Fin 3)) m) (θ' : Fin 1 → ℝ)
    (y' : SimpleGraph (Fin 3)) :
    @auxLawFromKernel (SimpleGraph (Fin 3)) m 1
      (fun θ ↦ @resetMixtureKernel (SimpleGraph (Fin 3)) m (39 / 40)
        (ergmMeasure boxTriEdgeStat θ)) 1 (fun _ ↦ ⊥) θ' y' = boxResetAuxLaw θ' y' := by
  classical
  let _ : MeasurableSpace (SimpleGraph (Fin 3)) := m
  let _ : MeasurableSingletonClass (SimpleGraph (Fin 3)) := hs
  rw [@auxLawFromKernel_def (SimpleGraph (Fin 3)) m 1, pow_one,
    @resetMixtureKernel_apply' (SimpleGraph (Fin 3)) m,
    show (1 - 39 / 40 : ℝ) = 1 / 40 by norm_num, ergmMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y'), ergmPMF_apply,
    Measure.dirac_apply' _ (measurableSet_singleton y'), ENNReal.toReal_add (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (by rw [Set.indicator_apply]; split_ifs <;> simp))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (ergmProb_pos _ _ _).le]
  by_cases hy : y' = ⊥
  · simp [boxResetAuxLaw, hy]; ring
  · simp [boxResetAuxLaw, hy, Ne.symm hy]

private lemma box_ergmPartition_le (θ : BoxTheta 1 1) :
    ergmPartition boxTriEdgeStat θ.1 ≤ 8 * Real.exp 3 := by
  rw [ergmPartition_def]
  calc ∑ G : SimpleGraph (Fin 3), Real.exp (dotProduct θ.1 (boxTriEdgeStat G))
    _ ≤ ∑ _G : SimpleGraph (Fin 3), Real.exp 3 := Finset.sum_le_sum fun G _ ↦
        Real.exp_le_exp.mpr (by
          rw [dotProduct, Fin.sum_univ_one]
          nlinarith [abs_le.mp (θ.2 0), boxTriEdgeStat_le_three G,
            show 0 ≤ boxTriEdgeStat G 0 from edgeCountSimpleGraph_nonneg G])
    _ ≤ 8 * Real.exp 3 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr box_simpleGraph3_card_le)
          (Real.exp_pos 3).le

private lemma box_witness_acc_mono (θ θ' : BoxTheta 1 1) (t : BoxLatent 1 (1 / 2) 2)
    {q : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ} (hq : ∀ a b, 0 ≤ q a b) (y' : SimpleGraph (Fin 3)) :
    (θ.1 0 ≤ θ'.1 0 → exchangeAcceptProb boxTriEdgeStat ⊥ y' (condGaussPrior 1 t.1) q θ.1 θ'.1 ≤
      exchangeAcceptProb boxTriEdgeStat ⊥ ⊥ (condGaussPrior 1 t.1) q θ.1 θ'.1) ∧
    (θ'.1 0 ≤ θ.1 0 → exchangeAcceptProb boxTriEdgeStat ⊥ ⊥ (condGaussPrior 1 t.1) q θ.1 θ'.1 ≤
      exchangeAcceptProb boxTriEdgeStat ⊥ y' (condGaussPrior 1 t.1) q θ.1 θ'.1) := by
  have hnn : 0 ≤ (condGaussPrior 1 t.1 θ'.1 / condGaussPrior 1 t.1 θ.1) *
      (q θ'.1 θ.1 / q θ.1 θ'.1) := mul_nonneg (div_nonneg (condGaussPrior_pos (by norm_num)
    t.1 _).le (condGaussPrior_pos (by norm_num) t.1 _).le) (div_nonneg (hq _ _) (hq _ _))
  have hrw : ∀ a b : Fin 1 → ℝ, exchangeRatio boxTriEdgeStat ⊥ y' (condGaussPrior 1 t.1) q a b =
      Real.exp ((a 0 - b 0) * boxTriEdgeStat y' 0) *
        ((condGaussPrior 1 t.1 b / condGaussPrior 1 t.1 a) * (q b a / q a b)) := fun a b ↦ by
    rw [exchangeRatio_def, dotProduct, Fin.sum_univ_one, Pi.sub_apply, Pi.sub_apply,
      boxTriEdgeStat_bot, sub_zero, mul_assoc]
  have hbot : exchangeRatio boxTriEdgeStat ⊥ ⊥ (condGaussPrior 1 t.1) q θ.1 θ'.1 =
      (condGaussPrior 1 t.1 θ'.1 / condGaussPrior 1 t.1 θ.1) * (q θ'.1 θ.1 / q θ.1 θ'.1) := by
    rw [exchangeRatio_def, sub_self, dotProduct_zero, Real.exp_zero, one_mul]
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩ <;> rw [exchangeAcceptProb_def, exchangeAcceptProb_def] <;>
    refine min_le_min le_rfl ?_ <;> rw [hrw, hbot]
  · exact mul_le_of_le_one_left hnn (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (edgeCountSimpleGraph_nonneg y')))
  · exact le_mul_of_one_le_left hnn
      (Real.one_le_exp (mul_nonneg (by linarith) (edgeCountSimpleGraph_nonneg y')))

private lemma box_witness_alpha_diff (θ θ' : BoxTheta 1 1) (t : BoxLatent 1 (1 / 2) 2)
    (q : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) {μ_L : (Fin 1 → ℝ) → SimpleGraph (Fin 3) → ℝ}
    (hμ_eq : ∀ u y', μ_L u y' = boxResetAuxLaw u y') :
    genAuxExpectedAcceptProb boxTriEdgeStat ⊥ (condGaussPrior 1 t.1) q μ_L θ.1 θ'.1 -
        genAuxExpectedAcceptProb boxTriEdgeStat ⊥ (condGaussPrior 1 t.1) q
          (fun u v ↦ ergmProb boxTriEdgeStat u v) θ.1 θ'.1 =
      (1 / 40 : ℝ) * ∑ y' : SimpleGraph (Fin 3), ergmProb boxTriEdgeStat θ'.1 y' *
        (exchangeAcceptProb boxTriEdgeStat ⊥ ⊥ (condGaussPrior 1 t.1) q θ.1 θ'.1 -
          exchangeAcceptProb boxTriEdgeStat ⊥ y' (condGaussPrior 1 t.1) q θ.1 θ'.1) := by
  have hbot : (∑ y' : SimpleGraph (Fin 3),
      @ite ℝ (y' = ⊥) (Classical.propDecidable _) (1 / 40) 0 *
        exchangeAcceptProb boxTriEdgeStat ⊥ y' (condGaussPrior 1 t.1) q θ.1 θ'.1) =
      (1 / 40 : ℝ) *
        exchangeAcceptProb boxTriEdgeStat ⊥ ⊥ (condGaussPrior 1 t.1) q θ.1 θ'.1 := by
    rw [Finset.sum_eq_single (⊥ : SimpleGraph (Fin 3))]
    · simp
    · intro y' _ hy'; simp [hy']
    · intro hmem; exact absurd (Finset.mem_univ (⊥ : SimpleGraph (Fin 3))) hmem
  simp_rw [genAuxExpectedAcceptProb_def, hμ_eq, boxResetAuxLaw, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, hbot, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_ergmProb, one_mul]
  ring

private lemma box_witness_alpha_cmp (θ θ' : BoxTheta 1 1) (t : BoxLatent 1 (1 / 2) 2)
    (q : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (hq : ∀ a b, 0 ≤ q a b)
    {μ_L : (Fin 1 → ℝ) → SimpleGraph (Fin 3) → ℝ} (hμ_eq : ∀ u y', μ_L u y' = boxResetAuxLaw u y') :
    (θ.1 0 ≤ θ'.1 0 → genAuxExpectedAcceptProb boxTriEdgeStat ⊥ (condGaussPrior 1 t.1) q
        (fun u v ↦ ergmProb boxTriEdgeStat u v) θ.1 θ'.1 ≤
      genAuxExpectedAcceptProb boxTriEdgeStat ⊥ (condGaussPrior 1 t.1) q μ_L θ.1 θ'.1) ∧
    (θ'.1 0 ≤ θ.1 0 → genAuxExpectedAcceptProb boxTriEdgeStat ⊥ (condGaussPrior 1 t.1) q
        μ_L θ.1 θ'.1 ≤ genAuxExpectedAcceptProb boxTriEdgeStat ⊥ (condGaussPrior 1 t.1) q
        (fun u v ↦ ergmProb boxTriEdgeStat u v) θ.1 θ'.1) := by
  have hd := box_witness_alpha_diff θ θ' t q hμ_eq
  refine ⟨fun hcmp ↦ ?_, fun hcmp ↦ ?_⟩
  · have hs : 0 ≤ ∑ y', ergmProb boxTriEdgeStat θ'.1 y' *
        (exchangeAcceptProb boxTriEdgeStat ⊥ ⊥ (condGaussPrior 1 t.1) q θ.1 θ'.1 -
          exchangeAcceptProb boxTriEdgeStat ⊥ y' (condGaussPrior 1 t.1) q θ.1 θ'.1) :=
      Finset.sum_nonneg fun y' _ ↦ mul_nonneg (ergmProb_pos _ _ _).le
        (sub_nonneg.mpr ((box_witness_acc_mono θ θ' t hq y').1 hcmp))
    linarith
  · have hs : ∑ y', ergmProb boxTriEdgeStat θ'.1 y' *
        (exchangeAcceptProb boxTriEdgeStat ⊥ ⊥ (condGaussPrior 1 t.1) q θ.1 θ'.1 -
          exchangeAcceptProb boxTriEdgeStat ⊥ y' (condGaussPrior 1 t.1) q θ.1 θ'.1) ≤ 0 :=
      Finset.sum_nonpos fun y' _ ↦ mul_nonpos_of_nonneg_of_nonpos (ergmProb_pos _ _ _).le
        (sub_nonpos.mpr ((box_witness_acc_mono θ θ' t hq y').2 hcmp))
    linarith

private noncomputable def boxWitnessS : Matrix (Fin 1) (Fin 1) ℝ := boxDiagSigmaMat 4
private lemma posDef_boxWitnessS : boxWitnessS.PosDef := posDef_boxDiagSigmaMat (by norm_num)
private noncomputable def boxWPhi : (Fin 1 → ℝ) → ℝ := gaussianInnovationDensity boxWitnessS
private noncomputable def boxWQ (θpop : Fin 3 → Fin 1 → ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
  popDEProposalDensity (1 / 2) boxWPhi θpop 0
private noncomputable def boxWCq : ℝ :=
  ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 ^ 2 : ℝ) ^ (-(1 : ℝ) / 2)) * Real.exp (-1 / 8)
private noncomputable def boxWCα : ℝ :=
  (1 / 40 : ℝ) * (1 / (8 * Real.exp 3)) * ((1 - Real.exp (-3 / 2)) * Real.exp (-137 / 72))
private noncomputable def boxWAcc (μ : (Fin 1 → ℝ) → SimpleGraph (Fin 3) → ℝ)
    (θpop : Fin 3 → Fin 1 → ℝ) (t θ θ' : Fin 1 → ℝ) : ℝ :=
  genAuxExpectedAcceptProb boxTriEdgeStat ⊥ (condGaussPrior 1 t) (boxWQ θpop) μ θ θ'

private noncomputable def boxWitnessIdealK :
    Kernel (Fin 3 → BoxChainState 1 1 (1 / 2) 2) (Fin 3 → BoxChainState 1 1 (1 / 2) 2) :=
  idealTruncPopExchangeGibbsKernel (H := 3) (lam1 := 1) (lam2 := 1) boxTriEdgeStat ⊥ (by norm_num)
    (by norm_num) (by decide) (1 / 2) (measurable_gaussianInnovationDensity boxWitnessS)
    (gaussianInnovationDensity_nonneg boxWitnessS)
    (integrable_gaussianInnovationDensity posDef_boxWitnessS)
    (integral_gaussianInnovationDensity_eq_one posDef_boxWitnessS) 1 (by norm_num) (by norm_num)

private noncomputable def boxWitnessApproxK {μ_L : (Fin 1 → ℝ) → SimpleGraph (Fin 3) → ℝ}
    (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_L θ' y')) (hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y')
    (hμ_sum : ∀ θ', ∑ y', μ_L θ' y' = 1) :
    Kernel (Fin 3 → BoxChainState 1 1 (1 / 2) 2) (Fin 3 → BoxChainState 1 1 (1 / 2) 2) :=
  truncPopExchangeGibbsKernel (H := 3) (lam1 := 1) (lam2 := 1) boxTriEdgeStat ⊥ (by norm_num)
    (by norm_num) (by decide) (1 / 2) (measurable_gaussianInnovationDensity boxWitnessS)
    (gaussianInnovationDensity_nonneg boxWitnessS)
    (integrable_gaussianInnovationDensity posDef_boxWitnessS)
    (integral_gaussianInnovationDensity_eq_one posDef_boxWitnessS)
    hμ_meas hμ_nn hμ_sum 1 (by norm_num) (by norm_num)

private lemma boxWitness_S_good_bounds {μ_L : (Fin 1 → ℝ) → SimpleGraph (Fin 3) → ℝ}
    (hμ_eq : ∀ θ' y', μ_L θ' y' = boxResetAuxLaw θ' y')
    (z : Fin 3 → BoxChainState 1 1 (1 / 2) 2) (hz_lo : -(1 / 4 : ℝ) ≤ (z 0).1.1 0)
    (hz_hi : (z 0).1.1 0 ≤ 0) {θ' : BoxTheta 1 1} (hθ' : 1 / 2 ≤ θ'.1 0 ∧ θ'.1 0 ≤ 2 / 3) :
    let q := boxWQ (fun i ↦ (z i).1.1)
    boxWCq ≤ q (z 0).1.1 θ'.1 ∧ boxWCα ≤
      boxWAcc μ_L (fun i ↦ (z i).1.1) (z 0).2.1 (z 0).1.1 θ'.1 -
      boxWAcc (fun u v ↦ ergmProb boxTriEdgeStat u v) (fun i ↦ (z i).1.1)
        (z 0).2.1 (z 0).1.1 θ'.1 := by
  intro q; let θ := (z 0).1; let t := (z 0).2; let θpop := fun i ↦ (z i).1.1
  let c_norm := (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 ^ 2 : ℝ) ^ (-(1 : ℝ) / 2)
  have hc_norm : 0 < c_norm := by dsimp only [c_norm]; positivity
  have hcard : (0 : ℝ) < (admissiblePairs 3 0).card :=
    Nat.cast_pos.mpr (admissiblePairs_nonempty (by decide) 0).card_pos
  have hqt : ∀ k ∈ admissiblePairs 3 0,
      boxWCq ≤ boxWPhi (θ'.1 - θ.1 - (1 / 2 : ℝ) • (θpop k.1 - θpop k.2)) ∧
        Real.exp (-1 / 8) * boxWPhi (θ'.1 - θ.1 - (1 / 2 : ℝ) • (θpop k.1 - θpop k.2)) ≤
          boxWPhi (θ.1 - θ'.1 - (1 / 2 : ℝ) • (θpop k.1 - θpop k.2)) ∧
        boxWPhi (θ.1 - θ'.1 - (1 / 2 : ℝ) • (θpop k.1 - θpop k.2)) ≤
          Real.exp (1 / 8) *
            boxWPhi (θ'.1 - θ.1 - (1 / 2 : ℝ) • (θpop k.1 - θpop k.2)) := fun k _ ↦ by
    let d := (1 / 2 : ℝ) * (θpop k.1 0 - θpop k.2 0)
    have hd : -1 ≤ d ∧ d ≤ 1 := by dsimp only [d, θpop]; exact
      ⟨by linarith [abs_le.mp ((z k.1).1.2 0), abs_le.mp ((z k.2).1.2 0)],
       by linarith [abs_le.mp ((z k.1).1.2 0), abs_le.mp ((z k.2).1.2 0)]⟩
    have hu₁ : (θ'.1 0 - θ.1 0 - d) ^ 2 ≤ 4 := by nlinarith [hθ'.1, hθ'.2, hd.1, hd.2]
    have hsq_diff : -4 ≤ (θ'.1 0 - θ.1 0 - d) ^ 2 - (θ.1 0 - θ'.1 0 - d) ^ 2 ∧
        (θ'.1 0 - θ.1 0 - d) ^ 2 - (θ.1 0 - θ'.1 0 - d) ^ 2 ≤ 4 := by
      rw [show (θ'.1 0 - θ.1 0 - d) ^ 2 - (θ.1 0 - θ'.1 0 - d) ^ 2 =
        -4 * (θ'.1 0 - θ.1 0) * d by ring]; constructor <;> nlinarith [hθ'.1, hθ'.2, hd.1, hd.2]
    dsimp only [boxWPhi, boxWitnessS, boxWCq]
    rw [gaussianInnovationDensity_boxDiagSigmaMat (σ := 4) (by norm_num),
      gaussianInnovationDensity_boxDiagSigmaMat (σ := 4) (by norm_num)]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [d] at hu₁ hsq_diff
    refine ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc_norm.le, ?_, ?_⟩ <;>
    · rw [mul_left_comm (Real.exp _), ← Real.exp_add]; exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [hsq_diff.1, hsq_diff.2])) hc_norm.le
  have hq_lo : boxWCq ≤ q θ.1 θ'.1 := by
    dsimp only [q, boxWQ]; rw [popDEProposalDensity_def]
    exact (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne',
        one_mul] : boxWCq = ((admissiblePairs 3 0).card : ℝ)⁻¹ * ∑ _k ∈ admissiblePairs 3 0,
        boxWCq).trans_le (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ (hqt k hk).1)
        (inv_nonneg.mpr hcard.le))
  have hq_pos : 0 < q θ.1 θ'.1 := (mul_pos hc_norm (Real.exp_pos _)).trans_le hq_lo
  have hq_nn := popDEProposalDensity_nonneg (1 / 2) (gaussianInnovationDensity_nonneg boxWitnessS)
    θpop 0
  have hq_ratio : Real.exp (-1 / 8) ≤ q θ'.1 θ.1 / q θ.1 θ'.1 ∧
      q θ'.1 θ.1 / q θ.1 θ'.1 ≤ Real.exp (1 / 8) := by
    refine ⟨(le_div_iff₀ hq_pos).mpr ?_, (div_le_iff₀ hq_pos).mpr ?_⟩ <;>
    · dsimp only [q, boxWQ]; rw [popDEProposalDensity_def, popDEProposalDensity_def, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard.le); rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ by first | exact (hqt k hk).2.1 | exact (hqt k hk).2.2
  have ht := t.2 0
  have ht1 : 1 < t.1 0 := by linarith
  have hts : 0 < t.1 0 - 1 := by linarith
  have hpr_bd : Real.exp (-16 / 9) ≤ condGaussPrior 1 t.1 θ'.1 / condGaussPrior 1 t.1 θ.1 ∧
      condGaussPrior 1 t.1 θ'.1 / condGaussPrior 1 t.1 θ.1 ≤ Real.exp (-3 / 8) := by
    rw [condGaussPrior_def, condGaussPrior_def, Fin.prod_univ_one, Fin.prod_univ_one,
      condGaussPrior1D_of_one_lt 1 ht1, condGaussPrior1D_of_one_lt 1 ht1, mul_div_mul_left _ _
      (Real.sqrt_pos.mpr (by positivity)).ne', ← Real.exp_sub]
    have h1 : 2 ≤ t.1 0 / (t.1 0 - 1) := (le_div_iff₀ hts).mpr (by linarith)
    have h2 : t.1 0 / (t.1 0 - 1) ≤ 4 := (div_le_iff₀ hts).mpr (by linarith)
    have h3 : 3 / 16 ≤ (θ'.1 0) ^ 2 - (θ.1 0) ^ 2 ∧ (θ'.1 0) ^ 2 - (θ.1 0) ^ 2 ≤ 4 / 9 :=
      ⟨by nlinarith [hθ'.1, hθ'.2], by nlinarith [hθ'.1, hθ'.2]⟩
    have hexp : -(t.1 0 * 1 / (t.1 0 - 1)) * (θ'.1 0) ^ 2 - -(t.1 0 * 1 / (t.1 0 - 1)) *
        (θ.1 0) ^ 2 = -(t.1 0 / (t.1 0 - 1)) * ((θ'.1 0) ^ 2 - (θ.1 0) ^ 2) := by ring
    exact ⟨Real.exp_le_exp.mpr (by rw [hexp]; nlinarith),
      Real.exp_le_exp.mpr (by rw [hexp]; nlinarith)⟩
  let ratio0 := (condGaussPrior 1 t.1 θ'.1 / condGaussPrior 1 t.1 θ.1) * (q θ'.1 θ.1 / q θ.1 θ'.1)
  have hrat_nn : 0 ≤ ratio0 := mul_nonneg (div_nonneg (condGaussPrior_pos (by norm_num) t.1 _).le
    (condGaussPrior_pos (by norm_num) t.1 _).le) (div_nonneg (hq_nn _ _) hq_pos.le)
  have hbot_le : ratio0 ≤ 1 := (mul_le_mul hpr_bd.2 hq_ratio.2 (div_nonneg (hq_nn _ _) hq_pos.le)
    (Real.exp_pos _).le).trans ((by rw [← Real.exp_add]; congr 1; ring : Real.exp (-3 / 8) *
    Real.exp (1 / 8) = Real.exp (-1 / 4)).trans_le (Real.exp_le_one_iff.mpr (by norm_num)))
  have hbot_ge : Real.exp (-137 / 72) ≤ ratio0 := (by rw [← Real.exp_add]; congr 1; ring :
    Real.exp (-137 / 72) = Real.exp (-16 / 9) * Real.exp (-1 / 8)).trans_le (mul_le_mul hpr_bd.1
    hq_ratio.1 (Real.exp_pos _).le (div_nonneg (condGaussPrior_pos (by norm_num) t.1 _).le
    (condGaussPrior_pos (by norm_num) t.1 _).le))
  let ea := fun y' ↦ exchangeAcceptProb boxTriEdgeStat ⊥ y' (condGaussPrior 1 t.1) q θ.1 θ'.1
  have htop_le : exchangeRatio boxTriEdgeStat ⊥ ⊤ (condGaussPrior 1 t.1) q θ.1 θ'.1 ≤
      Real.exp (-3 / 2) * ratio0 := by
    rw [exchangeRatio_def, dotProduct, Fin.sum_univ_one, Pi.sub_apply, Pi.sub_apply,
      boxTriEdgeStat_bot, boxTriEdgeStat_top, sub_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hθ'.1])) hrat_nn
  have hacc_gap : (1 - Real.exp (-3 / 2)) * Real.exp (-137 / 72) ≤ ea ⊥ - ea ⊤ := by
    have hprod_le : exchangeRatio boxTriEdgeStat ⊥ ⊤ (condGaussPrior 1 t.1) q θ.1 θ'.1 ≤ 1 :=
      htop_le.trans ((mul_le_mul (Real.exp_le_one_iff.mpr (by norm_num)) hbot_le
        ((Real.exp_pos _).le.trans hbot_ge) zero_le_one).trans_eq (one_mul 1))
    dsimp only [ea]
    rw [exchangeAcceptProb_def, exchangeAcceptProb_def, exchangeRatio_def,
      sub_self, dotProduct_zero, Real.exp_zero, one_mul, min_eq_right hbot_le,
      min_eq_right hprod_le]
    nlinarith [Real.exp_le_one_iff.mpr (show (-3 / 2 : ℝ) ≤ 0 by norm_num)]
  have hergm_top : 1 / (8 * Real.exp 3) ≤ ergmProb boxTriEdgeStat θ'.1 ⊤ := by
    rw [ergmProb_def]; exact div_le_div₀ (Real.exp_pos _).le (Real.one_le_exp (by
      rw [dotProduct, Fin.sum_univ_one, boxTriEdgeStat_top]; nlinarith [hθ'.1]))
      (ergmPartition_pos _ _) (box_ergmPartition_le θ')
  have hterm_ge := Finset.single_le_sum (f := fun y' : SimpleGraph (Fin 3) ↦
      ergmProb boxTriEdgeStat θ'.1 y' * (ea ⊥ - ea y')) (fun y' _ ↦ mul_nonneg
      (ergmProb_pos _ _ _).le (sub_nonneg.mpr ((box_witness_acc_mono θ θ' t hq_nn y').1
        (by linarith [hθ'.1])))) (Finset.mem_univ (⊤ : SimpleGraph (Fin 3)))
  have hdiff := box_witness_alpha_diff θ θ' t q hμ_eq
  have hmul_gap := mul_le_mul hergm_top hacc_gap (mul_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by norm_num))) (Real.exp_pos _).le) (ergmProb_pos _ _ _).le
  exact ⟨hq_lo, by dsimp only [boxWAcc, boxWCα, ea] at *; linarith⟩

private lemma truncBox_witness_head_bounds {μ_L : (Fin 1 → ℝ) → SimpleGraph (Fin 3) → ℝ}
    (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_L θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y') (hμ_sum : ∀ θ', ∑ y', μ_L θ' y' = 1)
    (hμ_eq : ∀ θ' y', μ_L θ' y' = boxResetAuxLaw θ' y') :
    let A : Set (Fin 3 → BoxChainState 1 1 (1 / 2) 2) := {w | 0 < (w 0).1.1 0}
    (∀ z, boxWitnessIdealK z A ≤ boxWitnessApproxK hμ_meas hμ_nn hμ_sum z A) ∧
      ∃ c_strict : ℝ, 0 < c_strict ∧ ∀ z, -(1 / 4 : ℝ) ≤ (z 0).1.1 0 → (z 0).1.1 0 ≤ 0 →
        boxWitnessIdealK z A + ENNReal.ofReal c_strict ≤
          boxWitnessApproxK hμ_meas hμ_nn hμ_sum z A := by
  intro A; let A₀ : Set (BoxTheta 1 1) := {u | 0 < u.1 0}
  let S_good : Set (BoxTheta 1 1) := {u | 1 / 2 ≤ u.1 0 ∧ u.1 0 ≤ 2 / 3}
  have hm0 : Measurable fun u : BoxTheta 1 1 ↦ u.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hA₀ : MeasurableSet A₀ := measurableSet_lt measurable_const hm0
  have hS_meas : MeasurableSet S_good :=
    (measurableSet_le measurable_const hm0).inter (measurableSet_le hm0 measurable_const)
  have hc_q : 0 < boxWCq := by dsimp only [boxWCq]; positivity
  have hc_α : 0 < boxWCα := mul_pos (mul_pos (by norm_num) (by positivity))
    (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (Real.exp_pos _))
  have hhead : ∀ z : Fin 3 → BoxChainState 1 1 (1 / 2) 2,
      boxWitnessIdealK z A = truncStageOneCondKernel boxTriEdgeStat ⊥ 1 (1 / 2)
        (measurable_gaussianInnovationDensity boxWitnessS)
        (fun u v ↦ ergmProb boxTriEdgeStat u v) 1 (1 / 2) 2 0 z (z 0).2 (z 0).1 A₀ ∧
      boxWitnessApproxK hμ_meas hμ_nn hμ_sum z A = truncStageOneCondKernel boxTriEdgeStat ⊥ 1
        (1 / 2) (measurable_gaussianInnovationDensity boxWitnessS) μ_L 1 (1 / 2) 2 0 z (z 0).2
        (z 0).1 A₀ := fun z ↦
    ⟨idealTruncPopExchangeGibbsKernel_head_apply _ _ _ _ _ _ _ _ _ _ _ _ _ z hA₀,
     truncPopExchangeGibbsKernel_head_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z hA₀⟩
  have hmk : ∀ θpop : Fin 3 → Fin 1 → ℝ, IsMarkovKernel (truncBoxProposalKernel 1 (1 / 2)
      (measurable_gaussianInnovationDensity boxWitnessS) θpop 0) := fun θpop ↦
    isMarkovKernel_truncBoxProposalKernel 1 (by decide) (1 / 2)
      (measurable_gaussianInnovationDensity boxWitnessS) (gaussianInnovationDensity_nonneg
      boxWitnessS) (integrable_gaussianInnovationDensity posDef_boxWitnessS)
      (integral_gaussianInnovationDensity_eq_one posDef_boxWitnessS) θpop 0
  have hα_id : ∀ (t_h : Fin 1 → ℝ) (θpop : Fin 3 → Fin 1 → ℝ), Measurable (Function.uncurry
      fun a b : BoxTheta 1 1 ↦ ENNReal.ofReal (genAuxExpectedAcceptProb boxTriEdgeStat ⊥
        (condGaussPrior 1 t_h) (popDEProposalDensity (1 / 2)
          (gaussianInnovationDensity boxWitnessS) θpop 0)
        (fun u v ↦ ergmProb boxTriEdgeStat u v) a.1 b.1)) := fun t_h θpop ↦
    measurable_truncExchangeAccept_pair boxTriEdgeStat ⊥ 1 (1 / 2)
      (measurable_gaussianInnovationDensity boxWitnessS)
      (fun y' ↦ (continuous_ergmProb _ y').measurable) 1 t_h θpop 0
  have hα_L : ∀ (t_h : Fin 1 → ℝ) (θpop : Fin 3 → Fin 1 → ℝ), Measurable (Function.uncurry
      fun a b : BoxTheta 1 1 ↦ ENNReal.ofReal (genAuxExpectedAcceptProb boxTriEdgeStat ⊥
        (condGaussPrior 1 t_h) (popDEProposalDensity (1 / 2)
          (gaussianInnovationDensity boxWitnessS) θpop 0) μ_L a.1 b.1)) := fun t_h θpop ↦
    measurable_truncExchangeAccept_pair boxTriEdgeStat ⊥ 1 (1 / 2)
      (measurable_gaussianInnovationDensity boxWitnessS) hμ_meas 1 t_h θpop 0
  refine ⟨fun z ↦ ?_, boxWCα * (boxWCq / 6), by positivity, fun z hz_lo hz_hi ↦ ?_⟩
  · rw [(hhead z).1, (hhead z).2]; let θ := (z 0).1; let t := (z 0).2
    let θpop := fun i ↦ (z i).1.1; let q := boxWQ θpop
    have hq_nn := popDEProposalDensity_nonneg (1 / 2)
      (gaussianInnovationDensity_nonneg boxWitnessS) θpop 0
    have := hmk θpop; by_cases hθ : θ ∈ A₀
    · rw [truncStageOneCondKernel_def, truncStageOneCondKernel_def,
        acceptRejectKernel_of_mem _ (hα_id t.1 θpop) (fun _ _ ↦ ENNReal.ofReal_le_one.mpr
          (genAuxExpectedAcceptProb_le_one _ _ _ _ (fun u v ↦ (ergmProb_pos _ u v).le)
            (fun u ↦ sum_ergmProb _ u) _ _)) θ hA₀ hθ,
        acceptRejectKernel_of_mem _ (hα_L t.1 θpop) (fun _ _ ↦ ENNReal.ofReal_le_one.mpr
          (genAuxExpectedAcceptProb_le_one _ _ _ _ hμ_nn hμ_sum _ _)) θ hA₀ hθ]
      exact add_le_add le_rfl (lintegral_mono_ae (ae_restrict_of_forall_mem hA₀.compl fun θ' hθ' ↦
        tsub_le_tsub_left (ENNReal.ofReal_le_ofReal ((box_witness_alpha_cmp θ θ' t q hq_nn
          hμ_eq).2 (by have : 0 < θ.1 0 := hθ; have : θ'.1 0 ≤ 0 := not_lt.mp hθ'; linarith))) 1))
    · rw [truncStageOneCondKernel_def, truncStageOneCondKernel_def, acceptRejectKernel_apply' _
        (hα_id t.1 θpop) θ hA₀, acceptRejectKernel_apply' _ (hα_L t.1 θpop) θ hA₀]
      simp only [Set.indicator_of_notMem hθ, zero_mul, add_zero]
      exact lintegral_mono_ae (ae_restrict_of_forall_mem hA₀ fun θ' hθ' ↦ ENNReal.ofReal_le_ofReal
        ((box_witness_alpha_cmp θ θ' t q hq_nn hμ_eq).1
          (by have : θ.1 0 ≤ 0 := not_lt.mp hθ; linarith [show 0 < θ'.1 0 from hθ'])))
  · rw [(hhead z).1, (hhead z).2]; let θ := (z 0).1; let t := (z 0).2
    let θpop := fun i ↦ (z i).1.1; let q := boxWQ θpop
    have := hmk θpop; have hθn : θ ∉ A₀ := not_lt.mpr hz_hi
    rw [truncStageOneCondKernel_def, truncStageOneCondKernel_def, acceptRejectKernel_apply' _
      (hα_id t.1 θpop) θ hA₀, acceptRejectKernel_apply' _ (hα_L t.1 θpop) θ hA₀]
    simp only [Set.indicator_of_notMem hθn, zero_mul, add_zero]
    let Qθ := truncBoxProposalKernel 1 (1 / 2) (measurable_gaussianInnovationDensity boxWitnessS)
      θpop 0 θ
    let α_id : BoxTheta 1 1 → ℝ := fun θ' ↦
      boxWAcc (fun u v ↦ ergmProb boxTriEdgeStat u v) θpop t.1 θ.1 θ'.1
    let α_L : BoxTheta 1 1 → ℝ := fun θ' ↦ boxWAcc μ_L θpop t.1 θ.1 θ'.1
    have hq_nn := popDEProposalDensity_nonneg (1 / 2)
      (gaussianInnovationDensity_nonneg boxWitnessS) θpop 0
    have hsplit : ∀ f : BoxTheta 1 1 → ℝ≥0∞, (∫⁻ θ' in A₀, f θ' ∂Qθ) =
        (∫⁻ θ' in S_good, f θ' ∂Qθ) + ∫⁻ θ' in S_goodᶜ ∩ A₀, f θ' ∂Qθ := fun f ↦ by
      rw [← lintegral_add_compl f hS_meas (μ := Qθ.restrict A₀), Measure.restrict_restrict hS_meas,
        Measure.restrict_restrict hS_meas.compl, inter_eq_self_of_subset_left
        (fun u hu ↦ by change 0 < u.1 0; linarith [hu.1])]
    have hQ_good : ENNReal.ofReal (boxWCq / 6) ≤ Qθ S_good := by
      dsimp only [Qθ]; rw [truncBoxProposalKernel_apply, add_apply, withDensity_apply _ hS_meas]
      refine le_trans ?_ le_self_add
      have hconst_eq : ENNReal.ofReal (boxWCq / 6) =
          ∫⁻ _θ' in S_good, ENNReal.ofReal boxWCq ∂(boxThetaVol 1 1) := by
        rw [setLIntegral_const, boxThetaVol1_Icc_eq (by norm_num) (by norm_num) (by norm_num),
          ← ENNReal.ofReal_mul hc_q.le]
        congr 1; ring
      exact hconst_eq.trans_le
        (lintegral_mono_ae (ae_restrict_of_forall_mem hS_meas fun θ' hθ' ↦
          ENNReal.ofReal_le_ofReal (boxWitness_S_good_bounds hμ_eq z hz_lo hz_hi hθ').1))
    have hgood_add : (∫⁻ θ' in S_good, ENNReal.ofReal (α_id θ') ∂Qθ) +
        ENNReal.ofReal (boxWCα * (boxWCq / 6)) ≤ ∫⁻ θ' in S_good, ENNReal.ofReal (α_L θ') ∂Qθ := by
      have hconst_le : ENNReal.ofReal (boxWCα * (boxWCq / 6)) ≤
          ∫⁻ _θ' in S_good, ENNReal.ofReal boxWCα ∂Qθ := by
        rw [setLIntegral_const, ENNReal.ofReal_mul hc_α.le]
        exact mul_le_mul' le_rfl hQ_good
      refine (add_le_add le_rfl hconst_le).trans ?_
      rw [← lintegral_add_right _ measurable_const]
      exact lintegral_mono_ae (ae_restrict_of_forall_mem hS_meas fun θ' hθ' ↦ by
        have hpt := (boxWitness_S_good_bounds hμ_eq z hz_lo hz_hi hθ').2
        change boxWCα ≤ α_L θ' - α_id θ' at hpt
        have hα_nn : 0 ≤ α_id θ' := genAuxExpectedAcceptProb_nonneg _ _
          (condGaussPrior_pos (by norm_num) t.1) hq_nn (fun u v ↦ (ergmProb_pos _ u v).le) _ _
        rw [← ENNReal.ofReal_add hα_nn hc_α.le]
        exact ENNReal.ofReal_le_ofReal (by linarith))
    have hrest_le : (∫⁻ θ' in S_goodᶜ ∩ A₀, ENNReal.ofReal (α_id θ') ∂Qθ) ≤
        ∫⁻ θ' in S_goodᶜ ∩ A₀, ENNReal.ofReal (α_L θ') ∂Qθ := lintegral_mono_ae
      (ae_restrict_of_forall_mem (hS_meas.compl.inter hA₀) fun θ' hθ' ↦ ENNReal.ofReal_le_ofReal
        ((box_witness_alpha_cmp θ θ' t q hq_nn hμ_eq).1
          (by linarith [hz_hi, show 0 < θ'.1 0 from hθ'.2])))
    change (∫⁻ θ' in A₀, ENNReal.ofReal (α_id θ') ∂Qθ) +
      ENNReal.ofReal (boxWCα * (boxWCq / 6)) ≤ ∫⁻ θ' in A₀, ENNReal.ofReal (α_L θ') ∂Qθ
    rw [hsplit, hsplit, add_right_comm]; exact add_le_add hgood_add hrest_le

/-- Non-vacuity witness on a genuine $3$-node ERGM (`SimpleGraph (Fin 3)`): there exist
parameters, a Markov auxiliary kernel `K_aux` with `L = 1` steps, a compact box (`R = 1`,
`δ = 1/2`, `T = 2`), and unique invariant measures `PiL`, `PiH` satisfying
`dobrushinCoeff idealK < 1` and `0 < tvDist PiL PiH ≤ (H * ε_L) / (1 - τ(P_box))`. -/
theorem exists_truncPop_stationary_perturbation_witness :
    let _ : MeasurableSpace (SimpleGraph (Fin 3)) := ⊤
    let _ : MeasurableSingletonClass (SimpleGraph (Fin 3)) := ⟨fun _ ↦ trivial⟩
    ∃ (s : SimpleGraph (Fin 3) → Fin 1 → ℝ) (y : SimpleGraph (Fin 3))
      (lam1 lam2 : ℝ) (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
      (H : ℕ) (hH : 3 ≤ H) (γ : ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ) (hS : S.PosDef)
      (K_aux : (Fin 1 → ℝ) → Kernel (SimpleGraph (Fin 3)) (SimpleGraph (Fin 3)))
      (L : ℕ) (x₀ : (Fin 1 → ℝ) → SimpleGraph (Fin 3))
      (R δ T : ℝ) (_hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T)
      (ε_L : ℝ) (_hε : 0 ≤ ε_L) (PiL PiH : Measure (Fin H → BoxChainState 1 R δ T))
      (_ : ∀ θ', IsMarkovKernel (K_aux θ'))
      (_ : ∀ x y' : SimpleGraph (Fin 3), Measurable (fun θ' ↦ K_aux θ' x {y'}))
      (_ : Measurable x₀)
      (hμ_meas : ∀ y', Measurable (fun θ' ↦ auxLawFromKernel K_aux L x₀ θ' y'))
      (hμ_nn : ∀ θ' y', 0 ≤ auxLawFromKernel K_aux L x₀ θ' y')
      (hμ_sum : ∀ θ', ∑ y', auxLawFromKernel K_aux L x₀ θ' y' = 1),
      IsProbabilityMeasure PiL ∧ IsProbabilityMeasure PiH ∧
        (truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ (measurable_gaussianInnovationDensity S)
          (gaussianInnovationDensity_nonneg S) (integrable_gaussianInnovationDensity hS)
          (integral_gaussianInnovationDensity_eq_one hS) hμ_meas hμ_nn hμ_sum R hδ hδT).Invariant
          PiL ∧
        (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
          (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
          (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
          R hδ hδT).Invariant PiH ∧
        (∀ θ' : BoxTheta 1 R, tvDist ((K_aux θ'.1 ^ L) (x₀ θ'.1)) (ergmMeasure s θ'.1) ≤ ε_L) ∧
        ProbabilityTheory.dobrushinCoeff (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
          (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
          (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
          R hδ hδT) < 1 ∧
        0 < tvDist PiL PiH ∧
          tvDist PiL PiH ≤ ((H : ℝ) * ε_L) / (1 - ProbabilityTheory.dobrushinCoeff
          (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
            (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
            (integrable_gaussianInnovationDensity hS)
            (integral_gaussianInnovationDensity_eq_one hS) R hδ hδT)) := by
  intro mS mSing
  let K_aux : (Fin 1 → ℝ) → Kernel (SimpleGraph (Fin 3)) (SimpleGraph (Fin 3)) :=
    fun θ' ↦ resetMixtureKernel (39 / 40) (ergmMeasure boxTriEdgeStat θ')
  have hK_markov : ∀ θ', IsMarkovKernel (K_aux θ') :=
    fun θ' ↦ isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _
  have hK_meas : ∀ x y' : SimpleGraph (Fin 3), Measurable (fun θ' ↦ K_aux θ' x {y'}) := by
    intro _ y'; dsimp only [K_aux]; simp_rw [resetMixtureKernel_apply', ergmMeasure_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y'), ergmPMF_apply]
    exact measurable_const.add (measurable_const.mul
      (ENNReal.measurable_ofReal.comp (continuous_ergmProb boxTriEdgeStat y').measurable))
  let x₀ : (Fin 1 → ℝ) → SimpleGraph (Fin 3) := fun _ ↦ ⊥; let μ_L := auxLawFromKernel K_aux 1 x₀
  have hμ_meas := measurable_auxLawFromKernel K_aux hK_meas 1 (measurable_const : Measurable x₀)
  have hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y' := auxLawFromKernel_nonneg K_aux 1 x₀
  have hμ_sum : ∀ θ', ∑ y', μ_L θ' y' = 1 := auxLawFromKernel_sum K_aux 1 x₀
  have htv_L : ∀ θ' : BoxTheta 1 1,
      tvDist ((K_aux θ'.1 ^ 1) (x₀ θ'.1)) (ergmMeasure boxTriEdgeStat θ'.1) ≤ (1 / 20 : ℝ) := by
    intro θ'; rw [pow_one, ← ENNReal.ofReal_le_ofReal_iff (by norm_num), ofReal_tvDist,
      show ENNReal.ofReal (1 / 20 : ℝ) = 2 * ENNReal.ofReal (1 / 40 : ℝ) by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num]
    refine (etvDist_le_two_mul_iff (by simp [measure_univ])).mpr fun B _ ↦ ?_
    dsimp only [K_aux]; rw [resetMixtureKernel_apply', show (1 - 39 / 40 : ℝ) = 1 / 40 by norm_num]
    exact (add_le_add (mul_le_mul' le_rfl prob_le_one) (mul_le_mul'
      (ENNReal.ofReal_le_one.mpr (by norm_num)) le_rfl)).trans_eq (by ring)
  obtain ⟨PiL, ⟨hPiL_prob, hPiL_inv⟩, _⟩ := existsUnique_invariant_truncPopExchangeGibbsKernel
    (lam1 := 1) (lam2 := 1) (H := 3) (R := 1) (δ := 1 / 2) (T := 2) boxTriEdgeStat ⊥
    (by norm_num) (by norm_num) (by decide) (1 / 2) posDef_boxWitnessS hμ_meas hμ_nn hμ_sum
    (by norm_num) (by norm_num) (by norm_num)
  let μ_post := truncErgmAugPosteriorMeasure boxTriEdgeStat ⊥ 1 1 1 (1 / 2) 2
  have := isProbabilityMeasure_truncErgmAugPosteriorMeasure boxTriEdgeStat ⊥
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : 1 + 1 / 2 < (2 : ℝ))
  let PiH : Measure (Fin 3 → BoxChainState 1 1 (1 / 2) 2) := Measure.pi fun _ ↦ μ_post
  have hPiH_inv := theorem_ideal_truncPop_invariance (lam1 := 1) (lam2 := 1) (H := 3) (R := 1)
    (δ := 1 / 2) (T := 2) boxTriEdgeStat ⊥ (by norm_num) (by norm_num) (by decide) (1 / 2)
    (measurable_gaussianInnovationDensity boxWitnessS)
    (gaussianInnovationDensity_nonneg boxWitnessS)
    (integrable_gaussianInnovationDensity posDef_boxWitnessS)
    (integral_gaussianInnovationDensity_eq_one posDef_boxWitnessS)
    (gaussianInnovationDensity_symm boxWitnessS) (by norm_num) (by norm_num) (by norm_num)
  have hstat := prop_auxiliary_perturbation_stationary_trunc (lam1 := 1) (lam2 := 1) (H := 3)
    (R := 1) (δ := 1 / 2) (T := 2) (ε_L := 1 / 20) boxTriEdgeStat ⊥ (by norm_num) (by norm_num)
    (by decide) (1 / 2) posDef_boxWitnessS hμ_meas hμ_nn hμ_sum (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun θ' ↦ by simpa only [pmf_auxLawFromKernel_eq] using htv_L θ')
    hPiL_inv hPiH_inv
  have hne : PiL ≠ PiH := by
    intro heq; obtain ⟨hmono, c_strict, hc_strict, hstrict⟩ := truncBox_witness_head_bounds
      hμ_meas hμ_nn hμ_sum (fun θ' y' ↦ boxResetAuxLaw_eq_auxLaw mS mSing θ' y')
    let A : Set (Fin 3 → BoxChainState 1 1 (1 / 2) 2) := {w | 0 < (w 0).1.1 0}
    let E₀ : Set (BoxTheta 1 1) := {θ | -(1 / 4 : ℝ) ≤ θ.1 0 ∧ θ.1 0 ≤ 0}
    let E : Set (Fin 3 → BoxChainState 1 1 (1 / 2) 2) := {z | (z 0).1 ∈ E₀}
    have hm0 : Measurable fun u : BoxTheta 1 1 ↦ u.1 0 :=
      (measurable_pi_apply 0).comp measurable_subtype_coe
    have hE₀ : MeasurableSet E₀ :=
      (measurableSet_le measurable_const hm0).inter (measurableSet_le hm0 measurable_const)
    have hE : MeasurableSet E := hE₀.preimage (measurable_fst.comp (measurable_pi_apply _))
    have hA : MeasurableSet A :=
      measurableSet_lt measurable_const (hm0.comp (measurable_fst.comp (measurable_pi_apply _)))
    have hE_pi : E = Set.univ.pi fun i : Fin 3 ↦ if i = 0 then E₀ ×ˢ Set.univ else Set.univ := by
      ext z; simp only [E, mem_univ_pi, Set.mem_ofPred_eq]
      exact ⟨fun h i ↦ by split_ifs with hi; exacts [hi ▸ ⟨h, trivial⟩, trivial], fun h ↦ (h 0).1⟩
    have hPiH_E : 0 < PiH E := by
      have hvol_eq : PiH E = μ_post (E₀ ×ˢ Set.univ) := by
        dsimp only [PiH]; rw [hE_pi, Measure.pi_pi, Fin.prod_univ_three]; simp [measure_univ]
      let μ₀ := (boxThetaVol 1 1).prod (boxLatentVol 1 (1 / 2) 2)
      let f : BoxChainState 1 1 (1 / 2) 2 → ℝ≥0∞ :=
        fun z ↦ ENNReal.ofReal (completeDataUnnormDensity boxTriEdgeStat ⊥ 1 1 (z.1.1, z.2.1))
      have hZ_ne_top : (∫⁻ z, f z ∂μ₀) ≠ ⊤ := fun htop ↦ by
        have h1 := measure_univ (μ := μ_post)
        rw [show μ_post = normalizedDensityMeasure μ₀ f from truncErgmAugPosteriorMeasure_def _ _ _
          _ _ _ _, normalizedDensityMeasure_apply _ _ MeasurableSet.univ, htop, ENNReal.inv_top,
          zero_mul] at h1; exact zero_ne_one h1
      let c_post := (1 / (8 * Real.exp 3)) * (elasticNetNormConst 1 1 * Real.exp (-2)) *
        (((2 - 1 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 * 2 / (1 / 2) * 1 ^ 2) -
          (1 ^ 2 / (4 * 1)) * 2)) / condLatentNorm1D 1 1 0)
      have hc_post : 0 < c_post := mul_pos (mul_pos (by positivity) (mul_pos
        (elasticNetNormConst_pos (by norm_num) (by norm_num)) (Real.exp_pos _)))
        (condLatentScaleDensity_box_ge (p := 1) (lam1 := 1) (lam2 := 1) (R := 1) (δ := 1 / 2)
          (T := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          ⟨0, fun _ ↦ by norm_num⟩ ⟨fun _ ↦ 3 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩).1
      have hnum_pos : 0 < ∫⁻ z in E₀ ×ˢ Set.univ, f z ∂μ₀ := by
        have hbox_pos : 0 < μ₀ (E₀ ×ˢ Set.univ) := by
          rw [Measure.prod_prod, boxThetaVol1_Icc_eq (by norm_num) (by norm_num) (by norm_num)]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 0 - -(1 / 4))).ne'
            (boxLatentVol_univ_pos 1 (by norm_num)).ne'
        refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_post).ne' hbox_pos.ne') ?_
        rw [← setLIntegral_const]; refine lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_
        rw [completeDataUnnormDensity_eq_marginal _ _ (by norm_num) (by norm_num),
          ergmUnnormPosterior_def]
        have hbot_ge : 1 / (8 * Real.exp 3) ≤ ergmProb boxTriEdgeStat z.1.1 ⊥ := by
          rw [ergmProb_def, dotProduct, Fin.sum_univ_one, boxTriEdgeStat_bot, mul_zero,
            Real.exp_zero]
          exact div_le_div₀ zero_le_one le_rfl (ergmPartition_pos _ _) (box_ergmPartition_le z.1)
        have hpr_ge : elasticNetNormConst 1 1 * Real.exp (-2) ≤ elasticNetPrior 1 1 z.1.1 := by
          rw [elasticNetPrior_def, pow_one, elasticNetPenalty_def, Fin.sum_univ_one,
            Fin.sum_univ_one]
          have h1 := z.1.2 0; have h2 : (z.1.1 0) ^ 2 ≤ 1 := by
            rw [← sq_abs (z.1.1 0)]; nlinarith [abs_nonneg (z.1.1 0)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
            (elasticNetNormConst_pos (by norm_num) (by norm_num)).le
        have hlat := condLatentScaleDensity_box_ge (p := 1) (lam1 := 1) (lam2 := 1) (R := 1)
          (δ := 1 / 2) (T := 2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) z.1 z.2
        have hlat_ge := hlat.2; rw [pow_one] at hlat_ge
        exact mul_le_mul (mul_le_mul hbot_ge hpr_ge (mul_nonneg (elasticNetNormConst_pos
          (by norm_num) (by norm_num)).le (Real.exp_pos _).le) (ergmProb_pos _ _ _).le)
          hlat_ge hlat.1.le (mul_nonneg (ergmProb_pos _ _ _).le
          (elasticNetPrior_pos (by norm_num) (by norm_num) _).le)
      rw [hvol_eq, show μ_post = normalizedDensityMeasure μ₀ f from
        truncErgmAugPosteriorMeasure_def _ _ _ _ _ _ _,
        normalizedDensityMeasure_apply _ _ (hE₀.prod MeasurableSet.univ)]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hZ_ne_top) hnum_pos.ne'
    let K_L := boxWitnessApproxK hμ_meas hμ_nn hμ_sum; let K_H := boxWitnessIdealK
    have hcomp_lt : (K_H ∘ₘ PiH) A + ENNReal.ofReal c_strict * PiH E ≤ (K_L ∘ₘ PiH) A := by
      rw [Measure.bind_apply hA K_H.aemeasurable, Measure.bind_apply hA K_L.aemeasurable,
        ← lintegral_add_compl _ hE, ← lintegral_add_compl (fun z ↦ K_L z A) hE, add_right_comm]
      refine add_le_add ?_ (lintegral_mono fun z ↦ hmono z)
      rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
      exact lintegral_mono_ae (ae_restrict_of_forall_mem hE fun z hz ↦ hstrict z hz.1 hz.2)
    have hinv_eq : (K_L ∘ₘ PiH) A = (K_H ∘ₘ PiH) A := by
      have h1 : K_H.Invariant PiH := hPiH_inv
      have h2 : K_L.Invariant PiH := heq ▸ hPiL_inv; rw [h1, h2]
    have hPiH_A : (K_H ∘ₘ PiH) A ≠ ⊤ := by
      have h1 : K_H.Invariant PiH := hPiH_inv; rw [h1]; exact measure_ne_top PiH A
    rw [hinv_eq] at hcomp_lt; exact (ENNReal.lt_add_right hPiH_A
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_strict).ne' hPiH_E.ne').ne').not_ge hcomp_lt
  exact ⟨boxTriEdgeStat, ⊥, 1, 1, by norm_num, by norm_num, 3, by decide, 1 / 2, boxWitnessS,
    posDef_boxWitnessS, K_aux, 1, x₀, 1, 1 / 2, 2, by norm_num, by norm_num, by norm_num,
    1 / 20, by norm_num, PiL, PiH, hK_markov, hK_meas, measurable_const, hμ_meas, hμ_nn, hμ_sum,
    hPiL_prob, inferInstance, hPiL_inv, hPiH_inv, htv_L,
    dobrushinCoeff_idealTruncPopExchangeGibbsKernel_lt_one (lam1 := 1) (lam2 := 1) (H := 3)
      (R := 1) (δ := 1 / 2) (T := 2) boxTriEdgeStat ⊥ (by norm_num) (by norm_num) (by decide)
      (1 / 2) posDef_boxWitnessS (by norm_num) (by norm_num) (by norm_num),
    lt_of_le_of_ne' tvDist_nonneg (mt tvDist_eq_zero_iff.mp hne), hstat⟩

end Papers.arxiv_2608_25280

end
