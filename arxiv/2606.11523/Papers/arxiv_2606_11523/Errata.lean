module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "Maximizing
   Connectivity of Uplink RIS-Assisted UAV Networks", arXiv:2606.11523 (v1),
   https://arxiv.org/abs/2606.11523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11523.LinkSelection
public import Papers.arxiv_2606_11523.RisPartitioning
public import Papers.arxiv_2606_11523.UavPositioning

import Mathlib.Tactic.Positivity

/-!
# Formalization Notes Counterexamples and Repaired Statements (`arXiv:2606.11523v1`)

Compiling real-carrier counterexamples and repaired statements for all five verified
discrepancies in Mohammed Saif and Shahrokh Valaee, *Maximizing Connectivity of Uplink
RIS-Assisted UAV Networks* (`Globecom2027.tex`, `arXiv:2606.11523v1`):

1. **Erratum 1 (`Globecom2027.tex`, line 439, proof of Proposition 2)**: the second moment
   $\mathbb{E}[Q^2]$ of the double-Nakagami sum $Q = \sum_{n=1}^N |g_{n,m}^{\mathrm{MR}}|
   |g_{n,k}^{\mathrm{RK}}|$ is evaluated as $N^2 z = (\mathbb{E}[Q])^2$ instead of
   $N + N(N - 1)z$; we exhibit a concrete independent Nakagami-$(5,1)$ product space
   (`nakagamiProdMeasure`) with `HasLaw`, `IndepFun`, and strict inequality, plus the general
   $N \ge 1$ bound (`nakagamiSum_secondMoment_gt_expectation_sq`).
2. **Erratum 2 (`Globecom2027.tex`, line 536, `\eqref{SDP}` in proof of Proposition 3)**: the
   SDP centering term uses $1/|\mathbf{x}| = 1/J$ instead of $1/|V|$; on `sampleUavNetwork`
   ($|V| = 5$, $J = 40$), `1/|V|` holds while `1/40` is infeasible for `s = λ₂ > 0`.
3. **Erratum 3 (`Globecom2027.tex`, lines 428–450, Proposition 2 `\eqref{closed}`)**:
   - **(3a)** Choosing $k^* = \arg\max_k \mathcal{R}_k$ is strictly suboptimal under
     heterogeneous RIS-UAV path-losses (`heterogeneousChannel`).
   - **(3b)** The formula $1 - \sum_{k=1}^{K_{\mathrm{RIS}}-1} \alpha^*_k$ fails whenever
     $k^* \neq K_{\mathrm{RIS}}$ and $\alpha^*_{k^*} < \alpha^*_{K_{\mathrm{RIS}}}$, violating
     $\sum_k \alpha_k \le 1$.
   - **(3c)** When the direct path exceeds the SINR threshold, the raw radicand in
     `\eqref{closed}` is strictly negative while `risPartitionMinAlpha` clamps to `0`.
4. **Erratum 4 (`Globecom2027.tex`, line 397, Proposition 1 `\label{prep1}`)**: replacing the
   added edge weight $w_{mk}$ by $\mathcal{R}_k$ fails on the 4-vertex path `counterexamplePath4`,
   where cutting `UAV 0` gives $\mathcal{R}_0 = 0$ while adding a weight-`1` RIS edge raises
   $\lambda_2$ from $\le 3/5$ to $\ge 1$.
5. **Erratum 5 (`Globecom2027.tex`, line 352)**: the text writes $\mathbf{L} \ge 1$ instead of
   $\mathbf{L} \succeq 0$ (`PosSemidef`), which fails for every nonempty finite network because
   $\mathbf{L}\mathbf{1} = \mathbf{0}$.
-/

@[expose] public section

namespace Papers.arxiv_2606_11523

/-! ### Erratum 1: Double-Nakagami Second Moment (`Globecom2027.tex`, line 439) -/

section ErratumOne

open MeasureTheory ProbabilityTheory

/-- Concrete product probability measure for two independent unit-spread Nakagami-$5$ fading
amplitudes (`f₁ = f₂ = 5`, `Ω₁ = Ω₂ = 1`, $N = 1$), matching Section V of `Globecom2027.tex`. -/
noncomputable def nakagamiProdMeasure : Measure (ℝ × ℝ) :=
  (TauCeti.Probability.nakagamiMeasure 5 1).prod (TauCeti.Probability.nakagamiMeasure 5 1)

/-- Definitional unfolding of `nakagamiProdMeasure`. -/
lemma nakagamiProdMeasure_def :
    nakagamiProdMeasure =
      (TauCeti.Probability.nakagamiMeasure 5 1).prod
        (TauCeti.Probability.nakagamiMeasure 5 1) :=
  rfl

/-- `nakagamiProdMeasure` is a probability measure. -/
theorem isProbabilityMeasure_nakagamiProdMeasure :
    IsProbabilityMeasure nakagamiProdMeasure := by
  let _ :=
    TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (m := 5) (Ω := 1)
      (by norm_num) (by norm_num)
  rw [nakagamiProdMeasure_def]
  infer_instance

/-- The first coordinate `Prod.fst` has law `Nakagami(5, 1)` under `nakagamiProdMeasure`. -/
theorem hasLaw_fst_nakagamiProdMeasure :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) (TauCeti.Probability.nakagamiMeasure 5 1)
      nakagamiProdMeasure where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by
    let _ :=
      TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (m := 5) (Ω := 1)
        (by norm_num) (by norm_num)
    rw [nakagamiProdMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- The second coordinate `Prod.snd` has law `Nakagami(5, 1)` under `nakagamiProdMeasure`. -/
theorem hasLaw_snd_nakagamiProdMeasure :
    HasLaw (Prod.snd : ℝ × ℝ → ℝ) (TauCeti.Probability.nakagamiMeasure 5 1)
      nakagamiProdMeasure where
  aemeasurable := measurable_snd.aemeasurable
  map_eq := by
    let _ :=
      TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (m := 5) (Ω := 1)
        (by norm_num) (by norm_num)
    rw [nakagamiProdMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- The coordinate amplitudes `Prod.fst` and `Prod.snd` are independent under
`nakagamiProdMeasure`. -/
theorem indepFun_fst_snd_nakagamiProdMeasure :
    (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[nakagamiProdMeasure] Prod.snd := by
  let _ := isProbabilityMeasure_nakagamiProdMeasure
  refine (indepFun_iff_hasLaw_prodMk_prod hasLaw_fst_nakagamiProdMeasure
    hasLaw_snd_nakagamiProdMeasure).mpr ?_
  have hid : (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id := funext fun _ ↦ rfl
  rw [hid, ← nakagamiProdMeasure_def]
  exact HasLaw.id

/-- Exact second moment of $\alpha Q = \frac{1}{2} X Y$ on `nakagamiProdMeasure` ($N = 1$,
$\alpha = 1/2$, $f_1 = f_2 = 5$). -/
theorem nakagamiProdMeasure_scaled_secondMoment :
    (∫ ω, ((1 / 2 : ℝ) * (ω.1 * ω.2)) ^ 2 ∂nakagamiProdMeasure) = (1 / 2 : ℝ) ^ 2 * 1 := by
  have hsq :
      (fun ω : ℝ × ℝ ↦ ((1 / 2 : ℝ) * (ω.1 * ω.2)) ^ 2) =
        fun ω ↦ (1 / 2 : ℝ) ^ 2 * (ω.1 * ω.2) ^ 2 :=
    funext fun ω ↦ by ring
  rw [hsq, MeasureTheory.integral_const_mul,
    nakagamiProduct_secondMoment nakagamiProdMeasure (by norm_num) (by norm_num)
      hasLaw_fst_nakagamiProdMeasure hasLaw_snd_nakagamiProdMeasure
      indepFun_fst_snd_nakagamiProdMeasure]

/-- Concrete refutation of the line-439 identity on `nakagamiProdMeasure`: the paper's formula
`(1/2)^2 * (1^2 * z(5, 5))` is strictly less than the true second moment
`∫ ω, ((1/2) * (ω.1 * ω.2))^2 ∂nakagamiProdMeasure`. -/
theorem nakagamiProdMeasure_paper_formula_strict_lt :
    (1 / 2 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 * nakagamiProductFactor 5 5) <
      ∫ ω, ((1 / 2 : ℝ) * (ω.1 * ω.2)) ^ 2 ∂nakagamiProdMeasure := by
  rw [nakagamiProdMeasure_scaled_secondMoment]
  have hz : nakagamiProductFactor 5 5 < 1 :=
    nakagamiProductFactor_lt_one (by norm_num) (by norm_num)
  nlinarith

/-- Corollary: the line-439 formula does not equal the true second moment on
`nakagamiProdMeasure`. -/
theorem nakagamiProdMeasure_paper_formula_ne :
    (1 / 2 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 * nakagamiProductFactor 5 5) ≠
      ∫ ω, ((1 / 2 : ℝ) * (ω.1 * ω.2)) ^ 2 ∂nakagamiProdMeasure :=
  nakagamiProdMeasure_paper_formula_strict_lt.ne

/-- General $N \ge 1$ strict discrepancy: for all `N ≥ 1` and `0 < f₁, f₂`, the paper's
$N^2 z$ is strictly smaller than the true second moment $N + N(N - 1)z$, with gap $N(1 - z) > 0$.
-/
theorem nakagamiSum_secondMoment_gt_expectation_sq {N : ℕ} {f₁ f₂ : ℝ}
    (hN : 0 < N) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    (N : ℝ) ^ 2 * nakagamiProductFactor f₁ f₂ <
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * nakagamiProductFactor f₁ f₂ := by
  have hz : nakagamiProductFactor f₁ f₂ < 1 := nakagamiProductFactor_lt_one hf₁ hf₂
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hgap : 0 < (N : ℝ) * (1 - nakagamiProductFactor f₁ f₂) :=
    mul_pos hNR (sub_pos.mpr hz)
  linarith

/-- Repaired second-moment strict inequality for $N \ge 1$ pairwise independent Nakagami
products $Z_1, \dots, Z_N$: $(\mathbb{E}[Q])^2 < \mathbb{E}[Q^2]$. -/
theorem nakagamiSum_expectation_sq_lt_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω → ℝ} {f₁ f₂ : ℝ}
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hInt : ∀ n, Integrable (Z n) P)
    (hMeas : ∀ n, AEStronglyMeasurable (Z n) P)
    (hIntProd : ∀ n₁ n₂, Integrable (fun ω ↦ Z n₁ ω * Z n₂ ω) P)
    (hIndep : Pairwise fun n₁ n₂ ↦ Z n₁ ⟂ᵢ[P] Z n₂)
    (hMean : ∀ n, ∫ ω, Z n ω ∂P = Real.sqrt (nakagamiProductFactor f₁ f₂))
    (hSec : ∀ n, ∫ ω, Z n ω ^ 2 ∂P = 1) :
    (∫ ω, ∑ n : Fin N, Z n ω ∂P) ^ 2 < ∫ ω, (∑ n : Fin N, Z n ω) ^ 2 ∂P := by
  have hz_nn : 0 ≤ nakagamiProductFactor f₁ f₂ :=
    (nakagamiProductFactor_pos hf₁ hf₂).le
  rw [nakagamiSum_expectation_sq P hInt hMean hz_nn,
    nakagamiSum_secondMoment P hz_nn hMeas hIntProd hIndep hMean hSec]
  exact nakagamiSum_secondMoment_gt_expectation_sq hN hf₁ hf₂

end ErratumOne

/-! ### Erratum 2: SDP Centering Denominator $1/|\mathbf{x}|$ vs $1/|V|$ (`\eqref{SDP}`) -/

section ErratumTwo

open scoped Matrix MatrixOrder

/-- Repaired SDP constraint `\eqref{SDP}` holds on `sampleUavNetwork` (`|V| = 5`) at
`s = sampleUavNetwork.algebraicConnectivity > 0` when using `Matrix.centeringProj` (`1/|V|`). -/
theorem sampleUavNetwork_sdp_centering_holds :
    sampleUavNetwork.algebraicConnectivity • Matrix.centeringProj (Fin 2 ⊕ Fin 3) ≤
      sampleUavNetwork.laplacianMatrix :=
  (sampleUavNetwork.smul_centeringProj_le_laplacianMatrix_iff
    sampleUavNetwork.algebraicConnectivity).mpr le_rfl

/-- Concrete refutation of line 536 (`\eqref{SDP}`): using the Section V grid cardinality
$|\mathbf{x}| = J = 40$ in place of $|V| = 5$ makes the LMI infeasible on `sampleUavNetwork` at
`s = sampleUavNetwork.algebraicConnectivity > 0`. -/
theorem sampleUavNetwork_sdp_grid_dim_fails :
    ¬ (sampleUavNetwork.algebraicConnectivity •
          ((1 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ) -
            (40 : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix (Fin 2 ⊕ Fin 3)) ≤
        sampleUavNetwork.laplacianMatrix) :=
  Matrix.not_smul_one_sub_inv_allOnes_le_of_lt
    (sampleUavNetwork.laplacianMatrix_mulVec_const 1)
    (by norm_num : (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) < 40)
    sampleUavNetwork_algebraicConnectivity_pos

/-- Combined Erratum 2 witness on `sampleUavNetwork` (`Fin 2 ⊕ Fin 3`, `|V| = 5`, `J = 40`). -/
theorem erratum2_sdp_centering_counterexample :
    0 < sampleUavNetwork.algebraicConnectivity ∧
      sampleUavNetwork.algebraicConnectivity • Matrix.centeringProj (Fin 2 ⊕ Fin 3) ≤
        sampleUavNetwork.laplacianMatrix ∧
      ¬ (sampleUavNetwork.algebraicConnectivity •
            ((1 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ) -
              (40 : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix (Fin 2 ⊕ Fin 3)) ≤
          sampleUavNetwork.laplacianMatrix) :=
  ⟨sampleUavNetwork_algebraicConnectivity_pos, sampleUavNetwork_sdp_centering_holds,
    sampleUavNetwork_sdp_grid_dim_fails⟩

end ErratumTwo

/-! ### Erratum 3: Closed-Form RIS Partition `\eqref{closed}` (`Globecom2027.tex`, 428–450) -/

section ErratumThree

/-- Concrete 2-UE, 2-UAV, 100-RIS-element channel with heterogeneous RIS-UAV path-losses
(`risUavPathLoss 0 = 1/10` while `risUavPathLoss 1 = 1`), showing that allocating surplus RIS
elements to the highest-reliability UAV `k* = argmax R` can be strictly suboptimal. -/
noncomputable def heterogeneousChannel : UplinkRisChannel where
  numUes := 2
  numUavs := 2
  numRisElements := 100
  numPartitions := 2
  transmitPower := 1 / 5
  noisePower := 1
  directGain := fun _ _ ↦ 1
  ueRisGain := fun _ _ ↦ 1
  risUavGain := fun _ _ ↦ 1
  directPathLoss := fun _ _ ↦ 1 / 100
  ueRisPathLoss := fun _ ↦ 1 / 10
  risUavPathLoss := fun k ↦ if k = 0 then 1 / 10 else 1
  transmitPower_pos := by norm_num
  noisePower_pos := by norm_num
  directPathLoss_nonneg := fun _ _ ↦ by norm_num
  ueRisPathLoss_nonneg := fun _ ↦ by norm_num
  risUavPathLoss_nonneg := fun k ↦ by fin_cases k <;> norm_num

@[simp, grind =]
lemma heterogeneousChannel_numUes : heterogeneousChannel.numUes = 2 := rfl

@[simp, grind =]
lemma heterogeneousChannel_numUavs : heterogeneousChannel.numUavs = 2 := rfl

@[simp, grind =]
lemma heterogeneousChannel_numRisElements : heterogeneousChannel.numRisElements = 100 := rfl

@[simp, grind =]
lemma heterogeneousChannel_numPartitions : heterogeneousChannel.numPartitions = 2 := rfl

@[simp, grind =]
lemma heterogeneousChannel_transmitPower : heterogeneousChannel.transmitPower = 1 / 5 := rfl

@[simp, grind =]
lemma heterogeneousChannel_noisePower : heterogeneousChannel.noisePower = 1 := rfl

@[simp, grind =]
lemma heterogeneousChannel_directPathLoss (m k : Fin 2) :
    heterogeneousChannel.directPathLoss m k = 1 / 100 := rfl

@[simp, grind =]
lemma heterogeneousChannel_ueRisPathLoss (m : Fin 2) :
    heterogeneousChannel.ueRisPathLoss m = 1 / 10 := rfl

@[simp, grind =]
lemma heterogeneousChannel_risUavPathLoss (k : Fin 2) :
    heterogeneousChannel.risUavPathLoss k = if k = 0 then 1 / 10 else 1 := rfl

private lemma heterogeneousChannel_interferencePower
    (k : Fin heterogeneousChannel.numUavs) :
    interferencePower heterogeneousChannel ⟨0, by simp⟩ k = 1 / 500 := by
  rw [interferencePower_def]
  let ue0 : Fin heterogeneousChannel.numUes := ⟨0, by simp⟩
  let ue1 : Fin heterogeneousChannel.numUes := ⟨1, by simp⟩
  have huniv : (Finset.univ : Finset (Fin heterogeneousChannel.numUes)) = {ue0, ue1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Fin.ext_iff, ue0, ue1]
    have hx : x.1 < 2 := by simpa using x.2
    omega
  have hue01 : ue0 ≠ ue1 := by simp [ue0, ue1]
  rw [huniv, Finset.sum_pair hue01]
  have hd1 : heterogeneousChannel.directPathLoss ue1 k = 1 / 100 :=
    heterogeneousChannel_directPathLoss ⟨1, by decide⟩ ⟨k.1, by simpa using k.2⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hue01.symm),
    heterogeneousChannel_transmitPower, hd1]
  norm_num

/-- **Erratum 3a**: On `heterogeneousChannel` (`2` UEs, `2` UAVs, `100` RIS elements) with
reliabilities `R 0 = 2 > 1 = R 1`, both `closedFormPartition ... 0` and
`closedFormPartition ... 1` are feasible, yet assigning the surplus to the most reliable UAV
`k* = 0` yields strictly lower sum-SINR than assigning the surplus to `UAV 1` (which maximizes
the marginal gain `d_k (2 m_k + Δ)` and achieves the global optimum). -/
theorem erratum3a_heterogeneous_suboptimal :
    let ue0 : Fin heterogeneousChannel.numUes := ⟨0, by simp⟩
    let uav0 : Fin heterogeneousChannel.numUavs := ⟨0, by simp⟩
    let uav1 : Fin heterogeneousChannel.numUavs := ⟨1, by simp⟩
    let R : Fin heterogeneousChannel.numUavs → ℝ := fun k ↦ if k = uav0 then 2 else 1
    let S : Finset (Fin heterogeneousChannel.numUavs) := {uav0, uav1}
    let opt0 := closedFormPartition heterogeneousChannel ue0 S (1 / 2) 1 R uav0
    let opt1 := closedFormPartition heterogeneousChannel ue0 S (1 / 2) 1 R uav1
    R uav1 < R uav0 ∧
      IsRisPartitionFeasible heterogeneousChannel ue0 S (1 / 2) 1 R opt0 ∧
      IsRisPartitionFeasible heterogeneousChannel ue0 S (1 / 2) 1 R opt1 ∧
      sumExpectedSinr heterogeneousChannel ue0 S (1 / 2) opt0 <
        sumExpectedSinr heterogeneousChannel ue0 S (1 / 2) opt1 ∧
      ∀ α, IsRisPartitionFeasible heterogeneousChannel ue0 S (1 / 2) 1 R α →
        sumExpectedSinr heterogeneousChannel ue0 S (1 / 2) α ≤
          sumExpectedSinr heterogeneousChannel ue0 S (1 / 2) opt1 := by
  intro ue0 uav0 uav1 R S opt0 opt1
  have hne01 : uav0 ≠ uav1 := by simp [uav0, uav1]
  have hu0_mem : uav0 ∈ S := Finset.mem_insert_self uav0 {uav1}
  have hu1_mem : uav1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self uav1)
  have hue : heterogeneousChannel.ueRisPathLoss ue0 = 1 / 10 :=
    heterogeneousChannel_ueRisPathLoss ⟨0, by decide⟩
  have hris0 : heterogeneousChannel.risUavPathLoss uav0 = 1 / 10 := by
    have h := heterogeneousChannel_risUavPathLoss ⟨0, by decide⟩
    simp [uav0] at h ⊢
  have hris1 : heterogeneousChannel.risUavPathLoss uav1 = 1 := by
    have h := heterogeneousChannel_risUavPathLoss ⟨1, by decide⟩
    simp [uav1] at h ⊢
  have hdir0 : heterogeneousChannel.directPathLoss ue0 uav0 = 1 / 100 :=
    heterogeneousChannel_directPathLoss ⟨0, by decide⟩ ⟨0, by decide⟩
  have hdir1 : heterogeneousChannel.directPathLoss ue0 uav1 = 1 / 100 :=
    heterogeneousChannel_directPathLoss ⟨0, by decide⟩ ⟨1, by decide⟩
  have hR0 : R uav0 = 2 := by
    dsimp only [R]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hR1 : R uav1 = 1 := by
    dsimp only [R]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne01.symm)]
  have hR_lt : R uav1 < R uav0 := by linarith
  have hpos : ∀ k ∈ S,
      0 < heterogeneousChannel.ueRisPathLoss ue0 * heterogeneousChannel.risUavPathLoss k *
        (heterogeneousChannel.numRisElements : ℝ) ^ 2 * (1 / 2 : ℝ) := by
    intro k hk
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hue, hris0, heterogeneousChannel_numRisElements]; norm_num
    · rw [hue, hris1, heterogeneousChannel_numRisElements]; norm_num
  have hm0_sq :
      (risPartitionMinAlpha heterogeneousChannel ue0 uav0 (1 / 2) 1 (R uav0)) ^ 2 =
        1001 / 5000 := by
    rw [risPartitionMinAlpha_def, heterogeneousChannel_interferencePower uav0, hR0, hdir0, hue,
      hris0, heterogeneousChannel_transmitPower, heterogeneousChannel_noisePower,
      heterogeneousChannel_numRisElements, Real.sq_sqrt (by norm_num)]
    norm_num
  have hm0_nn : 0 ≤ risPartitionMinAlpha heterogeneousChannel ue0 uav0 (1 / 2) 1 (R uav0) :=
    risPartitionMinAlpha_nonneg _ _ _ _ _ _
  have hm0_lt :
      risPartitionMinAlpha heterogeneousChannel ue0 uav0 (1 / 2) 1 (R uav0) < 1 / 2 := by
    rw [risPartitionMinAlpha_def, heterogeneousChannel_interferencePower uav0, hR0, hdir0, hue,
      hris0, heterogeneousChannel_transmitPower, heterogeneousChannel_noisePower,
      heterogeneousChannel_numRisElements, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hm1_eq :
      risPartitionMinAlpha heterogeneousChannel ue0 uav1 (1 / 2) 1 (R uav1) = 1 / 10 := by
    rw [risPartitionMinAlpha_def, heterogeneousChannel_interferencePower uav1, hR1, hdir1, hue,
      hris1, heterogeneousChannel_transmitPower, heterogeneousChannel_noisePower,
      heterogeneousChannel_numRisElements, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hsum_le :
      ∑ j ∈ S, risPartitionMinAlpha heterogeneousChannel ue0 j (1 / 2) 1 (R j) ≤ 1 := by
    have hS : S = {uav0, uav1} := rfl
    rw [hS, Finset.sum_pair hne01, hm1_eq]
    linarith
  have hfeas0 := (closedFormPartition_feasible heterogeneousChannel ue0 S (1 / 2) 1 R
    hu0_mem hpos hsum_le).1
  have hfeas1 := (closedFormPartition_feasible heterogeneousChannel ue0 S (1 / 2) 1 R
    hu1_mem hpos hsum_le).1
  have herase0 : S.erase uav0 = {uav1} := by
    dsimp only [S]
    rw [Finset.erase_insert (Finset.notMem_singleton.mpr hne01)]
  have herase1 : S.erase uav1 = {uav0} := by
    dsimp only [S]
    rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hne01.symm)]
  have hopt0_0 : opt0 uav0 = 9 / 10 := by
    dsimp only [opt0]
    rw [closedFormPartition_self heterogeneousChannel ue0 S (1 / 2) 1 R hu0_mem,
      herase0, Finset.sum_singleton, hm1_eq]
    norm_num
  have hopt0_1 : opt0 uav1 = 1 / 10 := by
    dsimp only [opt0]
    rw [closedFormPartition_of_mem_ne heterogeneousChannel ue0 S (1 / 2) 1 R hu1_mem
      hne01.symm, hm1_eq]
  have hopt1_0 :
      opt1 uav0 = risPartitionMinAlpha heterogeneousChannel ue0 uav0 (1 / 2) 1 (R uav0) :=
    closedFormPartition_of_mem_ne heterogeneousChannel ue0 S (1 / 2) 1 R hu0_mem hne01
  have hopt1_1 :
      opt1 uav1 = 1 - risPartitionMinAlpha heterogeneousChannel ue0 uav0 (1 / 2) 1 (R uav0) := by
    dsimp only [opt1]
    rw [closedFormPartition_self heterogeneousChannel ue0 S (1 / 2) 1 R hu1_mem,
      herase1, Finset.sum_singleton]
  have hd0 : sinrQuadCoeff heterogeneousChannel ue0 uav0 (1 / 2) = 5000 / 501 := by
    rw [sinrQuadCoeff_def, heterogeneousChannel_interferencePower uav0, hue, hris0,
      heterogeneousChannel_transmitPower, heterogeneousChannel_noisePower,
      heterogeneousChannel_numRisElements]
    norm_num
  have hd1 : sinrQuadCoeff heterogeneousChannel ue0 uav1 (1 / 2) = 50000 / 501 := by
    rw [sinrQuadCoeff_def, heterogeneousChannel_interferencePower uav1, hue, hris1,
      heterogeneousChannel_transmitPower, heterogeneousChannel_noisePower,
      heterogeneousChannel_numRisElements]
    norm_num
  have hsum0 :
      sumExpectedSinr heterogeneousChannel ue0 S (1 / 2) opt0 =
        (sinrDirectBase heterogeneousChannel ue0 uav0 +
            sinrDirectBase heterogeneousChannel ue0 uav1) +
          (5000 / 501 * (9 / 10 : ℝ) ^ 2 + 50000 / 501 * (1 / 10 : ℝ) ^ 2) := by
    have hS : S = {uav0, uav1} := rfl
    rw [sumExpectedSinr_eq_sum_base_add_quad, hS, Finset.sum_pair hne01,
      Finset.sum_pair hne01, hopt0_0, hopt0_1, hd0, hd1]
  have hsum1 :
      sumExpectedSinr heterogeneousChannel ue0 S (1 / 2) opt1 =
        (sinrDirectBase heterogeneousChannel ue0 uav0 +
            sinrDirectBase heterogeneousChannel ue0 uav1) +
          (5000 / 501 *
              (risPartitionMinAlpha heterogeneousChannel ue0 uav0 (1 / 2) 1 (R uav0)) ^ 2 +
            50000 / 501 *
              (1 -
                risPartitionMinAlpha heterogeneousChannel ue0 uav0 (1 / 2) 1 (R uav0)) ^ 2) := by
    have hS : S = {uav0, uav1} := rfl
    rw [sumExpectedSinr_eq_sum_base_add_quad, hS, Finset.sum_pair hne01,
      Finset.sum_pair hne01, hopt1_0, hopt1_1, hd0, hd1]
  have hlt_sum :
      sumExpectedSinr heterogeneousChannel ue0 S (1 / 2) opt0 <
        sumExpectedSinr heterogeneousChannel ue0 S (1 / 2) opt1 := by
    rw [hsum0, hsum1, hm0_sq]
    have hsq_half :
        (1 / 4 : ℝ) <
          (1 - risPartitionMinAlpha heterogeneousChannel ue0 uav0 (1 / 2) 1 (R uav0)) ^ 2 := by
      nlinarith
    linarith
  have hmax_gain : ∀ k ∈ S,
      sinrQuadCoeff heterogeneousChannel ue0 k (1 / 2) *
          (2 * risPartitionMinAlpha heterogeneousChannel ue0 k (1 / 2) 1 (R k) +
            (1 - ∑ j ∈ S, risPartitionMinAlpha heterogeneousChannel ue0 j (1 / 2) 1 (R j))) ≤
        sinrQuadCoeff heterogeneousChannel ue0 uav1 (1 / 2) *
          (2 * risPartitionMinAlpha heterogeneousChannel ue0 uav1 (1 / 2) 1 (R uav1) +
            (1 - ∑ j ∈ S, risPartitionMinAlpha heterogeneousChannel ue0 j (1 / 2) 1 (R j))) := by
    intro k hk
    have hsum_eq :
        ∑ j ∈ S, risPartitionMinAlpha heterogeneousChannel ue0 j (1 / 2) 1 (R j) =
          risPartitionMinAlpha heterogeneousChannel ue0 uav0 (1 / 2) 1 (R uav0) + 1 / 10 := by
      have hS : S = {uav0, uav1} := rfl
      rw [hS, Finset.sum_pair hne01, hm1_eq]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hsum_eq, hd0, hd1, hm1_eq]
      nlinarith
    · exact le_rfl
  refine ⟨hR_lt, hfeas0, hfeas1, hlt_sum, fun α hα ↦ ?_⟩
  exact closedFormPartition_maximizes_sumExpectedSinr heterogeneousChannel ue0 S (1 / 2) 1 R
    hu1_mem hpos hmax_gain hα

/-- Literal 0-based transcription of the `\eqref{closed}` formula `1 - ∑ k=1^{K-1} α*_k` on
`Fin 2`, summing only over indices `j.1 < 1` (`j = 0`). -/
def paperLiteralClosedPartitionFin2 (αMin : Fin 2 → ℝ) (kStar : Fin 2) : Fin 2 → ℝ :=
  fun k ↦ if k = kStar then
    1 - ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1), αMin j
  else αMin k

/-- Definitional unfolding of `paperLiteralClosedPartitionFin2`. -/
lemma paperLiteralClosedPartitionFin2_def (αMin : Fin 2 → ℝ) (kStar k : Fin 2) :
    paperLiteralClosedPartitionFin2 αMin kStar k =
      if k = kStar then
        1 - ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1), αMin j
      else αMin k :=
  rfl

/-- **Erratum 3b**: Whenever $k^* = 0 < 1$ and $\alpha_0 < \alpha_1$, the literal `\eqref{closed}`
formula `paperLiteralClosedPartitionFin2` assigns `(1 - α₀) + α₁ > 1`, violating the simplex
budget `∑ k, α k ≤ 1`. -/
theorem erratum3b_indexing_infeasible_fin2 {αMin : Fin 2 → ℝ} (hlt : αMin 0 < αMin 1) :
    1 < ∑ k : Fin 2, paperLiteralClosedPartitionFin2 αMin 0 k := by
  have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 1) = {0} := by decide
  rw [Fin.sum_univ_two]
  simp only [paperLiteralClosedPartitionFin2, ite_true, Fin.isValue, one_ne_zero, ite_false,
    hfilt, Finset.sum_singleton]
  linarith

/-- Concrete `Fin 2` witness (`α = ![1/5, 2/5]`) for Erratum 3b (`6/5 > 1`). -/
theorem erratum3b_concrete_fin2 :
    let αMin : Fin 2 → ℝ := ![1 / 5, 2 / 5]
    (1 : ℝ) < ∑ k : Fin 2, paperLiteralClosedPartitionFin2 αMin 0 k ∧
      ∑ k : Fin 2, paperLiteralClosedPartitionFin2 αMin 0 k = 6 / 5 := by
  intro αMin
  have hlt : αMin 0 < αMin 1 := by simp [αMin]; norm_num
  refine ⟨erratum3b_indexing_infeasible_fin2 hlt, ?_⟩
  have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 1) = {0} := by decide
  rw [Fin.sum_univ_two]
  simp only [paperLiteralClosedPartitionFin2, ite_true, Fin.isValue, one_ne_zero, ite_false,
    hfilt, Finset.sum_singleton, αMin, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **Erratum 3c (general)**: whenever the direct link already exceeds the reliability-scaled
SINR threshold (`R_k * γ_th * (γ̃ + N₀) < p * β^{MK}`), the raw radicand in `\eqref{closed}` is
strictly negative, `risPartitionMinAlpha` clamps to `0`, and `α = 0` strictly exceeds the
threshold `R_k * γ_th`. -/
theorem risPartitionMinAlpha_eq_zero_of_direct_exceeds (C : UplinkRisChannel)
    (m : Fin C.numUes) (k : Fin C.numUavs) {zNak : ℝ} (γTh Rk : ℝ)
    (hm : 0 < C.ueRisPathLoss m) (hk : 0 < C.risUavPathLoss k)
    (hN : 0 < C.numRisElements) (hz : 0 < zNak)
    (hdir :
      Rk * γTh * (interferencePower C m k + C.noisePower) <
        C.transmitPower * C.directPathLoss m k) :
    (Rk * γTh * (interferencePower C m k + C.noisePower) -
        C.transmitPower * C.directPathLoss m k) /
      (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
        (C.numRisElements : ℝ) ^ 2 * zNak) < 0 ∧
      risPartitionMinAlpha C m k zNak γTh Rk = 0 ∧
      Rk * γTh < expectedSinr C m k zNak 0 := by
  have hp := C.transmitPower_pos
  have hNR : (0 : ℝ) < C.numRisElements := Nat.cast_pos.mpr hN
  have hden :
      0 < C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
        (C.numRisElements : ℝ) ^ 2 * zNak := by positivity
  have hrad :
      (Rk * γTh * (interferencePower C m k + C.noisePower) -
          C.transmitPower * C.directPathLoss m k) /
        (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
          (C.numRisElements : ℝ) ^ 2 * zNak) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hdir) hden
  have hmin0 : risPartitionMinAlpha C m k zNak γTh Rk = 0 := by
    rw [risPartitionMinAlpha_def]
    exact Real.sqrt_eq_zero_of_nonpos hrad.le
  have hsinr : Rk * γTh < expectedSinr C m k zNak 0 := by
    simp only [expectedSinr_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, add_zero]
    rwa [lt_div_iff₀ (interferencePlusNoise_pos C m k)]
  exact ⟨hrad, hmin0, hsinr⟩

/-- Concrete witness for Erratum 3c on `sampleChannel` (`γTh = 1/1000`, `Rk = 1`): the raw
radicand is strictly negative, `risPartitionMinAlpha = 0`, and `1/1000 < expectedSinr ... 0`. -/
theorem erratum3c_negative_radicand_witness :
    let ue0 : Fin sampleChannel.numUes := ⟨0, by simp⟩
    let uav0 : Fin sampleChannel.numUavs := ⟨0, by simp⟩
    (1 * (1 / 1000 : ℝ) * (interferencePower sampleChannel ue0 uav0 + sampleChannel.noisePower) -
        sampleChannel.transmitPower * sampleChannel.directPathLoss ue0 uav0) /
      (sampleChannel.transmitPower * sampleChannel.ueRisPathLoss ue0 *
        sampleChannel.risUavPathLoss uav0 * (sampleChannel.numRisElements : ℝ) ^ 2 *
        (1 / 2 : ℝ)) < 0 ∧
      risPartitionMinAlpha sampleChannel ue0 uav0 (1 / 2) (1 / 1000) 1 = 0 ∧
      1 * (1 / 1000 : ℝ) < expectedSinr sampleChannel ue0 uav0 (1 / 2) 0 := by
  intro ue0 uav0
  have hintf : interferencePower sampleChannel ue0 uav0 = 1 / 500 := by
    rw [interferencePower_def]
    let ue1 : Fin sampleChannel.numUes := ⟨1, by simp⟩
    have huniv : (Finset.univ : Finset (Fin sampleChannel.numUes)) = {ue0, ue1} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Fin.ext_iff, ue0, ue1]
      have hx : x.1 < 2 := by simpa using x.2
      omega
    have hue01 : ue0 ≠ ue1 := by simp [ue0, ue1]
    rw [huniv, Finset.sum_pair hue01]
    have hd1 : sampleChannel.directPathLoss ue1 uav0 = 1 / 100 :=
      sampleChannel_directPathLoss ⟨1, by decide⟩ ⟨0, by decide⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hue01.symm), sampleChannel_transmitPower, hd1]
    norm_num
  have hdir :
      1 * (1 / 1000 : ℝ) * (interferencePower sampleChannel ue0 uav0 + sampleChannel.noisePower) <
        sampleChannel.transmitPower * sampleChannel.directPathLoss ue0 uav0 := by
    rw [hintf, sampleChannel_transmitPower, sampleChannel_noisePower]
    have hd0 : sampleChannel.directPathLoss ue0 uav0 = 1 / 100 :=
      sampleChannel_directPathLoss ⟨0, by decide⟩ ⟨0, by decide⟩
    rw [hd0]
    norm_num
  have hue : 0 < sampleChannel.ueRisPathLoss ue0 := by
    have h := sampleChannel_ueRisPathLoss ⟨0, by decide⟩
    change sampleChannel.ueRisPathLoss ue0 = 1 / 10 at h
    rw [h]; norm_num
  have huav : 0 < sampleChannel.risUavPathLoss uav0 := by
    have h := sampleChannel_risUavPathLoss ⟨0, by decide⟩
    change sampleChannel.risUavPathLoss uav0 = 1 / 10 at h
    rw [h]; norm_num
  exact risPartitionMinAlpha_eq_zero_of_direct_exceeds sampleChannel ue0 uav0 (1 / 1000) 1
    hue huav (by simp) (by norm_num) hdir

end ErratumThree

/-! ### Erratum 4: Proposition 1 Prefactor $\mathcal{R}_k$ vs Edge Weight $w_{mk}$ -/

section ErratumFour

/-- Concrete 4-vertex path network on `Fin 1 ⊕ Fin 3` (`Sum.inl 0 — Sum.inr 1 — Sum.inr 0 —
Sum.inr 2` with unit edge weights `1`), built via `snrThresholdNetwork`. -/
noncomputable def counterexamplePath4 : ElectricalNetwork.ResistorNetwork (Fin 1 ⊕ Fin 3) :=
  snrThresholdNetwork
    (fun _ k ↦ if k = 1 then 80 else 50)
    (fun k₁ k₂ ↦
      if (k₁ = 1 ∧ k₂ = 0) ∨ (k₁ = 0 ∧ k₂ = 1) ∨ (k₁ = 0 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 0)
      then 80 else 50)
    70 75
    (fun _ _ ↦ 1)
    (fun _ _ ↦ 1)
    (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num)
    (fun k₁ k₂ ↦ by fin_cases k₁ <;> fin_cases k₂ <;> rfl)
    (fun _ _ ↦ rfl)

@[simp]
private lemma counterexamplePath4_cond_inl_inl (m₁ m₂ : Fin 1) :
    counterexamplePath4.conductance (Sum.inl m₁) (Sum.inl m₂) = 0 := rfl

@[simp]
private lemma counterexamplePath4_cond_inl_inr (m : Fin 1) (k : Fin 3) :
    counterexamplePath4.conductance (Sum.inl m) (Sum.inr k) = if k = 1 then 1 else 0 := by
  have h : counterexamplePath4.conductance (Sum.inl m) (Sum.inr k) =
      if (70 : ℝ) ≤ (if k = 1 then 80 else 50) then 1 else 0 := rfl
  rw [h]
  fin_cases k <;> norm_num

@[simp]
private lemma counterexamplePath4_cond_inr_inl (k : Fin 3) (m : Fin 1) :
    counterexamplePath4.conductance (Sum.inr k) (Sum.inl m) = if k = 1 then 1 else 0 := by
  rw [counterexamplePath4.conductance_symm, counterexamplePath4_cond_inl_inr]

@[simp]
private lemma counterexamplePath4_cond_inr_inr (k₁ k₂ : Fin 3) :
    counterexamplePath4.conductance (Sum.inr k₁) (Sum.inr k₂) =
      if (k₁ = 1 ∧ k₂ = 0) ∨ (k₁ = 0 ∧ k₂ = 1) ∨ (k₁ = 0 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 0)
      then 1 else 0 := by
  have h : counterexamplePath4.conductance (Sum.inr k₁) (Sum.inr k₂) =
      if k₁ = k₂ then (0 : ℝ)
      else if (75 : ℝ) ≤
        (if (k₁ = 1 ∧ k₂ = 0) ∨ (k₁ = 0 ∧ k₂ = 1) ∨ (k₁ = 0 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 0)
         then 80 else 50) then 1 else 0 := rfl
  rw [h]
  fin_cases k₁ <;> fin_cases k₂ <;> norm_num

/-- Deleting the cut vertex `UAV 0` (`Sum.inr 0`) from `counterexamplePath4` isolates `UAV 2`
(`Sum.inr 2`), giving node reliability $\mathcal{R}_0 = 0$. -/
theorem counterexamplePath4_nodeReliability_uav0 :
    nodeReliability counterexamplePath4 (Sum.inr 0) = 0 := by
  rw [nodeReliability_def]
  have hcond_zero : ∀ v : Fin 1 ⊕ Fin 3, v ≠ Sum.inr 0 →
      counterexamplePath4.conductance (Sum.inr 2) v = 0 := fun v hv ↦ by
    rcases v with m | k
    · simp
    · fin_cases k
      · exact False.elim (hv rfl)
      · simp
      · simp
  have hnc : ¬ (deleteVertexNetwork counterexamplePath4 (Sum.inr 0)).Connected := by
    intro hconn
    have hreach :=
      hconn.preconnected ⟨Sum.inl 0, by decide⟩ ⟨Sum.inr 2, by decide⟩
    rcases hreach with ⟨w⟩
    have hinv : ∀ {a b : {x : Fin 1 ⊕ Fin 3 // x ≠ Sum.inr 0}},
        (deleteVertexNetwork counterexamplePath4 (Sum.inr 0)).supportGraph.Walk a b →
          (a.1 = Sum.inr 2 ↔ b.1 = Sum.inr 2) := by
      intro a b w'
      induction w' with
      | nil => rfl
      | @cons x y z hadj _ ih =>
        have hcond :
            0 < (deleteVertexNetwork counterexamplePath4 (Sum.inr 0)).conductance x y :=
          hadj
        have hxy : x.1 = Sum.inr 2 ↔ y.1 = Sum.inr 2 := by
          constructor
          · intro hx2
            have hz0 : counterexamplePath4.conductance x.1 y.1 = 0 := by
              rw [hx2]
              exact hcond_zero y.1 y.2
            exact False.elim (lt_irrefl 0 (hz0 ▸ hcond))
          · intro hy2
            have hz0 : counterexamplePath4.conductance x.1 y.1 = 0 := by
              rw [counterexamplePath4.conductance_symm, hy2]
              exact hcond_zero x.1 x.2
            exact False.elim (lt_irrefl 0 (hz0 ▸ hcond))
        exact hxy.trans ih
    have h02 := (hinv w).mpr rfl
    exact absurd h02 (by decide)
  have : Nontrivial {x : Fin 1 ⊕ Fin 3 // x ≠ Sum.inr 0} :=
    ⟨⟨⟨Sum.inl 0, by decide⟩, ⟨Sum.inr 2, by decide⟩, by decide⟩⟩
  have hpos :=
    (deleteVertexNetwork counterexamplePath4 (Sum.inr 0)).algebraicConnectivity_pos_iff_connected
  have hle : (deleteVertexNetwork counterexamplePath4 (Sum.inr 0)).algebraicConnectivity ≤ 0 := by
    by_contra hgt
    exact hnc (hpos.mp (not_le.mp hgt))
  exact le_antisymm hle
    (deleteVertexNetwork counterexamplePath4 (Sum.inr 0)).algebraicConnectivity_nonneg

/-- Upper bound `counterexamplePath4.algebraicConnectivity ≤ 3 / 5`, witnessed by the mean-zero
test vector `(2, 1, -1, -2)` along the path `Sum.inl 0 — Sum.inr 1 — Sum.inr 0 — Sum.inr 2`. -/
theorem counterexamplePath4_algebraicConnectivity_le :
    counterexamplePath4.algebraicConnectivity ≤ 3 / 5 := by
  let u : Fin 1 ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ 2) ![(-1 : ℝ), 1, -2]
  have hu0 : ∑ x : Fin 1 ⊕ Fin 3, u x = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    norm_num [u]
  have hu_sq : ∑ x : Fin 1 ⊕ Fin 3, u x ^ 2 = 10 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    norm_num [u]
  have hdir :
      (1 / 2 : ℝ) * ∑ x : Fin 1 ⊕ Fin 3, ∑ y : Fin 1 ⊕ Fin 3,
          counterexamplePath4.conductance x y * (u x - u y) ^ 2 = 6 := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
      counterexamplePath4_cond_inl_inl, counterexamplePath4_cond_inl_inr,
      counterexamplePath4_cond_inr_inl, counterexamplePath4_cond_inr_inr, u]
    norm_num
  have hray := counterexamplePath4.algebraicConnectivity_mul_sum_sq_le hu0
  rw [hu_sq, hdir] at hray
  linarith

/-- Network obtained by adding a single RIS link `(Sum.inl 0, Sum.inr 0)` of unit weight `1` to
`counterexamplePath4`. -/
noncomputable def counterexamplePath4Augmented :
    ElectricalNetwork.ResistorNetwork (Fin 1 ⊕ Fin 3) :=
  augmentNetwork counterexamplePath4
    (ElectricalNetwork.singleEdgeNetwork (Fin 1 ⊕ Fin 3) (Sum.inl 0) (Sum.inr 0) 1
      (by norm_num))

/-- Definitional unfolding of `counterexamplePath4Augmented`. -/
lemma counterexamplePath4Augmented_def :
    counterexamplePath4Augmented =
      augmentNetwork counterexamplePath4
        (ElectricalNetwork.singleEdgeNetwork (Fin 1 ⊕ Fin 3) (Sum.inl 0) (Sum.inr 0) 1
          (by norm_num)) :=
  rfl

/-- `counterexamplePath4` is a connected 4-node network (`0 < algebraicConnectivity`). -/
theorem counterexamplePath4_connected : counterexamplePath4.Connected := by
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  have hwalk : ∀ x : Fin 1 ⊕ Fin 3,
      counterexamplePath4.supportGraph.Reachable x (Sum.inr 0) := fun x ↦ by
    rcases x with m | k
    · fin_cases m
      have h1 : counterexamplePath4.supportGraph.Adj (Sum.inl 0) (Sum.inr 1) := by
        rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, counterexamplePath4_cond_inl_inr]
        norm_num
      have h2 : counterexamplePath4.supportGraph.Adj (Sum.inr 1) (Sum.inr 0) := by
        rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, counterexamplePath4_cond_inr_inr]
        norm_num
      exact h1.reachable.trans h2.reachable
    · fin_cases k
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by
          rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj,
            counterexamplePath4_cond_inr_inr]
          norm_num)
      · exact SimpleGraph.Adj.reachable (by
          rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj,
            counterexamplePath4_cond_inr_inr]
          norm_num)
  exact (hwalk a).trans (hwalk b).symm

/-- Adding the RIS edge `(Sum.inl 0, Sum.inr 0)` of weight `1` turns the path into the paw
graph with `1 ≤ counterexamplePath4Augmented.algebraicConnectivity`. -/
theorem counterexamplePath4Augmented_algebraicConnectivity_ge :
    1 ≤ counterexamplePath4Augmented.algebraicConnectivity := by
  obtain ⟨u, hu1, hu0, heig⟩ :=
    counterexamplePath4Augmented.exists_unit_eigenvector_algebraicConnectivity
  have hray :
      counterexamplePath4Augmented.algebraicConnectivity =
        (1 / 2 : ℝ) * ∑ x : Fin 1 ⊕ Fin 3, ∑ y : Fin 1 ⊕ Fin 3,
          counterexamplePath4Augmented.conductance x y * (u x - u y) ^ 2 := by
    rw [← counterexamplePath4Augmented.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq, heig,
      dotProduct_smul, smul_eq_mul]
    have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
    rw [hdot, mul_one]
  have hu_sum : u (Sum.inr 2) = -(u (Sum.inl 0) + u (Sum.inr 1) + u (Sum.inr 0)) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three] at hu0
    linarith
  have hnorm :
      u (Sum.inl 0) ^ 2 + u (Sum.inr 1) ^ 2 + u (Sum.inr 0) ^ 2 +
          (u (Sum.inl 0) + u (Sum.inr 1) + u (Sum.inr 0)) ^ 2 = 1 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three] at hu1
    rw [hu_sum] at hu1
    linarith
  have henergy :
      (1 / 2 : ℝ) * ∑ x : Fin 1 ⊕ Fin 3, ∑ y : Fin 1 ⊕ Fin 3,
          counterexamplePath4Augmented.conductance x y * (u x - u y) ^ 2 =
        (u (Sum.inl 0) - u (Sum.inr 1)) ^ 2 + (u (Sum.inr 1) - u (Sum.inr 0)) ^ 2 +
          (u (Sum.inl 0) - u (Sum.inr 0)) ^ 2 +
          (u (Sum.inl 0) + u (Sum.inr 1) + 2 * u (Sum.inr 0)) ^ 2 := by
    simp only [counterexamplePath4Augmented_def, augmentNetwork_conductance,
      ElectricalNetwork.singleEdgeNetwork_conductance, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_three, counterexamplePath4_cond_inl_inl,
      counterexamplePath4_cond_inl_inr, counterexamplePath4_cond_inr_inl,
      counterexamplePath4_cond_inr_inr]
    norm_num [hu_sum]
    ring
  rw [hray, henergy]
  nlinarith [sq_nonneg (u (Sum.inl 0) - u (Sum.inr 1)), sq_nonneg (u (Sum.inr 0))]

/-- **Erratum 4 (`Globecom2027.tex`, Proposition 1 `\label{prep1}`, line 397)**: for EVERY vector
`v : Fin 1 ⊕ Fin 3 → ℝ` (including any Fiedler vector of `counterexamplePath4`), the reliability-
prefactored RHS `λ₂(L) + R₀ (v_m - v_0)²` equals `λ₂(L) ≤ 3/5 < 1 ≤ λ₂(L')`, strictly
violating Proposition 1. -/
theorem erratum4_prop1_counterexample (v : Fin 1 ⊕ Fin 3 → ℝ) :
    counterexamplePath4.algebraicConnectivity +
        nodeReliability counterexamplePath4 (Sum.inr 0) *
          (v (Sum.inl 0) - v (Sum.inr 0)) ^ 2 <
      counterexamplePath4Augmented.algebraicConnectivity := by
  rw [counterexamplePath4_nodeReliability_uav0, zero_mul, add_zero]
  have hle := counterexamplePath4_algebraicConnectivity_le
  have hge := counterexamplePath4Augmented_algebraicConnectivity_ge
  linarith

/-- Repaired Proposition 1 upper bound on `counterexamplePath4Augmented` using the actual added
edge weight `w₀ = 1` in place of `nodeReliability`. -/
theorem erratum4_repaired_bound_on_counterexamplePath4 :
    counterexamplePath4Augmented.algebraicConnectivity ≤
      counterexamplePath4.algebraicConnectivity +
        1 * (fiedlerVector counterexamplePath4 (Sum.inl 0) -
          fiedlerVector counterexamplePath4 (Sum.inr 0)) ^ 2 := by
  rw [counterexamplePath4Augmented_def]
  exact fiedlerValue_add_singleEdge_le counterexamplePath4 Sum.inl_ne_inr 1 (by norm_num)
    (fiedlerVector_sum_sq counterexamplePath4) (fiedlerVector_sum counterexamplePath4)
    (fiedlerVector_dirichletEnergy counterexamplePath4)

end ErratumFour

/-! ### Erratum 5: Laplacian PSD Notation $\mathbf{L} \ge 1$ vs $\mathbf{L} \succeq 0$ -/

section ErratumFive

open scoped MatrixOrder

/-- **Erratum 5 (general, `Globecom2027.tex`, line 352)**: for every nonempty finite weighted
network `N`, `N.laplacianMatrix.PosSemidef` (`L ⪰ 0`) holds whereas `(1 : Matrix V V ℝ) ≤
N.laplacianMatrix` (`L ⪰ I`) always fails because `L.mulVec 1 = 0`. -/
theorem erratum5_laplacian_posSemidef_and_not_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (N : ElectricalNetwork.ResistorNetwork V) :
    N.laplacianMatrix.PosSemidef ∧ ¬ ((1 : Matrix V V ℝ) ≤ N.laplacianMatrix) := by
  refine ⟨laplacianMatrix_posSemidef N, fun hle ↦ ?_⟩
  rw [Matrix.le_iff] at hle
  have hquad := hle.dotProduct_mulVec_nonneg (1 : V → ℝ)
  have hL1 : N.laplacianMatrix.mulVec (1 : V → ℝ) = 0 := N.laplacianMatrix_mulVec_const 1
  rw [star_trivial, Matrix.sub_mulVec, hL1, Matrix.one_mulVec, zero_sub, dotProduct_neg] at hquad
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
  rw [h11] at hquad
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  linarith

/-- Concrete Erratum 5 specialization on `sampleUavNetwork` (`Fin 2 ⊕ Fin 3`):
`sampleUavNetwork.laplacianMatrix.PosSemidef` holds while
`¬ ((1 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ) ≤ sampleUavNetwork.laplacianMatrix)`. -/
theorem erratum5_sampleUavNetwork_not_ge_one :
    sampleUavNetwork.laplacianMatrix.PosSemidef ∧
      ¬ ((1 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ) ≤
          sampleUavNetwork.laplacianMatrix) :=
  erratum5_laplacian_posSemidef_and_not_ge_one sampleUavNetwork

/-- Entrywise $\mathbf{L} \ge 1$ also fails for every nontrivial finite weighted network `N`,
since every off-diagonal entry satisfies `N.laplacianMatrix i j = -N.conductance i j ≤ 0 < 1`. -/
theorem erratum5_laplacian_entrywise_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (N : ElectricalNetwork.ResistorNetwork V) :
    ∃ i j : V, N.laplacianMatrix i j < 1 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne V
  refine ⟨i, j, ?_⟩
  rw [N.laplacianMatrix_apply_ne hij]
  linarith [N.conductance_nonneg i j]

end ErratumFive

end Papers.arxiv_2606_11523
