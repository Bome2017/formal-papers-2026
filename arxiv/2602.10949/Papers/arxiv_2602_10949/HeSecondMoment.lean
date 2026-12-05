module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, Tassilo Schwarz, Samuel
   Kittle, "Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep
   Leaky ReLU Networks", arXiv:2602.10949 (v2), https://arxiv.org/abs/2602.10949v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2602_10949.Defs

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.CondExp

/-!
# Second-Moment Recurrence, He Initialization, and Orthogonal Initialization

Layerwise second-moment analysis of deep bias-free Leaky ReLU networks (`He_failure.tex:47-58`)
for `arXiv:2602.10949v2` (Kogler–Schwarz–Kittle, 2026), formalized under standard Lean axioms:

1. One-dimensional symmetric second-moment identity `E[leakyReLU α Z ^ 2] = ((1 + α^2) / 2) E[Z^2]`.
2. General i.i.d. symmetric entry recurrence `E[‖X_l‖^2] = (σ^2 * d * (1 + α^2) / 2)^l * ‖x₀‖^2`
   and coordinatewise form `E[(X_{l+1}^i)^2]` (`He_failure.tex:53`).
3. Centered i.i.d. Gaussian recurrence and He initialization `σ = √(2 / (d (1 + α^2)))`
   (`He_failure.tex:55`).
4. Scaled orthogonal Haar recurrence `E[‖X_l‖^2] = (η^2 * (1 + α^2) / 2)^l * ‖x₀‖^2` and
   preservation under orthogonal initialization `η = √(2 / (1 + α^2))` (`He_failure.tex:57-58`).

- **Main declarations**: `integral_sq_leakyReLU_of_map_neg_eq`, `iidEntryMatrixMeasure`,
  `integral_sq_norm_networkActivation_iidSymmetric`,
  `integral_sq_norm_networkActivation_iidGaussian`, `integral_sq_norm_networkActivation_heInit`,
  `integral_sq_norm_networkActivation_scaledOrthogonalHaar`,
  `integral_sq_norm_networkActivation_orthoInit`.
- **Source correspondence (`arXiv:2602.10949v2`)**: `He_failure.tex:47-58`, `\label{DefSigmaHe}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter
open scoped ENNReal NNReal Matrix Papers.arxiv_2602_10949

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ
local notation "Orth[" d "]" => Matrix.orthogonalGroup (Fin d) ℝ

/-! ### 1. Layer Filtration and Generic One-Step Induction -/

private lemma continuous_leakyReLU (α : ℝ) : Continuous (leakyReLU α) :=
  (continuous_genLeakyReLU 1 α).congr fun x ↦ by simp

private lemma continuous_matAct_pair' (d : ℕ) :
    Continuous (fun p : Mat[d] × Euc[d] ↦ matAct p.1 p.2) := by
  have h : Continuous (fun p : Mat[d] × Euc[d] ↦ WithLp.toLp 2 fun i : Fin d ↦
      ∑ j : Fin d, p.1 i j * p.2.ofLp j) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fun_prop)
  have heq : (fun p : Mat[d] × Euc[d] ↦ matAct p.1 p.2) =
      fun p : Mat[d] × Euc[d] ↦
        WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, p.1 i j * p.2.ofLp j := by
    ext p i; rfl
  rwa [heq]

private def layerFiltration (d : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Mat[d])) where
  seq k := ⨆ j < k, MeasurableSpace.comap (fun ω : ℕ → Mat[d] ↦ ω j) inferInstance
  mono' _ _ hmn := iSup₂_mono' fun j hj ↦ ⟨j, lt_of_lt_of_le hj hmn, le_rfl⟩
  le' _ := iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le

private lemma measurable_eval_layerFiltration {d : ℕ} {j k : ℕ} (hjk : j < k) :
    Measurable[layerFiltration d k] (fun ω : ℕ → Mat[d] ↦ ω j) :=
  (comap_measurable (fun ω : ℕ → Mat[d] ↦ ω j)).mono (le_iSup₂ (f := fun j (_ : j < k) ↦
    MeasurableSpace.comap (fun ω : ℕ → Mat[d] ↦ ω j) inferInstance) j hjk) le_rfl

private lemma measurable_networkActivation_layerFiltration {d : ℕ} (α : ℝ) (x₀ : Euc[d])
    (l : ℕ) :
    Measurable[layerFiltration d l] (fun ω : ℕ → Mat[d] ↦
      networkActivation (leakyReLU α) x₀ ω l) := by
  induction l with
  | zero => simp only [networkActivation_zero]; exact measurable_const
  | succ l ih =>
    have ih' : Measurable[layerFiltration d (l + 1)]
        (fun ω : ℕ → Mat[d] ↦ networkActivation (leakyReLU α) x₀ ω l) :=
      ih.mono ((layerFiltration d).mono (Nat.le_succ l)) le_rfl
    have hcoord (j : Fin d) : Measurable[layerFiltration d (l + 1)] (fun ω : ℕ → Mat[d] ↦
        (networkActivation (leakyReLU α) x₀ ω l).ofLp j) :=
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp ih'
    have hmat : Measurable[layerFiltration d (l + 1)] (fun ω : ℕ → Mat[d] ↦
        matAct (ω l) (networkActivation (leakyReLU α) x₀ ω l)) := by
      have heq : (fun ω : ℕ → Mat[d] ↦
          matAct (ω l) (networkActivation (leakyReLU α) x₀ ω l)) =
          fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦
            ∑ j : Fin d, ω l i j * (networkActivation (leakyReLU α) x₀ ω l).ofLp j := by
        ext ω i; rfl
      rw [heq]
      let : MeasurableSpace (ℕ → Mat[d]) := layerFiltration d (l + 1)
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp
          (measurable_eval_layerFiltration (Nat.lt_succ_self l))).mul (hcoord j)
    exact (continuous_applyActivation (continuous_leakyReLU α)).measurable.comp hmat

private lemma indep_eval_layerFiltration {d : ℕ} (μ : Measure Mat[d]) [IsProbabilityMeasure μ]
    (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Mat[d] ↦ ω k) inferInstance)
      (layerFiltration d k) (matrixPathMeasure μ) := by
  rw [matrixPathMeasure_def]
  let m : ℕ → MeasurableSpace (ℕ → Mat[d]) := fun i ↦
    MeasurableSpace.comap (fun ω : ℕ → Mat[d] ↦ ω i) inferInstance
  have hi : iIndep m (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
    have hfun : iIndepFun (fun i (ω : ℕ → Mat[d]) ↦ ω i)
        (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (W : Mat[d]) ↦ W)
        fun _ ↦ measurable_id
    simpa only [iIndepFun] using hfun.iIndep
  have hind := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hi
    (S := {k}) (T := {j : ℕ | j < k}) (Set.disjoint_singleton_left.mpr (lt_irrefl k))
  have hL : (⨆ i ∈ ({k} : Set ℕ), m i) = m k := by simp
  have hR : (⨆ j ∈ {j : ℕ | j < k}, m j) = layerFiltration d k := rfl
  rw [hL, hR] at hind; exact hind

private lemma euclidOpNorm_sq_le_frobenius_sq {d : ℕ} (W : Mat[d]) :
    euclidOpNorm W ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2 := by
  have hF_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop_le : euclidOpNorm W ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) := by
    rw [euclidOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    set y : Euc[d] := (Matrix.toEuclideanLin W).toContinuousLinearMap x
    have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hF_nn, EuclideanSpace.norm_sq_eq,
        Finset.sum_mul]
      simp_rw [Real.norm_eq_abs, sq_abs]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun j ↦ W i j) (fun j ↦ x.ofLp j)
    have hrhs_nn : 0 ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) * ‖x‖ := by positivity
    nlinarith [norm_nonneg y]
  exact (pow_le_pow_left₀ (euclidOpNorm_nonneg W) hop_le 2).trans_eq (Real.sq_sqrt hF_nn)

private lemma integrable_sq_norm_pair {d : ℕ} {μ : Measure Mat[d]}
    {ν : Measure Euc[d]}
    (hν : Integrable (fun x : Euc[d] ↦ ‖x‖ ^ 2) ν)
    (hFrob : Integrable (fun W : Mat[d] ↦ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) μ)
    (α : ℝ) :
    Integrable (fun p : Euc[d] × Mat[d] ↦
      ‖applyActivation (leakyReLU α) (matAct p.2 p.1)‖ ^ 2) (ν.prod μ) := by
  let G : Euc[d] × Mat[d] → ℝ := fun p ↦
    ‖applyActivation (leakyReLU α) (matAct p.2 p.1)‖ ^ 2
  have hG_cont : Continuous G :=
    (continuous_pow 2).comp (continuous_norm.comp ((continuous_applyActivation
      (continuous_leakyReLU α)).comp ((continuous_matAct_pair' d).comp
        (continuous_snd.prodMk continuous_fst))))
  have h2 : Integrable (fun W : Mat[d] ↦
      (max 1 |α|) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) μ := hFrob.const_mul _
  refine (hν.mul_prod h2).mono' hG_cont.measurable.aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle1 : ‖applyActivation (leakyReLU α) (matAct p.2 p.1)‖ ≤
      max 1 |α| * ‖matAct p.2 p.1‖ := by
    rw [leakyReLU_eq_genLeakyReLU]
    simpa only [abs_one] using (norm_applyActivation_genLeakyReLU_bounds 1 α (matAct p.2 p.1)).2
  have hle3 : ‖applyActivation (leakyReLU α) (matAct p.2 p.1)‖ ^ 2 ≤
      (max 1 |α| * (euclidOpNorm p.2 * ‖p.1‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hle1.trans
      (mul_le_mul_of_nonneg_left (norm_matAct_le p.2 p.1) (by positivity))) 2
  calc ‖applyActivation (leakyReLU α) (matAct p.2 p.1)‖ ^ 2
      ≤ (max 1 |α|) ^ 2 * euclidOpNorm p.2 ^ 2 * ‖p.1‖ ^ 2 := by
        simpa only [mul_pow, mul_assoc] using hle3
    _ ≤ (max 1 |α|) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, p.2 i j ^ 2) * ‖p.1‖ ^ 2 := by
        gcongr; exact euclidOpNorm_sq_le_frobenius_sq p.2
    _ = ‖p.1‖ ^ 2 * ((max 1 |α|) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, p.2 i j ^ 2) := by ring

private lemma map_networkActivation_prod_eval {d : ℕ} (μ : Measure Mat[d])
    [IsProbabilityMeasure μ] (α : ℝ) (x₀ : Euc[d]) (k : ℕ) :
    (matrixPathMeasure μ).map
        (fun ω ↦ (networkActivation (leakyReLU α) x₀ ω k, ω k)) =
      ((matrixPathMeasure μ).map
        (fun ω ↦ networkActivation (leakyReLU α) x₀ ω k)).prod μ := by
  let P := matrixPathMeasure μ
  have hmap_k : P.map (fun ω : ℕ → Mat[d] ↦ ω k) = μ := by
    dsimp [P]; rw [matrixPathMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) k
  have hprod := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
    (μ := P) ((layerFiltration d).le k) (measurable_networkActivation_layerFiltration α x₀ k)
    (measurable_pi_apply k) (indep_eval_layerFiltration μ k) MeasurableSet.univ
  simpa only [Measure.restrict_univ, hmap_k] using hprod

private lemma integral_sq_norm_networkActivation_of_one_step {d : ℕ}
    {μ : Measure Mat[d]} [IsProbabilityMeasure μ]
    (hFrob : Integrable (fun W : Mat[d] ↦ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) μ)
    (α c : ℝ)
    (hone : ∀ x : Euc[d],
      ∫ W : Mat[d], ‖applyActivation (leakyReLU α) (matAct W x)‖ ^ 2 ∂μ = c * ‖x‖ ^ 2)
    (x₀ : Euc[d]) (l : ℕ) :
    Integrable (fun ω ↦ ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2)
        (matrixPathMeasure μ) ∧
      ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2 ∂(matrixPathMeasure μ) =
        c ^ l * ‖x₀‖ ^ 2 := by
  let P := matrixPathMeasure μ
  let X : ℕ → (ℕ → Mat[d]) → Euc[d] := fun k ω ↦ networkActivation (leakyReLU α) x₀ ω k
  induction l with
  | zero =>
    simp only [networkActivation_zero, pow_zero, one_mul]
    exact ⟨integrable_const _, by simp⟩
  | succ k ih =>
    have hX_meas : Measurable (X k) :=
      (measurable_networkActivation_layerFiltration α x₀ k).mono ((layerFiltration d).le k) le_rfl
    have hstep : P.map (fun ω ↦ (X k ω, ω k)) = (P.map (X k)).prod μ :=
      map_networkActivation_prod_eval μ α x₀ k
    let G : Euc[d] × Mat[d] → ℝ := fun p ↦
      ‖applyActivation (leakyReLU α) (matAct p.2 p.1)‖ ^ 2
    have hG_cont : Continuous G :=
      (continuous_pow 2).comp (continuous_norm.comp ((continuous_applyActivation
        (continuous_leakyReLU α)).comp ((continuous_matAct_pair' d).comp
          (continuous_snd.prodMk continuous_fst))))
    have h1 : Integrable (fun x : Euc[d] ↦ ‖x‖ ^ 2) (P.map (X k)) := by
      rw [integrable_map_measure (continuous_norm.measurable.pow_const 2).aestronglyMeasurable
        hX_meas.aemeasurable]
      exact ih.1
    have hG_int_prod : Integrable G ((P.map (X k)).prod μ) :=
      integrable_sq_norm_pair h1 hFrob α
    have hcomp_G : (fun ω : ℕ → Mat[d] ↦ ‖X (k + 1) ω‖ ^ 2) =
        fun ω : ℕ → Mat[d] ↦ G (X k ω, ω k) := rfl
    have hsucc_int : Integrable (fun ω : ℕ → Mat[d] ↦ ‖X (k + 1) ω‖ ^ 2) P := by
      rw [hcomp_G]
      exact (integrable_map_measure (by rw [hstep]; exact hG_cont.measurable.aestronglyMeasurable)
        (hX_meas.prodMk (measurable_pi_apply k)).aemeasurable).mp (by rw [hstep]; exact hG_int_prod)
    refine ⟨hsucc_int, ?_⟩
    rw [hcomp_G, ← integral_map (hX_meas.prodMk (measurable_pi_apply k)).aemeasurable
      (by rw [hstep]; exact hG_cont.measurable.aestronglyMeasurable), hstep,
      integral_prod _ hG_int_prod]
    have hinner (x : Euc[d]) : ∫ W : Mat[d], G (x, W) ∂μ = c * ‖x‖ ^ 2 := hone x
    have hmap_norm : ∫ x : Euc[d], ‖x‖ ^ 2 ∂(P.map (X k)) = c ^ k * ‖x₀‖ ^ 2 := by
      rw [integral_map hX_meas.aemeasurable
        (continuous_norm.measurable.pow_const 2).aestronglyMeasurable]
      exact ih.2
    simp_rw [hinner, integral_const_mul, hmap_norm]; ring

private lemma eq_one_of_nonneg_pow_eq_one {r : ℝ} (hr : 0 ≤ r) {l : ℕ} (hl : 1 ≤ l)
    (hrl : r ^ l = 1) : r = 1 := by
  have hl_ne : l ≠ 0 := by omega
  rcases lt_trichotomy r 1 with hlt | heq | hgt
  · exact absurd hrl (pow_lt_one₀ hr hlt hl_ne).ne
  · exact heq
  · exact absurd hrl (one_lt_pow₀ hgt hl_ne).ne'

/-! ### 2. Symmetric 1D Second-Moment Identity (`He_failure.tex:49`) -/

private lemma sq_leakyReLU_add_neg (α z : ℝ) :
    (leakyReLU α z) ^ 2 + (leakyReLU α (-z)) ^ 2 = (1 + α ^ 2) * z ^ 2 := by
  rw [leakyReLU_apply, leakyReLU_apply]
  rcases le_total z (α * z) with h | h
  · have hneg : α * (-z) ≤ -z := by linarith
    rw [max_eq_right h, max_eq_left hneg]; ring
  · have hneg : -z ≤ α * (-z) := by linarith
    rw [max_eq_left h, max_eq_right hneg]; ring

/-- **Symmetric 1D Leaky ReLU second-moment identity (`He_failure.tex:49`)**:
if `ν` is a symmetric measure on `ℝ` (`ν.map (-·) = ν`) with finite second moment, then
`(leakyReLU α z)^2` is `ν`-integrable and `E[(leakyReLU α Z)^2] = ((1 + α^2) / 2) * E[Z^2]`. -/
theorem integral_sq_leakyReLU_of_map_neg_eq {ν : Measure ℝ}
    (hsym : ν.map (fun z : ℝ ↦ -z) = ν) (hint : Integrable (fun z : ℝ ↦ z ^ 2) ν)
    (α : ℝ) :
    Integrable (fun z : ℝ ↦ (leakyReLU α z) ^ 2) ν ∧
      ∫ z : ℝ, (leakyReLU α z) ^ 2 ∂ν = ((1 + α ^ 2) / 2) * ∫ z : ℝ, z ^ 2 ∂ν := by
  have hbound : Integrable (fun z : ℝ ↦ (max 1 |α|) ^ 2 * z ^ 2) ν := hint.const_mul _
  have hmeas : Measurable (fun z : ℝ ↦ (leakyReLU α z) ^ 2) :=
    ((continuous_pow 2).comp (continuous_leakyReLU α)).measurable
  have hint_pos : Integrable (fun z : ℝ ↦ (leakyReLU α z) ^ 2) ν := by
    refine hbound.mono' hmeas.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (leakyReLU α z), ← sq_abs z, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [leakyReLU_eq_genLeakyReLU]
    simpa only [abs_one] using (abs_genLeakyReLU_bounds 1 α z).2
  have hint_neg : Integrable (fun z : ℝ ↦ (leakyReLU α (-z)) ^ 2) ν :=
    (integrable_map_measure (hsym.symm ▸ hint_pos.aestronglyMeasurable)
      measurable_neg.aemeasurable).mp (hsym.symm ▸ hint_pos)
  have heq_neg : ∫ z : ℝ, (leakyReLU α (-z)) ^ 2 ∂ν =
      ∫ z : ℝ, (leakyReLU α z) ^ 2 ∂ν := by
    have hmap := integral_map measurable_neg.aemeasurable
      (f := fun z : ℝ ↦ (leakyReLU α z) ^ 2) (hsym.symm ▸ hint_pos.aestronglyMeasurable)
    rw [hsym] at hmap
    exact hmap.symm
  have hsum : (∫ z : ℝ, (leakyReLU α z) ^ 2 ∂ν) +
      ∫ z : ℝ, (leakyReLU α (-z)) ^ 2 ∂ν =
      (1 + α ^ 2) * ∫ z : ℝ, z ^ 2 ∂ν := by
    rw [← integral_add hint_pos hint_neg,
      integral_congr_ae (.of_forall (sq_leakyReLU_add_neg α)), integral_const_mul]
  refine ⟨hint_pos, ?_⟩
  linarith

private lemma integral_id_eq_zero_of_map_neg_eq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsym : ν.map (fun z : ℝ ↦ -z) = ν) (hint : Integrable (fun z : ℝ ↦ z ^ 2) ν) :
    ∫ z : ℝ, z ∂ν = 0 := by
  have hmem : MemLp (id : ℝ → ℝ) 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hint
  have hint_id : Integrable (id : ℝ → ℝ) ν := hmem.integrable one_le_two
  have hmap : ∫ z : ℝ, -z ∂ν = ∫ z : ℝ, z ∂ν := by
    have h := integral_map measurable_neg.aemeasurable
      (f := fun z : ℝ ↦ z) (hsym.symm ▸ hint_id.aestronglyMeasurable)
    rw [hsym] at h
    exact h.symm
  rw [integral_neg] at hmap
  linarith

/-! ### 3. General i.i.d. Symmetric Entry Recurrence (`He_failure.tex:53`) -/

/-- Matrix measure on `Matrix (Fin d) (Fin d) ℝ` with independent, identically distributed entries
distributed according to `ν : Measure ℝ`. -/
@[expose] def iidEntryMatrixMeasure (d : ℕ) (ν : Measure ℝ) : Measure Mat[d] :=
  (Measure.pi fun _ : Fin d × Fin d ↦ ν).map (fun f ↦ Matrix.of fun i j ↦ f (i, j))

/-- Definitional unfolding of `iidEntryMatrixMeasure`. -/
theorem iidEntryMatrixMeasure_def (d : ℕ) (ν : Measure ℝ) :
    iidEntryMatrixMeasure d ν =
      (Measure.pi fun _ : Fin d × Fin d ↦ ν).map (fun f ↦ Matrix.of fun i j ↦ f (i, j)) := rfl

/-- `iidEntryMatrixMeasure d ν` is a probability measure whenever `ν` is a probability measure. -/
scoped instance instIsProbabilityMeasureIidEntryMatrixMeasure (d : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (iidEntryMatrixMeasure d ν) := by
  rw [iidEntryMatrixMeasure_def]
  have hm : Measurable (fun f : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- Identification of `iidGaussianMatrixMeasure d σ` with `iidEntryMatrixMeasure`. -/
theorem iidGaussianMatrixMeasure_eq_iidEntryMatrixMeasure (d : ℕ) (σ : ℝ) :
    iidGaussianMatrixMeasure d σ =
      iidEntryMatrixMeasure d (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := rfl

private lemma integrable_sum_sq_iidEntry {d : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℝ ↦ z ^ 2) ν) :
    Integrable (fun W : Mat[d] ↦ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2)
      (iidEntryMatrixMeasure d ν) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  let toMat : (Fin d × Fin d → ℝ) → Mat[d] := fun f ↦ Matrix.of fun r s ↦ f (r, s)
  have htoMat_meas : Measurable toMat :=
    Matrix.measurable_iff.mpr fun r s ↦ measurable_pi_apply (r, s)
  rw [iidEntryMatrixMeasure_def]
  change Integrable (fun W : Mat[d] ↦ W i j ^ 2) ((Measure.pi fun _ : Fin d × Fin d ↦ ν).map toMat)
  rw [integrable_map_measure ((Matrix.measurable_apply (i := i) (j :=
    j)).pow_const 2).aestronglyMeasurable htoMat_meas.aemeasurable]
  exact (measurePreserving_eval (fun _ : Fin d × Fin d ↦ ν) (i, j)).integrable_comp_of_integrable
    hint

private lemma one_step_sq_coord_iidSymmetric {d : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : ν.map (fun z : ℝ ↦ -z) = ν) (hint : Integrable (fun z : ℝ ↦ z ^ 2) ν)
    {σ : ℝ} (hvar : variance id ν = σ ^ 2) (α : ℝ) (x : Euc[d]) (i : Fin d) :
    Integrable (fun W : Mat[d] ↦ (leakyReLU α ((matAct W x).ofLp i)) ^ 2)
        (iidEntryMatrixMeasure d ν) ∧
      ∫ W : Mat[d], (leakyReLU α ((matAct W x).ofLp i)) ^ 2 ∂(iidEntryMatrixMeasure d ν) =
        (σ ^ 2 * (1 + α ^ 2) / 2) * ‖x‖ ^ 2 := by
  let μ := iidEntryMatrixMeasure d ν
  let row : Mat[d] → (Fin d → ℝ) := fun W j ↦ W i j
  have hm_row : Measurable row :=
    measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply (i := i) (j := j)
  let toMat : (Fin d × Fin d → ℝ) → Mat[d] := fun f ↦ Matrix.of fun r s ↦ f (r, s)
  have htoMat_meas : Measurable toMat :=
    Matrix.measurable_iff.mpr fun r s ↦ measurable_pi_apply (r, s)
  let emb : Fin d ↪ Fin d × Fin d := ⟨fun j ↦ (i, j), fun _ _ h ↦ congrArg Prod.snd h⟩
  let P_row : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ ν
  have hrow_map : μ.map row = P_row := by
    rw [show μ = (Measure.pi fun _ : Fin d × Fin d ↦ ν).map toMat from rfl,
      Measure.map_map hm_row htoMat_meas]
    exact (TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin d × Fin d ↦ ν) emb).map_eq
  let S : (Fin d → ℝ) → ℝ := fun v ↦ ∑ j : Fin d, v j * x.ofLp j
  have hm_S : Measurable S :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
  let ρ : Measure ℝ := P_row.map S
  have hsym_row : P_row.map (fun v j ↦ -v j) = P_row := by
    dsimp only [P_row]
    rw [Measure.pi_map_pi (μ := fun _ : Fin d ↦ ν) (f := fun _ z ↦ -z)
      fun _ ↦ measurable_neg.aemeasurable]
    congr 1; funext j; exact hsym
  have hsym_ρ : ρ.map (fun z : ℝ ↦ -z) = ρ := by
    have hcomm : (fun z : ℝ ↦ -z) ∘ S = S ∘ (fun v j ↦ -v j) := by
      ext v; simp only [Function.comp_apply, S, Finset.sum_neg_distrib, neg_mul]
    have hm_neg : Measurable (fun (v : Fin d → ℝ) j ↦ -v j) :=
      measurable_pi_iff.mpr fun j ↦ measurable_neg.comp (measurable_pi_apply j)
    dsimp only [ρ]
    rw [Measure.map_map measurable_neg hm_S, hcomm, ← Measure.map_map hm_S hm_neg, hsym_row]
  have hMem_id : MemLp (id : ℝ → ℝ) 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hint
  have hS_eq : S = ∑ j : Fin d, fun v : Fin d → ℝ ↦ v j * x.ofLp j := by
    ext v; simp only [S, Finset.sum_apply]
  have hMem_S : MemLp S 2 P_row := by
    rw [hS_eq]
    exact memLp_finsetSum' _ fun j _ ↦
      (hMem_id.comp_measurePreserving (measurePreserving_eval (fun _ : Fin d ↦ ν) j)).mul_const
        (x.ofLp j)
  have hρ_sq_int : Integrable (fun z : ℝ ↦ z ^ 2) ρ :=
    (integrable_map_measure ((continuous_pow 2).measurable.aestronglyMeasurable)
      hm_S.aemeasurable).mpr hMem_S.integrable_sq
  have hmean_ν : ∫ z : ℝ, z ∂ν = 0 := integral_id_eq_zero_of_map_neg_eq hsym hint
  have hS_mean : ∫ v, S v ∂P_row = 0 := by
    have hterm_int (j : Fin d) : Integrable (fun v : Fin d → ℝ ↦ v j * x.ofLp j) P_row :=
      (integrable_eval (μ := fun _ : Fin d ↦ ν) (hMem_id.integrable one_le_two)).mul_const
        (x.ofLp j)
    have hterm_zero (j : Fin d) : ∫ v : Fin d → ℝ, v j * x.ofLp j ∂P_row = 0 := by
      rw [integral_mul_const,
        integral_comp_eval (μ := fun _ : Fin d ↦ ν) (i := j) (f := fun z : ℝ ↦ z)
          aestronglyMeasurable_id,
        hmean_ν, zero_mul]
    dsimp only [S]
    rw [integral_finsetSum _ fun j _ ↦ hterm_int j]
    simp only [hterm_zero, Finset.sum_const_zero]
  have hvar' : variance (fun u : ℝ ↦ u) ν = σ ^ 2 := hvar
  have hρ_sq_eq : ∫ z : ℝ, z ^ 2 ∂ρ = σ ^ 2 * ‖x‖ ^ 2 := by
    rw [integral_map hm_S.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable,
      ← variance_of_integral_eq_zero hm_S.aemeasurable hS_mean, hS_eq,
      variance_sum_pi (X := fun j u ↦ u * x.ofLp j) (fun j ↦ hMem_id.mul_const (x.ofLp j))]
    simp_rw [variance_mul_const, hvar', ← Finset.mul_sum]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have h1d := integral_sq_leakyReLU_of_map_neg_eq hsym_ρ hρ_sq_int α
  have hm_f : Measurable (fun z : ℝ ↦ (leakyReLU α z) ^ 2) :=
    ((continuous_pow 2).comp (continuous_leakyReLU α)).measurable
  have hcomp_S : (fun W : Mat[d] ↦ (leakyReLU α ((matAct W x).ofLp i)) ^ 2) =
      fun W ↦ (leakyReLU α (S (row W))) ^ 2 := by
    ext W; rfl
  have hS_int : Integrable (fun v : Fin d → ℝ ↦ (leakyReLU α (S v)) ^ 2) P_row :=
    (integrable_map_measure hm_f.aestronglyMeasurable hm_S.aemeasurable).mp h1d.1
  have hW_int : Integrable (fun W : Mat[d] ↦ (leakyReLU α ((matAct W x).ofLp i)) ^ 2) μ := by
    rw [hcomp_S]
    exact (integrable_map_measure (by rw [hrow_map]; exact hS_int.aestronglyMeasurable)
      hm_row.aemeasurable).mp (by rw [hrow_map]; exact hS_int)
  refine ⟨hW_int, ?_⟩
  have hint_row := integral_map (μ := μ) (φ := row) hm_row.aemeasurable
    (f := fun v : Fin d → ℝ ↦ (leakyReLU α (S v)) ^ 2)
    (by rw [hrow_map]; exact hS_int.aestronglyMeasurable)
  have hint_S := integral_map (μ := P_row) (φ := S) hm_S.aemeasurable
    (f := fun z : ℝ ↦ (leakyReLU α z) ^ 2) h1d.1.aestronglyMeasurable
  rw [hcomp_S, ← hint_row, hrow_map, ← hint_S]
  change ∫ z : ℝ, (leakyReLU α z) ^ 2 ∂ρ = _
  rw [h1d.2, hρ_sq_eq]; ring

private lemma one_step_sq_norm_iidSymmetric {d : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : ν.map (fun z : ℝ ↦ -z) = ν) (hint : Integrable (fun z : ℝ ↦ z ^ 2) ν)
    {σ : ℝ} (hvar : variance id ν = σ ^ 2) (α : ℝ) (x : Euc[d]) :
    ∫ W : Mat[d], ‖applyActivation (leakyReLU α) (matAct W x)‖ ^ 2
        ∂(iidEntryMatrixMeasure d ν) =
      (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2) * ‖x‖ ^ 2 := by
  have heq : (fun W : Mat[d] ↦ ‖applyActivation (leakyReLU α) (matAct W x)‖ ^ 2) =
      fun W ↦ ∑ i : Fin d, (leakyReLU α ((matAct W x).ofLp i)) ^ 2 := by
    ext W; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [applyActivation_ofLp, Real.norm_eq_abs, sq_abs]
  rw [heq, integral_finsetSum Finset.univ
    fun i _ ↦ (one_step_sq_coord_iidSymmetric hsym hint hvar α x i).1]
  simp_rw [fun i : Fin d ↦ (one_step_sq_coord_iidSymmetric hsym hint hvar α x i).2,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- **Second-moment recurrence for i.i.d. symmetric Leaky ReLU networks (`He_failure.tex:53`)**:
if the matrix entries are i.i.d. according to a symmetric probability measure `ν` on `ℝ` with
finite second moment and variance `σ^2`, then for every `α : ℝ`, `x₀ : Euc[d]`, and layer
`l : ℕ`, `E[‖X_l‖^2] = (σ^2 * d * (1 + α^2) / 2)^l * ‖x₀‖^2`. -/
theorem integral_sq_norm_networkActivation_iidSymmetric {d : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hsym : ν.map (fun z : ℝ ↦ -z) = ν)
    (hint : Integrable (fun z : ℝ ↦ z ^ 2) ν) {σ : ℝ} (hvar : variance id ν = σ ^ 2)
    (α : ℝ) (x₀ : Euc[d]) (l : ℕ) :
    ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2
        ∂(matrixPathMeasure (iidEntryMatrixMeasure d ν)) =
      (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2) ^ l * ‖x₀‖ ^ 2 :=
  (integral_sq_norm_networkActivation_of_one_step (integrable_sum_sq_iidEntry hint) α
    (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2)
    (one_step_sq_norm_iidSymmetric hsym hint hvar α) x₀ l).2

/-- Variant of `integral_sq_norm_networkActivation_iidSymmetric` when `0 < σ` and
`variance id ν = σ^2` (finite second moment follows automatically from nonzero variance). -/
theorem integral_sq_norm_networkActivation_iidSymmetric_of_pos {d : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hsym : ν.map (fun z : ℝ ↦ -z) = ν) {σ : ℝ} (hσ : 0 < σ)
    (hvar : variance id ν = σ ^ 2) (α : ℝ) (x₀ : Euc[d]) (l : ℕ) :
    ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2
        ∂(matrixPathMeasure (iidEntryMatrixMeasure d ν)) =
      (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2) ^ l * ‖x₀‖ ^ 2 := by
  have hvar_ne : variance id ν ≠ 0 := by rw [hvar]; exact (sq_pos_of_pos hσ).ne'
  have hint : Integrable (fun z : ℝ ↦ z ^ 2) ν :=
    (memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable hvar_ne).integrable_sq
  exact integral_sq_norm_networkActivation_iidSymmetric hsym hint hvar α x₀ l

/-- Single-step layer recurrence for i.i.d. symmetric Leaky ReLU networks (`He_failure.tex:53`):
`E[‖X_{l+1}‖^2] = (σ^2 * d * (1 + α^2) / 2) * E[‖X_l‖^2]`. -/
theorem integral_sq_norm_networkActivation_iidSymmetric_succ {d : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hsym : ν.map (fun z : ℝ ↦ -z) = ν)
    (hint : Integrable (fun z : ℝ ↦ z ^ 2) ν) {σ : ℝ} (hvar : variance id ν = σ ^ 2)
    (α : ℝ) (x₀ : Euc[d]) (l : ℕ) :
    ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω (l + 1)‖ ^ 2
        ∂(matrixPathMeasure (iidEntryMatrixMeasure d ν)) =
      (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2) *
        ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2
          ∂(matrixPathMeasure (iidEntryMatrixMeasure d ν)) := by
  rw [integral_sq_norm_networkActivation_iidSymmetric hsym hint hvar α x₀ (l + 1),
    integral_sq_norm_networkActivation_iidSymmetric hsym hint hvar α x₀ l, pow_succ']
  ring

/-- Coordinatewise second moment at layer `l + 1` under i.i.d. symmetric weights
(`He_failure.tex:53`): for every coordinate `i : Fin d`,
`E[(X_{l+1}^i)^2] = (σ^2 * (1 + α^2) / 2) * (σ^2 * d * (1 + α^2) / 2)^l * ‖x₀‖^2`. -/
theorem integral_sq_coord_networkActivation_iidSymmetric_succ {d : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hsym : ν.map (fun z : ℝ ↦ -z) = ν)
    (hint : Integrable (fun z : ℝ ↦ z ^ 2) ν) {σ : ℝ} (hvar : variance id ν = σ ^ 2)
    (α : ℝ) (x₀ : Euc[d]) (l : ℕ) (i : Fin d) :
    ∫ ω, (networkActivation (leakyReLU α) x₀ ω (l + 1)).ofLp i ^ 2
        ∂(matrixPathMeasure (iidEntryMatrixMeasure d ν)) =
      (σ ^ 2 * (1 + α ^ 2) / 2) *
        (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2) ^ l * ‖x₀‖ ^ 2 := by
  let μ := iidEntryMatrixMeasure d ν
  let P := matrixPathMeasure μ
  let X : ℕ → (ℕ → Mat[d]) → Euc[d] := fun k ω ↦ networkActivation (leakyReLU α) x₀ ω k
  have hX_meas : Measurable (X l) :=
    (measurable_networkActivation_layerFiltration α x₀ l).mono ((layerFiltration d).le l) le_rfl
  have hstep : P.map (fun ω ↦ (X l ω, ω l)) = (P.map (X l)).prod μ :=
    map_networkActivation_prod_eval μ α x₀ l
  let Gi : Euc[d] × Mat[d] → ℝ := fun p ↦ (leakyReLU α ((matAct p.2 p.1).ofLp i)) ^ 2
  have hGi_cont : Continuous Gi :=
    (continuous_pow 2).comp ((continuous_leakyReLU α).comp ((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp ((continuous_matAct_pair' d).comp
        (continuous_snd.prodMk continuous_fst)))))
  have hX_int : Integrable (fun ω ↦ ‖X l ω‖ ^ 2) P :=
    (integral_sq_norm_networkActivation_of_one_step (integrable_sum_sq_iidEntry hint) α
      (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2)
      (one_step_sq_norm_iidSymmetric hsym hint hvar α) x₀ l).1
  have h1 : Integrable (fun x : Euc[d] ↦ ‖x‖ ^ 2) (P.map (X l)) := by
    rw [integrable_map_measure (continuous_norm.measurable.pow_const 2).aestronglyMeasurable
      hX_meas.aemeasurable]
    exact hX_int
  have hG_int : Integrable (fun p : Euc[d] × Mat[d] ↦
      ‖applyActivation (leakyReLU α) (matAct p.2 p.1)‖ ^ 2) ((P.map (X l)).prod μ) :=
    integrable_sq_norm_pair h1 (integrable_sum_sq_iidEntry hint) α
  have hGi_int : Integrable Gi ((P.map (X l)).prod μ) := by
    refine hG_int.mono' hGi_cont.measurable.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    dsimp only [Gi]
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin d ↦ ‖(applyActivation (leakyReLU α) (matAct p.2 p.1)).ofLp j‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa only [applyActivation_ofLp, Real.norm_eq_abs, sq_abs] using hsingle
  have hcomp_Gi : (fun ω : ℕ → Mat[d] ↦ (X (l + 1) ω).ofLp i ^ 2) =
      fun ω : ℕ → Mat[d] ↦ Gi (X l ω, ω l) := rfl
  rw [hcomp_Gi, ← integral_map (hX_meas.prodMk (measurable_pi_apply l)).aemeasurable
    (by rw [hstep]; exact hGi_cont.measurable.aestronglyMeasurable), hstep,
    integral_prod _ hGi_int]
  have hinner (x : Euc[d]) : ∫ W : Mat[d], Gi (x, W) ∂μ =
      (σ ^ 2 * (1 + α ^ 2) / 2) * ‖x‖ ^ 2 :=
    (one_step_sq_coord_iidSymmetric hsym hint hvar α x i).2
  have hmap_norm : ∫ x : Euc[d], ‖x‖ ^ 2 ∂(P.map (X l)) =
      (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2) ^ l * ‖x₀‖ ^ 2 := by
    rw [integral_map hX_meas.aemeasurable
      (continuous_norm.measurable.pow_const 2).aestronglyMeasurable]
    exact integral_sq_norm_networkActivation_iidSymmetric hsym hint hvar α x₀ l
  simp_rw [hinner, integral_const_mul, hmap_norm]; ring

/-- When each coordinate of `x₀` satisfies `x₀.ofLp j ^ 2 = 1` (so `s₀ = 1`), the coordinatewise
second moment is `E[(X_l^i)^2] = (σ^2 * d * (1 + α^2) / 2)^l` for every layer `l : ℕ`
(`He_failure.tex:53`). -/
theorem integral_sq_coord_networkActivation_iidSymmetric_of_unit_coord {d : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hsym : ν.map (fun z : ℝ ↦ -z) = ν)
    (hint : Integrable (fun z : ℝ ↦ z ^ 2) ν) {σ : ℝ} (hvar : variance id ν = σ ^ 2)
    (α : ℝ) {x₀ : Euc[d]} (hx₀ : ∀ j : Fin d, x₀.ofLp j ^ 2 = 1) (l : ℕ) (i : Fin d) :
    ∫ ω, (networkActivation (leakyReLU α) x₀ ω l).ofLp i ^ 2
        ∂(matrixPathMeasure (iidEntryMatrixMeasure d ν)) =
      (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2) ^ l := by
  cases l with
  | zero =>
    simp only [networkActivation_zero, pow_zero, integral_const, smul_eq_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    exact hx₀ i
  | succ k =>
    have hnorm : ‖x₀‖ ^ 2 = (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, hx₀, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one]
    rw [integral_sq_coord_networkActivation_iidSymmetric_succ hsym hint hvar α x₀ k i, hnorm,
      pow_succ']
    ring

/-! ### 4. Gaussian Recurrence and He Initialization (`He_failure.tex:53-55`) -/

/-- **Second-moment recurrence for i.i.d. Gaussian Leaky ReLU networks (`He_failure.tex:47-55`)**:
for `d : ℕ`, `σ > 0`, `α : ℝ`, `x₀ : Euc[d]`, and every layer `l : ℕ`,
`E[‖X_l‖^2] = (σ^2 * d * (1 + α^2) / 2)^l * ‖x₀‖^2`. -/
theorem integral_sq_norm_networkActivation_iidGaussian {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (α : ℝ) (x₀ : Euc[d]) (l : ℕ) :
    ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2
        ∂(matrixPathMeasure (iidGaussianMatrixMeasure d σ)) =
      (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2) ^ l * ‖x₀‖ ^ 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hsym : (gaussianReal 0 v).map (fun z : ℝ ↦ -z) = gaussianReal 0 v := by
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := v))
  have hvar : variance id (gaussianReal 0 v) = σ ^ 2 := by
    rw [variance_id_gaussianReal]; rfl
  rw [iidGaussianMatrixMeasure_eq_iidEntryMatrixMeasure]
  exact integral_sq_norm_networkActivation_iidSymmetric_of_pos hsym hσ hvar α x₀ l

/-- **Corollary (`He_failure.tex:55`)**: under He initialization `σ = heStdDev d α`, the expected
squared activation norm is preserved identically across all layers: `E[‖X_l‖^2] = ‖x₀‖^2`. -/
theorem integral_sq_norm_networkActivation_heInit {d : ℕ} [NeZero d] (α : ℝ) (x₀ : Euc[d])
    (l : ℕ) :
    ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2
        ∂(matrixPathMeasure (iidGaussianMatrixMeasure d (heStdDev d α))) =
      ‖x₀‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hα_pos : 0 < 1 + α ^ 2 := by positivity
  rw [integral_sq_norm_networkActivation_iidGaussian (heStdDev_pos d α), sq_heStdDev]
  have hbase : 2 / ((d : ℝ) * (1 + α ^ 2)) * (d : ℝ) * (1 + α ^ 2) / 2 = 1 := by
    field_simp [hd_pos.ne', hα_pos.ne']
  rw [hbase, one_pow, one_mul]

/-- Characterization of He initialization (`He_failure.tex:55`): for `d ≥ 1`, `σ ≥ 0`, `x₀ ≠ 0`,
and `l ≥ 1`, `E[‖X_l‖^2] = ‖x₀‖^2` under `iidGaussianMatrixMeasure d σ` if and only if
`σ = heStdDev d α`. -/
theorem integral_sq_norm_networkActivation_iidGaussian_eq_iff {d : ℕ} [NeZero d] {σ : ℝ}
    (hσ : 0 ≤ σ) (α : ℝ) {x₀ : Euc[d]} (hx₀ : x₀ ≠ 0) {l : ℕ} (hl : 1 ≤ l) :
    ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2
          ∂(matrixPathMeasure (iidGaussianMatrixMeasure d σ)) =
        ‖x₀‖ ^ 2 ↔
      σ = heStdDev d α := by
  constructor
  · intro h
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hsym : (gaussianReal 0 v).map (fun z : ℝ ↦ -z) = gaussianReal 0 v := by
      simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := v))
    have hint : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
    have hvar : variance id (gaussianReal 0 v) = σ ^ 2 := by
      rw [variance_id_gaussianReal]; rfl
    rw [iidGaussianMatrixMeasure_eq_iidEntryMatrixMeasure,
      integral_sq_norm_networkActivation_iidSymmetric hsym hint hvar α x₀ l] at h
    have hx₀_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    let r : ℝ := σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2
    have hr1 : r = 1 := eq_one_of_nonneg_pow_eq_one (by positivity) hl
      (mul_right_cancel₀ hx₀_pos.ne' (h.trans (one_mul _).symm))
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hα_pos : 0 < 1 + α ^ 2 := by positivity
    have hσ_sq : σ ^ 2 = 2 / ((d : ℝ) * (1 + α ^ 2)) := by
      dsimp only [r] at hr1
      field_simp [hd_pos.ne', hα_pos.ne'] at hr1 ⊢
      linarith
    rw [← Real.sqrt_sq hσ, hσ_sq, heStdDev_def]
  · intro h; rw [h]; exact integral_sq_norm_networkActivation_heInit α x₀ l

/-! ### 5. Scaled Orthogonal Haar Recurrence and Orthogonal Initialization
(`He_failure.tex:57-58`) -/

private lemma integrable_sum_sq_scaledOrthogonalHaar {d : ℕ} (η : ℝ) :
    Integrable (fun W : Mat[d] ↦ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2)
      (scaledOrthogonalHaar d η) := by
  have hm_sum : Measurable (fun W : Mat[d] ↦ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (Matrix.measurable_apply (i := i) (j := j)).pow_const 2
  have hm_smul : Measurable (fun Q : Orth[d] ↦ η • (Q : Mat[d])) :=
    (continuous_subtype_val.const_smul η).measurable
  rw [scaledOrthogonalHaar_def]
  refine (integrable_map_measure hm_sum.aestronglyMeasurable hm_smul.aemeasurable).mpr ?_
  have hconst : (fun Q : Orth[d] ↦ ∑ i : Fin d, ∑ j : Fin d, (η • (Q : Mat[d])) i j ^ 2) =
      fun _ ↦ η ^ 2 * (d : ℝ) := by
    ext Q
    have hmul : (Q : Mat[d]) * (Q : Mat[d])ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp Q.2
    have hrow (i : Fin d) : ∑ j : Fin d, (Q : Mat[d]) i j ^ 2 = 1 := by
      have hi := congrFun (congrFun hmul i) i
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using hi
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hrow, mul_one,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  change Integrable
    (fun Q : Orth[d] ↦ ∑ i : Fin d, ∑ j : Fin d, (η • (Q : Mat[d])) i j ^ 2) _
  rw [hconst]
  exact integrable_const _

private lemma one_step_sq_norm_scaledOrthogonalHaar {d : ℕ} (η α : ℝ) (x : Euc[d]) :
    ∫ W : Mat[d], ‖applyActivation (leakyReLU α) (matAct W x)‖ ^ 2
        ∂(scaledOrthogonalHaar d η) =
      (η ^ 2 * (1 + α ^ 2) / 2) * ‖x‖ ^ 2 := by
  have hm_smul : Measurable (fun Q : Orth[d] ↦ η • (Q : Mat[d])) :=
    (continuous_subtype_val.const_smul η).measurable
  let f : Mat[d] → ℝ := fun W ↦ ‖applyActivation (leakyReLU α) (matAct W x)‖ ^ 2
  have hf_cont : Continuous f :=
    (continuous_pow 2).comp (continuous_norm.comp ((continuous_applyActivation
      (continuous_leakyReLU α)).comp ((continuous_matAct_pair' d).comp
        (continuous_id.prodMk continuous_const))))
  let g : Orth[d] → ℝ := fun Q ↦ f (η • (Q : Mat[d]))
  have hg_cont : Continuous g := hf_cont.comp (continuous_subtype_val.const_smul η)
  have hnorm_orth (Q : Orth[d]) : ‖matAct (η • (Q : Mat[d])) x‖ ^ 2 = η ^ 2 * ‖x‖ ^ 2 := by
    have hmat : matAct (η • (Q : Mat[d])) x = η • matAct (Q : Mat[d]) x := by
      ext i
      change ((η • (Q : Mat[d])) *ᵥ x.ofLp) i = η * ((Q : Mat[d]) *ᵥ x.ofLp) i
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have hact : matAct (Q : Mat[d]) x = orthToLinearIsometryEquiv Q x := by
      rw [orthToLinearIsometryEquiv_apply]; rfl
    rw [hmat, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hact, LinearIsometryEquiv.norm_map]
  have hg_int : Integrable g (orthogonalHaarProbMeasure d) := by
    refine (integrable_const ((max 1 |α|) ^ 2 * (η ^ 2 * ‖x‖ ^ 2))).mono'
      hg_cont.measurable.aestronglyMeasurable (.of_forall fun Q ↦ ?_)
    dsimp only [g, f]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖applyActivation (leakyReLU α) (matAct (η • (Q : Mat[d])) x)‖ ≤
        max 1 |α| * ‖matAct (η • (Q : Mat[d])) x‖ := by
      rw [leakyReLU_eq_genLeakyReLU]
      simpa only [abs_one] using (norm_applyActivation_genLeakyReLU_bounds 1 α _).2
    calc ‖applyActivation (leakyReLU α) (matAct (η • (Q : Mat[d])) x)‖ ^ 2
        ≤ (max 1 |α| * ‖matAct (η • (Q : Mat[d])) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (max 1 |α|) ^ 2 * (η ^ 2 * ‖x‖ ^ 2) := by rw [mul_pow, hnorm_orth]
  have hinv := map_mul_right_eq_self (orthogonalHaarProbMeasure d) (-1 : Orth[d])
  have hg_neg : ∫ Q : Orth[d], g (Q * (-1 : Orth[d])) ∂(orthogonalHaarProbMeasure d) =
      ∫ Q : Orth[d], g Q ∂(orthogonalHaarProbMeasure d) := by
    have hint := integral_map (μ := orthogonalHaarProbMeasure d)
      (φ := fun Q : Orth[d] ↦ Q * (-1 : Orth[d]))
      (measurable_mul_const (-1 : Orth[d])).aemeasurable
      (hinv.symm ▸ hg_int.aestronglyMeasurable)
    rw [hinv] at hint
    exact hint.symm
  have hg_int_neg : Integrable (fun Q : Orth[d] ↦ g (Q * (-1 : Orth[d])))
      (orthogonalHaarProbMeasure d) :=
    (integrable_map_measure (g := g) (hinv.symm ▸ hg_int.aestronglyMeasurable)
      (measurable_mul_const (-1 : Orth[d])).aemeasurable).mp (hinv.symm ▸ hg_int)
  have hsum_pt (Q : Orth[d]) :
      g Q + g (Q * (-1 : Orth[d])) = (1 + α ^ 2) * (η ^ 2 * ‖x‖ ^ 2) := by
    have hneg_act : matAct (η • ((Q * (-1 : Orth[d]) : Orth[d]) : Mat[d])) x =
        -(matAct (η • (Q : Mat[d])) x) := by
      have hcoe : ((Q * (-1 : Orth[d]) : Orth[d]) : Mat[d]) = -(Q : Mat[d]) := by
        change (Q : Mat[d]) * (-1 : Mat[d]) = -(Q : Mat[d]); rw [mul_neg, mul_one]
      rw [hcoe]; ext i
      change ((η • (-(Q : Mat[d]))) *ᵥ x.ofLp) i = -(((η • (Q : Mat[d])) *ᵥ x.ofLp) i)
      simp only [Matrix.smul_mulVec, Matrix.neg_mulVec, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul, mul_neg]
    dsimp only [g, f]
    rw [hneg_act, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    have hcoord (i : Fin d) :
        ‖(applyActivation (leakyReLU α) (matAct (η • (Q : Mat[d])) x)).ofLp i‖ ^ 2 +
          ‖(applyActivation (leakyReLU α) (-(matAct (η • (Q : Mat[d])) x))).ofLp i‖ ^ 2 =
        (1 + α ^ 2) * (matAct (η • (Q : Mat[d])) x).ofLp i ^ 2 := by
      simp only [applyActivation_ofLp, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]
      rw [sq_leakyReLU_add_neg]
    simp_rw [hcoord, ← Finset.mul_sum]
    have hnorm_sum : (∑ i : Fin d, (matAct (η • (Q : Mat[d])) x).ofLp i ^ 2) =
        η ^ 2 * ‖x‖ ^ 2 := by
      rw [← hnorm_orth Q, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sum]
  have htwo : 2 * ∫ Q : Orth[d], g Q ∂(orthogonalHaarProbMeasure d) =
      (1 + α ^ 2) * (η ^ 2 * ‖x‖ ^ 2) := by
    calc 2 * ∫ Q : Orth[d], g Q ∂(orthogonalHaarProbMeasure d)
        = (∫ Q : Orth[d], g Q ∂(orthogonalHaarProbMeasure d)) +
            ∫ Q : Orth[d], g (Q * (-1 : Orth[d])) ∂(orthogonalHaarProbMeasure d) := by
          rw [hg_neg, two_mul]
      _ = ∫ Q : Orth[d], g Q + g (Q * (-1 : Orth[d])) ∂(orthogonalHaarProbMeasure d) :=
          (integral_add hg_int hg_int_neg).symm
      _ = ∫ _ : Orth[d], (1 + α ^ 2) * (η ^ 2 * ‖x‖ ^ 2) ∂(orthogonalHaarProbMeasure d) :=
          integral_congr_ae (.of_forall hsum_pt)
      _ = (1 + α ^ 2) * (η ^ 2 * ‖x‖ ^ 2) := by simp
  change ∫ W : Mat[d], f W ∂(scaledOrthogonalHaar d η) = _
  rw [scaledOrthogonalHaar_def,
    integral_map hm_smul.aemeasurable hf_cont.measurable.aestronglyMeasurable]
  change ∫ Q : Orth[d], g Q ∂(orthogonalHaarProbMeasure d) = _
  linarith

/-- **Second-moment recurrence for scaled orthogonal Haar Leaky ReLU networks
(`He_failure.tex:57-58`)**: for every `d : ℕ`, `η α : ℝ`, `x₀ : Euc[d]`, and `l : ℕ`,
`E[‖X_l‖^2] = (η^2 * (1 + α^2) / 2)^l * ‖x₀‖^2` under
`matrixPathMeasure (scaledOrthogonalHaar d η)`. -/
theorem integral_sq_norm_networkActivation_scaledOrthogonalHaar {d : ℕ} (η α : ℝ)
    (x₀ : Euc[d]) (l : ℕ) :
    ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2
        ∂(matrixPathMeasure (scaledOrthogonalHaar d η)) =
      (η ^ 2 * (1 + α ^ 2) / 2) ^ l * ‖x₀‖ ^ 2 :=
  (integral_sq_norm_networkActivation_of_one_step (integrable_sum_sq_scaledOrthogonalHaar η) α
    (η ^ 2 * (1 + α ^ 2) / 2) (one_step_sq_norm_scaledOrthogonalHaar η α) x₀ l).2

/-- Single-step layer recurrence for scaled orthogonal Haar Leaky ReLU networks
(`He_failure.tex:57`): `E[‖X_{l+1}‖^2] = (η^2 * (1 + α^2) / 2) * E[‖X_l‖^2]`. -/
theorem integral_sq_norm_networkActivation_scaledOrthogonalHaar_succ {d : ℕ} (η α : ℝ)
    (x₀ : Euc[d]) (l : ℕ) :
    ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω (l + 1)‖ ^ 2
        ∂(matrixPathMeasure (scaledOrthogonalHaar d η)) =
      (η ^ 2 * (1 + α ^ 2) / 2) *
        ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2
          ∂(matrixPathMeasure (scaledOrthogonalHaar d η)) := by
  rw [integral_sq_norm_networkActivation_scaledOrthogonalHaar η α x₀ (l + 1),
    integral_sq_norm_networkActivation_scaledOrthogonalHaar η α x₀ l, pow_succ']
  ring

/-- **Orthogonal initialization (`He_failure.tex:57-58`)**: under scaled orthogonal Haar
initialization with gain `η = √(2 / (1 + α^2))`, the expected squared activation norm is
preserved identically across all layers: `E[‖X_l‖^2] = ‖x₀‖^2`. -/
theorem integral_sq_norm_networkActivation_orthoInit {d : ℕ} (α : ℝ) (x₀ : Euc[d]) (l : ℕ) :
    ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2
        ∂(matrixPathMeasure (scaledOrthogonalHaar d (Real.sqrt (2 / (1 + α ^ 2))))) =
      ‖x₀‖ ^ 2 := by
  have hα_pos : 0 < 1 + α ^ 2 := by positivity
  rw [integral_sq_norm_networkActivation_scaledOrthogonalHaar,
    Real.sq_sqrt (div_nonneg zero_le_two hα_pos.le)]
  have hbase : 2 / (1 + α ^ 2) * (1 + α ^ 2) / 2 = 1 := by field_simp [hα_pos.ne']
  rw [hbase, one_pow, one_mul]

/-- Characterization of orthogonal initialization (`He_failure.tex:58`): for `η ≥ 0`, `x₀ ≠ 0`,
and `l ≥ 1`, `E[‖X_l‖^2] = ‖x₀‖^2` under `scaledOrthogonalHaar d η` if and only if
`η = √(2 / (1 + α^2))`. -/
theorem integral_sq_norm_networkActivation_scaledOrthogonalHaar_eq_iff {d : ℕ} {η : ℝ}
    (hη : 0 ≤ η) (α : ℝ) {x₀ : Euc[d]} (hx₀ : x₀ ≠ 0) {l : ℕ} (hl : 1 ≤ l) :
    ∫ ω, ‖networkActivation (leakyReLU α) x₀ ω l‖ ^ 2
          ∂(matrixPathMeasure (scaledOrthogonalHaar d η)) =
        ‖x₀‖ ^ 2 ↔
      η = Real.sqrt (2 / (1 + α ^ 2)) := by
  constructor
  · intro h
    rw [integral_sq_norm_networkActivation_scaledOrthogonalHaar] at h
    have hx₀_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    let r : ℝ := η ^ 2 * (1 + α ^ 2) / 2
    have hr1 : r = 1 := eq_one_of_nonneg_pow_eq_one (by positivity) hl
      (mul_right_cancel₀ hx₀_pos.ne' (h.trans (one_mul _).symm))
    have hα_pos : 0 < 1 + α ^ 2 := by positivity
    have hη_sq : η ^ 2 = 2 / (1 + α ^ 2) := by
      dsimp only [r] at hr1
      field_simp [hα_pos.ne'] at hr1 ⊢
      linarith
    rw [← Real.sqrt_sq hη, hη_sq]
  · intro h; rw [h]; exact integral_sq_norm_networkActivation_orthoInit α x₀ l

end Papers.arxiv_2602_10949
end
