module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2603_04994.ControlRiccatiAndTrace

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Filtered Gaussian–Wiener Probability Space and Quadratic LQG Cost

This module constructs the concrete filtered Gaussian–Wiener probability space
`GaussWienerSpace n k p` and homogeneous quadratic LQG cost functionals for the linearized
Kalman–Bucy analysis under standard Lean axioms:

1. **Product Gaussian–Wiener Space (`GaussWienerSpace`)**:
   Product sample space `(Fin n → ℝ) × MultiWienerSpace (Fin k ⊕ Fin p)` equipped with
   `gaussWienerMeasure`, `gaussWienerFiltration`, cross-orthogonal Brownian channels
   `gaussWienerCoord`, and centered Gaussian initial state `gaussInitVec P₀` with law
   `multivariateGaussian 0 P₀` and covariance `P₀` independent of the Wiener channels.
2. **Homogeneous LQG Path and Expected Cost**:
   `lqgPathCost` and `lqgExpectedCost`, together with reduction to `QuadraticBolzaCost.pathCost`.

## Main declarations

- `Papers.«arxiv-2603.04994».GaussWienerSpace`,
  `Papers.«arxiv-2603.04994».gaussWienerMeasure`,
  `Papers.«arxiv-2603.04994».gaussWienerFiltration`,
  `Papers.«arxiv-2603.04994».gaussWienerCoord`,
  `Papers.«arxiv-2603.04994».isFilteredPreBrownianReal_gaussWienerCoord`,
  `Papers.«arxiv-2603.04994».isCrossOrthogonalBrownian_gaussWienerCoord`,
  `Papers.«arxiv-2603.04994».gaussInitVec`,
  `Papers.«arxiv-2603.04994».hasLaw_gaussInitVec`,
  `Papers.«arxiv-2603.04994».vecCov_gaussInitVec`,
  `Papers.«arxiv-2603.04994».lqgPathCost`,
  `Papers.«arxiv-2603.04994».lqgExpectedCost`.

## Source correspondence

- `arXiv:2603.04994v1`, Methods, proof of Theorem 2: linearized state-observation
  initial distribution $\delta x_0 \sim \mathcal{N}(0, \mathrm{cov}(\xi))$, independent Wiener
  processes $(w, v)$, and homogeneous quadratic LQG cost $\mathbb{J}^{\mathrm{lq}}(\delta u)$.
-/


@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Filtered Gaussian–Wiener Probability Space -/

section GaussWienerSpace

/-- Product sample space $(\mathbb{R}^n) \times \mathrm{MultiWienerSpace}(\mathrm{Fin}\,k \oplus
\mathrm{Fin}\,p)$ supporting an independent $n$-dimensional Gaussian initial state alongside
independent $k$-dimensional state and $p$-dimensional observation Wiener processes. -/
abbrev GaussWienerSpace (n k p : ℕ) : Type :=
  (Fin n → ℝ) × MultiWienerSpace (Fin k ⊕ Fin p)

/-- Standard Gaussian product measure on $\mathbb{R}^n$. -/
def stdGaussPiMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

theorem stdGaussPiMeasure_def (n : ℕ) :
    stdGaussPiMeasure n = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := rfl

instance isProbabilityMeasure_stdGaussPiMeasure (n : ℕ) :
    IsProbabilityMeasure (stdGaussPiMeasure n) := by
  rw [stdGaussPiMeasure_def]; infer_instance

/-- Joint Gaussian–Wiener probability measure on `GaussWienerSpace n k p`. -/
def gaussWienerMeasure (n k p : ℕ) : Measure (GaussWienerSpace n k p) :=
  (stdGaussPiMeasure n).prod (multiWienerMeasure (Fin k ⊕ Fin p))

theorem gaussWienerMeasure_def (n k p : ℕ) :
    gaussWienerMeasure n k p =
      (stdGaussPiMeasure n).prod (multiWienerMeasure (Fin k ⊕ Fin p)) := rfl

instance isProbabilityMeasure_gaussWienerMeasure (n k p : ℕ) :
    IsProbabilityMeasure (gaussWienerMeasure n k p) := by
  rw [gaussWienerMeasure_def]; infer_instance

private lemma measurePreserving_fst_gaussWiener (n k p : ℕ) :
    MeasurePreserving Prod.fst (gaussWienerMeasure n k p) (stdGaussPiMeasure n) :=
  ⟨measurable_fst, by rw [gaussWienerMeasure_def]; simp⟩

private lemma measurePreserving_snd_gaussWiener (n k p : ℕ) :
    MeasurePreserving Prod.snd (gaussWienerMeasure n k p) (multiWienerMeasure (Fin k ⊕ Fin p)) :=
  ⟨measurable_snd, by rw [gaussWienerMeasure_def]; simp⟩

/-- Joint filtration on `GaussWienerSpace n k p` combining the full Borel $\sigma$-algebra of the
initial Gaussian vector at $t = 0$ with `multiWienerFiltration (Fin k ⊕ Fin p) t`. -/
def gaussWienerFiltration (n k p : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (GaussWienerSpace n k p)) where
  seq t := @Prod.instMeasurableSpace (Fin n → ℝ) (MultiWienerSpace (Fin k ⊕ Fin p))
    inferInstance (multiWienerFiltration (Fin k ⊕ Fin p) t)
  mono' _ _ hst := sup_le_sup_left
    (MeasurableSpace.comap_mono ((multiWienerFiltration (Fin k ⊕ Fin p)).mono hst)) _
  le' t := sup_le_sup_left
    (MeasurableSpace.comap_mono ((multiWienerFiltration (Fin k ⊕ Fin p)).le t)) _

theorem gaussWienerFiltration_apply (n k p : ℕ) (t : ℝ≥0) :
    gaussWienerFiltration n k p t =
      @Prod.instMeasurableSpace (Fin n → ℝ) (MultiWienerSpace (Fin k ⊕ Fin p))
        inferInstance (multiWienerFiltration (Fin k ⊕ Fin p) t) := rfl

/-- Coordinate Brownian motion channel `c : Fin k ⊕ Fin p` on `GaussWienerSpace n k p`. -/
def gaussWienerCoord {n k p : ℕ} (c : Fin k ⊕ Fin p) (t : ℝ≥0)
    (q : GaussWienerSpace n k p) : ℝ :=
  multiWienerCoord c t q.2

theorem gaussWienerCoord_def {n k p : ℕ} (c : Fin k ⊕ Fin p) (t : ℝ≥0)
    (q : GaussWienerSpace n k p) :
    gaussWienerCoord c t q = multiWienerCoord c t q.2 := rfl

@[simp, grind =]
theorem gaussWienerCoord_apply {n k p : ℕ} (c : Fin k ⊕ Fin p) (t : ℝ≥0)
    (q : GaussWienerSpace n k p) :
    gaussWienerCoord c t q = multiWienerCoord c t q.2 := rfl

theorem gaussWienerCoord_zero {n k p : ℕ} (c : Fin k ⊕ Fin p)
    (q : GaussWienerSpace n k p) :
    gaussWienerCoord c 0 q = 0 :=
  multiWienerCoord_zero c q.2

/-- Sample-path continuity of every `gaussWienerCoord c`. -/
theorem continuous_gaussWienerCoord {n k p : ℕ} (c : Fin k ⊕ Fin p)
    (q : GaussWienerSpace n k p) :
    Continuous (fun t ↦ gaussWienerCoord c t q) :=
  continuous_multiWienerCoord c q.2

/-- Adaptedness of `gaussWienerCoord c` to `gaussWienerFiltration n k p`. -/
theorem adapted_gaussWienerCoord {n k p : ℕ} (c : Fin k ⊕ Fin p) :
    Adapted (gaussWienerFiltration n k p) (gaussWienerCoord c) := fun t ↦ by
  have hm : Measurable[(multiWienerFiltration (Fin k ⊕ Fin p) t).comap Prod.snd]
      (gaussWienerCoord (n := n) c t) :=
    (adapted_multiWienerCoord c t).comp (comap_measurable Prod.snd)
  exact hm.mono le_sup_right le_rfl

private lemma indep_comap_snd_prod {α β : Type*} {m₁ m₂ : MeasurableSpace β}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm₁ : m₁ ≤ mβ) (hm₂ : m₂ ≤ mβ) (hind : Indep m₁ m₂ ν) :
    Indep (m₁.comap Prod.snd) ((mα.comap Prod.fst) ⊔ (m₂.comap Prod.snd)) (μ.prod ν) := by
  let mP₂ : MeasurableSpace (α × β) := (mα.comap Prod.fst) ⊔ (m₂.comap Prod.snd)
  let S₁ : Set (Set (α × β)) := {E | ∃ A, MeasurableSet[m₁] A ∧ E = Set.univ ×ˢ A}
  let S₂ : Set (Set (α × β)) :=
    {F | ∃ S B, MeasurableSet[mα] S ∧ MeasurableSet[m₂] B ∧ F = S ×ˢ B}
  have hpi₁ : IsPiSystem S₁ := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, by ext ⟨x, y⟩; simp⟩
  have hpi₂ : IsPiSystem S₂ := by
    rintro _ ⟨S₁', B₁, hS₁', hB₁, rfl⟩ _ ⟨S₂', B₂, hS₂', hB₂, rfl⟩ _
    exact ⟨S₁' ∩ S₂', B₁ ∩ B₂, hS₁'.inter hS₂', hB₁.inter hB₂, by ext ⟨x, y⟩; simp; tauto⟩
  have hgen₁ : m₁.comap Prod.snd = MeasurableSpace.generateFrom S₁ := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rintro E ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨A, hA, by ext ⟨x, y⟩; simp⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact ⟨A, hA, by ext ⟨x, y⟩; simp⟩
  have hgen₂ : mP₂ = MeasurableSpace.generateFrom S₂ := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro E ⟨S, hS, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨S, Set.univ, hS, MeasurableSet.univ, by ext ⟨x, y⟩; simp⟩
    · rintro E ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, by ext ⟨x, y⟩; simp⟩
    · rintro _ ⟨S, B, hS, hB, rfl⟩
      have heq : S ×ˢ B = (Prod.fst ⁻¹' S) ∩ (Prod.snd ⁻¹' B) := by ext ⟨x, y⟩; simp
      rw [heq]
      have h1 : MeasurableSet[mP₂] (Prod.fst ⁻¹' S) :=
        (le_sup_left : mα.comap Prod.fst ≤ mP₂) _ ⟨S, hS, rfl⟩
      have h2 : MeasurableSet[mP₂] (Prod.snd ⁻¹' B) :=
        (le_sup_right : m₂.comap Prod.snd ≤ mP₂) _ ⟨B, hB, rfl⟩
      exact @MeasurableSet.inter (α × β) mP₂ _ _ h1 h2
  have hle₁ : m₁.comap Prod.snd ≤ @Prod.instMeasurableSpace α β mα mβ :=
    (MeasurableSpace.comap_mono hm₁).trans le_sup_right
  have hle₂ : mP₂ ≤ @Prod.instMeasurableSpace α β mα mβ :=
    sup_le_sup_left (MeasurableSpace.comap_mono hm₂) _
  refine IndepSets.indep hle₁ hle₂ hpi₁ hpi₂ hgen₁ hgen₂ ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨S, B, hS, hB, rfl⟩
  have hinter : (Set.univ ×ˢ A) ∩ (S ×ˢ B) = S ×ˢ (A ∩ B) := by ext ⟨x, y⟩; simp; tauto
  rw [hinter, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (Indep_iff _ _ _).mp hind A B hA hB, measure_univ, one_mul, mul_left_comm (μ S)]

/-- Each channel `gaussWienerCoord c` is a filtered Brownian motion relative to
`gaussWienerFiltration n k p` under `gaussWienerMeasure n k p`. -/
theorem isFilteredPreBrownianReal_gaussWienerCoord {n k p : ℕ} (c : Fin k ⊕ Fin p) :
    IsFilteredPreBrownianReal (gaussWienerFiltration n k p)
      (gaussWienerCoord (n := n) (k := k) (p := p) c) (gaussWienerMeasure n k p) := by
  refine (adapted_gaussWienerCoord c).isFilteredPreBrownianReal
    (.of_forall fun q ↦ gaussWienerCoord_zero c q) (fun s t hst ↦ ?_) (fun s t hst ↦ ?_)
  · have hmp := measurePreserving_snd_gaussWiener n k p
    have hm_sub : Measurable (multiWienerCoord (κ := Fin k ⊕ Fin p) c t -
        multiWienerCoord (κ := Fin k ⊕ Fin p) c s) :=
      ((adapted_multiWienerCoord c t).mono ((multiWienerFiltration _).le t) le_rfl).sub
        ((adapted_multiWienerCoord c s).mono ((multiWienerFiltration _).le s) le_rfl)
    have hlaw := hasLaw_sub_multiWienerCoord (κ := Fin k ⊕ Fin p) c hst
    refine ⟨(hm_sub.comp hmp.measurable).aemeasurable, ?_⟩
    change (gaussWienerMeasure n k p).map
      ((multiWienerCoord c t - multiWienerCoord c s) ∘ Prod.snd) = _
    rw [← Measure.map_map hm_sub hmp.measurable, hmp.map_eq, hlaw.map_eq]
  · have hle_comap : MeasurableSpace.comap
        (gaussWienerCoord (n := n) (k := k) (p := p) c t -
          gaussWienerCoord (n := n) (k := k) (p := p) c s) inferInstance ≤
        (MeasurableSpace.comap (multiWienerCoord (κ := Fin k ⊕ Fin p) c t -
          multiWienerCoord (κ := Fin k ⊕ Fin p) c s) inferInstance).comap Prod.snd := by
      rintro _ ⟨E, hE, rfl⟩
      refine ⟨(multiWienerCoord (κ := Fin k ⊕ Fin p) c t -
        multiWienerCoord (κ := Fin k ⊕ Fin p) c s) ⁻¹' E, ⟨E, hE, rfl⟩, ?_⟩
      ext ⟨z, ω⟩
      simp only [Set.mem_preimage, Pi.sub_apply, gaussWienerCoord_apply]
    have hind_prod : Indep
        ((MeasurableSpace.comap (multiWienerCoord (κ := Fin k ⊕ Fin p) c t -
          multiWienerCoord (κ := Fin k ⊕ Fin p) c s) inferInstance).comap Prod.snd)
        (gaussWienerFiltration n k p s) (gaussWienerMeasure n k p) :=
      indep_comap_snd_prod (μ := stdGaussPiMeasure n)
        (ν := multiWienerMeasure (Fin k ⊕ Fin p))
        (((adapted_multiWienerCoord c t).mono ((multiWienerFiltration _).le t) le_rfl).sub
          ((adapted_multiWienerCoord c s).mono ((multiWienerFiltration _).le s) le_rfl)).comap_le
        ((multiWienerFiltration (Fin k ⊕ Fin p)).le s)
        ((isFilteredPreBrownianReal_multiWienerCoord (κ := Fin k ⊕ Fin p) c).indep_sub hst)
    exact indep_of_indep_of_le_left hind_prod hle_comap

private lemma measurable_prodMk_left_gaussWienerFiltration {n k p : ℕ} (z : Fin n → ℝ)
    (s : ℝ≥0) :
    @Measurable (MultiWienerSpace (Fin k ⊕ Fin p)) (GaussWienerSpace n k p)
      (multiWienerFiltration (Fin k ⊕ Fin p) s) (gaussWienerFiltration n k p s) (Prod.mk z) := by
  rw [gaussWienerFiltration_apply]
  have hz : @Measurable (MultiWienerSpace (Fin k ⊕ Fin p)) (Fin n → ℝ)
      (multiWienerFiltration (Fin k ⊕ Fin p) s) inferInstance (fun _ ↦ z) :=
    @measurable_const _ _ inferInstance (multiWienerFiltration (Fin k ⊕ Fin p) s) z
  have hid : @Measurable (MultiWienerSpace (Fin k ⊕ Fin p)) (MultiWienerSpace (Fin k ⊕ Fin p))
      (multiWienerFiltration (Fin k ⊕ Fin p) s) (multiWienerFiltration (Fin k ⊕ Fin p) s) id :=
    @measurable_id _ (multiWienerFiltration (Fin k ⊕ Fin p) s)
  exact hz.prodMk hid

private lemma measurable_snd_gaussWienerFiltration {n k p : ℕ} (s : ℝ≥0) :
    @Measurable (GaussWienerSpace n k p) (MultiWienerSpace (Fin k ⊕ Fin p))
      (gaussWienerFiltration n k p s) (multiWienerFiltration (Fin k ⊕ Fin p) s) Prod.snd := by
  rw [gaussWienerFiltration_apply]
  exact @measurable_snd (Fin n → ℝ) (MultiWienerSpace (Fin k ⊕ Fin p)) inferInstance
    (multiWienerFiltration (Fin k ⊕ Fin p) s)

/-- Pairwise $L^2$-orthogonality of the Brownian channels `gaussWienerCoord` on
`GaussWienerSpace n k p`. -/
theorem isCrossOrthogonalBrownian_gaussWienerCoord {n k p : ℕ} :
    IsCrossOrthogonalBrownian (gaussWienerFiltration n k p)
      (gaussWienerCoord (n := n) (k := k) (p := p)) (gaussWienerMeasure n k p)
      (fun c ↦ isFilteredPreBrownianReal_gaussWienerCoord c) := by
  rw [isCrossOrthogonalBrownian_iff]
  intro c₁ c₂ hne H₁ H₂ hH₁ hH₂ t
  let P := gaussWienerMeasure n k p
  let ℱ := gaussWienerFiltration n k p
  let μ := stdGaussPiMeasure n
  let ν := multiWienerMeasure (Fin k ⊕ Fin p)
  let hW := fun c : Fin k ⊕ Fin p ↦
    isFilteredPreBrownianReal_gaussWienerCoord (n := n) (k := k) (p := p) c
  let hWm := fun c : Fin k ⊕ Fin p ↦
    isFilteredPreBrownianReal_multiWienerCoord (κ := Fin k ⊕ Fin p) c
  have hc (c : Fin k ⊕ Fin p) : ∀ᵐ q ∂P, Continuous (fun u ↦ gaussWienerCoord c u q) :=
    .of_forall (continuous_gaussWienerCoord c)
  have hcm (c : Fin k ⊕ Fin p) : ∀ᵐ ω ∂ν, Continuous (fun u ↦ multiWienerCoord c u ω) :=
    .of_forall (continuous_multiWienerCoord c)
  obtain ⟨N₁, τ₁, a₁, C₁, -, hτ₁, ha₁, hb₁, herr₁⟩ := hH₁.exists_seq_simpleHolding_tendsto_eLpNorm
  obtain ⟨N₂, τ₂, a₂, C₂, -, hτ₂, ha₂, hb₂, herr₂⟩ := hH₂.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₁_lp (m j : ℕ) (hj : j < N₁ m) : MemLp (a₁ m j) 2 P :=
    MemLp.of_bound ((ha₁ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C₁ m)
      (.of_forall fun q ↦ hb₁ m j hj q)
  have ha₂_lp (m j : ℕ) (hj : j < N₂ m) : MemLp (a₂ m j) 2 P :=
    MemLp.of_bound ((ha₂ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C₂ m)
      (.of_forall fun q ↦ hb₂ m j hj q)
  let G₁ (m : ℕ) := simpleGains (τ₁ m) (N₁ m) (a₁ m) (gaussWienerCoord c₁) t
  let G₂ (m : ℕ) := simpleGains (τ₂ m) (N₂ m) (a₂ m) (gaussWienerCoord c₂) t
  let I₁ := (hW c₁).itoIntegral H₁ t
  let I₂ := (hW c₂).itoIntegral H₂ t
  have hG₁_lp (m : ℕ) : MemLp (G₁ m) 2 P :=
    (hW c₁).memLp_simpleGains (hτ₁ m).monotoneOn (ha₁ m) (ha₁_lp m) t
  have hG₂_lp (m : ℕ) : MemLp (G₂ m) 2 P :=
    (hW c₂).memLp_simpleGains (hτ₂ m).monotoneOn (ha₂ m) (ha₂_lp m) t
  have hI₁_lp : MemLp I₁ 2 P := (hW c₁).memLp_itoIntegral (hc c₁) hH₁ t
  have hI₂_lp : MemLp I₂ 2 P := (hW c₂).memLp_itoIntegral (hc c₂) hH₂ t
  have ht₁ := ((hW c₁).isBrownianItoIntegral_itoIntegral (hc c₁) hH₁).tendsto_simpleGains
    t N₁ τ₁ a₁ (fun m ↦ (hτ₁ m).monotoneOn) ha₁ ha₁_lp (herr₁ t)
  have ht₂ := ((hW c₂).isBrownianItoIntegral_itoIntegral (hc c₂) hH₂).tendsto_simpleGains
    t N₂ τ₂ a₂ (fun m ↦ (hτ₂ m).monotoneOn) ha₂ ha₂_lp (herr₂ t)
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hL2_1 : Tendsto (fun m ↦ (hG₁_lp m).toLp (G₁ m)) atTop (𝓝 (hI₁_lp.toLp I₁)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G₁ hG₁_lp I₁ hI₁_lp).mpr ht₁
  have hL2_2 : Tendsto (fun m ↦ (hG₂_lp m).toLp (G₂ m)) atTop (𝓝 (hI₂_lp.toLp I₂)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G₂ hG₂_lp I₂ hI₂_lp).mpr ht₂
  have hinner_lim : Tendsto (fun m ↦ ⟪(hG₁_lp m).toLp (G₁ m), (hG₂_lp m).toLp (G₂ m)⟫_ℝ)
      atTop (𝓝 ⟪hI₁_lp.toLp I₁, hI₂_lp.toLp I₂⟫_ℝ) :=
    hL2_1.inner hL2_2
  have hinner_zero (m : ℕ) : ⟪(hG₁_lp m).toLp (G₁ m), (hG₂_lp m).toLp (G₂ m)⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hcoe : (fun q ↦ ⟪((hG₁_lp m).toLp (G₁ m)) q, ((hG₂_lp m).toLp (G₂ m)) q⟫_ℝ) =ᵐ[P]
        fun q ↦ G₁ m q * G₂ m q := by
      filter_upwards [(hG₁_lp m).coeFn_toLp, (hG₂_lp m).coeFn_toLp] with q h1 h2
      rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
    rw [integral_congr_ae hcoe]
    change ∫ q, G₁ m q * G₂ m q ∂(μ.prod ν) = 0
    rw [integral_prod (fun q : GaussWienerSpace n k p ↦ G₁ m q * G₂ m q)
      ((hG₁_lp m).integrable_mul (hG₂_lp m))]
    suffices hslice : ∀ z : Fin n → ℝ, ∫ ω, G₁ m (z, ω) * G₂ m (z, ω) ∂ν = 0 by
      rw [integral_congr_ae (.of_forall hslice), integral_zero]
    intro z
    let b₁ (j : ℕ) (ω : MultiWienerSpace (Fin k ⊕ Fin p)) : ℝ := a₁ m j (z, ω)
    let b₂ (j : ℕ) (ω : MultiWienerSpace (Fin k ⊕ Fin p)) : ℝ := a₂ m j (z, ω)
    have hb₁_m (j : ℕ) (hj : j < N₁ m) :
        StronglyMeasurable[multiWienerFiltration (Fin k ⊕ Fin p) (τ₁ m j)] (b₁ j) :=
      (ha₁ m j hj).comp_measurable (measurable_prodMk_left_gaussWienerFiltration z (τ₁ m j))
    have hb₂_m (j : ℕ) (hj : j < N₂ m) :
        StronglyMeasurable[multiWienerFiltration (Fin k ⊕ Fin p) (τ₂ m j)] (b₂ j) :=
      (ha₂ m j hj).comp_measurable (measurable_prodMk_left_gaussWienerFiltration z (τ₂ m j))
    have hb₁_lp (j : ℕ) (hj : j < N₁ m) : MemLp (b₁ j) 2 ν :=
      MemLp.of_bound ((hb₁_m j hj).mono ((multiWienerFiltration _).le _)).aestronglyMeasurable
        (C₁ m) (.of_forall fun ω ↦ hb₁ m j hj (z, ω))
    have hb₂_lp (j : ℕ) (hj : j < N₂ m) : MemLp (b₂ j) 2 ν :=
      MemLp.of_bound ((hb₂_m j hj).mono ((multiWienerFiltration _).le _)).aestronglyMeasurable
        (C₂ m) (.of_forall fun ω ↦ hb₂ m j hj (z, ω))
    have hind₁ := ((hWm c₁).itoIntegral_simpleHolding_indist (hcm c₁) (hτ₁ m).monotoneOn
      hb₁_m hb₁_lp).ae_eq_eval t
    have hind₂ := ((hWm c₂).itoIntegral_simpleHolding_indist (hcm c₂) (hτ₂ m).monotoneOn
      hb₂_m hb₂_lp).ae_eq_eval t
    have hG₁_eq (ω : MultiWienerSpace (Fin k ⊕ Fin p)) :
        G₁ m (z, ω) = simpleGains (τ₁ m) (N₁ m) b₁ (multiWienerCoord c₁) t ω := by
      simp only [G₁, simpleGains_def, gaussWienerCoord_apply, b₁]
    have hG₂_eq (ω : MultiWienerSpace (Fin k ⊕ Fin p)) :
        G₂ m (z, ω) = simpleGains (τ₂ m) (N₂ m) b₂ (multiWienerCoord c₂) t ω := by
      simp only [G₂, simpleGains_def, gaussWienerCoord_apply, b₂]
    have hae_prod : (fun ω ↦ G₁ m (z, ω) * G₂ m (z, ω)) =ᵐ[ν]
        fun ω ↦ (hWm c₁).itoIntegral (simpleHolding (τ₁ m) (N₁ m) b₁) t ω *
          (hWm c₂).itoIntegral (simpleHolding (τ₂ m) (N₂ m) b₂) t ω := by
      filter_upwards [hind₁, hind₂] with ω h1 h2
      rw [hG₁_eq ω, hG₂_eq ω, ← h1, ← h2]
    rw [integral_congr_ae hae_prod]
    exact isCrossOrthogonalBrownian_iff.mp isCrossOrthogonalBrownian_multiWienerCoord c₁ c₂ hne
      (simpleHolding (τ₁ m) (N₁ m) b₁) (simpleHolding (τ₂ m) (N₂ m) b₂)
      (brownianIntegrable_simpleHolding hb₁_m hb₁_lp)
      (brownianIntegrable_simpleHolding hb₂_m hb₂_lp) t
  have hlim_zero : ⟪hI₁_lp.toLp I₁, hI₂_lp.toLp I₂⟫_ℝ = 0 :=
    tendsto_nhds_unique hinner_lim (by simpa only [hinner_zero] using tendsto_const_nhds)
  rw [L2.inner_def] at hlim_zero
  have hcoeI : (fun q ↦ ⟪(hI₁_lp.toLp I₁) q, (hI₂_lp.toLp I₂) q⟫_ℝ) =ᵐ[P]
      fun q ↦ I₁ q * I₂ q := by
    filter_upwards [hI₁_lp.coeFn_toLp, hI₂_lp.coeFn_toLp] with q h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  rwa [← integral_congr_ae hcoeI]

/-- Pullback of a scalar `IsMultiItoProcess` from `MultiWienerSpace (Fin k ⊕ Fin p)` to
`GaussWienerSpace n k p` along `Prod.snd`. -/
theorem isMultiItoProcess_comp_snd {n k p : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin k ⊕ Fin p) → ℝ}
    {X₀ : MultiWienerSpace (Fin k ⊕ Fin p) → ℝ}
    {a : ℝ≥0 → MultiWienerSpace (Fin k ⊕ Fin p) → ℝ}
    {b : (Fin k ⊕ Fin p) → ℝ≥0 → MultiWienerSpace (Fin k ⊕ Fin p) → ℝ}
    (hX : IsMultiItoProcess (multiWienerFiltration (Fin k ⊕ Fin p))
      (multiWienerCoord (κ := Fin k ⊕ Fin p)) (multiWienerMeasure (Fin k ⊕ Fin p))
      (fun c ↦ isFilteredPreBrownianReal_multiWienerCoord c) X X₀ a b) :
    IsMultiItoProcess (gaussWienerFiltration n k p)
      (gaussWienerCoord (n := n) (k := k) (p := p)) (gaussWienerMeasure n k p)
      (fun c ↦ isFilteredPreBrownianReal_gaussWienerCoord c)
      (fun t q ↦ X t q.2) (fun q ↦ X₀ q.2) (fun s q ↦ a s q.2) (fun c s q ↦ b c s q.2) := by
  let P := gaussWienerMeasure n k p
  let ℱ := gaussWienerFiltration n k p
  let ν := multiWienerMeasure (Fin k ⊕ Fin p)
  let ℱm := multiWienerFiltration (Fin k ⊕ Fin p)
  let hW := fun c : Fin k ⊕ Fin p ↦
    isFilteredPreBrownianReal_gaussWienerCoord (n := n) (k := k) (p := p) c
  let hWm := fun c : Fin k ⊕ Fin p ↦
    isFilteredPreBrownianReal_multiWienerCoord (κ := Fin k ⊕ Fin p) c
  have hmp : MeasurePreserving Prod.snd P ν := measurePreserving_snd_gaussWiener n k p
  have hpred_lift {H : ℝ≥0 → MultiWienerSpace (Fin k ⊕ Fin p) → ℝ}
      (hHp : IsStronglyPredictable ℱm H) :
      IsStronglyPredictable ℱ (fun s q ↦ H s q.2) := by
    let φ : ℝ≥0 × GaussWienerSpace n k p → ℝ≥0 × MultiWienerSpace (Fin k ⊕ Fin p) :=
      fun r ↦ (r.1, r.2.2)
    have hφ : @Measurable _ _ ℱ.predictable ℱm.predictable φ := by
      refine @measurable_generateFrom _ _ ℱ.predictable _ _ ?_
      rintro _ (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩)
      · have hpre : φ ⁻¹' ({⊥} ×ˢ A) = {⊥} ×ˢ (Prod.snd ⁻¹' A) := by ext ⟨u, z, ω⟩; simp [φ]
        rw [hpre]
        exact measurableSet_predictable_singleton_bot_prod
          ((measurable_snd_gaussWienerFiltration 0) hA)
      · have hpre : φ ⁻¹' (Set.Ioi s ×ˢ A) = Set.Ioi s ×ˢ (Prod.snd ⁻¹' A) := by
          ext ⟨u, z, ω⟩; simp [φ]
        rw [hpre]
        exact measurableSet_predictable_Ioi_prod ((measurable_snd_gaussWienerFiltration s) hA)
    exact hHp.comp_measurable hφ
  have hbi_lift {H : ℝ≥0 → MultiWienerSpace (Fin k ⊕ Fin p) → ℝ}
      (hH : BrownianIntegrable ℱm ν H) :
      BrownianIntegrable ℱ P (fun s q ↦ H s q.2) := by
    refine ⟨hpred_lift hH.isStronglyPredictable, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hmpT : MeasurePreserving (fun r : ℝ≥0 × GaussWienerSpace n k p ↦ (r.1, r.2.2))
        ((timeMeasure T).prod P) ((timeMeasure T).prod ν) :=
      (MeasurePreserving.id (timeMeasure T)).prod hmp
    exact (hH.memLp_timeMeasure T).comp_measurePreserving hmpT
  have hito_lift (c : Fin k ⊕ Fin p) (t : ℝ≥0) :
      (hW c).itoIntegral (fun s q ↦ b c s q.2) t =ᵐ[P]
        fun q ↦ (hWm c).itoIntegral (b c) t q.2 := by
    have hbc := hX.brownianIntegrable_diff c
    have hc_g : ∀ᵐ q ∂P, Continuous (fun u ↦ gaussWienerCoord c u q) :=
      .of_forall (continuous_gaussWienerCoord c)
    have hc_m : ∀ᵐ ω ∂ν, Continuous (fun u ↦ multiWienerCoord c u ω) :=
      .of_forall (continuous_multiWienerCoord c)
    obtain ⟨N, τ, a_s, C, -, hτ, ha_s, hb_s, herr⟩ := hbc.exists_seq_simpleHolding_tendsto_eLpNorm
    have ha_m_lp (m j : ℕ) (hj : j < N m) : MemLp (a_s m j) 2 ν :=
      MemLp.of_bound ((ha_s m j hj).mono (ℱm.le _)).aestronglyMeasurable (C m)
        (.of_forall fun ω ↦ hb_s m j hj ω)
    let a_g (m j : ℕ) (q : GaussWienerSpace n k p) : ℝ := a_s m j q.2
    have ha_g_m (m j : ℕ) (hj : j < N m) : StronglyMeasurable[ℱ (τ m j)] (a_g m j) :=
      (ha_s m j hj).comp_measurable (measurable_snd_gaussWienerFiltration (τ m j))
    have ha_g_lp (m j : ℕ) (hj : j < N m) : MemLp (a_g m j) 2 P :=
      (ha_m_lp m j hj).comp_measurePreserving hmp
    have hmpT : MeasurePreserving (fun r : ℝ≥0 × GaussWienerSpace n k p ↦ (r.1, r.2.2))
        ((timeMeasure t).prod P) ((timeMeasure t).prod ν) :=
      (MeasurePreserving.id (timeMeasure t)).prod hmp
    have herr_g : Tendsto (fun m ↦ eLpNorm
        (fun r ↦ simpleHolding (τ m) (N m) (a_g m) r.1 r.2 - b c r.1 r.2.2) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0) := by
      refine (herr t).congr fun m ↦ ?_
      have hfn : (fun r : ℝ≥0 × GaussWienerSpace n k p ↦
          simpleHolding (τ m) (N m) (a_g m) r.1 r.2 - b c r.1 r.2.2) =
          (Function.uncurry (simpleHolding (τ m) (N m) (a_s m)) - Function.uncurry (b c)) ∘
            (fun r ↦ (r.1, r.2.2)) := by
        ext ⟨u, z, ω⟩; simp [simpleHolding_def, a_g]
      have hlhs : (fun p_1 : ℝ≥0 × MultiWienerSpace (Fin k ⊕ Fin p) ↦
          simpleHolding (τ m) (N m) (a_s m) p_1.1 p_1.2 - b c p_1.1 p_1.2) =
          Function.uncurry (simpleHolding (τ m) (N m) (a_s m)) - Function.uncurry (b c) := rfl
      rw [hfn, hlhs]
      have hsub_lp := ((brownianIntegrable_simpleHolding (ha_s m) (ha_m_lp m)).memLp_timeMeasure
        t).sub (hbc.memLp_timeMeasure t)
      exact (eLpNorm_comp_measurePreserving hsub_lp.aestronglyMeasurable hmpT).symm
    have ht_lhs :=
      ((hW c).isBrownianItoIntegral_itoIntegral hc_g (hbi_lift hbc)).tendsto_simpleGains
        t N τ a_g (fun m ↦ (hτ m).monotoneOn) ha_g_m ha_g_lp herr_g
    have ht_rhs_m := ((hWm c).isBrownianItoIntegral_itoIntegral hc_m hbc).tendsto_simpleGains
      t N τ a_s (fun m ↦ (hτ m).monotoneOn) ha_s ha_m_lp (herr t)
    have ht_rhs : Tendsto (fun m ↦ eLpNorm
        (simpleGains (τ m) (N m) (a_g m) (gaussWienerCoord c) t -
          fun q ↦ (hWm c).itoIntegral (b c) t q.2) 2 P) atTop (𝓝 0) := by
      refine ht_rhs_m.congr fun m ↦ ?_
      have hfn : (simpleGains (τ m) (N m) (a_g m) (gaussWienerCoord c) t -
          fun q : GaussWienerSpace n k p ↦ (hWm c).itoIntegral (b c) t q.2) =
          (simpleGains (τ m) (N m) (a_s m) (multiWienerCoord c) t -
            (hWm c).itoIntegral (b c) t) ∘ Prod.snd := by
        ext ⟨z, ω⟩; simp [simpleGains_def, gaussWienerCoord_apply, a_g]
      rw [hfn, eLpNorm_comp_measurePreserving (p := 2)
        (((hWm c).memLp_simpleGains (hτ m).monotoneOn (ha_s m) (ha_m_lp m) t).sub
          ((hWm c).memLp_itoIntegral hc_m hbc t)).aestronglyMeasurable hmp]
    exact ae_eq_of_tendsto_eLpNorm_two
      (fun m ↦ (hW c).memLp_simpleGains (hτ m).monotoneOn (ha_g_m m) (ha_g_lp m) t)
      ((hW c).memLp_itoIntegral hc_g (hbi_lift hbc) t)
      (((hWm c).memLp_itoIntegral hc_m hbc t).comp_measurePreserving hmp)
      ht_lhs ht_rhs
  rw [isMultiItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init.comp_measurable (measurable_snd_gaussWienerFiltration 0),
    hX.memLp_init.comp_measurePreserving hmp,
    hpred_lift hX.isStronglyPredictable_X,
    hmp.quasiMeasurePreserving.ae hX.ae_continuous_X,
    fun t ↦ (hX.memLp_X t).comp_measurePreserving hmp,
    hbi_lift hX.brownianIntegrable_drift,
    fun c ↦ hbi_lift (hX.brownianIntegrable_diff c),
    fun t ↦ ?_⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae (hX.ae_eq t),
    ae_all_iff.mpr (fun c ↦ hito_lift c t)] with q hq hito
  rw [hq]
  have hsum : ∑ c : Fin k ⊕ Fin p, (hWm c).itoIntegral (b c) t q.2 =
      ∑ c : Fin k ⊕ Fin p, (hW c).itoIntegral (fun s q' ↦ b c s q'.2) t q :=
    Finset.sum_congr rfl fun c _ ↦ (hito c).symm
  rw [hsum]

/-- Centered Gaussian initial random vector $P_0^{1/2} z \in \mathbb{R}^n$ on
`GaussWienerSpace n k p`, defined via the symmetric matrix square root `CFC.sqrt P₀`. -/
def gaussInitVec {n k p : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (q : GaussWienerSpace n k p) : Fin n → ℝ :=
  CFC.sqrt P₀ *ᵥ q.1

theorem gaussInitVec_def {n k p : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (q : GaussWienerSpace n k p) :
    gaussInitVec P₀ q = CFC.sqrt P₀ *ᵥ q.1 := rfl

@[simp, grind =]
theorem gaussInitVec_apply {n k p : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (q : GaussWienerSpace n k p) (i : Fin n) :
    gaussInitVec P₀ q i = (CFC.sqrt P₀ *ᵥ q.1) i := rfl

@[simp]
theorem gaussInitVec_one {n k p : ℕ} (q : GaussWienerSpace n k p) :
    gaussInitVec (1 : Matrix (Fin n) (Fin n) ℝ) q = q.1 := by
  simp [gaussInitVec_def]

@[simp]
theorem gaussInitVec_zero {n k p : ℕ} (q : GaussWienerSpace n k p) :
    gaussInitVec (0 : Matrix (Fin n) (Fin n) ℝ) q = 0 := by
  simp [gaussInitVec_def]

private lemma continuous_mulVec_const {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun z : Fin n → ℝ ↦ M *ᵥ z) :=
  continuous_pi fun i ↦ by
    simp only [mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_const (y := M i j)).mul (continuous_apply j)

/-- Initial filtration measurability of `gaussInitVec P₀` at $t = 0$. -/
theorem stronglyMeasurable_gaussInitVec {n k p : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    StronglyMeasurable[gaussWienerFiltration n k p 0]
      (gaussInitVec (n := n) (k := k) (p := p) P₀) := by
  have hm_fst : @Measurable (GaussWienerSpace n k p) (Fin n → ℝ)
      (gaussWienerFiltration n k p 0) inferInstance Prod.fst := by
    rw [gaussWienerFiltration_apply]
    exact @measurable_fst (Fin n → ℝ) (MultiWienerSpace (Fin k ⊕ Fin p)) inferInstance
      (multiWienerFiltration (Fin k ⊕ Fin p) 0)
  exact (continuous_mulVec_const (CFC.sqrt P₀)).stronglyMeasurable.comp_measurable hm_fst

/-- Initial filtration measurability of `WithLp.toLp 2 ∘ gaussInitVec P₀` at $t = 0$. -/
theorem stronglyMeasurable_toLp_gaussInitVec {n k p : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    StronglyMeasurable[gaussWienerFiltration n k p 0]
      (fun q : GaussWienerSpace n k p ↦ WithLp.toLp 2 (gaussInitVec P₀ q)) :=
  (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp_stronglyMeasurable
    (stronglyMeasurable_gaussInitVec P₀)

private lemma hasLaw_fst_coord {n k p : ℕ} (i : Fin n) :
    HasLaw (fun q : GaussWienerSpace n k p ↦ q.1 i) (gaussianReal 0 1)
      (gaussWienerMeasure n k p) := by
  have hmp₁ := measurePreserving_fst_gaussWiener n k p
  have hmp₂ : MeasurePreserving (Function.eval i) (stdGaussPiMeasure n) (gaussianReal 0 1) := by
    rw [stdGaussPiMeasure_def]; exact measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
  have hmp := hmp₂.comp hmp₁
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

private lemma memLp_fst_coord {n k p : ℕ} (i : Fin n) :
    MemLp (fun q : GaussWienerSpace n k p ↦ q.1 i) 2 (gaussWienerMeasure n k p) :=
  (hasLaw_fst_coord i).memLp (memLp_id_gaussianReal 2)

private lemma vecMean_fst_gaussWiener {n k p : ℕ} :
    vecMean (gaussWienerMeasure n k p) (Prod.fst : GaussWienerSpace n k p → Fin n → ℝ) = 0 := by
  ext i
  rw [vecMean_apply, Pi.zero_apply]
  have h := (hasLaw_fst_coord (n := n) (k := k) (p := p) i).integral_comp
    (f := id) measurable_id.aestronglyMeasurable
  simpa only [id_eq, Function.comp_def, integral_id_gaussianReal] using h

private lemma vecCov_fst_gaussWiener {n k p : ℕ} :
    vecCov (gaussWienerMeasure n k p) (Prod.fst : GaussWienerSpace n k p → Fin n → ℝ) = 1 := by
  have hmp₁ := measurePreserving_fst_gaussWiener n k p
  ext i j
  rw [vecCov_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, covariance_self (memLp_fst_coord i).aemeasurable]
    have hlaw := hasLaw_fst_coord (n := n) (k := k) (p := p) i
    rw [← variance_id_map hlaw.aemeasurable, hlaw.map_eq, variance_id_gaussianReal]
    simp
  · rw [Matrix.one_apply_ne hij]
    have hind_pi : iIndepFun (fun (r : Fin n) (z : Fin n → ℝ) ↦ z r) (stdGaussPiMeasure n) := by
      rw [stdGaussPiMeasure_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hind_ij : IndepFun (fun z : Fin n → ℝ ↦ z i) (fun z : Fin n → ℝ ↦ z j)
        (stdGaussPiMeasure n) := hind_pi.indepFun hij
    have hcov_pi : cov[fun z : Fin n → ℝ ↦ z i, fun z : Fin n → ℝ ↦ z j;
        stdGaussPiMeasure n] = 0 :=
      hind_ij.covariance_eq_zero
        ((memLp_id_gaussianReal 2).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i))
        ((memLp_id_gaussianReal 2).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j))
    have hcov_map : cov[fun q : GaussWienerSpace n k p ↦ q.1 i,
        fun q : GaussWienerSpace n k p ↦ q.1 j; gaussWienerMeasure n k p] =
        cov[fun z : Fin n → ℝ ↦ z i, fun z : Fin n → ℝ ↦ z j; stdGaussPiMeasure n] := by
      rw [← hmp₁.map_eq, covariance_map
        (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable hmp₁.measurable.aemeasurable]
      rfl
    rw [hcov_map, hcov_pi]

/-- Coordinatewise $L^2$ integrability of `gaussInitVec P₀`. -/
theorem memLp_gaussInitVec {n k p : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    MemLp (fun q : GaussWienerSpace n k p ↦ gaussInitVec P₀ q i) 2 (gaussWienerMeasure n k p) :=
  memLp_mulVec (CFC.sqrt P₀) (fun j ↦ memLp_fst_coord j) i

/-- Euclidean $L^2$ integrability of `gaussInitVec P₀`. -/
theorem memLp_toLp_gaussInitVec {n k p : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    MemLp (fun q : GaussWienerSpace n k p ↦ WithLp.toLp 2 (gaussInitVec P₀ q)) 2
      (gaussWienerMeasure n k p) :=
  memLp_two_euclidean_iff.mpr (memLp_gaussInitVec P₀)

/-- Zero mean of `gaussInitVec P₀`. -/
@[simp]
theorem vecMean_gaussInitVec {n k p : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    vecMean (gaussWienerMeasure n k p) (gaussInitVec (n := n) (k := k) (p := p) P₀) = 0 := by
  change vecMean (gaussWienerMeasure n k p) (fun q ↦ CFC.sqrt P₀ *ᵥ q.1) = 0
  rw [vecMean_mulVec (CFC.sqrt P₀) (fun j ↦ (memLp_fst_coord j).integrable one_le_two),
    vecMean_fst_gaussWiener, mulVec_zero]

/-- Exact covariance `vecCov ... (gaussInitVec P₀) = P₀` for any positive semidefinite `P₀`. -/
theorem vecCov_gaussInitVec {n k p : ℕ} {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef) :
    vecCov (gaussWienerMeasure n k p) (gaussInitVec (n := n) (k := k) (p := p) P₀) = P₀ := by
  have hsymm : (CFC.sqrt P₀).IsSymm :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P₀)).isHermitian.isSymm
  change vecCov (gaussWienerMeasure n k p) (fun q ↦ CFC.sqrt P₀ *ᵥ q.1) = P₀
  rw [vecCov_mulVec (CFC.sqrt P₀) (fun j ↦ memLp_fst_coord j),
    vecCov_fst_gaussWiener, Matrix.mul_one, hsymm.eq, CFC.sqrt_mul_sqrt_self P₀ hP₀.nonneg]

/-- Exact raw second moment `vecCrossMoment` of `gaussInitVec P₀` equals `P₀`. -/
theorem vecCrossMoment_gaussInitVec {n k p : ℕ} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hP₀ : P₀.PosSemidef) :
    vecCrossMoment (gaussWienerMeasure n k p)
      (fun q ↦ WithLp.toLp 2 (gaussInitVec P₀ q))
      (fun q ↦ WithLp.toLp 2 (gaussInitVec P₀ q)) = P₀ := by
  rw [vecCrossMoment_eq_vecSecondMoment,
    vecSecondMoment_eq_secondMomentMatrix (memLp_gaussInitVec P₀),
    vecMean_gaussInitVec, vecCov_gaussInitVec hP₀]
  ext i j; simp [secondMomentMatrix_apply]

/-- Pushforward law of `gaussInitVec P₀` in `EuclideanSpace ℝ (Fin n)` is
`multivariateGaussian 0 P₀`. -/
theorem hasLaw_gaussInitVec {n k p : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    HasLaw (fun q : GaussWienerSpace n k p ↦ WithLp.toLp 2 (gaussInitVec P₀ q))
      (multivariateGaussian 0 P₀) (gaussWienerMeasure n k p) := by
  have hmp₁ := measurePreserving_fst_gaussWiener n k p
  let φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun z ↦ WithLp.toLp 2 (CFC.sqrt P₀ *ᵥ z)
  have hφ_meas : Measurable φ :=
    ((PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp
      (continuous_mulVec_const (CFC.sqrt P₀))).measurable
  refine ⟨(hφ_meas.comp hmp₁.measurable).aemeasurable, ?_⟩
  change (gaussWienerMeasure n k p).map (φ ∘ Prod.fst) = multivariateGaussian 0 P₀
  rw [← Measure.map_map hφ_meas hmp₁.measurable, hmp₁.map_eq]
  have hφ_eq : φ = (fun x ↦ (0 : EuclideanSpace ℝ (Fin n)) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P₀) x) ∘ WithLp.toLp 2 := by
    ext z i
    rw [Function.comp_apply, zero_add]
    have hlin : ((CFC.sqrt P₀).toEuclideanLin (WithLp.toLp 2 z)).ofLp = CFC.sqrt P₀ *ᵥ z := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) (CFC.sqrt P₀) (WithLp.toLp 2 z)
    exact (congrFun hlin i).symm
  rw [hφ_eq, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussPiMeasure_def,
    map_pi_eq_stdGaussian, multivariateGaussian]

/-- Independence of `gaussInitVec P₀` from the Wiener sample path coordinate `Prod.snd`. -/
theorem indepFun_gaussInitVec_snd {n k p : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    IndepFun (gaussInitVec (n := n) (k := k) (p := p) P₀) Prod.snd
      (gaussWienerMeasure n k p) := by
  let m₂ := (inferInstance : MeasurableSpace (MultiWienerSpace (Fin k ⊕ Fin p)))
  have hfst_snd : IndepFun (Prod.fst : GaussWienerSpace n k p → Fin n → ℝ) Prod.snd
      (gaussWienerMeasure n k p) := by
    rw [gaussWienerMeasure_def, IndepFun_iff_Indep]
    have h := indep_comap_snd_prod (μ := stdGaussPiMeasure n)
      (ν := multiWienerMeasure (Fin k ⊕ Fin p)) (m₁ := m₂) (m₂ := ⊥)
      le_rfl bot_le (indep_bot_right m₂)
    exact indep_of_indep_of_le_left h.symm le_sup_left
  exact hfst_snd.comp (continuous_mulVec_const (CFC.sqrt P₀)).measurable measurable_id

end GaussWienerSpace

/-! ### 2. Repaired Linearized Kalman–Bucy System, Projection Orthogonality, and Cost Identity -/

section RepairedKalmanBucy

private lemma setIntegral_Ioc_coe_nnvolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

private def matrixEntryCLM {α β : Type*} (i : α) (j : β) :
    Matrix α β ℝ →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    cont := (continuous_apply j).comp (continuous_apply i) }

private lemma matrix_intervalIntegral_apply {α β : Type*} [Fintype α] [Fintype β]
    {F : ℝ → Matrix α β ℝ} {a b : ℝ} (hF : IntervalIntegrable F volume a b) (i : α) (j : β) :
    (∫ s in a..b, F s) i j = ∫ s in a..b, F s i j :=
  ((matrixEntryCLM i j).intervalIntegral_comp_comm hF).symm

private lemma norm_matrix_mul_le_kb {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    ‖A * B‖ ≤ (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i k
  rw [Matrix.mul_apply, Real.norm_eq_abs]
  calc |∑ j : n, A i j * B j k|
      ≤ ∑ j : n, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma continuous_matrix_mul_kb {m n p : Type*} [Fintype n] :
    Continuous (fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 * q.2) :=
  continuous_matrix fun i k ↦ by
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact Continuous.mul
      (f := fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 i j)
      (g := fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.2 j k)
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
      ((continuous_apply k).comp ((continuous_apply j).comp continuous_snd))

private lemma continuous_matrix_transpose_kb {m n : Type*} :
    Continuous (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ) :=
  continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j)

private lemma continuousOn_matrix_inv_kb {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {s : Set ℝ} (hM : ContinuousOn M s)
    (hdet : ∀ t ∈ s, IsUnit (M t).det) :
    ContinuousOn (fun t ↦ (M t)⁻¹) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hM ⊢
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  exact hM.continuousAt.matrix_inv (isUnit_iff_ne_zero.mp (hdet x.1 x.2))

private lemma integrableOn_mul_continuousOn_kb {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ((Integrable.norm hk).mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_matrix_mul_continuousOn_kb {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {A : ℝ → Matrix m n ℝ} {P : ℝ → Matrix n p ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T)) (hP : ContinuousOn P (Icc 0 T)) :
    IntegrableOn (fun s ↦ A s * P s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  refine ((Integrable.norm hA).const_mul ((Fintype.card n : ℝ) * max M 0)).mono'
    (continuous_matrix_mul_kb.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk (hP.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
    (by positivity : 0 ≤ (Fintype.card n : ℝ) * ‖A s‖)
  exact (norm_matrix_mul_le_kb _ _).trans (by linarith)

private lemma integrableOn_continuousOn_mul_matrix_kb {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {P : ℝ → Matrix m n ℝ} {A : ℝ → Matrix n p ℝ} {T : ℝ}
    (hP : ContinuousOn P (Icc 0 T)) (hA : IntegrableOn A (Icc 0 T)) :
    IntegrableOn (fun s ↦ P s * A s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  refine ((Integrable.norm hA).const_mul ((Fintype.card n : ℝ) * max M 0)).mono'
    (continuous_matrix_mul_kb.comp_aestronglyMeasurable
      ((hP.aestronglyMeasurable measurableSet_Icc).prodMk hA.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
      (Nat.cast_nonneg (Fintype.card n))) (norm_nonneg (A s))
  exact (norm_matrix_mul_le_kb _ _).trans (by linarith)

private lemma integrableOn_transpose_kb {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {s : Set ℝ} (hA : IntegrableOn A s) :
    IntegrableOn (fun t ↦ (A t)ᵀ) s :=
  (Integrable.norm hA).mono'
    (continuous_matrix_transpose_kb.comp_aestronglyMeasurable hA.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by rw [Matrix.norm_transpose])

private lemma integrableOn_of_memGainL2 {n m : ℕ} {T : ℝ}
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L) :
    IntegrableOn L (Icc 0 T) := by
  have hentry (i : Fin m) (j : Fin n) : IntegrableOn (fun t ↦ L t i j) (Icc 0 T) := by
    simpa only [IntegrableOn, ← horizonMeasure_def] using (hL i j).integrable one_le_two
  have hsum : L = fun t ↦ ∑ i : Fin m, ∑ j : Fin n, Matrix.single i j (L t i j) := by
    ext t r c
    simp only [Matrix.sum_apply, Matrix.single]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [hne]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro r' _ hne
      rw [Finset.sum_eq_zero]
      intro c' _; simp [hne]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hsum]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  let e : ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    (Matrix.singleLinearMap ℝ i j).toContinuousLinearMap
  exact e.integrable_comp (hentry i j)

private lemma sylvester_zero_of_integral {ι : Type*} [Fintype ι] {T : ℝ}
    {A₁ A₂ M : ℝ → Matrix ι ι ℝ}
    (hA₁ : IntegrableOn A₁ (Icc 0 T)) (hA₂ : IntegrableOn A₂ (Icc 0 T))
    (hM_cont : ContinuousOn M (Icc 0 T))
    (hM_eq : ∀ t ∈ Icc 0 T, M t = ∫ s in (0 : ℝ)..t, (A₁ s * M s + M s * (A₂ s)ᵀ)) :
    ∀ t ∈ Icc 0 T, M t = 0 := by
  let k : ℝ → ℝ := fun s ↦ (Fintype.card ι : ℝ) * (‖A₁ s‖ + ‖A₂ s‖)
  have hk_int : IntegrableOn k (Icc 0 T) :=
    ((Integrable.norm hA₁).add (Integrable.norm hA₂)).const_mul _
  let u : ℝ → ℝ := fun t ↦ ‖M t‖
  have hu_cont : ContinuousOn u (Icc 0 T) := continuous_norm.comp_continuousOn hM_cont
  have hu_ineq : ∀ t ∈ Icc 0 T, u t ≤ 0 + ∫ s in (0 : ℝ)..t, k s * u s := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hRHS_int : IntegrableOn (fun s ↦ A₁ s * M s + M s * (A₂ s)ᵀ) (Icc 0 t) :=
      (integrableOn_matrix_mul_continuousOn_kb (hA₁.mono_set hsub) (hM_cont.mono hsub)).add
        (integrableOn_continuousOn_mul_matrix_kb (hM_cont.mono hsub)
          (integrableOn_transpose_kb (hA₂.mono_set hsub)))
    rw [zero_add]
    calc ‖M t‖ = ‖∫ s in (0 : ℝ)..t, (A₁ s * M s + M s * (A₂ s)ᵀ)‖ := by rw [← hM_eq t ht]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖A₁ s * M s + M s * (A₂ s)ᵀ‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, k s * u s := by
          refine intervalIntegral.integral_mono_on ht.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (Integrable.norm hRHS_int))
            ?_ (fun s _ ↦ ?_)
          · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (integrableOn_mul_continuousOn_kb (hk_int.mono_set hsub) (hu_cont.mono hsub))
          · calc ‖A₁ s * M s + M s * (A₂ s)ᵀ‖
                ≤ ‖A₁ s * M s‖ + ‖M s * (A₂ s)ᵀ‖ := norm_add_le _ _
              _ ≤ (Fintype.card ι : ℝ) * ‖A₁ s‖ * ‖M s‖ +
                  (Fintype.card ι : ℝ) * ‖M s‖ * ‖(A₂ s)ᵀ‖ :=
                  add_le_add (norm_matrix_mul_le_kb _ _) (norm_matrix_mul_le_kb _ _)
              _ = k s * u s := by rw [Matrix.norm_transpose]; dsimp only [k, u]; ring
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hk_int
    (.of_forall fun s ↦ by dsimp only [k]; positivity) hu_ineq
  intro t ht
  have hle0 : ‖M t‖ ≤ 0 := by simpa only [zero_mul] using hgron t ht
  exact norm_le_zero_iff.mp hle0

private lemma vecCrossMoment_add_left {Ω n' m' : Type*} [Fintype n'] [Fintype m']
    [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → EuclideanSpace ℝ n'} {Z : Ω → EuclideanSpace ℝ m'}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hZ : MemLp Z 2 P) :
    vecCrossMoment P (X₁ + X₂) Z = vecCrossMoment P X₁ Z + vecCrossMoment P X₂ Z := by
  have h1 := memLp_two_euclidean_iff.mp hX₁
  have h2 := memLp_two_euclidean_iff.mp hX₂
  have hz := memLp_two_euclidean_iff.mp hZ
  ext i k
  simp only [vecCrossMoment_apply, Pi.add_apply, PiLp.add_apply, add_mul, Matrix.add_apply]
  exact integral_add ((h1 i).integrable_mul (hz k)) ((h2 i).integrable_mul (hz k))

private lemma vecCrossMoment_add_right {Ω n' m' : Type*} [Fintype n'] [Fintype m']
    [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n'} {Z₁ Z₂ : Ω → EuclideanSpace ℝ m'}
    (hX : MemLp X 2 P) (hZ₁ : MemLp Z₁ 2 P) (hZ₂ : MemLp Z₂ 2 P) :
    vecCrossMoment P X (Z₁ + Z₂) = vecCrossMoment P X Z₁ + vecCrossMoment P X Z₂ := by
  rw [← vecCrossMoment_transpose, vecCrossMoment_add_left hZ₁ hZ₂ hX, transpose_add,
    vecCrossMoment_transpose, vecCrossMoment_transpose]

private lemma vecCrossMoment_neg_left {Ω n' m' : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ n') (Z : Ω → EuclideanSpace ℝ m') :
    vecCrossMoment P (-X) Z = -vecCrossMoment P X Z := by
  ext i k
  simp only [vecCrossMoment_apply, Pi.neg_apply, PiLp.neg_apply, neg_mul, integral_neg,
    Matrix.neg_apply]

private lemma vecCrossMoment_neg_right {Ω n' m' : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ n') (Z : Ω → EuclideanSpace ℝ m') :
    vecCrossMoment P X (-Z) = -vecCrossMoment P X Z := by
  ext i k
  simp only [vecCrossMoment_apply, Pi.neg_apply, PiLp.neg_apply, mul_neg, integral_neg,
    Matrix.neg_apply]

private lemma vecCrossMoment_sub_left {Ω n' m' : Type*} [Fintype n'] [Fintype m']
    [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → EuclideanSpace ℝ n'} {Z : Ω → EuclideanSpace ℝ m'}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hZ : MemLp Z 2 P) :
    vecCrossMoment P (X₁ - X₂) Z = vecCrossMoment P X₁ Z - vecCrossMoment P X₂ Z := by
  rw [sub_eq_add_neg, vecCrossMoment_add_left hX₁ hX₂.neg hZ, vecCrossMoment_neg_left,
    sub_eq_add_neg]

private lemma vecCrossMoment_sub_right {Ω n' m' : Type*} [Fintype n'] [Fintype m']
    [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n'} {Z₁ Z₂ : Ω → EuclideanSpace ℝ m'}
    (hX : MemLp X 2 P) (hZ₁ : MemLp Z₁ 2 P) (hZ₂ : MemLp Z₂ 2 P) :
    vecCrossMoment P X (Z₁ - Z₂) = vecCrossMoment P X Z₁ - vecCrossMoment P X Z₂ := by
  rw [sub_eq_add_neg, vecCrossMoment_add_right hX hZ₁ hZ₂.neg, vecCrossMoment_neg_right,
    sub_eq_add_neg]

private lemma vecCov_eq_vecCrossMoment_of_vecMean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {x : Ω → Fin n → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hmean : vecMean P x = 0) :
    vecCov P x = vecCrossMoment P (fun ω ↦ WithLp.toLp 2 (x ω))
      (fun ω ↦ WithLp.toLp 2 (x ω)) := by
  rw [vecCrossMoment_eq_vecSecondMoment, vecSecondMoment_eq_secondMomentMatrix hx, hmean]
  ext i j; simp [secondMomentMatrix_apply]

/-- Homogeneous quadratic Bolza path cost
$J^{\mathrm{lq}}(\delta x, \delta u) = \delta x_T^\top Q_\psi\,\delta x_T +
\int_0^T (\delta u_t^\top R(t)\,\delta u_t + \delta x_t^\top Q(t)\,\delta x_t)\,dt$. -/
def lqgPathCost {n m : ℕ} (cost : QuadraticBolzaCost n m) (T : ℝ)
    (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) : ℝ :=
  δx T ⬝ᵥ (cost.Q_ψ *ᵥ δx T) +
    ∫ t in (0 : ℝ)..T, (δu t ⬝ᵥ (cost.R t *ᵥ δu t) + δx t ⬝ᵥ (cost.Q t *ᵥ δx t))

theorem lqgPathCost_def {n m : ℕ} (cost : QuadraticBolzaCost n m) (T : ℝ)
    (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) :
    lqgPathCost cost T δx δu =
      δx T ⬝ᵥ (cost.Q_ψ *ᵥ δx T) +
        ∫ t in (0 : ℝ)..T, (δu t ⬝ᵥ (cost.R t *ᵥ δu t) + δx t ⬝ᵥ (cost.Q t *ᵥ δx t)) := rfl

@[simp, grind =]
theorem lqgPathCost_apply {n m : ℕ} (cost : QuadraticBolzaCost n m) (T : ℝ)
    (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) :
    lqgPathCost cost T δx δu =
      δx T ⬝ᵥ (cost.Q_ψ *ᵥ δx T) +
        ∫ t in (0 : ℝ)..T, (δu t ⬝ᵥ (cost.R t *ᵥ δu t) + δx t ⬝ᵥ (cost.Q t *ᵥ δx t)) := rfl

/-- Expected homogeneous quadratic LQG cost $\mathbb{J}^{\mathrm{lq}}(\delta u) =
\mathbb{E}[J^{\mathrm{lq}}(\delta x, \delta u)]$. -/
def lqgExpectedCost {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} (P : Measure Ω)
    (cost : QuadraticBolzaCost n m) (T : ℝ)
    (δx : ℝ → Ω → Fin n → ℝ) (δu : ℝ → Ω → Fin m → ℝ) : ℝ :=
  ∫ ω, lqgPathCost cost T (fun t ↦ δx t ω) (fun t ↦ δu t ω) ∂P

theorem lqgExpectedCost_def {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} (P : Measure Ω)
    (cost : QuadraticBolzaCost n m) (T : ℝ)
    (δx : ℝ → Ω → Fin n → ℝ) (δu : ℝ → Ω → Fin m → ℝ) :
    lqgExpectedCost P cost T δx δu =
      ∫ ω, lqgPathCost cost T (fun t ↦ δx t ω) (fun t ↦ δu t ω) ∂P := rfl

private def homogeneousBolzaCost {n m : ℕ} (cost : QuadraticBolzaCost n m) :
    QuadraticBolzaCost n m where
  R := cost.R
  Q := cost.Q
  q := 0
  r := 0
  Q_ψ := cost.Q_ψ
  q_ψ := 0

private lemma lqgPathCost_eq_homogeneous_pathCost {n m : ℕ} (cost : QuadraticBolzaCost n m)
    (T : ℝ) (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) :
    lqgPathCost cost T δx δu = (homogeneousBolzaCost cost).pathCost T δx δu := by
  rw [lqgPathCost_def, QuadraticBolzaCost.pathCost_def, QuadraticBolzaCost.terminalCost_def]
  simp [homogeneousBolzaCost]

private lemma isRegularOn_homogeneousBolzaCost {n m : ℕ} {cost : QuadraticBolzaCost n m}
    {T : ℝ} (hcost : cost.IsRegularOn T) : (homogeneousBolzaCost cost).IsRegularOn T :=
  ⟨hcost.1, hcost.2.1, continuousOn_const, continuousOn_const, hcost.2.2.2.2.1, hcost.2.2.2.2.2⟩

end RepairedKalmanBucy

end Papers.arxiv_2603_04994
