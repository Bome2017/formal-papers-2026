module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Aliasghar Pourghani, Mahsa
   Ghasemi, Vijay Gupta, Abolfazl Hashemi, "Learning to Control Coupled-Dynamics Environments
   with Joint Markov Decision Processes", arXiv:2608.22765 (v1),
   https://arxiv.org/abs/2608.22765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22765.Defs
public import Papers.arxiv_2608_22765.MomentControl
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Configuration Space, Marginal Consistency, and Fixed-Policy Distributional Bellman Operator

Formalization of Section 5.1 of `arXiv:2608.22765v1`, defining configurations
$\mathcal{H}_d = (\mathcal{S} \times \mathcal{A})^d$, marginally consistent return-law families
$\mathcal{E}_p$, the configuration Wasserstein metric $D_p$, the fixed-policy distributional
Bellman operator $\mathcal{T}^\pi : \mathcal{E}_p \to \mathcal{E}_p$, Proposition 1, and the
unique fixed-point family $\eta^\pi_{\mathcal{H}}$.

## Main declarations

- `Papers.arxiv_2608_22765.Config`, `Papers.arxiv_2608_22765.stateConfig`: configurations
  $h = ((s_i, a_i))_{i=1}^d \in \mathcal{H}_d$ and canonical state configurations
  $h_s = ((s, a))_{a \in \mathcal{A}}$.
- `Papers.arxiv_2608_22765.IsMarginallyConsistent`,
  `Papers.arxiv_2608_22765.MarginalConsistentFamily`: marginal consistency
  (`eq:marginal-consistency`) and the complete metric space $(\mathcal{E}_p, D_p)$.
- `Papers.arxiv_2608_22765.JMDP.configBellmanOp`,
  `Papers.arxiv_2608_22765.JMDP.dist_configBellmanOp_le`: the fixed-policy operator
  $\mathcal{T}^\pi : \mathcal{E}_p \to \mathcal{E}_p$, Proposition 1,
  and the unique fixed family $\eta^\pi_{\mathcal{H}}$.

## Source correspondence

Corresponds to `tmlr.tex` (`arXiv:2608.22765v1`, Section 5.1):
- `tmlr.tex:176`: `Config`, `actionEnum`, `stateConfig`.
- `\label{eq:marginal-consistency}` (`tmlr.tex:183-187`): `IsMarginallyConsistent`,
  `MarginalConsistentFamily`.
- `\label{eq:configuration-operator}` (`tmlr.tex:188-192`): `JMDP.configBellmanOp`,
  `JMDP.fixedPolicyFamily`.
- `\label{eq:wasserstein}`, `\label{eq:configuration-metric}` (`tmlr.tex:194-204`):
  `dist_pi_real_eq_sup`, `MarginalConsistentFamily`.
- `\label{prop:contraction}` (`tmlr.tex:206-220`): `JMDP.dist_configBellmanOp_le`,
  `JMDP.contractingWith_configBellmanOp`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2608_22765

/-! ### Configurations, Marginal Consistency, and Completeness of $(\mathcal{E}_p, D_p)$ -/

/-- The configuration space $\mathcal{H}_d = (\mathcal{S} \times \mathcal{A})^d$ with
$d = |\mathcal{A}|$ (`tmlr.tex:176`). -/
abbrev Config (S A : Type*) [Fintype A] :=
  Fin (Fintype.card A) → S × A

/-- Canonical enumeration of the finite action set $\mathcal{A}$ by
$\{0, \dots, d - 1\}$ (`tmlr.tex:176`). -/
@[expose] def actionEnum (A : Type*) [Fintype A] : Fin (Fintype.card A) ≃ A :=
  (Fintype.equivFin A).symm

/-- Canonical state configuration $h_s = ((s, a))_{a \in \mathcal{A}} \in \mathcal{H}_d$
(`tmlr.tex:176`). -/
@[expose] def stateConfig (S A : Type*) [Fintype A] (s : S) : Config S A :=
  fun i ↦ (s, actionEnum A i)

/-- Coordinate evaluation of the canonical state configuration $h_s$. -/
@[simp] lemma stateConfig_apply (S A : Type*) [Fintype A] (s : S) (i : Fin (Fintype.card A)) :
    stateConfig S A s i = (s, actionEnum A i) := rfl

/-- On $\mathbb{R}^d$ (`Fin d → ℝ`), Mathlib's sup-metric coincides with
$\|x - y\|_\infty = \max_i |x_i - y_i|$ (`eq:wasserstein`, `tmlr.tex:194`). -/
lemma dist_pi_real_eq_sup {d : ℕ} (hd : 0 < d) (x y : Fin d → ℝ) :
    dist x y =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd))
        (fun i ↦ |x i - y i|) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |x i - y i|) hne.choose_spec))]
    intro i
    rw [Real.dist_eq]
    exact Finset.le_sup' (fun j ↦ |x j - y j|) (Finset.mem_univ i)
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i

/-- Marginal consistency (`eq:marginal-consistency`, `tmlr.tex:183-186`): the scalar marginal law
attached to a state-action pair is independent of the configuration in which it appears. -/
@[expose] def IsMarginallyConsistent {S A : Type*} [Fintype A] {p : ℝ≥0∞}
    (η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ)) : Prop :=
  ∀ (h₁ h₂ : Config S A) (i j : Fin (Fintype.card A)),
    h₁ i = h₂ j →
      (((η h₁ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x i)) =
      (((η h₂ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x j))

/-- The space $\mathcal{E}_p$ of marginally consistent families
$\eta \in \mathcal{P}_p(\mathbb{R}^d)^{\mathcal{H}_d}$ (`tmlr.tex:187`), equipped with the
sup-Wasserstein metric $D_p(\eta, \zeta) = \max_{h \in \mathcal{H}_d} W_p(\eta(h), \zeta(h))$
(`eq:configuration-metric`, `tmlr.tex:202`). -/
abbrev MarginalConsistentFamily (S A : Type*) [Fintype A] (p : ℝ≥0∞) :=
  {η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ) //
    IsMarginallyConsistent η}

/-- The constant Dirac family at $0 \in \mathbb{R}^d$ belongs to $\mathcal{E}_p$, witnessing
nonemptiness of `MarginalConsistentFamily`. -/
def defaultMarginalConsistentFamily {S A : Type*} [Fintype A] (p : ℝ≥0∞) :
    MarginalConsistentFamily S A p :=
  let x₀ : Fin (Fintype.card A) → ℝ := 0
  let δ₀ : TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ) :=
    TauCeti.WassersteinSpace.mk (diracProba x₀)
      (TauCeti.hasFiniteMoment_of_ae_mem_finset x₀ (s := {x₀})
        (by
          have hcoe : ((diracProba x₀ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)) = Measure.dirac x₀ := rfl
          rw [hcoe, ae_dirac_iff
            (p := fun y ↦ y ∈ ({x₀} : Finset (Fin (Fintype.card A) → ℝ)))
            (Finset.measurableSet {x₀})]
          simp))
  ⟨fun _ ↦ δ₀, fun _ _ i j _ ↦ by
    have hcoe : ((δ₀ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)) = Measure.dirac x₀ :=
      congr_arg (fun ρ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ) ↦
        (ρ : Measure (Fin (Fintype.card A) → ℝ))) (TauCeti.WassersteinSpace.coe_mk _ _)
    rw [hcoe,
      Measure.map_dirac (f := fun x : Fin (Fintype.card A) → ℝ ↦ x i) x₀,
      Measure.map_dirac (f := fun x : Fin (Fintype.card A) → ℝ ↦ x j) x₀]
    simp [x₀]⟩

/-- Marginal consistency is closed under $D_p$-convergence (`tmlr.tex:253`). -/
lemma isClosed_isMarginallyConsistent {S A : Type*} [Fintype A]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed {η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ) |
      IsMarginallyConsistent η} := by
  have heq : {η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ) |
      IsMarginallyConsistent η} =
      ⋂ (h₁ : Config S A) (h₂ : Config S A) (i : Fin (Fintype.card A))
        (j : Fin (Fintype.card A)) (_ : h₁ i = h₂ j),
        {η | (((η h₁ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x i)) =
            (((η h₂ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x j))} := by
    ext η
    simp only [Set.mem_ofPred_eq, IsMarginallyConsistent, Set.mem_iInter]
  rw [heq]
  refine isClosed_iInter fun h₁ ↦ isClosed_iInter fun h₂ ↦
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  let f₁ : (Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ)) →
      ProbabilityMeasure ℝ := fun η ↦
    (η h₁ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x i)
  let f₂ : (Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ)) →
      ProbabilityMeasure ℝ := fun η ↦
    (η h₂ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x j)
  have hc₁ : Continuous f₁ :=
    (ProbabilityMeasure.continuous_map (continuous_apply i)).comp
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp (continuous_apply h₁))
  have hc₂ : Continuous f₂ :=
    (ProbabilityMeasure.continuous_map (continuous_apply j)).comp
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp (continuous_apply h₂))
  have hcoe_map : ∀ (μ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) (k : Fin (Fintype.card A)),
      ((μ.map (fun x ↦ x k) : ProbabilityMeasure ℝ) : Measure ℝ) =
        (μ : Measure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x k) := by
    intro μ k
    refine Measure.ext fun A hA ↦ ?_
    rw [ProbabilityMeasure.map_apply' μ (continuous_apply k).aemeasurable hA,
      Measure.map_apply (measurable_pi_apply k) hA]
  have hset : {η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ) |
      (((η h₁ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x i)) =
      (((η h₂ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x j))} =
      {η | f₁ η = f₂ η} := by
    ext η
    simp only [Set.mem_ofPred_eq, f₁, f₂]
    refine ⟨fun h ↦ ProbabilityMeasure.toMeasure_injective ?_, fun h ↦ ?_⟩
    · rw [hcoe_map, hcoe_map]
      exact h
    · have hm := congr_arg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ)) h
      simpa only [hcoe_map] using hm
  rw [hset]
  exact isClosed_eq hc₁ hc₂

/-- Completeness of $(\mathcal{E}_p, D_p)$ (`tmlr.tex:253`). -/
lemma completeSpace_marginalConsistentFamily {S A : Type*} [Fintype A]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (MarginalConsistentFamily S A p) :=
  (isClosed_isMarginallyConsistent (S := S) (A := A) p).completeSpace_coe

/-! ### Fixed-Policy Distributional Bellman Operator $\mathcal{T}^\pi$ (Proposition 1) -/

namespace JMDP

section ConfigHelpers

variable {S A : Type*} [Fintype A]

/-- Random successor configuration $h'(\omega) = ((S'_i, \pi(S'_i)))_{i=1}^d$
(`eq:configuration-operator`, `tmlr.tex:189`). -/
@[expose] def succConfig (π : S → A) (h : Config S A)
    (ω : S → (A → Set.Icc (0 : ℝ) 1 × S)) : Config S A :=
  fun i ↦
    let s' := (ω (h i).1 (h i).2).2
    (s', π s')

/-- Coordinate evaluation of the random successor configuration $h'(\omega)$. -/
@[simp] lemma succConfig_apply (π : S → A) (h : Config S A)
    (ω : S → (A → Set.Icc (0 : ℝ) 1 × S)) (i : Fin (Fintype.card A)) :
    succConfig π h ω i = ((ω (h i).1 (h i).2).2, π (ω (h i).1 (h i).2).2) := rfl

/-- Affine one-step return map $z \mapsto (R_i(\omega) + \gamma z_i)_{i=1}^d$
(`eq:configuration-operator`, `tmlr.tex:189`). -/
@[expose] def affineReturnMap (γ : ℝ) (h : Config S A)
    (ω : S → (A → Set.Icc (0 : ℝ) 1 × S)) (z : Fin (Fintype.card A) → ℝ) :
    Fin (Fintype.card A) → ℝ :=
  fun i ↦ ((ω (h i).1 (h i).2).1 : ℝ) + γ * z i

/-- Coordinate evaluation of the affine one-step return map. -/
@[simp] lemma affineReturnMap_apply (γ : ℝ) (h : Config S A)
    (ω : S → (A → Set.Icc (0 : ℝ) 1 × S)) (z : Fin (Fintype.card A) → ℝ)
    (i : Fin (Fintype.card A)) :
    affineReturnMap γ h ω z i = ((ω (h i).1 (h i).2).1 : ℝ) + γ * z i := rfl

private lemma measurable_affineReturnMap (γ : ℝ) (h : Config S A)
    (ω : S → (A → Set.Icc (0 : ℝ) 1 × S)) :
    Measurable (affineReturnMap γ h ω) :=
  Measurable.of_eval fun i ↦
    measurable_const.add (measurable_const.mul (measurable_pi_apply i))

private lemma norm_affineReturnMap_le [MeasurableSpace S] [MeasurableSpace A]
    (J : JMDP S A) (h : Config S A)
    (ω : S → (A → Set.Icc (0 : ℝ) 1 × S)) (z : Fin (Fintype.card A) → ℝ) :
    ‖affineReturnMap J.discount h ω z‖ ≤ 1 + ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [affineReturnMap, Real.norm_eq_abs]
  have hr : ‖((ω (h i).1 (h i).2).1 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (ω (h i).1 (h i).2).1.2.1]
    exact (ω (h i).1 (h i).2).1.2.2
  have hz : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
  calc |((ω (h i).1 (h i).2).1 : ℝ) + J.discount * z i|
    _ ≤ |((ω (h i).1 (h i).2).1 : ℝ)| + |J.discount * z i| := abs_add_le _ _
    _ = ‖((ω (h i).1 (h i).2).1 : ℝ)‖ + J.discount * ‖z i‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg J.discount_nonneg, Real.norm_eq_abs]
    _ ≤ 1 + 1 * ‖z‖ := by
        refine add_le_add hr (mul_le_mul (le_of_lt J.discount_lt_one) hz (norm_nonneg _)
          zero_le_one)
    _ = 1 + ‖z‖ := by ring

end ConfigHelpers

section ConfigBellman

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] [Fintype S] [Nonempty S]
  [Fintype A] [Nonempty A]

omit [DiscreteMeasurableSpace A] [Fintype S] [Nonempty S] [Nonempty A] in
private lemma measurable_succConfig (π : S → A) (h : Config S A) :
    Measurable (succConfig π h) := by
  refine Measurable.of_eval fun i ↦ ?_
  have h1 : Measurable (fun ω : S → (A → Set.Icc (0 : ℝ) 1 × S) ↦
      (ω (h i).1 (h i).2).2) :=
    measurable_snd.comp ((measurable_pi_apply (h i).2).comp (measurable_pi_apply (h i).1))
  exact h1.prodMk (Measurable.of_discrete.comp h1)

/-- Independent product of state outcome-table laws
$\bigotimes_{\bar{s} \in \mathcal{S}} J(\cdot \mid \bar{s})$, realizing shared tables at identical
states and independent tables at distinct states (`tmlr.tex:188`). -/
@[expose] def tableProductMeasure (J : JMDP S A) :
    Measure (S → (A → Set.Icc (0 : ℝ) 1 × S)) :=
  Measure.pi (fun s : S ↦ (J.jointKernel s : Measure (A → Set.Icc (0 : ℝ) 1 × S)))

omit [DiscreteMeasurableSpace S] [DiscreteMeasurableSpace A] [Nonempty S] [Fintype A]
  [Nonempty A] in
/-- Unfolding equation for `JMDP.tableProductMeasure`. -/
lemma tableProductMeasure_def (J : JMDP S A) :
    J.tableProductMeasure =
      Measure.pi (fun s : S ↦ (J.jointKernel s : Measure (A → Set.Icc (0 : ℝ) 1 × S))) := rfl

instance isProbabilityMeasure_tableProductMeasure (J : JMDP S A) :
    IsProbabilityMeasure J.tableProductMeasure := by
  rw [tableProductMeasure]
  infer_instance

/-- Raw measure-valued distributional Bellman update $(\mathcal{T}^\pi \eta)(h)$
(`eq:configuration-operator`, `tmlr.tex:189`). -/
@[expose] def configBellmanMeasure {p : ℝ≥0∞} (J : JMDP S A) (π : S → A)
    (η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ))
    (h : Config S A) : Measure (Fin (Fintype.card A) → ℝ) :=
  J.tableProductMeasure.bind fun ω ↦
    (((η (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
      Measure (Fin (Fintype.card A) → ℝ)).map (affineReturnMap J.discount h ω))

omit [DiscreteMeasurableSpace S] [DiscreteMeasurableSpace A] [Nonempty S] [Nonempty A] in
/-- Unfolding equation for `JMDP.configBellmanMeasure`. -/
lemma configBellmanMeasure_def {p : ℝ≥0∞} (J : JMDP S A) (π : S → A)
    (η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ))
    (h : Config S A) :
    J.configBellmanMeasure π η h =
      J.tableProductMeasure.bind fun ω ↦
        (((η (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
          Measure (Fin (Fintype.card A) → ℝ)).map (affineReturnMap J.discount h ω)) := rfl

omit [Nonempty S] [Nonempty A] in
/-- Measurability of the configuration Bellman transition kernel (`eq:configuration-operator`). -/
lemma aemeasurable_configBellmanKernel {p : ℝ≥0∞} (J : JMDP S A)
    (π : S → A) (η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ))
    (h : Config S A) :
    AEMeasurable
      (fun ω ↦ (((η (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)).map (affineReturnMap J.discount h ω)))
      J.tableProductMeasure := by
  refine Measurable.aemeasurable ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hdecomp : ∀ ω : S → (A → Set.Icc (0 : ℝ) 1 × S),
      (((η (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)).map (affineReturnMap J.discount h ω)) s =
      ∑ c : Config S A,
        Set.indicator {ω' | succConfig π h ω' = c} (fun ω' ↦
          (((η c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)).map (affineReturnMap J.discount h ω')) s) ω := by
    intro ω
    rw [Finset.sum_eq_single (succConfig π h ω)]
    · simp
    · intro c _ hc
      simp [hc.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hfun : (fun ω ↦ (((η (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)).map (affineReturnMap J.discount h ω)) s) =
      fun ω ↦ ∑ c : Config S A,
        Set.indicator {ω' | succConfig π h ω' = c} (fun ω' ↦
          (((η c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)).map (affineReturnMap J.discount h ω')) s) ω :=
    funext hdecomp
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
  have hsing : MeasurableSet {ω' | succConfig π h ω' = c} :=
    measurable_succConfig π h (measurableSet_singleton c)
  refine Measurable.indicator ?_ hsing
  simp_rw [Measure.map_apply (measurable_affineReturnMap J.discount h _) hs]
  let rVec : (S → (A → Set.Icc (0 : ℝ) 1 × S)) → (Fin (Fintype.card A) → ℝ) :=
    fun ω i ↦ ((ω (h i).1 (h i).2).1 : ℝ)
  have hrVec : Measurable rVec :=
    Measurable.of_eval fun i ↦
      measurable_subtype_coe.comp
        (measurable_fst.comp ((measurable_pi_apply (h i).2).comp (measurable_pi_apply (h i).1)))
  let addScale : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) →
      (Fin (Fintype.card A) → ℝ) :=
    fun p i ↦ p.1 i + J.discount * p.2 i
  have haddScale : Measurable addScale :=
    Measurable.of_eval fun i ↦
      (measurable_pi_apply i |>.comp measurable_fst).add
        (measurable_const.mul (measurable_pi_apply i |>.comp measurable_snd))
  have hlin : Measurable (fun ω : S → (A → Set.Icc (0 : ℝ) 1 × S) ↦
      ∫⁻ z : Fin (Fintype.card A) → ℝ,
        (fun x z' ↦ (addScale ⁻¹' s).indicator 1 (x, z')) (rVec ω) z
        ∂((η c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
          Measure (Fin (Fintype.card A) → ℝ))) :=
    (Measurable.lintegral_prod_right
      (f := fun x z' ↦ (addScale ⁻¹' s).indicator 1 (x, z'))
      (measurable_one.indicator (haddScale hs))).comp hrVec
  have hsect : ∀ ω,
      ((η c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)) (affineReturnMap J.discount h ω ⁻¹' s) =
      ∫⁻ z : Fin (Fintype.card A) → ℝ,
        (fun x z' ↦ (addScale ⁻¹' s).indicator 1 (x, z')) (rVec ω) z
        ∂((η c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
          Measure (Fin (Fintype.card A) → ℝ)) := by
    intro ω
    have hpre : affineReturnMap J.discount h ω ⁻¹' s =
        Prod.mk (rVec ω) ⁻¹' (addScale ⁻¹' s) := rfl
    rw [hpre, ← lintegral_indicator_one (measurable_prodMk_left (haddScale hs))]
    rfl
  simp_rw [hsect]
  exact hlin

private instance isProbabilityMeasure_configBellmanMeasure {p : ℝ≥0∞}
    (J : JMDP S A) (π : S → A)
    (η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ))
    (h : Config S A) :
    IsProbabilityMeasure (J.configBellmanMeasure π η h) := by
  refine ⟨?_⟩
  rw [configBellmanMeasure,
    Measure.bind_apply MeasurableSet.univ (J.aemeasurable_configBellmanKernel π η h)]
  simp

omit [Nonempty S] [Nonempty A] in
private lemma hasFiniteMoment_configBellmanMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (J : JMDP S A) (π : S → A)
    (η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ))
    (h : Config S A) :
    TauCeti.HasFiniteMoment p (J.configBellmanMeasure π η h) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp 0]
  rw [configBellmanMeasure, Measure.lintegral_bind (J.aemeasurable_configBellmanKernel π η h)
    ((measurable_edist_right).pow_const p.toReal).aemeasurable]
  let B : Config S A → ℝ≥0∞ := fun c ↦
    ∫⁻ z : Fin (Fintype.card A) → ℝ,
      ENNReal.ofReal ((1 + ‖z‖) ^ p.toReal)
      ∂((η c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ))
  have hB_ne_top : ∀ c : Config S A, B c ≠ ∞ := by
    intro c
    have hfin := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp 0
      ((η c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ))).mp (η c).hasFiniteMoment
    have hpt : ∀ z : Fin (Fintype.card A) → ℝ,
        ENNReal.ofReal ((1 + ‖z‖) ^ p.toReal) ≤
          ENNReal.ofReal (2 ^ p.toReal) *
            (1 + edist (0 : Fin (Fintype.card A) → ℝ) z ^ p.toReal) := by
      intro z
      have h1z : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
        have := le_max_left (1 : ℝ) ‖z‖
        have := le_max_right (1 : ℝ) ‖z‖
        linarith
      have hrpow1 : (1 + ‖z‖) ^ p.toReal ≤ (2 * max 1 ‖z‖) ^ p.toReal :=
        Real.rpow_le_rpow (by positivity) h1z ENNReal.toReal_nonneg
      have hmax : (max 1 ‖z‖) ^ p.toReal ≤ 1 + ‖z‖ ^ p.toReal := by
        rcases le_total 1 ‖z‖ with h1 | h1
        · rw [max_eq_right h1]
          linarith [Real.rpow_nonneg (norm_nonneg z) p.toReal]
        · rw [max_eq_left h1, Real.one_rpow]
          linarith [Real.rpow_nonneg (norm_nonneg z) p.toReal]
      calc ENNReal.ofReal ((1 + ‖z‖) ^ p.toReal)
        _ ≤ ENNReal.ofReal ((2 * max 1 ‖z‖) ^ p.toReal) := ENNReal.ofReal_le_ofReal hrpow1
        _ = ENNReal.ofReal (2 ^ p.toReal) * ENNReal.ofReal ((max 1 ‖z‖) ^ p.toReal) := by
            rw [Real.mul_rpow zero_le_two (le_max_of_le_left zero_le_one),
              ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (2 ^ p.toReal) * (1 + ENNReal.ofReal (‖z‖ ^ p.toReal)) := by
            gcongr
            calc ENNReal.ofReal ((max 1 ‖z‖) ^ p.toReal)
              _ ≤ ENNReal.ofReal (1 + ‖z‖ ^ p.toReal) := ENNReal.ofReal_le_ofReal hmax
              _ = 1 + ENNReal.ofReal (‖z‖ ^ p.toReal) := by
                  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
        _ = ENNReal.ofReal (2 ^ p.toReal) *
              (1 + edist (0 : Fin (Fintype.card A) → ℝ) z ^ p.toReal) := by
            rw [edist_dist, dist_zero_left, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z)
              ENNReal.toReal_nonneg]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left measurable_const]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨?_, hfin⟩)
    simp
  let M_all : ℝ≥0∞ := ∑ c : Config S A, B c
  have hM_ne_top : M_all ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun c _ ↦ hB_ne_top c
  refine ne_top_of_le_ne_top hM_ne_top ?_
  calc ∫⁻ ω, ∫⁻ y, edist 0 y ^ p.toReal
        ∂(((η (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
          Measure (Fin (Fintype.card A) → ℝ)).map (affineReturnMap J.discount h ω))
        ∂J.tableProductMeasure
    _ ≤ ∫⁻ _ : S → (A → Set.Icc (0 : ℝ) 1 × S), M_all ∂J.tableProductMeasure := by
        refine lintegral_mono fun ω ↦ ?_
        rw [lintegral_map ((measurable_edist_right).pow_const p.toReal)
          (measurable_affineReturnMap J.discount h ω)]
        have hle_B : ∫⁻ z, edist 0 (affineReturnMap J.discount h ω z) ^ p.toReal
            ∂((η (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)) ≤ B (succConfig π h ω) := by
          refine lintegral_mono fun z ↦ ?_
          rw [edist_dist, dist_zero_left,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (norm_nonneg _) (J.norm_affineReturnMap_le h ω z)
              ENNReal.toReal_nonneg)
        exact le_trans hle_B (Finset.single_le_sum (fun _ _ ↦ zero_le)
          (Finset.mem_univ (succConfig π h ω)))
    _ = M_all := by simp

/-- Raw configuration Bellman update mapping $\mathcal{P}_p(\mathbb{R}^d)^{\mathcal{H}_d}$
into itself (`eq:configuration-operator`, `tmlr.tex:189`). -/
def configBellmanRawOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : JMDP S A) (π : S → A)
    (η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ))
    (h : Config S A) : TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ) :=
  TauCeti.WassersteinSpace.mk
    ⟨J.configBellmanMeasure π η h, inferInstance⟩
    (J.hasFiniteMoment_configBellmanMeasure hp π η h)

omit [Nonempty S] [Nonempty A] in
/-- Underlying measure of `configBellmanRawOp` (`eq:configuration-operator`). -/
lemma configBellmanRawOp_coe {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : JMDP S A) (π : S → A)
    (η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ))
    (h : Config S A) :
    ((J.configBellmanRawOp hp π η h :
      ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
      Measure (Fin (Fintype.card A) → ℝ)) = J.configBellmanMeasure π η h :=
  congr_arg (fun ρ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ) ↦
    (ρ : Measure (Fin (Fintype.card A) → ℝ))) (TauCeti.WassersteinSpace.coe_mk _ _)

omit [Nonempty S] [Nonempty A] in
/-- `configBellmanRawOp` preserves marginal consistency (`prop:contraction`, `tmlr.tex:213`). -/
lemma isMarginallyConsistent_configBellmanRawOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : JMDP S A) (π : S → A)
    {η : Config S A → TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ)}
    (hη : IsMarginallyConsistent η) :
    IsMarginallyConsistent (J.configBellmanRawOp hp π η) := by
  intro h₁ h₂ i j hij
  rw [J.configBellmanRawOp_coe hp π η h₁, J.configBellmanRawOp_coe hp π η h₂,
    configBellmanMeasure, configBellmanMeasure,
    Measure.map_bind (J.aemeasurable_configBellmanKernel π η h₁)
      (measurable_pi_apply i).aemeasurable,
    Measure.map_bind (J.aemeasurable_configBellmanKernel π η h₂)
      (measurable_pi_apply j).aemeasurable]
  congr 1
  ext ω
  rw [Measure.map_map (measurable_pi_apply i) (measurable_affineReturnMap J.discount h₁ ω),
    Measure.map_map (measurable_pi_apply j) (measurable_affineReturnMap J.discount h₂ ω)]
  have hcomp₁ : (fun x : Fin (Fintype.card A) → ℝ ↦ x i) ∘ affineReturnMap J.discount h₁ ω =
      (fun u : ℝ ↦ ((ω (h₁ i).1 (h₁ i).2).1 : ℝ) + J.discount * u) ∘ (fun z ↦ z i) := rfl
  have hcomp₂ : (fun x : Fin (Fintype.card A) → ℝ ↦ x j) ∘ affineReturnMap J.discount h₂ ω =
      (fun u : ℝ ↦ ((ω (h₂ j).1 (h₂ j).2).1 : ℝ) + J.discount * u) ∘ (fun z ↦ z j) := rfl
  have hlin₁ : Measurable (fun u : ℝ ↦ ((ω (h₁ i).1 (h₁ i).2).1 : ℝ) + J.discount * u) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hlin₂ : Measurable (fun u : ℝ ↦ ((ω (h₂ j).1 (h₂ j).2).1 : ℝ) + J.discount * u) :=
    measurable_const.add (measurable_const.mul measurable_id)
  rw [hcomp₁, hcomp₂,
    ← Measure.map_map hlin₁ (measurable_pi_apply i),
    ← Measure.map_map hlin₂ (measurable_pi_apply j)]
  have hsucc_eq : succConfig π h₁ ω i = succConfig π h₂ ω j := by
    simp [succConfig, hij]
  rw [hη (succConfig π h₁ ω) (succConfig π h₂ ω) i j hsucc_eq, hij]

/-- Fixed-policy distributional Bellman operator
$\mathcal{T}^\pi : \mathcal{E}_p \to \mathcal{E}_p$
(`eq:configuration-operator`, `prop:contraction`). -/
def configBellmanOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : JMDP S A) (π : S → A)
    (η : MarginalConsistentFamily S A p) : MarginalConsistentFamily S A p :=
  ⟨J.configBellmanRawOp hp π η.1, J.isMarginallyConsistent_configBellmanRawOp hp π η.2⟩

omit [Nonempty S] [Nonempty A] in
/-- Underlying measure of `(J.configBellmanOp hp π η).1 h` (`eq:configuration-operator`). -/
lemma configBellmanOp_coe {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : JMDP S A) (π : S → A)
    (η : MarginalConsistentFamily S A p) (h : Config S A) :
    (((J.configBellmanOp hp π η).1 h :
      ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
      Measure (Fin (Fintype.card A) → ℝ)) = J.configBellmanMeasure π η.1 h :=
  J.configBellmanRawOp_coe hp π η.1 h

omit [Nonempty S] [Nonempty A] in
/-- Proposition 1 (`\label{prop:contraction}`, `tmlr.tex:206-220`):
Every deterministic stationary policy $\pi$ induces a $\gamma$-contraction
$\mathcal{T}^\pi : \mathcal{E}_p \to \mathcal{E}_p$ in $D_p$:
$$D_p(\mathcal{T}^\pi \eta, \mathcal{T}^\pi \zeta) \le \gamma D_p(\eta, \zeta).$$ -/
lemma dist_configBellmanOp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : JMDP S A)
    (π : S → A) (η ζ : MarginalConsistentFamily S A p) :
    dist (J.configBellmanOp hp π η) (J.configBellmanOp hp π ζ) ≤ J.discount * dist η ζ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Subtype.dist_eq, dist_pi_le_iff (mul_nonneg J.discount_nonneg dist_nonneg)]
  intro h
  have hW_goal : TauCeti.wassersteinEDist p
      (J.configBellmanMeasure π η.1 h) (J.configBellmanMeasure π ζ.1 h) ≤
      ENNReal.ofReal (J.discount * dist η ζ) := by
    have hex : ∀ c : Config S A, ∃ πc : Measure ((Fin (Fintype.card A) → ℝ) ×
        (Fin (Fintype.card A) → ℝ)),
        TauCeti.IsCoupling πc
          ((η.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ))
          ((ζ.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) ∧
        eLpNorm (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦
          edist z.1 z.2) p πc =
          TauCeti.wassersteinEDist p
            ((η.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ))
            ((ζ.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)) := by
      intro c
      exact TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist hp0 hp _ _
        ⟨_, TauCeti.isCoupling_prod _ _⟩
    let optCoup : Config S A → Measure ((Fin (Fintype.card A) → ℝ) ×
        (Fin (Fintype.card A) → ℝ)) := fun c ↦ Classical.choose (hex c)
    have hopt_spec : ∀ c : Config S A,
        TauCeti.IsCoupling (optCoup c)
          ((η.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ))
          ((ζ.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) ∧
        eLpNorm (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦
          edist z.1 z.2) p (optCoup c) =
          TauCeti.wassersteinEDist p
            ((η.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ))
            ((ζ.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)) :=
      fun c ↦ Classical.choose_spec (hex c)
    let pairMap : (S → (A → Set.Icc (0 : ℝ) 1 × S)) →
        (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) →
        (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) :=
      fun ω uv ↦ (affineReturnMap J.discount h ω uv.1, affineReturnMap J.discount h ω uv.2)
    have hpairMap : ∀ ω, Measurable (pairMap ω) := fun ω ↦
      ((measurable_affineReturnMap J.discount h ω).comp measurable_fst).prodMk
        ((measurable_affineReturnMap J.discount h ω).comp measurable_snd)
    let Λ : Measure ((Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ)) :=
      J.tableProductMeasure.bind fun ω ↦ (optCoup (succConfig π h ω)).map (pairMap ω)
    have hΛ_aem : AEMeasurable
        (fun ω ↦ (optCoup (succConfig π h ω)).map (pairMap ω)) J.tableProductMeasure := by
      refine Measurable.aemeasurable ?_
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have hdecomp : ∀ ω, ((optCoup (succConfig π h ω)).map (pairMap ω)) s =
          ∑ c : Config S A,
            Set.indicator {ω' | succConfig π h ω' = c}
              (fun ω' ↦ ((optCoup c).map (pairMap ω')) s) ω := by
        intro ω
        rw [Finset.sum_eq_single (succConfig π h ω)]
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [show (fun ω ↦ ((optCoup (succConfig π h ω)).map (pairMap ω)) s) = _ from
        funext hdecomp]
      refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
      have : IsProbabilityMeasure (optCoup c) := (hopt_spec c).1.isProbabilityMeasure
      have hsing : MeasurableSet {ω' | succConfig π h ω' = c} :=
        measurable_succConfig π h (measurableSet_singleton c)
      refine Measurable.indicator ?_ hsing
      simp_rw [Measure.map_apply (hpairMap _) hs]
      let rVec : (S → (A → Set.Icc (0 : ℝ) 1 × S)) → (Fin (Fintype.card A) → ℝ) :=
        fun ω i ↦ ((ω (h i).1 (h i).2).1 : ℝ)
      have hrVec : Measurable rVec :=
        Measurable.of_eval fun i ↦
          measurable_subtype_coe.comp
            (measurable_fst.comp
              ((measurable_pi_apply (h i).2).comp (measurable_pi_apply (h i).1)))
      let bigMap : (Fin (Fintype.card A) → ℝ) ×
          ((Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ)) →
          (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) :=
        fun p ↦ (fun i ↦ p.1 i + J.discount * p.2.1 i, fun i ↦ p.1 i + J.discount * p.2.2 i)
      have hbigMap : Measurable bigMap :=
        (Measurable.of_eval fun i ↦
          (measurable_pi_apply i |>.comp measurable_fst).add
            (measurable_const.mul
              (measurable_pi_apply i |>.comp (measurable_fst.comp measurable_snd)))).prodMk
        (Measurable.of_eval fun i ↦
          (measurable_pi_apply i |>.comp measurable_fst).add
            (measurable_const.mul
              (measurable_pi_apply i |>.comp (measurable_snd.comp measurable_snd))))
      have hlin : Measurable (fun ω : S → (A → Set.Icc (0 : ℝ) 1 × S) ↦
          ∫⁻ uv : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ),
            (fun x uv' ↦ (bigMap ⁻¹' s).indicator 1 (x, uv')) (rVec ω) uv
            ∂optCoup c) :=
        (Measurable.lintegral_prod_right
          (f := fun x uv' ↦ (bigMap ⁻¹' s).indicator 1 (x, uv'))
          (measurable_one.indicator (hbigMap hs))).comp hrVec
      have hsect : ∀ ω, optCoup c (pairMap ω ⁻¹' s) =
          ∫⁻ uv : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ),
            (fun x uv' ↦ (bigMap ⁻¹' s).indicator 1 (x, uv')) (rVec ω) uv
            ∂optCoup c := by
        intro ω
        have hpre : pairMap ω ⁻¹' s = Prod.mk (rVec ω) ⁻¹' (bigMap ⁻¹' s) := rfl
        rw [hpre, ← lintegral_indicator_one (measurable_prodMk_left (hbigMap hs))]
        rfl
      simp_rw [hsect]
      exact hlin
    have hΛ_coup : TauCeti.IsCoupling Λ
        (J.configBellmanMeasure π η.1 h) (J.configBellmanMeasure π ζ.1 h) := by
      refine ⟨?_, ?_⟩
      · dsimp [Λ]
        rw [Measure.fst, Measure.map_bind hΛ_aem measurable_fst.aemeasurable, configBellmanMeasure]
        congr 1
        ext ω
        rw [Measure.map_map measurable_fst (hpairMap ω)]
        have hcomp : Prod.fst ∘ pairMap ω =
            affineReturnMap J.discount h ω ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map (measurable_affineReturnMap J.discount h ω) measurable_fst,
          ← Measure.fst, (hopt_spec (succConfig π h ω)).1.fst_eq]
      · dsimp [Λ]
        rw [Measure.snd, Measure.map_bind hΛ_aem measurable_snd.aemeasurable, configBellmanMeasure]
        congr 1
        ext ω
        rw [Measure.map_map measurable_snd (hpairMap ω)]
        have hcomp : Prod.snd ∘ pairMap ω =
            affineReturnMap J.discount h ω ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map (measurable_affineReturnMap J.discount h ω) measurable_snd,
          ← Measure.snd, (hopt_spec (succConfig π h ω)).1.snd_eq]
    have hcost : ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂Λ ≤
        ENNReal.ofReal (J.discount * dist η ζ) ^ p.toReal := by
      dsimp [Λ]
      rw [Measure.lintegral_bind hΛ_aem ((measurable_edist).pow_const p.toReal).aemeasurable]
      have hpoint_ω : ∀ ω : S → (A → Set.Icc (0 : ℝ) 1 × S),
          ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂((optCoup (succConfig π h ω)).map (pairMap ω)) ≤
            ENNReal.ofReal (J.discount * dist η ζ) ^ p.toReal := by
        intro ω
        have : IsProbabilityMeasure (optCoup (succConfig π h ω)) :=
          (hopt_spec (succConfig π h ω)).1.isProbabilityMeasure
        rw [lintegral_map ((measurable_edist).pow_const p.toReal) (hpairMap ω)]
        have hpt_uv : ∀ uv : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ),
            edist (pairMap ω uv).1 (pairMap ω uv).2 ^ p.toReal ≤
              ENNReal.ofReal (J.discount ^ p.toReal) * edist uv.1 uv.2 ^ p.toReal := by
          intro uv
          have hdist_le : dist (pairMap ω uv).1 (pairMap ω uv).2 ≤
              J.discount * dist uv.1 uv.2 := by
            rw [dist_pi_le_iff (mul_nonneg J.discount_nonneg dist_nonneg)]
            intro i
            simp only [pairMap, affineReturnMap, Real.dist_eq, add_sub_add_left_eq_sub,
              ← mul_sub, abs_mul, abs_of_nonneg J.discount_nonneg]
            exact mul_le_mul_of_nonneg_left (dist_le_pi_dist uv.1 uv.2 i) J.discount_nonneg
          rw [edist_dist, edist_dist,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg J.discount_nonneg p.toReal),
            ← Real.mul_rpow J.discount_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow dist_nonneg hdist_le ENNReal.toReal_nonneg)
        calc ∫⁻ uv, edist (pairMap ω uv).1 (pairMap ω uv).2 ^ p.toReal
              ∂optCoup (succConfig π h ω)
          _ ≤ ∫⁻ uv, ENNReal.ofReal (J.discount ^ p.toReal) * edist uv.1 uv.2 ^ p.toReal
                ∂optCoup (succConfig π h ω) := lintegral_mono hpt_uv
          _ = ENNReal.ofReal (J.discount ^ p.toReal) *
                ∫⁻ uv, edist uv.1 uv.2 ^ p.toReal ∂optCoup (succConfig π h ω) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (J.discount ^ p.toReal) *
                TauCeti.wassersteinEDist p
                  ((η.1 (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
                    Measure (Fin (Fintype.card A) → ℝ))
                  ((ζ.1 (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
                    Measure (Fin (Fintype.card A) → ℝ)) ^ p.toReal := by
              rw [← (hopt_spec (succConfig π h ω)).2,
                eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp measurable_edist.aestronglyMeasurable,
                one_div, ENNReal.rpow_inv_rpow (ne_of_gt hpr)]
              simp [eNorm_eq_self]
        have hW_le : TauCeti.wassersteinEDist p
            ((η.1 (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ))
            ((ζ.1 (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)) ≤ ENNReal.ofReal (dist η ζ) := by
          rw [← TauCeti.WassersteinSpace.edist_def
            (η.1 (succConfig π h ω)) (ζ.1 (succConfig π h ω)), edist_dist]
          exact ENNReal.ofReal_le_ofReal (dist_le_pi_dist η.1 ζ.1 (succConfig π h ω))
        calc ENNReal.ofReal (J.discount ^ p.toReal) *
              TauCeti.wassersteinEDist p
                ((η.1 (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
                  Measure (Fin (Fintype.card A) → ℝ))
                ((ζ.1 (succConfig π h ω) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
                  Measure (Fin (Fintype.card A) → ℝ)) ^ p.toReal
          _ ≤ ENNReal.ofReal (J.discount ^ p.toReal) *
                ENNReal.ofReal (dist η ζ) ^ p.toReal :=
              mul_le_mul_of_nonneg_left
                (ENNReal.rpow_le_rpow hW_le ENNReal.toReal_nonneg) zero_le
          _ = ENNReal.ofReal (J.discount * dist η ζ) ^ p.toReal := by
              rw [← ENNReal.ofReal_rpow_of_nonneg J.discount_nonneg ENNReal.toReal_nonneg,
                ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
                ← ENNReal.ofReal_mul J.discount_nonneg]
      calc ∫⁻ ω, ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂((optCoup (succConfig π h ω)).map (pairMap ω))
            ∂J.tableProductMeasure
        _ ≤ ∫⁻ _ : S → (A → Set.Icc (0 : ℝ) 1 × S),
              ENNReal.ofReal (J.discount * dist η ζ) ^ p.toReal ∂J.tableProductMeasure :=
            lintegral_mono hpoint_ω
        _ = ENNReal.ofReal (J.discount * dist η ζ) ^ p.toReal := by simp
    have hW_rpow :=
      (TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist hp0 hp hΛ_coup).trans hcost
    exact (ENNReal.rpow_le_rpow_iff hpr).mp hW_rpow
  rw [TauCeti.WassersteinSpace.dist_def]
  have hcoe_η : (((J.configBellmanOp hp π η).1 h :
      ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
      Measure (Fin (Fintype.card A) → ℝ)) = J.configBellmanMeasure π η.1 h :=
    congr_arg (fun ρ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ) ↦
      (ρ : Measure (Fin (Fintype.card A) → ℝ))) (TauCeti.WassersteinSpace.coe_mk _ _)
  have hcoe_ζ : (((J.configBellmanOp hp π ζ).1 h :
      ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
      Measure (Fin (Fintype.card A) → ℝ)) = J.configBellmanMeasure π ζ.1 h :=
    congr_arg (fun ρ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ) ↦
      (ρ : Measure (Fin (Fintype.card A) → ℝ))) (TauCeti.WassersteinSpace.coe_mk _ _)
  rw [hcoe_η, hcoe_ζ, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg J.discount_nonneg dist_nonneg)]
  have hne_top : TauCeti.wassersteinEDist p
      (J.configBellmanMeasure π η.1 h) (J.configBellmanMeasure π ζ.1 h) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW_goal
  rwa [ENNReal.ofReal_toReal hne_top]

omit [Nonempty S] [Nonempty A] in
/-- `J.configBellmanOp hp π` is a $\gamma$-contraction on $(\mathcal{E}_p, D_p)$
(`prop:contraction`, `tmlr.tex:206-210`). -/
lemma contractingWith_configBellmanOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : JMDP S A)
    (π : S → A) :
    ContractingWith ⟨J.discount, J.discount_nonneg⟩ (J.configBellmanOp hp π) :=
  ⟨J.discount_lt_one, LipschitzWith.of_dist_le_mul (J.dist_configBellmanOp_le hp π)⟩

/-- Fixed-policy joint return family $\eta^\pi_{\mathcal{H}} \in \mathcal{E}_p$
(`tmlr.tex:192`, `253`), the unique fixed point of $\mathcal{T}^\pi$ on $\mathcal{E}_p$. -/
def fixedPolicyFamily {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : JMDP S A) (π : S → A) :
    MarginalConsistentFamily S A p :=
  have : Nonempty (MarginalConsistentFamily S A p) :=
    ⟨Papers.arxiv_2608_22765.defaultMarginalConsistentFamily p⟩
  have : CompleteSpace (MarginalConsistentFamily S A p) :=
    completeSpace_marginalConsistentFamily (S := S) (A := A) p
  (J.contractingWith_configBellmanOp hp π).fixedPoint (J.configBellmanOp hp π)

omit [Nonempty S] [Nonempty A] in
/-- `fixedPolicyFamily` satisfies $\mathcal{T}^\pi \eta^\pi_{\mathcal{H}} = \eta^\pi_{\mathcal{H}}$
(`tmlr.tex:192`). -/
@[simp] lemma configBellmanOp_fixedPolicyFamily {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : JMDP S A) (π : S → A) :
    J.configBellmanOp hp π (J.fixedPolicyFamily hp π) = J.fixedPolicyFamily hp π := by
  have : Nonempty (MarginalConsistentFamily S A p) :=
    ⟨Papers.arxiv_2608_22765.defaultMarginalConsistentFamily p⟩
  have : CompleteSpace (MarginalConsistentFamily S A p) :=
    completeSpace_marginalConsistentFamily (S := S) (A := A) p
  exact (J.contractingWith_configBellmanOp hp π).fixedPoint_isFixedPt

omit [Nonempty S] [Nonempty A] in
/-- Uniqueness of $\eta^\pi_{\mathcal{H}} \in \mathcal{E}_p$ (`tmlr.tex:253`). -/
lemma fixedPolicyFamily_unique {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : JMDP S A)
    (π : S → A) {η : MarginalConsistentFamily S A p}
    (hη : J.configBellmanOp hp π η = η) :
    η = J.fixedPolicyFamily hp π := by
  have : Nonempty (MarginalConsistentFamily S A p) :=
    ⟨Papers.arxiv_2608_22765.defaultMarginalConsistentFamily p⟩
  have : CompleteSpace (MarginalConsistentFamily S A p) :=
    completeSpace_marginalConsistentFamily (S := S) (A := A) p
  exact (J.contractingWith_configBellmanOp hp π).fixedPoint_unique hη

end ConfigBellman

end JMDP

end Papers.arxiv_2608_22765
