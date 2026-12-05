module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14297.MixedGradient

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.WithDensity

/-!
# Fully Stochastic Hybrid Policies and Ionescu-Tulcea Trajectory Tower (Appendix B.4)

Constructs the stochastic continuous policy density, joint policy density, Ionescu-Tulcea
trajectory kernel `sfTrajMeasure`, finite-prefix density factorization, and Markov tower property
underlying Appendix B.4 (`\label{appendix:sf-estimator}`, `\label{eq:sf-gradient}`) of Alvo,
Russo, and Kanoria (`arXiv:2605.14297v1`).

## Main declarations

- `Papers.«arxiv-2605.14297».StochasticContPolicy`,
  `Papers.«arxiv-2605.14297».ParamStochasticHybridPolicy`,
  `Papers.«arxiv-2605.14297».stochasticJointDensity`: stochastic continuous and hybrid policies.
- `Papers.«arxiv-2605.14297».sfTrajMeasure`, `Papers.«arxiv-2605.14297».sfValueFn`,
  `Papers.«arxiv-2605.14297».sfActionValueFn`, `Papers.«arxiv-2605.14297».sfObjectiveJ`:
  Ionescu-Tulcea trajectory measure and value functions.
- `Papers.«arxiv-2605.14297».sfTrajMeasure_map_prefix`,
  `Papers.«arxiv-2605.14297».markov_tower_sfTrajMeasure`: prefix density law and Markov tower
  identity.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
Appendix B.4 (`\label{appendix:sf-estimator}`, `\label{eq:sf-gradient}`, lines 1424--1456).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function InnerProductSpace MeasureTheory Preorder ProbabilityTheory Set
open TopologicalSpace
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

private abbrev SfSt (dS : ℕ) := EuclideanSpace ℝ (Fin dS)
private abbrev SfZ (p : ℕ) (X Ξ : Type*) := (X × EuclideanSpace ℝ (Fin p)) × Ξ

/-! ### 1. Fully Stochastic Hybrid Policies and Ionescu-Tulcea Trajectory Law (Appendix B.4) -/

section SFModel
variable {Φ K : Type*} {dS p : ℕ} {X Ξ : Type*}

/-- Stochastic continuous policy $\pi^{\mathcal{B}}(b \mid s, x)$ given by a nonnegative jointly
measurable conditional Lebesgue density $p(s, x, b)$ on $\mathbb{R}^p$. -/
@[ext]
structure StochasticContPolicy (dS p : ℕ) (X : Type*) where
  /-- Conditional Lebesgue density $p(s, x, b)$ over continuous actions $b \in \mathbb{R}^p$. -/
  density : EuclideanSpace ℝ (Fin dS) → X → EuclideanSpace ℝ (Fin p) → ℝ
  density_nonneg : ∀ s x b, 0 ≤ density s x b
  lintegral_density_eq_one : ∀ s x, ∫⁻ b, ENNReal.ofReal (density s x b) ∂volume = 1
  measurable_density : ∀ x, Measurable
    (fun sb : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) ↦ density sb.1 x sb.2)

/-- Parameterized fully stochastic hybrid policy
$\pi_\theta((x, b) \mid s) = \pi^{\mathcal{X}}_\phi(x \mid s)\, p_\kappa(b \mid s, x)$. -/
structure ParamStochasticHybridPolicy (Φ K : Type*) (dS p : ℕ) (X : Type*) [Fintype X] where
  /-- Parameterized discrete action policy $\pi^{\mathcal{X}}_\phi$. -/
  disc : Φ → DiscretePolicy dS X
  /-- Parameterized conditional continuous action density $p_\kappa$. -/
  cont : K → StochasticContPolicy dS p X

/-- Joint hybrid policy density $\pi_\theta((x, b) \mid s) = \pi^{\mathcal{X}}_\phi(x \mid s)\,
p_\kappa(b \mid s, x)$ (`\label{appendix:sf-estimator}`, lines 1435--1439). -/
def stochasticJointDensity [Fintype X] (P : ParamStochasticHybridPolicy Φ K dS p X)
    (θ : Φ × K) (s : EuclideanSpace ℝ (Fin dS)) (a : X × EuclideanSpace ℝ (Fin p)) : ℝ :=
  (P.disc θ.1).prob s a.1 * (P.cont θ.2).density s a.1 a.2
@[simp] lemma stochasticJointDensity_apply [Fintype X]
    (P : ParamStochasticHybridPolicy Φ K dS p X) (θ : Φ × K)
    (s : EuclideanSpace ℝ (Fin dS)) (a : X × EuclideanSpace ℝ (Fin p)) :
    stochasticJointDensity P θ s a =
      (P.disc θ.1).prob s a.1 * (P.cont θ.2).density s a.1 a.2 := by rfl

lemma measurable_sfCase {α β : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    {xof : α → X} (hx : Measurable xof) {g : X → α → β} (hg : ∀ x, Measurable (g x)) :
    Measurable (fun a ↦ g (xof a) a) := by
  classical
  let _ := Fintype.ofFinite X
  rw [show (fun a ↦ g (xof a) a) =
      fun a ↦ ∑ x : X, (if xof a = x then (1 : ℝ) else 0) • g x a from funext fun _ ↦ by simp]
  exact Finset.measurable_sum Finset.univ fun x _ ↦
    (Measurable.ite (hx (measurableSet_singleton x)) measurable_const measurable_const).smul (hg x)

private lemma measurable_jointDensity [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X) :
    Measurable (Function.uncurry fun (s : SfSt dS) (a : X × EuclideanSpace ℝ (Fin p)) ↦
      Real.toNNReal (πX.prob s a.1 * πB.density s a.1 a.2)) :=
  (measurable_sfCase (measurable_fst.comp measurable_snd) fun x ↦
    ((πX.measurable_prob x).comp measurable_fst).mul ((πB.measurable_density x).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).real_toNNReal

private abbrev sfTrajCoord.{u, v} (dS p : ℕ) (X : Type u) (Ξ : Type v) : ℕ → Type (max u v)
  | 0 => ULift.{max u v, 0} (SfSt dS)
  | _ + 1 => SfZ p X Ξ
private instance instMeasurableSfTrajCoord.{u, v} (dS p : ℕ) (X : Type u) (Ξ : Type v)
    [MeasurableSpace X] [MeasurableSpace Ξ] (n : ℕ) : MeasurableSpace (sfTrajCoord dS p X Ξ n) :=
  match n with
  | 0 => inferInstanceAs (MeasurableSpace (ULift.{max u v, 0} (SfSt dS)))
  | _ + 1 => inferInstanceAs (MeasurableSpace (SfZ p X Ξ))
private def sfInitCoord (dS p : ℕ) (X Ξ : Type*) (s₀ : SfSt dS) :
    Π i : Finset.Iic 0, sfTrajCoord dS p X Ξ i.1
  | ⟨0, _⟩ => ULift.up s₀
  | ⟨k + 1, hk⟩ => absurd (Finset.mem_Iic.1 hk) (Nat.not_succ_le_zero k)
private lemma measurable_sfInitCoord (dS p : ℕ) (X Ξ : Type*) [MeasurableSpace X]
    [MeasurableSpace Ξ] : Measurable (sfInitCoord dS p X Ξ) :=
  Measurable.of_eval fun ⟨i, hi⟩ ↦ match i, hi with
    | 0, _ => MeasurableEquiv.ulift.symm.measurable
    | _ + 1, hk => absurd (Finset.mem_Iic.1 hk) (Nat.not_succ_le_zero _)

section KernelSetup
variable [MeasurableSpace Ξ] (M : HybridMDP dS p X Ξ)

/-- Realized state $s_t$ along a fully stochastic trajectory. -/
def sfTrajState (s₀ : EuclideanSpace ℝ (Fin dS))
    (ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) : ℕ → EuclideanSpace ℝ (Fin dS)
  | 0 => s₀
  | t + 1 => M.step (sfTrajState s₀ ω t) (ω t).1 (ω t).2
@[simp] lemma sfTrajState_zero (s₀ : EuclideanSpace ℝ (Fin dS))
    (ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) : sfTrajState M s₀ ω 0 = s₀ := by rfl
@[simp] lemma sfTrajState_succ (s₀ : EuclideanSpace ℝ (Fin dS))
    (ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) (t : ℕ) :
    sfTrajState M s₀ ω (t + 1) = M.step (sfTrajState M s₀ ω t) (ω t).1 (ω t).2 := by rfl

/-- Realized per-period cost $c(s_t, a_t, \xi_t)$ along a fully stochastic trajectory $\omega$. -/
def sfStepCost (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ)
    (t : ℕ) : ℝ := M.cost (sfTrajState M s₀ ω t) (ω t).1 (ω t).2
@[simp] lemma sfStepCost_apply (s₀ : EuclideanSpace ℝ (Fin dS))
    (ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) (t : ℕ) :
    sfStepCost M s₀ ω t = M.cost (sfTrajState M s₀ ω t) (ω t).1 (ω t).2 := by rfl

/-- Finite-prefix state evaluation $s_u$ ($0 \le u \le t$) from sampled history $q$. -/
def sfPrefixState (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ}
    (q : Fin t → (X × EuclideanSpace ℝ (Fin p)) × Ξ) : ∀ u : ℕ, u ≤ t → EuclideanSpace ℝ (Fin dS)
  | 0, _ => s₀
  | u + 1, hu => M.step (sfPrefixState s₀ q u (Nat.le_of_succ_le hu)) (q ⟨u, hu⟩).1 (q ⟨u, hu⟩).2
@[simp] lemma sfPrefixState_zero (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ}
    (q : Fin t → (X × EuclideanSpace ℝ (Fin p)) × Ξ) (h0 : 0 ≤ t) :
    sfPrefixState M s₀ q 0 h0 = s₀ := by rfl
@[simp] lemma sfPrefixState_succ (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ}
    (q : Fin t → (X × EuclideanSpace ℝ (Fin p)) × Ξ) (u : ℕ) (hu : u + 1 ≤ t) :
    sfPrefixState M s₀ q (u + 1) hu = M.step
      (sfPrefixState M s₀ q u (Nat.le_of_succ_le hu)) (q ⟨u, hu⟩).1 (q ⟨u, hu⟩).2 := by rfl

lemma sfPrefixState_eq_sfTrajState (s₀ : EuclideanSpace ℝ (Fin dS))
    (ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) {t : ℕ} :
    ∀ (u : ℕ) (hu : u ≤ t), sfPrefixState M s₀ (fun k : Fin t ↦ ω k.1) u hu = sfTrajState M s₀ ω u
  | 0, _ => rfl
  | u + 1, hu => by rw [sfPrefixState_succ, sfPrefixState_eq_sfTrajState s₀ ω u _]; rfl
private lemma sfPrefixState_congr {s₀ s₁ : SfSt dS} (hs : s₀ = s₁) {t₁ t₂ : ℕ}
    {q₁ : Fin t₁ → SfZ p X Ξ} {q₂ : Fin t₂ → SfZ p X Ξ} : ∀ (u : ℕ) (h₁ : u ≤ t₁) (h₂ : u ≤ t₂),
    (∀ (k : ℕ) (hk₁ : k < t₁) (hk₂ : k < t₂), k < u → q₁ ⟨k, hk₁⟩ = q₂ ⟨k, hk₂⟩) →
    sfPrefixState M s₀ q₁ u h₁ = sfPrefixState M s₁ q₂ u h₂
  | 0, _, _, _ => hs
  | u + 1, h₁, h₂, hq => by
    rw [sfPrefixState_succ, sfPrefixState_succ,
      sfPrefixState_congr hs u _ _ (fun k hk₁ hk₂ hk ↦ hq k hk₁ hk₂ (Nat.lt_succ_of_lt hk)),
      hq u h₁ h₂ (Nat.lt_succ_self u)]
private lemma sfPrefixState_snoc_le (s₀ : SfSt dS) {m : ℕ} (q₀ : Fin m → SfZ p X Ξ)
    (qLast : SfZ p X Ξ) (u : ℕ) (hu : u ≤ m) :
    sfPrefixState M s₀ (Fin.snoc (α := fun _ ↦ SfZ p X Ξ) q₀ qLast) u (hu.trans (Nat.le_succ m)) =
      sfPrefixState M s₀ q₀ u hu :=
  sfPrefixState_congr M rfl u _ _ fun k _ hk₂ _ ↦
    @Fin.snoc_castSucc m (fun _ ↦ SfZ p X Ξ) qLast q₀ ⟨k, hk₂⟩
private lemma sfPrefixState_add (s₀ : SfSt dS) {a b : ℕ} (q : Fin (a + b) → SfZ p X Ξ) :
    ∀ (k : ℕ) (hk : k ≤ b), sfPrefixState M s₀ q (a + k) (by omega) = sfPrefixState M
      (sfPrefixState M s₀ (fun i : Fin a ↦ q ⟨i.1, by omega⟩) a le_rfl)
      (fun j : Fin b ↦ q ⟨a + j.1, by omega⟩) k hk
  | 0, _ => sfPrefixState_congr M rfl a _ le_rfl fun _ _ _ _ ↦ rfl
  | k + 1, hk => by
    have hsucc : sfPrefixState M s₀ q (a + (k + 1)) (by omega) =
        M.step (sfPrefixState M s₀ q (a + k) (by omega))
          (q ⟨a + k, by omega⟩).1 (q ⟨a + k, by omega⟩).2 := by
      have h0 := sfPrefixState_succ M s₀ q (a + k) (by omega)
      have h1 := sfPrefixState_congr M (s₀ := s₀) (s₁ := s₀) rfl (a + k + 1) (by omega)
        (by omega) (q₁ := q) (q₂ := q) (fun _ _ _ _ ↦ rfl)
      rw [← h1] at h0; exact h0
    rw [hsucc, sfPrefixState_succ, sfPrefixState_add s₀ q k (Nat.le_of_succ_le hk)]

private def sfHistTerminalState {n : ℕ}
    (u : Π i : Finset.Iic n, sfTrajCoord dS p X Ξ i.1) : SfSt dS :=
  sfPrefixState M (u ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩).down
    (fun k : Fin n ↦ u ⟨k.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt k.2)⟩) n le_rfl

section MeasurableFinite
variable [MeasurableSpace X]

/-- Base single-step reference measure `((count × volume) × μ_ξ)` for stochastic trajectories. -/
def sfBaseStep (p : ℕ) (M : HybridMDP dS p X Ξ) :
    Measure ((X × EuclideanSpace ℝ (Fin p)) × Ξ) :=
  ((Measure.count : Measure X).prod volume).prod M.noiseLaw
lemma sfBaseStep_def (p : ℕ) (M : HybridMDP dS p X Ξ) :
    sfBaseStep p M = ((Measure.count : Measure X).prod volume).prod M.noiseLaw := by rfl

section FiniteOps
variable [Finite X] [DiscreteMeasurableSpace X]

lemma measurable_sfPrefixState {t : ℕ} : ∀ (u : ℕ) (hu : u ≤ t),
    Measurable (fun p : EuclideanSpace ℝ (Fin dS) ×
      (Fin t → (X × EuclideanSpace ℝ (Fin p)) × Ξ) ↦ sfPrefixState M p.1 p.2 u hu)
  | 0, _ => measurable_fst
  | u + 1, hu =>
    have hqt := (measurable_pi_apply (⟨u, hu⟩ : Fin t)).comp
      (measurable_snd (α := SfSt dS) (β := Fin t → SfZ p X Ξ))
    measurable_sfCase (measurable_fst.comp (measurable_fst.comp hqt)) fun x ↦
      (M.measurable_step x).comp (((measurable_sfPrefixState u (Nat.le_of_succ_le hu)).prodMk
        (measurable_snd.comp (measurable_fst.comp hqt))).prodMk (measurable_snd.comp hqt))

lemma measurable_sfTrajState : ∀ t : ℕ, Measurable (fun p :
    EuclideanSpace ℝ (Fin dS) × (ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) ↦
      sfTrajState M p.1 p.2 t)
  | 0 => measurable_fst
  | t + 1 =>
    have hwt := (measurable_pi_apply t).comp (measurable_snd (α := SfSt dS) (β := ℕ → SfZ p X Ξ))
    measurable_sfCase (measurable_fst.comp (measurable_fst.comp hwt)) fun x ↦
      (M.measurable_step x).comp (((measurable_sfTrajState t).prodMk
        (measurable_snd.comp (measurable_fst.comp hwt))).prodMk (measurable_snd.comp hwt))

lemma measurable_sfStepCost (t : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin dS) ×
      (ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) ↦ sfStepCost M p.1 p.2 t) :=
  have hwt := (measurable_pi_apply t).comp (measurable_snd (α := SfSt dS) (β := ℕ → SfZ p X Ξ))
  measurable_sfCase (measurable_fst.comp (measurable_fst.comp hwt)) fun x ↦
    (M.measurable_cost x).comp (((measurable_sfTrajState M t).prodMk
      (measurable_snd.comp (measurable_fst.comp hwt))).prodMk (measurable_snd.comp hwt))

private lemma measurable_sfHistTerminalState (n : ℕ) :
    Measurable (sfHistTerminalState M (n := n)) :=
  (measurable_sfPrefixState M n le_rfl).comp ((MeasurableEquiv.ulift.measurable.comp
    (measurable_pi_apply (⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ : Finset.Iic n))).prodMk
    (Measurable.of_eval fun k ↦ measurable_pi_apply (⟨k.1 + 1,
      Finset.mem_Iic.2 (Nat.succ_le_of_lt k.2)⟩ : Finset.Iic n)))

instance instSigmaFiniteSfBaseStep : SigmaFinite (sfBaseStep p M) := by
  have : SigmaFinite (Measure.count : Measure X) :=
    let _ := Fintype.ofFinite X
    Measure.sigmaFinite_of_countable (Set.to_countable ({Set.univ} : Set (Set X)))
      (fun _ hs ↦ by
        rw [Set.mem_singleton_iff.1 hs, Measure.count_apply_finite Set.univ Set.finite_univ]
        exact ENNReal.natCast_lt_top _) (by simp)
  unfold sfBaseStep; infer_instance

end FiniteOps
end MeasurableFinite

section MeasurableSF
variable [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Single-period transition kernel for $(x_t, b_t, \xi_t)$ given $s_t$. -/
def sfStepKernel (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X) :
    Kernel (EuclideanSpace ℝ (Fin dS)) ((X × EuclideanSpace ℝ (Fin p)) × Ξ) :=
  (Kernel.withDensity (Kernel.const _ ((Measure.count : Measure X).prod volume))
      (fun s a ↦ (Real.toNNReal (πX.prob s a.1 * πB.density s a.1 a.2) : ℝ≥0∞))) ×ₖ
    Kernel.const _ M.noiseLaw

private lemma sfStepKernel_eq_prod (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s : SfSt dS) : sfStepKernel M πX πB s =
    (((Measure.count : Measure X).prod volume).withDensity
      (fun a ↦ (Real.toNNReal (πX.prob s a.1 * πB.density s a.1 a.2) : ℝ≥0∞))).prod M.noiseLaw := by
  rw [sfStepKernel, Kernel.prod_apply, Kernel.withDensity_apply _
    (measurable_jointDensity πX πB).coe_nnreal_ennreal, Kernel.const_apply, Kernel.const_apply]

lemma lintegral_sfStepKernel (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) {f : (X × EuclideanSpace ℝ (Fin p)) × Ξ → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ z, f z ∂(sfStepKernel M πX πB s) =
      ∫⁻ z, ENNReal.ofReal (πX.prob s z.1.1 * πB.density s z.1.1 z.1.2) * f z
        ∂(((Measure.count : Measure X).prod volume).prod M.noiseLaw) := by
  let w : X × EuclideanSpace ℝ (Fin p) → ℝ≥0∞ := fun a ↦
    (Real.toNNReal (πX.prob s a.1 * πB.density s a.1 a.2) : ℝ≥0∞)
  have hm : Measurable w := ((measurable_jointDensity πX πB).coe_nnreal_ennreal).comp
    ((measurable_const (a := s)).prodMk measurable_id)
  have hm_prod : Measurable (fun z : SfZ p X Ξ ↦ w z.1 * f z) :=
    (hm.comp measurable_fst).mul hf
  rw [sfStepKernel_eq_prod, MeasureTheory.lintegral_prod _ hf.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hm hf.lintegral_prod_right']
  have hr : (∫⁻ a, ((w a) * ∫⁻ b, f (a, b) ∂M.noiseLaw)
      ∂((Measure.count : Measure X).prod volume)) =
      ∫⁻ a, ∫⁻ b, w a * f (a, b) ∂M.noiseLaw ∂((Measure.count : Measure X).prod volume) :=
    lintegral_congr fun a ↦ (lintegral_const_mul _ (hf.comp (measurable_const.prodMk
      measurable_id))).symm
  change (∫⁻ a, w a * ∫⁻ b, f (a, b) ∂M.noiseLaw ∂((Measure.count : Measure X).prod volume)) = _
  rw [hr, ← MeasureTheory.lintegral_prod _ hm_prod.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  dsimp only [w]
  rw [ENNReal.ofReal]

instance instIsMarkovKernelSfStepKernel (πX : DiscretePolicy dS X)
    (πB : StochasticContPolicy dS p X) : IsMarkovKernel (sfStepKernel M πX πB) where
  isProbabilityMeasure s := by
    constructor; rw [← lintegral_one, lintegral_sfStepKernel M πX πB s measurable_const]
    have hx_m : Measurable (fun a : X × EuclideanSpace ℝ (Fin p) ↦
        ENNReal.ofReal (πX.prob s a.1 * πB.density s a.1 a.2)) :=
      (measurable_sfCase measurable_fst fun x ↦ measurable_const.mul
        ((πB.measurable_density x).comp (measurable_const.prodMk measurable_snd))).ennreal_ofReal
    simp_rw [mul_one]
    have hl_eq : ∫⁻ z : SfZ p X Ξ, ENNReal.ofReal (πX.prob s z.1.1 * πB.density s z.1.1 z.1.2)
        ∂(((Measure.count : Measure X).prod volume).prod M.noiseLaw) =
        ∫⁻ z : (X × EuclideanSpace ℝ (Fin p)) × Ξ,
          ((fun a : X × EuclideanSpace ℝ (Fin p) ↦
            ENNReal.ofReal (πX.prob s a.1 * πB.density s a.1 a.2)) ∘ Prod.fst) z
        ∂(((Measure.count : Measure X).prod volume).prod M.noiseLaw) := rfl
    rw [hl_eq, MeasureTheory.lintegral_prod _ (hx_m.comp measurable_fst).aemeasurable]
    simp_rw [Function.comp_apply, lintegral_const, measure_univ, mul_one]
    rw [MeasureTheory.lintegral_prod _ hx_m.aemeasurable, lintegral_count, tsum_fintype]
    have hx : ∀ x : X, (∫⁻ b : EuclideanSpace ℝ (Fin p),
        ENNReal.ofReal (πX.prob s x * πB.density s x b) ∂volume) = ENNReal.ofReal (πX.prob s x) :=
      fun x ↦ by
        simp_rw [ENNReal.ofReal_mul (πX.prob_nonneg s x)]
        have hdm : Measurable (fun b : EuclideanSpace ℝ (Fin p) ↦
            ENNReal.ofReal (πB.density s x b)) :=
          ((πB.measurable_density x).comp ((measurable_const (a := s)).prodMk
            measurable_id)).ennreal_ofReal
        rw [MeasureTheory.lintegral_const_mul _ hdm, πB.lintegral_density_eq_one s x, mul_one]
    simp_rw [hx, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ πX.prob_nonneg s x),
      πX.prob_sum_one s, ENNReal.ofReal_one]

private def sfHistStepKernels (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (n : ℕ) :
    Kernel (Π i : Finset.Iic n, sfTrajCoord dS p X Ξ i.1) (sfTrajCoord dS p X Ξ (n + 1)) :=
  (sfStepKernel M πX πB).comap (sfHistTerminalState M (n := n)) (measurable_sfHistTerminalState M n)
private instance instIsMarkovSfHistStepKernels (πX : DiscretePolicy dS X)
    (πB : StochasticContPolicy dS p X) (n : ℕ) : IsMarkovKernel (sfHistStepKernels M πX πB n) := by
  unfold sfHistStepKernels; infer_instance

/-- Infinite-horizon Markov trajectory kernel for a fully stochastic hybrid policy. -/
def sfTrajKernel (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X) :
    Kernel (EuclideanSpace ℝ (Fin dS)) (ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) :=
  ((Kernel.traj (sfHistStepKernels M πX πB) 0).comap
    (sfInitCoord dS p X Ξ) (measurable_sfInitCoord dS p X Ξ)).map (fun y t ↦ y (t + 1))
instance instIsMarkovKernelSfTrajKernel (πX : DiscretePolicy dS X)
    (πB : StochasticContPolicy dS p X) : IsMarkovKernel (sfTrajKernel M πX πB) := by
  unfold sfTrajKernel
  exact Kernel.IsMarkovKernel.map _ (Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1))

/-- Infinite-horizon trajectory law $\mathbb{P}_{(\pi^{\mathcal{X}}, \pi^{\mathcal{B}})}$ over
$\mathbb{N} \to (X \times \mathbb{R}^p) \times \Xi$ starting from $s_0$. -/
def sfTrajMeasure (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) : Measure (ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) :=
  sfTrajKernel M πX πB s₀
lemma sfTrajMeasure_def (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    sfTrajMeasure M πX πB s₀ = sfTrajKernel M πX πB s₀ := by rfl
instance instIsProbabilityMeasureSfTrajMeasure (πX : DiscretePolicy dS X)
    (πB : StochasticContPolicy dS p X) (s₀ : EuclideanSpace ℝ (Fin dS)) :
    IsProbabilityMeasure (sfTrajMeasure M πX πB s₀) := by
  rw [sfTrajMeasure_def]; infer_instance

/-- Discounted infinite-horizon state-value function $V_\pi^{\mathrm{SF}}(s_0)$. -/
def sfValueFn (γ : ℝ) (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) : ℝ :=
  ∫ ω, (∑' t : ℕ, γ ^ t * sfStepCost M s₀ ω t) ∂(sfTrajMeasure M πX πB s₀)
lemma sfValueFn_def (γ : ℝ) (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) : sfValueFn M γ πX πB s₀ =
    ∫ ω, (∑' t : ℕ, γ ^ t * sfStepCost M s₀ ω t) ∂(sfTrajMeasure M πX πB s₀) := by rfl

/-- Action-value function $Q_\pi^{\mathrm{SF}}(s, a) = \int_\Xi (c(s, a, \xi) +
\gamma V_\pi^{\mathrm{SF}}(f(s, a, \xi)))\,d\mu_\xi(\xi)$ under a fully stochastic policy. -/
def sfActionValueFn (γ : ℝ) (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (a : X × EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ ξ, (M.cost s a ξ + γ * sfValueFn M γ πX πB (M.step s a ξ)) ∂M.noiseLaw
lemma sfActionValueFn_def (γ : ℝ) (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) (a : X × EuclideanSpace ℝ (Fin p)) :
    sfActionValueFn M γ πX πB s a =
      ∫ ξ, (M.cost s a ξ + γ * sfValueFn M γ πX πB (M.step s a ξ)) ∂M.noiseLaw := by rfl

/-- Fully stochastic discounted objective $J_{\mathrm{SF}}(\theta)$ (`\label{eq:sf-gradient}`). -/
def sfObjectiveJ (P : ParamStochasticHybridPolicy Φ K dS p X) (M : HybridMDP dS p X Ξ) (γ : ℝ)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (θ : Φ × K) : ℝ :=
  sfValueFn M γ (P.disc θ.1) (P.cont θ.2) s₀
@[simp] lemma sfObjectiveJ_apply (P : ParamStochasticHybridPolicy Φ K dS p X)
    (M : HybridMDP dS p X Ξ) (γ : ℝ) (s₀ : EuclideanSpace ℝ (Fin dS)) (θ : Φ × K) :
    sfObjectiveJ P M γ s₀ θ = sfValueFn M γ (P.disc θ.1) (P.cont θ.2) s₀ := by rfl

/-! ### 2. Finite-Prefix Law, Value Expansion, and Markov Tower for `sfTrajMeasure` -/

/-- Length-$t$ prefix joint density $\prod_{u=0}^{t-1} \pi^{\mathcal{X}}(x_u \mid s_u)\,
p(s_u, x_u, b_u)$ wrt the $t$-fold reference measure `(sfBaseStep p M)^t`. -/
def sfPrefixDensity (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ}
    (q : Fin t → (X × EuclideanSpace ℝ (Fin p)) × Ξ) : ℝ :=
  ∏ u : Fin t, πX.prob (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 *
    πB.density (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2
omit [MeasurableSpace X] [DiscreteMeasurableSpace X] in
lemma sfPrefixDensity_def (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ}
    (q : Fin t → (X × EuclideanSpace ℝ (Fin p)) × Ξ) :
    sfPrefixDensity M πX πB s₀ q =
      ∏ u : Fin t, πX.prob (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 *
        πB.density (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2 := by rfl
omit [MeasurableSpace X] [DiscreteMeasurableSpace X] in
lemma sfPrefixDensity_nonneg (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ}
    (q : Fin t → (X × EuclideanSpace ℝ (Fin p)) × Ξ) : 0 ≤ sfPrefixDensity M πX πB s₀ q :=
  Finset.prod_nonneg fun _ _ ↦ mul_nonneg (πX.prob_nonneg _ _) (πB.density_nonneg _ _ _)
omit [MeasurableSpace X] [DiscreteMeasurableSpace X] in
private lemma sfPrefixDensity_snoc (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : SfSt dS) {m : ℕ} (q : Fin m → SfZ p X Ξ) (z : SfZ p X Ξ) :
    sfPrefixDensity M πX πB s₀ (Fin.snoc q z) = sfPrefixDensity M πX πB s₀ q *
      (πX.prob (sfPrefixState M s₀ q m le_rfl) z.1.1 *
        πB.density (sfPrefixState M s₀ q m le_rfl) z.1.1 z.1.2) := by
  dsimp only [sfPrefixDensity]; rw [Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [show sfPrefixState M s₀ (Fin.snoc q z) (u.castSucc : Fin (m + 1)).1
        (Nat.le_of_lt u.castSucc.2) = sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2) from
      sfPrefixState_snoc_le M s₀ q z u.1 (Nat.le_of_lt u.2),
      @Fin.snoc_castSucc m (fun _ ↦ SfZ p X Ξ) z q u]
  · rw [show sfPrefixState M s₀ (Fin.snoc q z) (Fin.last m).1 (Nat.le_of_lt (Fin.last m).2) =
        sfPrefixState M s₀ q m le_rfl from sfPrefixState_snoc_le M s₀ q z m le_rfl,
      @Fin.snoc_last m (fun _ ↦ SfZ p X Ξ) z q]
lemma measurable_sfPrefixDensity (πX : DiscretePolicy dS X)
    (πB : StochasticContPolicy dS p X) (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) :
    Measurable (sfPrefixDensity M πX πB s₀ (t := t)) :=
  Finset.measurable_prod Finset.univ fun u _ ↦ by
    have hst := (measurable_sfPrefixState M u.1 (Nat.le_of_lt u.2)).comp
      ((measurable_const (a := s₀)).prodMk measurable_id)
    have ha := measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin t ↦ SfZ p X Ξ) u)
    exact measurable_sfCase (measurable_fst.comp ha) fun x ↦
      ((πX.measurable_prob x).comp hst).mul
        ((πB.measurable_density x).comp (hst.prodMk (measurable_snd.comp ha)))

private lemma lintegral_pi_snoc {α : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
    {m : ℕ} {F : (Fin (m + 1) → α) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q : Fin (m + 1) → α, F q ∂(Measure.pi fun _ ↦ ν) =
      ∫⁻ q₀ : Fin m → α, ∫⁻ z : α, F (Fin.snoc q₀ z) ∂ν ∂(Measure.pi fun _ ↦ ν) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) (Fin.last m)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ ↦ ν) (Fin.last m)).symm
  have he : ∀ q₀ z, e (z, q₀) = Fin.snoc q₀ z := fun q₀ z ↦ by
    funext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding F]
  change ∫⁻ pr, (F ∘ e) pr ∂(ν.prod (Measure.pi fun _ ↦ ν)) = _
  rw [MeasureTheory.lintegral_prod_symm _ (hF.comp e.measurable).aemeasurable]
  exact lintegral_congr fun q₀ ↦ lintegral_congr fun z ↦ by simp [he]

private lemma lintegral_sfTraj_prefix (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (m : ℕ) (x : Π i : Finset.Iic m, sfTrajCoord dS p X Ξ i.1) :
    ∀ (t : ℕ) {f : (Fin t → SfZ p X Ξ) → ℝ≥0∞}, Measurable f →
      ∫⁻ y, f (fun k : Fin t ↦ y (m + k.1 + 1))
        ∂(Kernel.traj (sfHistStepKernels M πX πB) m x) =
        ∫⁻ q : Fin t → SfZ p X Ξ,
          ENNReal.ofReal (sfPrefixDensity M πX πB (sfHistTerminalState M x) q) * f q
          ∂(Measure.pi (fun _ : Fin t ↦ sfBaseStep p M))
  | 0, f, _ => by
    rw [show (fun y : Π n, sfTrajCoord dS p X Ξ n ↦
          f (fun k : Fin 0 ↦ y (m + k.1 + 1))) =
        fun _ ↦ f default from funext fun _ ↦ congrArg f (Subsingleton.elim _ _),
      show (fun q : Fin 0 → SfZ p X Ξ ↦ ENNReal.ofReal (sfPrefixDensity M πX πB
        (sfHistTerminalState M x) q) * f q) = fun _ ↦ f default from
        funext fun q ↦ by simp [sfPrefixDensity, Subsingleton.elim q default],
      lintegral_const, measure_univ, mul_one, lintegral_const, Measure.pi_empty_univ, mul_one]
  | t + 1, f, hf => by
    let κ := sfHistStepKernels M πX πB; let s₀ := sfHistTerminalState M x
    let projQ : (Π i : Finset.Iic (m + t), sfTrajCoord dS p X Ξ i.1) → Fin t → SfZ p X Ξ :=
      fun u k ↦ u ⟨m + k.1 + 1, Finset.mem_Iic.2 (by omega)⟩
    have hprojQ_m : Measurable projQ := Measurable.of_eval fun k ↦
      measurable_pi_apply (⟨m + k.1 + 1, Finset.mem_Iic.2 (by omega)⟩ : Finset.Iic (m + t))
    have hsnoc_m : Measurable (fun pr : (Fin t → SfZ p X Ξ) × SfZ p X Ξ ↦
        Fin.snoc (α := fun _ ↦ SfZ p X Ξ) pr.1 pr.2) :=
      Measurable.of_eval fun k ↦ Fin.lastCases (by simpa [Fin.snoc] using measurable_snd)
        (fun i ↦ by simpa [Fin.snoc, Function.comp_def] using
          (measurable_pi_apply i).comp measurable_fst) k
    have hpair_m : Measurable (fun pr : (Π i : Finset.Iic (m + t), sfTrajCoord dS p X Ξ i.1) ×
        SfZ p X Ξ ↦ f (Fin.snoc (projQ pr.1) pr.2)) :=
      hf.comp (hsnoc_m.comp ((hprojQ_m.comp measurable_fst).prodMk measurable_snd))
    simp_rw [fun y : Π n, sfTrajCoord dS p X Ξ n ↦
        show f (fun k : Fin (t + 1) ↦ y (m + k.1 + 1)) =
          f (Fin.snoc (fun k : Fin t ↦ y (m + k.1 + 1)) (y ((m + t) + 1))) from by
      congr 1; funext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [Fin.snoc]
      · simp [Fin.snoc]]
    rw [show ∫⁻ y, f (Fin.snoc (fun k : Fin t ↦ y (m + k.1 + 1)) (y ((m + t) + 1)))
          ∂(Kernel.traj κ m x) =
        ∫⁻ pr, f (Fin.snoc (projQ pr.1) pr.2) ∂((Kernel.partialTraj κ m (m + t) x) ⊗ₘ
          (κ (m + t))) from by
      rw [Kernel.partialTraj_compProd_eq_map_traj (Nat.le_add_right m t),
        lintegral_map hpair_m ((measurable_frestrictLe (m + t)).prodMk
          (measurable_pi_apply ((m + t) + 1)))]; rfl,
      Measure.lintegral_compProd hpair_m]
    simp_rw [fun u ↦ show ∫⁻ z, f (Fin.snoc (projQ u) z) ∂(κ (m + t) u) =
        ∫⁻ z, ENNReal.ofReal (πX.prob (sfHistTerminalState M u) z.1.1 *
          πB.density (sfHistTerminalState M u) z.1.1 z.1.2) * f (Fin.snoc (projQ u) z)
          ∂(sfBaseStep p M) by
      simpa [κ, sfHistStepKernels, Kernel.comap_apply, sfBaseStep] using
        lintegral_sfStepKernel M πX πB (sfHistTerminalState M u)
          (hpair_m.comp (measurable_const.prodMk measurable_id))]
    let g : (Fin t → SfZ p X Ξ) → ℝ≥0∞ := fun q ↦ ∫⁻ z, ENNReal.ofReal
      (πX.prob (sfPrefixState M s₀ q t le_rfl) z.1.1 *
        πB.density (sfPrefixState M s₀ q t le_rfl) z.1.1 z.1.2) * f (Fin.snoc q z) ∂(sfBaseStep p M)
    have hjd := (measurable_jointDensity πX πB).coe_nnreal_ennreal
    have hgm : Measurable g :=
      ((hjd.comp (((measurable_sfPrefixState M t le_rfl).comp ((measurable_const (a := s₀)).prodMk
        measurable_fst)).prodMk (measurable_fst.comp measurable_snd))).mul
        (hf.comp hsnoc_m)).lintegral_prod_right'
    have hu_m : Measurable (fun u : Π i : Finset.Iic (m + t), sfTrajCoord dS p X Ξ i.1 ↦
        ∫⁻ z, ENNReal.ofReal (πX.prob (sfHistTerminalState M u) z.1.1 *
          πB.density (sfHistTerminalState M u) z.1.1 z.1.2) * f (Fin.snoc (projQ u) z)
          ∂(sfBaseStep p M)) :=
      ((hjd.comp (((measurable_sfHistTerminalState M (m + t)).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).mul hpair_m).lintegral_prod_right'
    have hmap_back : ∫⁻ u, (∫⁻ z, ENNReal.ofReal (πX.prob (sfHistTerminalState M u) z.1.1 *
          πB.density (sfHistTerminalState M u) z.1.1 z.1.2) * f (Fin.snoc (projQ u) z)
          ∂(sfBaseStep p M)) ∂(Kernel.partialTraj κ m (m + t) x) =
        ∫⁻ y, g (fun k : Fin t ↦ y (m + k.1 + 1)) ∂(Kernel.traj κ m x) := by
      rw [← Kernel.traj_map_frestrictLe_apply m (m + t) x,
        lintegral_map hu_m (measurable_frestrictLe (m + t))]
      change ∫⁻ a, ((fun u ↦ ∫⁻ z, ENNReal.ofReal (πX.prob (sfHistTerminalState M u) z.1.1 *
          πB.density (sfHistTerminalState M u) z.1.1 z.1.2) * f (Fin.snoc (projQ u) z)
          ∂(sfBaseStep p M)) ∘ frestrictLe (m + t)) a ∂(Kernel.traj κ m x) =
        ∫⁻ y, (g ∘ fun y (k : Fin t) ↦ y (m + k.1 + 1)) y ∂(Kernel.traj κ m x)
      rw [Kernel.lintegral_traj x (hu_m.comp (measurable_frestrictLe (m + t))),
        Kernel.lintegral_traj x (hgm.comp (Measurable.of_eval fun k ↦
          measurable_pi_apply (m + k.1 + 1)))]
      refine lintegral_congr fun y ↦ ?_; dsimp only [Function.comp_apply, g]
      have hst : sfHistTerminalState M (frestrictLe (m + t) (updateFinset y (Finset.Iic m) x)) =
          sfPrefixState M s₀ (projQ (frestrictLe (m + t) (updateFinset y (Finset.Iic m) x)))
            t le_rfl := by
        dsimp only [sfHistTerminalState, s₀]
        rw [sfPrefixState_add M _ _ t le_rfl]
        exact sfPrefixState_congr M
          (sfPrefixState_congr M (by simp [frestrictLe_apply, updateFinset]) m le_rfl le_rfl
            fun j hj₁ hj₂ _ ↦ by simp [frestrictLe_apply, updateFinset, hj₂])
          t le_rfl le_rfl fun k _ _ _ ↦ by simp only [projQ, frestrictLe_apply]
      have hproj_eq : projQ (frestrictLe (m + t) (updateFinset y (Finset.Iic m) x)) =
          fun k : Fin t ↦ updateFinset y (Finset.Iic m) x (m + k.1 + 1) :=
        funext fun k ↦ by simp only [projQ, frestrictLe_apply]
      rw [hst, hproj_eq]
    have hsnoc_int := lintegral_pi_snoc (sfBaseStep p M)
      ((measurable_sfPrefixDensity M πX πB s₀ (t + 1)).ennreal_ofReal.mul hf)
    rw [hmap_back, lintegral_sfTraj_prefix πX πB m x t hgm]
    refine Eq.trans ?_ hsnoc_int.symm
    refine lintegral_congr fun q ↦ ?_; dsimp only [g]
    have hfz_m : Measurable (fun z : SfZ p X Ξ ↦ ENNReal.ofReal
        (πX.prob (sfPrefixState M s₀ q t le_rfl) z.1.1 *
          πB.density (sfPrefixState M s₀ q t le_rfl) z.1.1 z.1.2) * f (Fin.snoc q z)) :=
      ((measurable_sfCase (measurable_fst.comp measurable_fst) fun a ↦ measurable_const.mul
        ((πB.measurable_density a).comp (measurable_const.prodMk
          (measurable_snd.comp measurable_fst)))).ennreal_ofReal).mul
        ((hf.comp hsnoc_m).comp (measurable_const.prodMk measurable_id))
    rw [← lintegral_const_mul _ hfz_m]
    refine lintegral_congr fun z ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sfPrefixDensity_nonneg _ _ _ _ _), sfPrefixDensity_snoc]

lemma sfTrajMeasure_map_prefix (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) :
    (sfTrajMeasure M πX πB s₀).map
        (fun ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ ↦ fun k : Fin t ↦ ω k.1) =
      (Measure.pi (fun _ : Fin t ↦ sfBaseStep p M)).withDensity
        (fun q ↦ ENNReal.ofReal (sfPrefixDensity M πX πB s₀ q)) := by
  have hproj : Measurable (fun ω : ℕ → SfZ p X Ξ ↦ fun k : Fin t ↦ ω k.1) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.1
  ext S hS
  have hind : Measurable (S.indicator (1 : (Fin t → SfZ p X Ξ) → ℝ≥0∞)) :=
    measurable_one.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS, lintegral_map hind hproj,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_sfPrefixDensity M πX πB s₀ t).ennreal_ofReal hind,
    sfTrajMeasure_def, sfTrajKernel, Kernel.map_apply _ (Measurable.of_eval fun m ↦
      measurable_pi_apply (m + 1)), Kernel.comap_apply]
  change ∫⁻ ω, (S.indicator (1 : (Fin t → SfZ p X Ξ) → ℝ≥0∞) ∘
      (fun ω : ℕ → SfZ p X Ξ ↦ fun k : Fin t ↦ ω k.1)) ω
      ∂((Kernel.traj (sfHistStepKernels M πX πB) 0 (sfInitCoord dS p X Ξ s₀)).map
        fun y t ↦ y (t + 1)) = _
  rw [lintegral_map (hind.comp hproj) (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1))]
  have hs0 : sfHistTerminalState M (sfInitCoord dS p X Ξ s₀) = s₀ := rfl
  have hpf := lintegral_sfTraj_prefix M πX πB 0 (sfInitCoord dS p X Ξ s₀) t hind
  rw [hs0] at hpf
  simp only [Function.comp_def, Pi.mul_apply] at hpf ⊢
  refine Eq.trans ?_ hpf
  refine lintegral_congr fun y ↦ congrArg (S.indicator 1) (funext fun k ↦ ?_)
  rw [Nat.zero_add]

lemma integral_sfTrajMeasure_prefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ)
    {g : (Fin t → (X × EuclideanSpace ℝ (Fin p)) × Ξ) → E}
    (hg : Integrable (fun q ↦ sfPrefixDensity M πX πB s₀ q • g q)
      (Measure.pi (fun _ : Fin t ↦ sfBaseStep p M))) :
    ∫ ω, g (fun k : Fin t ↦ ω k.1) ∂(sfTrajMeasure M πX πB s₀) =
      ∫ q, sfPrefixDensity M πX πB s₀ q • g q ∂(Measure.pi (fun _ : Fin t ↦ sfBaseStep p M)) := by
  have hproj : Measurable (fun ω : ℕ → SfZ p X Ξ ↦ fun k : Fin t ↦ ω k.1) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.1
  have hpush : Integrable g ((sfTrajMeasure M πX πB s₀).map (fun ω k ↦ ω k.1)) := by
    rw [sfTrajMeasure_map_prefix, integrable_withDensity_iff_integrable_smul'
      (measurable_sfPrefixDensity M πX πB s₀ t).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hg.congr (Eventually.of_forall fun q ↦ by
      simp [ENNReal.toReal_ofReal (sfPrefixDensity_nonneg M πX πB s₀ q)])
  rw [← integral_map hproj.aemeasurable hpush.aestronglyMeasurable, sfTrajMeasure_map_prefix,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_sfPrefixDensity M πX πB s₀ t).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun q ↦ by
    simp [ENNReal.toReal_ofReal (sfPrefixDensity_nonneg M πX πB s₀ q)])

lemma integrable_sfPrefixDensity (πX : DiscretePolicy dS X)
    (πB : StochasticContPolicy dS p X) (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) :
    Integrable (sfPrefixDensity M πX πB s₀ (t := t))
      (Measure.pi (fun _ : Fin t ↦ sfBaseStep p M)) ∧
    ∫ q, sfPrefixDensity M πX πB s₀ q ∂(Measure.pi (fun _ : Fin t ↦ sfBaseStep p M)) = 1 := by
  have hm : ((sfTrajMeasure M πX πB s₀).map (fun ω ↦ fun k : Fin t ↦ ω k.1)) univ = 1 := by
    rw [Measure.map_apply (Measurable.of_eval fun k ↦ measurable_pi_apply k.1) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  rw [sfTrajMeasure_map_prefix, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
  have hne : ∫⁻ q, ENNReal.ofReal (sfPrefixDensity M πX πB s₀ q)
      ∂(Measure.pi (fun _ : Fin t ↦ sfBaseStep p M)) ≠ ∞ := by rw [hm]; exact ENNReal.one_ne_top
  have hint := (integrable_toReal_of_lintegral_ne_top
    (measurable_sfPrefixDensity M πX πB s₀ t).ennreal_ofReal.aemeasurable hne).congr
    (Eventually.of_forall fun q ↦ ENNReal.toReal_ofReal (sfPrefixDensity_nonneg M πX πB s₀ q))
  refine ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (sfPrefixDensity_nonneg M πX πB s₀))
    zero_le_one).1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall (sfPrefixDensity_nonneg M πX πB s₀)), hm, ENNReal.ofReal_one]

lemma integrable_sfPrefixDensity_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ)
    {g : (Fin t → (X × EuclideanSpace ℝ (Fin p)) × Ξ) → E} {C : ℝ}
    (hg_sm : StronglyMeasurable g) (hg_bd : ∀ q, ‖g q‖ ≤ C) :
    Integrable (fun q ↦ sfPrefixDensity M πX πB s₀ q • g q)
      (Measure.pi fun _ : Fin t ↦ sfBaseStep p M) ∧
    ‖∫ q, sfPrefixDensity M πX πB s₀ q • g q ∂(Measure.pi fun _ : Fin t ↦ sfBaseStep p M)‖ ≤
      max C 0 := by
  obtain ⟨hd1, hd_eq⟩ := integrable_sfPrefixDensity M πX πB s₀ t
  have hint := Integrable.mono' (hd1.norm.const_mul (max C 0))
    ((measurable_sfPrefixDensity M πX πB s₀ t).aestronglyMeasurable.smul
      hg_sm.aestronglyMeasurable) (Eventually.of_forall fun q ↦ by
      change ‖sfPrefixDensity M πX πB s₀ q • g q‖ ≤ max C 0 * ‖sfPrefixDensity M πX πB s₀ q‖
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((hg_bd q).trans (le_max_left _ 0))
        (abs_nonneg _)).trans_eq (mul_comm _ _))
  refine ⟨hint, (norm_integral_le_of_norm_le (hd1.const_mul (max C 0))
    (Eventually.of_forall fun q ↦ ?_)).trans_eq (by rw [integral_const_mul, hd_eq, mul_one])⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sfPrefixDensity_nonneg M πX πB s₀ q)]
  exact (mul_le_mul_of_nonneg_left ((hg_bd q).trans (le_max_left _ 0))
    (sfPrefixDensity_nonneg M πX πB s₀ q)).trans_eq (mul_comm _ _)

omit [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] in
lemma abs_sfStepCost_sum_le {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : EuclideanSpace ℝ (Fin dS))
    (ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) :
    Summable (fun t : ℕ ↦ γ ^ t * sfStepCost M s₀ ω t) ∧
    |∑' t : ℕ, γ ^ t * sfStepCost M s₀ ω t| ≤ B_c / (1 - γ) := by
  have hb : ∀ t : ℕ, ‖γ ^ t * sfStepCost M s₀ ω t‖ ≤ γ ^ t * B_c := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left (hCost.abs_cost_le _ _ _) (pow_nonneg hγ0 t)
  have hnm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
    ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B_c)
  exact ⟨hnm.of_norm, (Real.norm_eq_abs _).symm.trans_le ((norm_tsum_le_tsum_norm hnm).trans
    ((hnm.tsum_le_tsum hb ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B_c)).trans_eq (by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv, mul_comm])))⟩

lemma abs_sfValueFn_le {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s : EuclideanSpace ℝ (Fin dS)) : |sfValueFn M γ πX πB s| ≤ B_c / (1 - γ) := by
  rw [sfValueFn_def, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := B_c / (1 - γ)) (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact (abs_sfStepCost_sum_le M hCost hγ0 hγ1 s ω).2)).trans (by simp)

lemma measurable_sfValueFn {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X) :
    Measurable (sfValueFn M γ πX πB) := by
  have hts : Measurable (fun z : SfSt dS × (ℕ → SfZ p X Ξ) ↦
      ∑' t : ℕ, γ ^ t * sfStepCost M z.1 z.2 t) :=
    measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum (Finset.range N)
      fun t _ ↦ measurable_const.mul (measurable_sfStepCost M t))
      (tendsto_pi_nhds.2 fun z ↦ (abs_sfStepCost_sum_le M hCost hγ0 hγ1 z.1 z.2).1.hasSum
        |>.tendsto_sum_nat)
  exact (hts.stronglyMeasurable.integral_kernel_prod_right' (κ := sfTrajKernel M πX πB)).measurable

lemma sfValueFn_eq_tsum {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) : sfValueFn M γ πX πB s₀ =
      ∑' t : ℕ, γ ^ t * ∫ ω, sfStepCost M s₀ ω t ∂(sfTrajMeasure M πX πB s₀) := by
  have hF_int : ∀ t : ℕ, Integrable (fun ω ↦ γ ^ t * sfStepCost M s₀ ω t)
      (sfTrajMeasure M πX πB s₀) := fun t ↦
    Integrable.of_bound ((measurable_const.mul ((measurable_sfStepCost M t).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable) (γ ^ t * B_c)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
        exact mul_le_mul_of_nonneg_left (hCost.abs_cost_le _ _ _) (pow_nonneg hγ0 t))
  have hF_sum := Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun t ↦ (integral_mono (hF_int t).norm (integrable_const (γ ^ t * B_c)) fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
      exact mul_le_mul_of_nonneg_left (hCost.abs_cost_le _ _ _) (pow_nonneg hγ0 t)).trans (by simp))
    ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B_c)
  rw [sfValueFn_def, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr fun t ↦ integral_const_mul _ _

omit [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] in
lemma sfTrajState_add_succ (s : EuclideanSpace ℝ (Fin dS))
    (ω : ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) (v : ℕ) :
    ∀ m : ℕ, sfTrajState M s ω (v + (m + 1)) =
      sfTrajState M (sfTrajState M s ω (v + 1)) (fun n ↦ ω (v + n + 1)) m
  | 0 => rfl
  | m + 1 => by
    have ha : v + (m + 1 + 1) = (v + (m + 1)) + 1 := by omega
    have hb : v + (m + 1) = v + m + 1 := by omega
    rw [ha, sfTrajState_succ, sfTrajState_add_succ s ω v m, sfTrajState_succ, hb]
    rfl

lemma sfTower_cond_lastNoise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (v : ℕ)
    {H : (Fin v → (X × EuclideanSpace ℝ (Fin p)) × Ξ) →
      (X × EuclideanSpace ℝ (Fin p)) → Ξ → E} {B_H : ℝ}
    (hH_sm : StronglyMeasurable
      (fun q : ((Fin v → (X × EuclideanSpace ℝ (Fin p)) × Ξ) ×
        (X × EuclideanSpace ℝ (Fin p))) × Ξ ↦ H q.1.1 q.1.2 q.2))
    (hH_bd : ∀ q a ξ, ‖H q a ξ‖ ≤ B_H) :
    ∫ ω, H (fun i : Fin v ↦ ω i.1) (ω v).1 (ω v).2 ∂(sfTrajMeasure M πX πB s₀) =
      ∫ ω, (∫ ξLast, H (fun i : Fin v ↦ ω i.1) (ω v).1 ξLast ∂M.noiseLaw)
        ∂(sfTrajMeasure M πX πB s₀) := by
  let μπ := Measure.pi (fun _ : Fin (v + 1) ↦ sfBaseStep p M)
  let ν₀ := Measure.pi (fun _ : Fin v ↦ sfBaseStep p M)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (v + 1) ↦ SfZ p X Ξ) (Fin.last v)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (v + 1) ↦ sfBaseStep p M)
    (Fin.last v)).symm
  have he : ∀ (z : SfZ p X Ξ) (q₀ : Fin v → SfZ p X Ξ), e (z, q₀) = Fin.snoc q₀ z :=
    fun z q₀ ↦ by funext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;>
      simp [e, MeasurableEquiv.piFinSuccAbove]
  let H' : (Fin (v + 1) → SfZ p X Ξ) → E := fun q ↦
    H (Fin.init q) (q (Fin.last v)).1 (q (Fin.last v)).2
  let Hbar : (Fin (v + 1) → SfZ p X Ξ) → E := fun q ↦
    ∫ ξLast, H (Fin.init q) (q (Fin.last v)).1 ξLast ∂M.noiseLaw
  have hH'_sm : StronglyMeasurable H' := hH_sm.comp_measurable
    (((Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_fst.comp (measurable_pi_apply (Fin.last v)))).prodMk
      (measurable_snd.comp (measurable_pi_apply (Fin.last v))))
  have hHbar_sm : StronglyMeasurable Hbar := by
    have hmap : Measurable (fun pr : (Fin (v + 1) → SfZ p X Ξ) × Ξ ↦
        ((Fin.init pr.1, (pr.1 (Fin.last v)).1), pr.2)) :=
      (((Measurable.of_eval fun i : Fin v ↦
        (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        (measurable_fst.comp ((measurable_pi_apply (Fin.last v)).comp measurable_fst))).prodMk
        measurable_snd)
    have hsub : StronglyMeasurable (fun pr : (Fin (v + 1) → SfZ p X Ξ) × Ξ ↦
        H (Fin.init pr.1) (pr.1 (Fin.last v)).1 pr.2) := hH_sm.comp_measurable hmap
    simpa [Hbar, Kernel.const_apply] using
      hsub.integral_kernel_prod_right' (κ := Kernel.const (Fin (v + 1) → SfZ p X Ξ) M.noiseLaw)
  let B' := max B_H 0
  have hH'_int : Integrable (fun q ↦ sfPrefixDensity M πX πB s₀ q • H' q) μπ :=
    (integrable_sfPrefixDensity_smul M πX πB s₀ (v + 1) hH'_sm (fun q ↦ hH_bd _ _ _)).1
  have hHbar_int : Integrable (fun q ↦ sfPrefixDensity M πX πB s₀ q • Hbar q) μπ :=
    (integrable_sfPrefixDensity_smul M πX πB s₀ (v + 1) hHbar_sm (fun q ↦
      (norm_integral_le_of_norm_le_const (C := B') (Eventually.of_forall fun ξ ↦
        (hH_bd _ _ _).trans (le_max_left _ 0))).trans_eq
        (by rw [probReal_univ, mul_one]))).1
  have hL : ∫ ω, H (fun i : Fin v ↦ ω i.1) (ω v).1 (ω v).2 ∂(sfTrajMeasure M πX πB s₀) =
      ∫ q, sfPrefixDensity M πX πB s₀ q • H' q ∂μπ := by
    rw [← integral_sfTrajMeasure_prefix M πX πB s₀ (v + 1) hH'_int]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [H', Fin.init_def, Fin.val_last]
  have hR : ∫ ω, (∫ ξLast, H (fun i : Fin v ↦ ω i.1) (ω v).1 ξLast ∂M.noiseLaw)
        ∂(sfTrajMeasure M πX πB s₀) =
      ∫ q, sfPrefixDensity M πX πB s₀ q • Hbar q ∂μπ := by
    rw [← integral_sfTrajMeasure_prefix M πX πB s₀ (v + 1) hHbar_int]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Hbar, Fin.init_def, Fin.val_last]
  rw [hL, hR, ← hmp.integral_comp', ← hmp.integral_comp']
  have h1 : Integrable (fun pr : SfZ p X Ξ × (Fin v → SfZ p X Ξ) ↦
      sfPrefixDensity M πX πB s₀ (e pr) • H' (e pr)) ((sfBaseStep p M).prod ν₀) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).2 hH'_int
  have h2 : Integrable (fun pr : SfZ p X Ξ × (Fin v → SfZ p X Ξ) ↦
      sfPrefixDensity M πX πB s₀ (e pr) • Hbar (e pr)) ((sfBaseStep p M).prod ν₀) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).2 hHbar_int
  change ∫ pr : SfZ p X Ξ × (Fin v → SfZ p X Ξ),
      sfPrefixDensity M πX πB s₀ (e pr) • H' (e pr) ∂((sfBaseStep p M).prod ν₀) =
    ∫ pr : SfZ p X Ξ × (Fin v → SfZ p X Ξ),
      sfPrefixDensity M πX πB s₀ (e pr) • Hbar (e pr) ∂((sfBaseStep p M).prod ν₀)
  rw [MeasureTheory.integral_prod_symm _ h1, MeasureTheory.integral_prod_symm _ h2]
  have hae1 : ∀ᵐ q₀ ∂ν₀, Integrable (fun z ↦ sfPrefixDensity M πX πB s₀ (e (z, q₀)) •
      H' (e (z, q₀))) (sfBaseStep p M) := h1.prod_left_ae
  have hae2 : ∀ᵐ q₀ ∂ν₀, Integrable (fun z ↦ sfPrefixDensity M πX πB s₀ (e (z, q₀)) •
      Hbar (e (z, q₀))) (sfBaseStep p M) := h2.prod_left_ae
  refine integral_congr_ae (hae1.mp (hae2.mono fun q₀ h2q h1q ↦ ?_))
  let μA : Measure (X × EuclideanSpace ℝ (Fin p)) := (Measure.count : Measure X).prod volume
  have h1q' : Integrable (fun z : SfZ p X Ξ ↦ (sfPrefixDensity M πX πB s₀ q₀ *
      (πX.prob (sfPrefixState M s₀ q₀ v le_rfl) z.1.1 *
        πB.density (sfPrefixState M s₀ q₀ v le_rfl) z.1.1 z.1.2)) •
      H q₀ z.1 z.2) (μA.prod M.noiseLaw) :=
    h1q.congr (Eventually.of_forall fun z ↦ by
      simp [he, sfPrefixDensity_snoc, H', Fin.init_snoc, Fin.snoc_last])
  have h2q' : Integrable (fun z : SfZ p X Ξ ↦ (sfPrefixDensity M πX πB s₀ q₀ *
      (πX.prob (sfPrefixState M s₀ q₀ v le_rfl) z.1.1 *
        πB.density (sfPrefixState M s₀ q₀ v le_rfl) z.1.1 z.1.2)) •
      ∫ ξLast, H q₀ z.1 ξLast ∂M.noiseLaw) (μA.prod M.noiseLaw) :=
    h2q.congr (Eventually.of_forall fun z ↦ by
      simp [he, sfPrefixDensity_snoc, Hbar, Fin.init_snoc, Fin.snoc_last])
  have heq1 : ∫ z, sfPrefixDensity M πX πB s₀ (e (z, q₀)) • H' (e (z, q₀)) ∂(sfBaseStep p M) =
      ∫ a : X × EuclideanSpace ℝ (Fin p), ∫ ξ : Ξ,
        (sfPrefixDensity M πX πB s₀ q₀ * (πX.prob (sfPrefixState M s₀ q₀ v le_rfl) a.1 *
          πB.density (sfPrefixState M s₀ q₀ v le_rfl) a.1 a.2)) • H q₀ a ξ
        ∂M.noiseLaw ∂μA := by
    rw [← MeasureTheory.integral_prod _ h1q']
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp [he, sfPrefixDensity_snoc, H', Fin.init_snoc, Fin.snoc_last])
  have heq2 : ∫ z, sfPrefixDensity M πX πB s₀ (e (z, q₀)) • Hbar (e (z, q₀)) ∂(sfBaseStep p M) =
      ∫ a : X × EuclideanSpace ℝ (Fin p), ∫ ξ : Ξ,
        (sfPrefixDensity M πX πB s₀ q₀ * (πX.prob (sfPrefixState M s₀ q₀ v le_rfl) a.1 *
          πB.density (sfPrefixState M s₀ q₀ v le_rfl) a.1 a.2)) •
          (∫ ξLast, H q₀ a ξLast ∂M.noiseLaw) ∂M.noiseLaw ∂μA := by
    rw [← MeasureTheory.integral_prod _ h2q']
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp [he, sfPrefixDensity_snoc, Hbar, Fin.init_snoc, Fin.snoc_last])
  dsimp only
  rw [heq1, heq2]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [integral_smul, integral_const, probReal_univ, one_smul]

private lemma sfTraj_map_shift (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (b : ℕ) (u₀ : Π i : Finset.Iic b, sfTrajCoord dS p X Ξ i.1) :
    (Kernel.traj (sfHistStepKernels M πX πB) b u₀).map (fun y m ↦ y (b + m + 1)) =
      sfTrajMeasure M πX πB (sfHistTerminalState M u₀) := by
  have hsh_m : Measurable (fun y : Π k, sfTrajCoord dS p X Ξ k ↦ fun m ↦ y (b + m + 1)) :=
    Measurable.of_eval fun m ↦ measurable_pi_apply (b + m + 1)
  let μ₁ : Measure (ℕ → SfZ p X Ξ) :=
    (Kernel.traj (sfHistStepKernels M πX πB) b u₀).map (fun y m ↦ y (b + m + 1))
  have _ : IsProbabilityMeasure μ₁ := ⟨by rw [Measure.map_apply hsh_m MeasurableSet.univ]; simp⟩
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders (fun _ : ℕ ↦ SfZ p X Ξ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun C hC ↦ ?_) (by simp)
  obtain ⟨N, S, hS, rfl⟩ :
      ∃ (N : ℕ) (S : Set (Π _ : Finset.Iic N, SfZ p X Ξ)),
        MeasurableSet S ∧ C = cylinder (α := fun _ : ℕ ↦ SfZ p X Ξ) (Finset.Iic N) S := by
    simpa [measurableCylinders_nat] using hC
  let rebuild : (Fin (N + 1) → SfZ p X Ξ) → (Π _ : Finset.Iic N, SfZ p X Ξ) :=
    fun q i ↦ q ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.1 i.2)⟩
  have hS_ind : Measurable (S.indicator (1 : (Π _ : Finset.Iic N, SfZ p X Ξ) → ℝ≥0∞)) :=
    measurable_one.indicator hS
  have hreb_m : Measurable (fun q : Fin (N + 1) → SfZ p X Ξ ↦
      S.indicator (1 : (Π _ : Finset.Iic N, SfZ p X Ξ) → ℝ≥0∞) (rebuild q)) :=
    hS_ind.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  have hcyl : ∀ ω : ℕ → SfZ p X Ξ,
      (cylinder (α := fun _ : ℕ ↦ SfZ p X Ξ) (Finset.Iic N) S).indicator
          (1 : (ℕ → SfZ p X Ξ) → ℝ≥0∞) ω =
        S.indicator 1 (rebuild (fun k : Fin (N + 1) ↦ ω k.1)) := fun ω ↦ by
    have heq : rebuild (fun k : Fin (N + 1) ↦ ω k.1) = (Finset.Iic N).restrict ω :=
      funext fun _ ↦ rfl
    by_cases hmem : (Finset.Iic N).restrict ω ∈ S <;> simp [cylinder, heq, hmem]
  have hcyl_m : MeasurableSet (cylinder (α := fun _ : ℕ ↦ SfZ p X Ξ) (Finset.Iic N) S) := by
    rw [cylinder]; exact hS.preimage (Finset.measurable_restrict (Finset.Iic N))
  rw [← lintegral_indicator_one hcyl_m, ← lintegral_indicator_one hcyl_m]
  simp_rw [hcyl]
  have hμ₁ : ∫⁻ ω, S.indicator 1 (rebuild (fun k : Fin (N + 1) ↦ ω k.1)) ∂μ₁ =
      ∫⁻ y, S.indicator 1 (rebuild (fun k : Fin (N + 1) ↦ y (b + k.1 + 1)))
        ∂(Kernel.traj (sfHistStepKernels M πX πB) b u₀) :=
    lintegral_map (hreb_m.comp (Measurable.of_eval fun k : Fin (N + 1) ↦
      measurable_pi_apply (X := fun _ : ℕ ↦ SfZ p X Ξ) k.1)) hsh_m
  have hμ₂ : ∫⁻ ω, S.indicator 1 (rebuild (fun k : Fin (N + 1) ↦ ω k.1))
        ∂(sfTrajMeasure M πX πB (sfHistTerminalState M u₀)) =
      ∫⁻ q : Fin (N + 1) → SfZ p X Ξ, ENNReal.ofReal
        (sfPrefixDensity M πX πB (sfHistTerminalState M u₀) q) * S.indicator 1 (rebuild q)
        ∂(Measure.pi (fun _ : Fin (N + 1) ↦ sfBaseStep p M)) := by
    have hmap : (sfTrajMeasure M πX πB (sfHistTerminalState M u₀)).map
          (fun ω : ℕ → SfZ p X Ξ ↦ fun k : Fin (N + 1) ↦ ω k.1) =
        (Measure.pi (fun _ : Fin (N + 1) ↦ sfBaseStep p M)).withDensity
          (fun q ↦ ENNReal.ofReal (sfPrefixDensity M πX πB (sfHistTerminalState M u₀) q)) :=
      sfTrajMeasure_map_prefix M πX πB (sfHistTerminalState M u₀) (N + 1)
    have hpr_m : Measurable (fun ω : ℕ → SfZ p X Ξ ↦ fun k : Fin (N + 1) ↦ ω k.1) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply k.1
    calc
      ∫⁻ ω, S.indicator 1 (rebuild (fun k : Fin (N + 1) ↦ ω k.1))
          ∂(sfTrajMeasure M πX πB (sfHistTerminalState M u₀))
        = ∫⁻ q, S.indicator 1 (rebuild q) ∂((sfTrajMeasure M πX πB (sfHistTerminalState M u₀)).map
            (fun ω : ℕ → SfZ p X Ξ ↦ fun k : Fin (N + 1) ↦ ω k.1)) :=
          (lintegral_map hreb_m hpr_m).symm
      _ = ∫⁻ q, ENNReal.ofReal (sfPrefixDensity M πX πB (sfHistTerminalState M u₀) q) *
            S.indicator 1 (rebuild q) ∂(Measure.pi (fun _ : Fin (N + 1) ↦ sfBaseStep p M)) := by
          rw [hmap, lintegral_withDensity_eq_lintegral_mul _
            (measurable_sfPrefixDensity M πX πB (sfHistTerminalState M u₀) (N + 1)).ennreal_ofReal
            hreb_m]
          rfl
  rw [hμ₁, hμ₂]
  exact lintegral_sfTraj_prefix M πX πB b u₀ (N + 1) hreb_m

lemma sfTraj_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (n : ℕ)
    {G : (Fin n → (X × EuclideanSpace ℝ (Fin p)) × Ξ) →
      (ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) → E} {B_G : ℝ}
    (hG_sm : StronglyMeasurable (fun pr :
      (Fin n → (X × EuclideanSpace ℝ (Fin p)) × Ξ) ×
        (ℕ → (X × EuclideanSpace ℝ (Fin p)) × Ξ) ↦ G pr.1 pr.2))
    (hG_bd : ∀ q ω, ‖G q ω‖ ≤ B_G) :
    ∫ ω, G (fun i : Fin n ↦ ω i.1) (fun m ↦ ω (n + m)) ∂(sfTrajMeasure M πX πB s₀) =
      ∫ ω, (∫ ω', G (fun i : Fin n ↦ ω i.1) ω'
        ∂(sfTrajMeasure M πX πB (sfTrajState M s₀ ω n))) ∂(sfTrajMeasure M πX πB s₀) := by
  let κ := sfHistStepKernels M πX πB; let u₀ := sfInitCoord dS p X Ξ s₀
  let B' := max B_G 0
  let F : (Π k, sfTrajCoord dS p X Ξ k) → E := fun y ↦
    G (fun i : Fin n ↦ y (i.1 + 1)) (fun m ↦ y (n + m + 1))
  have hF_sm : StronglyMeasurable F := hG_sm.comp_measurable
    ((Measurable.of_eval fun i ↦ measurable_pi_apply (i.1 + 1)).prodMk
      (Measurable.of_eval fun m ↦ measurable_pi_apply (n + m + 1)))
  have hF_int : Integrable F (Kernel.traj κ 0 u₀) :=
    Integrable.of_bound hF_sm.aestronglyMeasurable B' (Eventually.of_forall fun _ ↦
      (hG_bd _ _).trans (le_max_left _ 0))
  have hL : ∫ ω, G (fun i : Fin n ↦ ω i.1) (fun m ↦ ω (n + m)) ∂(sfTrajMeasure M πX πB s₀) =
      ∫ y, F y ∂(Kernel.traj κ 0 u₀) := by
    have hsm : AEStronglyMeasurable (fun ω : ℕ → SfZ p X Ξ ↦
        G (fun i : Fin n ↦ ω i.1) (fun m ↦ ω (n + m)))
        ((Kernel.traj κ 0 u₀).map fun y t ↦ y (t + 1)) :=
      (hG_sm.comp_measurable ((Measurable.of_eval fun i ↦ measurable_pi_apply i.1).prodMk
        (Measurable.of_eval fun m ↦ measurable_pi_apply (n + m)))).aestronglyMeasurable
    rw [sfTrajMeasure_def, sfTrajKernel, Kernel.map_apply _
      (Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1)), Kernel.comap_apply,
      integral_map (Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1)).aemeasurable hsm]
  rw [hL, ← Kernel.integral_traj_partialTraj (Nat.zero_le n) hF_int]
  let tail : (Π i : Finset.Iic n, sfTrajCoord dS p X Ξ i.1) → E := fun x ↦
    ∫ ω', G (fun i : Fin n ↦ x ⟨i.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt i.2)⟩) ω'
      ∂(sfTrajMeasure M πX πB (sfHistTerminalState M x))
  have hcon : ∀ x : Π i : Finset.Iic n, sfTrajCoord dS p X Ξ i.1,
      (∫ y, F y ∂(Kernel.traj κ n x)) = tail x := fun x ↦ by
    rw [Kernel.integral_traj x hF_sm.aestronglyMeasurable]
    let H_y : (Π k, sfTrajCoord dS p X Ξ k) → E := fun y ↦
      G (fun i : Fin n ↦ x ⟨i.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt i.2)⟩)
        (fun m ↦ y (n + m + 1))
    have heq_y : ∀ y : Π k, sfTrajCoord dS p X Ξ k, F (updateFinset y (Finset.Iic n) x) = H_y y :=
      fun y ↦ by
        dsimp only [F, H_y]; congr 1
        · funext i; simp [updateFinset, Nat.succ_le_of_lt i.2]
        · funext m; have hnot : ¬ (n + m + 1) ≤ n := by omega
          simp [updateFinset, hnot]
    simp_rw [heq_y]
    have hsh_m : Measurable (fun y : Π k, sfTrajCoord dS p X Ξ k ↦ fun m ↦ y (n + m + 1)) :=
      Measurable.of_eval fun m ↦ measurable_pi_apply (n + m + 1)
    have hsm_g : AEStronglyMeasurable (fun ω' : ℕ → SfZ p X Ξ ↦
        G (fun i : Fin n ↦ x ⟨i.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt i.2)⟩) ω')
        ((Kernel.traj κ n x).map (fun y m ↦ y (n + m + 1))) :=
      (hG_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [← integral_map hsh_m.aemeasurable hsm_g, sfTraj_map_shift M πX πB n x]
  simp_rw [hcon]
  have htail_sm : StronglyMeasurable tail := by
    let ktail : Kernel (Π i : Finset.Iic n, sfTrajCoord dS p X Ξ i.1) (ℕ → SfZ p X Ξ) :=
      (sfTrajKernel M πX πB).comap (sfHistTerminalState M (n := n))
        (measurable_sfHistTerminalState M n)
    have hp1 : Measurable (fun pr : (Π i : Finset.Iic n, sfTrajCoord dS p X Ξ i.1) ×
        (ℕ → SfZ p X Ξ) ↦ fun i : Fin n ↦
        pr.1 ⟨i.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt i.2)⟩) :=
      Measurable.of_eval fun i ↦
        (measurable_pi_apply (⟨i.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt i.2)⟩ :
          Finset.Iic n)).comp (measurable_fst (β := ℕ → SfZ p X Ξ))
    have hsm_ker : StronglyMeasurable (fun pr : (Π i : Finset.Iic n, sfTrajCoord dS p X Ξ i.1) ×
        (ℕ → SfZ p X Ξ) ↦
        G (fun i : Fin n ↦ pr.1 ⟨i.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt i.2)⟩) pr.2) :=
      hG_sm.comp_measurable (hp1.prodMk measurable_snd)
    have hteq : tail = fun x ↦ ∫ ω', G (fun i : Fin n ↦
        x ⟨i.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt i.2)⟩) ω' ∂(ktail x) := funext fun x ↦ by
      simp only [tail, ktail, Kernel.comap_apply, sfTrajMeasure_def]
    rw [hteq]
    exact hsm_ker.integral_kernel_prod_right' (κ := ktail)
  rw [← Kernel.traj_map_frestrictLe_apply 0 n u₀,
    integral_map (measurable_frestrictLe n).aemeasurable htail_sm.aestronglyMeasurable]
  have hsm_r : AEStronglyMeasurable (fun ω : ℕ → SfZ p X Ξ ↦
      ∫ ω', G (fun i : Fin n ↦ ω i.1) ω' ∂(sfTrajMeasure M πX πB (sfTrajState M s₀ ω n)))
      ((Kernel.traj κ 0 u₀).map fun y t ↦ y (t + 1)) := by
    have hsm_k : StronglyMeasurable (fun pr : (ℕ → SfZ p X Ξ) × (ℕ → SfZ p X Ξ) ↦
        G (fun i : Fin n ↦ pr.1 i.1) pr.2) :=
      hG_sm.comp_measurable ((Measurable.of_eval fun i ↦
        (measurable_pi_apply i.1).comp measurable_fst).prodMk measurable_snd)
    have hst_m : Measurable (fun ω : ℕ → SfZ p X Ξ ↦ sfTrajState M s₀ ω n) :=
      (measurable_sfTrajState M n).comp ((measurable_const (a := s₀)).prodMk measurable_id)
    let kst : Kernel (ℕ → SfZ p X Ξ) (ℕ → SfZ p X Ξ) :=
      (sfTrajKernel M πX πB).comap (fun ω ↦ sfTrajState M s₀ ω n) hst_m
    have heq_r : (fun ω : ℕ → SfZ p X Ξ ↦
          ∫ ω', G (fun i : Fin n ↦ ω i.1) ω' ∂(sfTrajMeasure M πX πB (sfTrajState M s₀ ω n))) =
        fun ω ↦ ∫ ω', G (fun i : Fin n ↦ ω i.1) ω' ∂(kst ω) := funext fun ω ↦ by
      simp only [kst, Kernel.comap_apply, sfTrajMeasure_def]
    rw [heq_r]
    exact (hsm_k.integral_kernel_prod_right' (κ := kst)).aestronglyMeasurable
  rw [sfTrajMeasure_def, sfTrajKernel, Kernel.map_apply _
    (Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1)), Kernel.comap_apply,
    integral_map (Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1)).aemeasurable hsm_r]
  change ∫ y, (tail ∘ frestrictLe n) y ∂(Kernel.traj κ 0 u₀) = _
  rw [Kernel.integral_traj u₀
    (htail_sm.comp_measurable (measurable_frestrictLe n)).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply, tail]
  have hy0 : ∀ k : ℕ, (updateFinset y (Finset.Iic 0) u₀ (k + 1) : SfZ p X Ξ) = y (k + 1) :=
    fun k ↦ by simp [updateFinset]
  have hst : sfHistTerminalState M (frestrictLe n (updateFinset y (Finset.Iic 0) u₀)) =
      sfTrajState M s₀ (fun t ↦ y (t + 1)) n := by
    rw [← sfPrefixState_eq_sfTrajState M s₀ (fun t ↦ y (t + 1)) n le_rfl]
    refine sfPrefixState_congr M (by simp [frestrictLe_apply, updateFinset, u₀, sfInitCoord])
      n le_rfl le_rfl fun k _ _ _ ↦ by simp [frestrictLe_apply, hy0 k]
  rw [hst]; congr 2

lemma markov_tower_sfTrajMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {B_c γ : ℝ} (hCost : M.HasBoundedCost B_c) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πX : DiscretePolicy dS X) (πB : StochasticContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (v : ℕ)
    {ψ : (Fin v → (X × EuclideanSpace ℝ (Fin p)) × Ξ) → (X × EuclideanSpace ℝ (Fin p)) → E}
    {B_ψ : ℝ}
    (hψ_sm : StronglyMeasurable (fun p :
      (Fin v → (X × EuclideanSpace ℝ (Fin p)) × Ξ) × (X × EuclideanSpace ℝ (Fin p)) ↦
        ψ p.1 p.2))
    (hψ_bound : ∀ q a, ‖ψ q a‖ ≤ B_ψ) :
    ∫ ω, (∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k)) •
        ψ (fun i : Fin v ↦ ω i.1) (ω v).1 ∂(sfTrajMeasure M πX πB s₀) =
      ∫ ω, sfActionValueFn M γ πX πB (sfTrajState M s₀ ω v) (ω v).1 •
        ψ (fun i : Fin v ↦ ω i.1) (ω v).1 ∂(sfTrajMeasure M πX πB s₀) := by
  let B' := max B_ψ 0
  have hC_nn : 0 ≤ B_c + γ * (B_c / (1 - γ)) :=
    add_nonneg hCost.nonneg (mul_nonneg hγ0 (div_nonneg hCost.nonneg (sub_nonneg.2 hγ1.le)))
  let G : (Fin (v + 1) → SfZ p X Ξ) → (ℕ → SfZ p X Ξ) → E := fun q ω' ↦
    (M.cost (sfPrefixState M s₀ q v (Nat.le_succ v)) (q (Fin.last v)).1 (q (Fin.last v)).2 +
      γ * ∑' m : ℕ, γ ^ m * sfStepCost M
        (sfPrefixState M s₀ q (v + 1) le_rfl) ω' m) •
      ψ (Fin.init q) (q (Fin.last v)).1
  have hG_sm : StronglyMeasurable (fun pr : (Fin (v + 1) → SfZ p X Ξ) × (ℕ → SfZ p X Ξ) ↦
      G pr.1 pr.2) := by
    let fstQ : (Fin (v + 1) → SfZ p X Ξ) × (ℕ → SfZ p X Ξ) → Fin (v + 1) → SfZ p X Ξ := Prod.fst
    have hfstQ : Measurable fstQ := measurable_fst
    have hsv : Measurable (fun pr : (Fin (v + 1) → SfZ p X Ξ) × (ℕ → SfZ p X Ξ) ↦
        sfPrefixState M s₀ pr.1 v (Nat.le_succ v)) :=
      (measurable_sfPrefixState M v (Nat.le_succ v)).comp (measurable_const.prodMk hfstQ)
    have hsn : Measurable (fun pr : (Fin (v + 1) → SfZ p X Ξ) × (ℕ → SfZ p X Ξ) ↦
        sfPrefixState M s₀ pr.1 (v + 1) le_rfl) :=
      (measurable_sfPrefixState M (v + 1) le_rfl).comp (measurable_const.prodMk hfstQ)
    have hq_last := (measurable_pi_apply (Fin.last v)).comp hfstQ
    have hc := measurable_sfCase (measurable_fst.comp (measurable_fst.comp hq_last)) fun a ↦
      (M.measurable_cost a).comp ((hsv.prodMk (measurable_snd.comp (measurable_fst.comp hq_last)))
        |>.prodMk (measurable_snd.comp hq_last))
    have hts : Measurable (fun pr : (Fin (v + 1) → SfZ p X Ξ) × (ℕ → SfZ p X Ξ) ↦
        ∑' m : ℕ, γ ^ m * sfStepCost M (sfPrefixState M s₀ pr.1 (v + 1) le_rfl) pr.2 m) :=
      measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum (Finset.range N) fun m _ ↦
        measurable_const.mul ((measurable_sfStepCost M m).comp (hsn.prodMk measurable_snd)))
        (tendsto_pi_nhds.2 fun pr ↦ (abs_sfStepCost_sum_le M hCost hγ0 hγ1 _ _).1.hasSum
          |>.tendsto_sum_nat)
    exact (hc.add (measurable_const.mul hts)).stronglyMeasurable.smul
      (hψ_sm.comp_measurable ((Measurable.of_eval fun i : Fin v ↦
        (measurable_pi_apply i.castSucc).comp hfstQ).prodMk (measurable_fst.comp hq_last)))
  have hG_bd : ∀ q ω', ‖G q ω'‖ ≤ (B_c + γ * (B_c / (1 - γ))) * B' := fun q ω' ↦ by
    dsimp only [G]; rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ((abs_add_le _ _).trans (add_le_add (hCost.abs_cost_le _ _ _) ?_))
      ((hψ_bound _ _).trans (le_max_left _ 0)) (norm_nonneg _) hC_nn
    rw [abs_mul, abs_of_nonneg hγ0]
    exact mul_le_mul_of_nonneg_left (abs_sfStepCost_sum_le M hCost hγ0 hγ1 _ _).2 hγ0
  have hcon_lhs : (fun ω : ℕ → SfZ p X Ξ ↦
      (∑' k : ℕ, γ ^ k * sfStepCost M s₀ ω (v + k)) • ψ (fun i : Fin v ↦ ω i.1) (ω v).1) =
      fun ω ↦ G (fun i : Fin (v + 1) ↦ ω i.1) (fun m ↦ ω ((v + 1) + m)) := funext fun ω ↦ by
    have hs : Summable (fun k : ℕ ↦ γ ^ k * sfStepCost M s₀ ω (v + k)) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B_c) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 k)]
        exact mul_le_mul_of_nonneg_left (hCost.abs_cost_le _ _ _) (pow_nonneg hγ0 k)
    have hpv := sfPrefixState_eq_sfTrajState M s₀ ω v (Nat.le_succ v)
    have hpv1 := sfPrefixState_eq_sfTrajState M s₀ ω (v + 1) le_rfl
    have hsh : ∀ m : ℕ, sfStepCost M (sfTrajState M s₀ ω (v + 1)) (fun n ↦ ω ((v + 1) + n)) m =
        sfStepCost M s₀ ω (v + (m + 1)) := fun m ↦ by
      rw [sfStepCost_apply, sfStepCost_apply]
      have hst : sfTrajState M s₀ ω ((v + 1) + m) =
          sfTrajState M (sfTrajState M s₀ ω (v + 1)) (fun n ↦ ω ((v + 1) + n)) m := by
        induction m with
        | zero => rfl
        | succ m ih =>
          have h2 : (v + 1) + (m + 1) = ((v + 1) + m) + 1 := by omega
          rw [h2, sfTrajState_succ, ih, sfTrajState_succ]; rfl
      have ha : v + (m + 1) = (v + 1) + m := by omega
      rw [ha, hst]
    dsimp only [G]
    rw [hs.tsum_eq_zero_add, pow_zero, one_mul, add_zero, sfStepCost_apply]
    congr 1; congr 1
    · simpa [Fin.val_last] using congrArg (fun s ↦ M.cost s (ω v).1 (ω v).2) hpv.symm
    · rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [hpv1, hsh m, pow_succ', mul_assoc]
  rw [hcon_lhs, sfTraj_split M πX πB s₀ (v + 1) hG_sm hG_bd]
  have hcon_mid : (fun ω : ℕ → SfZ p X Ξ ↦
      ∫ ω', G (fun i : Fin (v + 1) ↦ ω i.1) ω'
        ∂(sfTrajMeasure M πX πB (sfTrajState M s₀ ω (v + 1)))) =
      fun ω ↦ (M.cost (sfTrajState M s₀ ω v) (ω v).1 (ω v).2 +
        γ * sfValueFn M γ πX πB (sfTrajState M s₀ ω (v + 1))) •
        ψ (fun i : Fin v ↦ ω i.1) (ω v).1 := funext fun ω ↦ by
    dsimp only [G]
    rw [integral_smul_const]
    have hpv := sfPrefixState_eq_sfTrajState M s₀ ω v (Nat.le_succ v)
    have hpv1 := sfPrefixState_eq_sfTrajState M s₀ ω (v + 1) le_rfl
    have hinit : Fin.init (fun i : Fin (v + 1) ↦ ω i.1) = fun i : Fin v ↦ ω i.1 := rfl
    simp_rw [hpv, hpv1, Fin.val_last, hinit]
    have hsum_m : Measurable (fun ω' : ℕ → SfZ p X Ξ ↦
        γ * ∑' m : ℕ, γ ^ m * sfStepCost M (sfTrajState M s₀ ω (v + 1)) ω' m) :=
      measurable_const.mul (measurable_of_tendsto_metrizable
        (fun N ↦ Finset.measurable_sum (Finset.range N) fun m _ ↦ measurable_const.mul
          ((measurable_sfStepCost M m).comp
            ((measurable_const (a := sfTrajState M s₀ ω (v + 1))).prodMk measurable_id)))
        (tendsto_pi_nhds.2 fun ω' ↦
          (abs_sfStepCost_sum_le M hCost hγ0 hγ1 _ ω').1.hasSum.tendsto_sum_nat))
    have hsum_int : Integrable (fun ω' ↦ γ * ∑' m : ℕ,
        γ ^ m * sfStepCost M (sfTrajState M s₀ ω (v + 1)) ω' m)
        (sfTrajMeasure M πX πB (sfTrajState M s₀ ω (v + 1))) :=
      Integrable.of_bound hsum_m.aestronglyMeasurable (γ * (B_c / (1 - γ)))
        (Eventually.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ0]
          exact mul_le_mul_of_nonneg_left (abs_sfStepCost_sum_le M hCost hγ0 hγ1 _ ω').2 hγ0)
    rw [integral_add (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul,
      integral_const_mul, sfValueFn_def]
  rw [hcon_mid]
  let H : (Fin v → SfZ p X Ξ) → (X × EuclideanSpace ℝ (Fin p)) → Ξ → E := fun q a ξ ↦
    (M.cost (sfPrefixState M s₀ q v le_rfl) a ξ +
      γ * sfValueFn M γ πX πB (M.step (sfPrefixState M s₀ q v le_rfl) a ξ)) • ψ q a
  have hH_sm : StronglyMeasurable
      (fun pr : ((Fin v → SfZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p))) × Ξ ↦
        H pr.1.1 pr.1.2 pr.2) := by
    have hsv : Measurable (fun pr : ((Fin v → SfZ p X Ξ) × (X × EuclideanSpace ℝ (Fin p))) × Ξ ↦
        sfPrefixState M s₀ pr.1.1 v le_rfl) :=
      (measurable_sfPrefixState M v le_rfl).comp
        ((measurable_const (a := s₀)).prodMk (measurable_fst.comp measurable_fst))
    have hc := measurable_sfCase (measurable_fst.comp (measurable_snd.comp measurable_fst)) fun a ↦
      (M.measurable_cost a).comp ((hsv.prodMk (measurable_snd.comp
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
    have hst := measurable_sfCase (measurable_fst.comp (measurable_snd.comp measurable_fst)) fun a ↦
      (M.measurable_step a).comp ((hsv.prodMk (measurable_snd.comp
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
    exact (hc.add (measurable_const.mul ((measurable_sfValueFn M hCost hγ0 hγ1 πX πB).comp
      hst))).stronglyMeasurable.smul (hψ_sm.comp_measurable measurable_fst)
  have hH_bd : ∀ q a ξ, ‖H q a ξ‖ ≤ (B_c + γ * (B_c / (1 - γ))) * B' := fun q a ξ ↦ by
    dsimp only [H]; rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ((abs_add_le _ _).trans (add_le_add (hCost.abs_cost_le _ _ _) ?_))
      ((hψ_bound _ _).trans (le_max_left _ 0)) (norm_nonneg _) hC_nn
    rw [abs_mul, abs_of_nonneg hγ0]
    exact mul_le_mul_of_nonneg_left (abs_sfValueFn_le M hCost hγ0 hγ1 πX πB _) hγ0
  have hcon_H : (fun ω : ℕ → SfZ p X Ξ ↦ (M.cost (sfTrajState M s₀ ω v) (ω v).1 (ω v).2 +
      γ * sfValueFn M γ πX πB (sfTrajState M s₀ ω (v + 1))) • ψ (fun i : Fin v ↦ ω i.1) (ω v).1) =
      fun ω ↦ H (fun i : Fin v ↦ ω i.1) (ω v).1 (ω v).2 := funext fun ω ↦ by
    dsimp only [H]; rw [sfPrefixState_eq_sfTrajState M s₀ ω v le_rfl, sfTrajState_succ]
  rw [hcon_H, sfTower_cond_lastNoise M πX πB s₀ v hH_sm hH_bd]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [H]; rw [integral_smul_const, ← sfActionValueFn_def,
    sfPrefixState_eq_sfTrajState M s₀ ω v le_rfl]

end MeasurableSF
end KernelSetup
end SFModel

end Papers.arxiv_2605_14297
