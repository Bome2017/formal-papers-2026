module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Pasechnyuk-Vilensky,
   "Order-Sensitive Sequential Interventions on Ideal Lattices", arXiv:2604.26472,
   https://arxiv.org/abs/2604.26472. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26472.CausalPaths

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-Sample-Space Toolkit and Intended-Domain Causal Model Witness

Constructs a reusable finite-sample-space longitudinal causal model toolkit and a joint
non-degenerate longitudinal causal model witness on `Bool × Bool` for Section 6
(`\label{sec:causal}`) of Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential Interventions on
Ideal Lattices* (`arXiv:2604.26472`), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section 6 statement-discrepancy counterexamples follow in
`Papers.«arxiv-2604.26472».CausalErrata`.

## Main declarations

- `boolProdCausalModel`, `boolProdCausalModel_joint_witness`: causal model on `Bool × Bool` with
  context `Bool` jointly satisfying **C1**--**C4**, `IsMarkovReducedState`, two-sided diamond
  support with `localOrderEffect = 1`, and reachable diamond support from `⊥`.
- `mkCountableKernel`, `twoPointMeasure`, `finUnif`, `detIdealStep`, `evalOptActions`,
  `mkTwoCoinCausalModel`, `mkTwoCoinCausalModel_props`: finite-sample-space longitudinal causal
  model toolkit.

## Source correspondence

- `nipsreal.tex`: Section `\label{sec:causal}`
  (`\label{eq:initial-state-conditional-value}`, `\label{eq:reduced-state-ignorability}`,
  `\label{eq:path-induced-state-law}`, `\label{eq:path-support}`, `\label{eq:local-order-effect}`,
  `\label{eq:statewise-additive-mean}`).
-/

public section
namespace Papers.arxiv_2604_26472
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Finite-Sample-Space Toolkit -/
section FiniteToolkit
scoped instance instDiscreteMeasurableSpaceLowerSet {S : Type*} [LE S] :
    DiscreteMeasurableSpace (LowerSet S) := ⟨fun _ ↦ trivial⟩
scoped instance instCountableLowerSet {S : Type*} [PartialOrder S] [Finite S] :
    Countable (LowerSet S) :=
  have : Finite (LowerSet S) := Finite.of_injective SetLike.coe SetLike.coe_injective
  inferInstance
lemma countable_traj {S 𝒳 : Type*} [PartialOrder S] [Finite S] [Countable 𝒳] :
    ∀ b : ℕ, Countable (Traj S 𝒳 b)
  | 0 => inferInstanceAs (Countable (LowerSet S × 𝒳))
  | b + 1 => have := countable_traj (S := S) (𝒳 := 𝒳) b
      inferInstanceAs (Countable ((Traj S 𝒳 b × Option S) × (LowerSet S × 𝒳)))
lemma discreteMeasurableSpace_traj {S 𝒳 : Type*} [PartialOrder S] [Finite S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] : ∀ b : ℕ, DiscreteMeasurableSpace (Traj S 𝒳 b)
  | 0 => inferInstanceAs (DiscreteMeasurableSpace (LowerSet S × 𝒳))
  | b + 1 => have := countable_traj (S := S) (𝒳 := 𝒳) b
      have := discreteMeasurableSpace_traj (S := S) (𝒳 := 𝒳) b
      inferInstanceAs (DiscreteMeasurableSpace ((Traj S 𝒳 b × Option S) × (LowerSet S × 𝒳)))
/-- Construct a measurable kernel from any map out of a countable discrete space. -/
@[expose] noncomputable def mkCountableKernel {α β : Type*} [MeasurableSpace α] [Countable α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (f : α → Measure β) : Kernel α β :=
  ⟨f, measurable_of_countable f⟩
@[simp] lemma mkCountableKernel_apply {α β : Type*} [MeasurableSpace α] [Countable α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (f : α → Measure β) (x : α) :
    mkCountableKernel f x = f x := rfl
lemma isMarkovKernel_mkCountableKernel {α β : Type*} [MeasurableSpace α] [Countable α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] {f : α → Measure β}
    (hf : ∀ x, IsProbabilityMeasure (f x)) : IsMarkovKernel (mkCountableKernel f) := ⟨hf⟩
/-- Two-point weighted sum of Dirac measures `p • δ_{y₀} + q • δ_{y₁}`. -/
@[expose] noncomputable def twoPointMeasure {β : Type*} [MeasurableSpace β] (p q : ℝ≥0∞)
    (y₀ y₁ : β) : Measure β := p • Measure.dirac y₀ + q • Measure.dirac y₁
lemma isProbabilityMeasure_twoPointMeasure {β : Type*} [MeasurableSpace β] {p q : ℝ≥0∞}
    (hpq : p + q = 1) (y₀ y₁ : β) : IsProbabilityMeasure (twoPointMeasure p q y₀ y₁) :=
  ⟨by simp [twoPointMeasure, hpq]⟩
lemma twoPointMeasure_singleton {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] [DecidableEq β] (p q : ℝ≥0∞) (y₀ y₁ y : β) :
    twoPointMeasure p q y₀ y₁ {y} = (if y = y₀ then p else 0) + (if y = y₁ then q else 0) := by
  simp [twoPointMeasure, Set.indicator_apply, eq_comm]
lemma twoPointMeasure_half_ne_zero {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {y₀ y₁ y : β} (h : y = y₀ ∨ y = y₁) :
    twoPointMeasure (1 / 2) (1 / 2) y₀ y₁ {y} ≠ 0 := by
  classical
  rcases h with rfl | rfl <;> simp [twoPointMeasure_singleton]
/-- Uniform probability measure on `Fin N`. -/
@[expose] noncomputable def finUnif (N : ℕ) : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • Measure.count
instance isProbabilityMeasure_finUnif (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (finUnif N) := ⟨by simp [finUnif, Measure.count_univ,
  ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)]⟩
lemma finUnif_apply {N : ℕ} (E : Set (Fin N)) [DecidablePred (· ∈ E)] :
    finUnif N E = (N : ℝ≥0∞)⁻¹ * ((Finset.univ.filter (· ∈ E)).card : ℝ≥0∞) := by
  have hE : E = ((Finset.univ.filter (· ∈ E) : Finset (Fin N)) : Set (Fin N)) := by ext ω; simp
  rw [finUnif, smul_apply, smul_eq_mul]; conv_lhs => rw [hE]; rw [Measure.count_apply_finset]
lemma finUnif_ne_zero_of_nonempty {N : ℕ} {E : Set (Fin N)}
    [DecidablePred (· ∈ E)] (hne : (Finset.univ.filter (· ∈ E)).Nonempty) : finUnif N E ≠ 0 := by
  rw [finUnif_apply]; exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N))
    (Nat.cast_ne_zero.mpr hne.card_pos.ne')
lemma setAverage_finUnif {N : ℕ} [NeZero N] {E : Set (Fin N)} [DecidablePred (· ∈ E)]
    (f : Fin N → ℝ) : ⨍ ω in E, f ω ∂(finUnif N) =
      (∑ ω ∈ Finset.univ.filter (· ∈ E), f ω) / (Finset.univ.filter (· ∈ E)).card := by
  have hF : E = ((Finset.univ.filter (· ∈ E) : Finset (Fin N)) : Set (Fin N)) := by ext ω; simp
  have hint : ∫ ω in E, f ω ∂(finUnif N) =
      (N : ℝ)⁻¹ * ∑ ω ∈ Finset.univ.filter (· ∈ E), f ω := by
    rw [finUnif, Measure.restrict_smul, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]; conv_lhs => rw [hF]
    rw [setIntegral_finset _ Integrable.of_finite.integrableOn]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [setAverage_eq, smul_eq_mul, Measure.real, finUnif_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hint]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
lemma map_prod_eq_compProd_comap_of_singleton {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [Countable β] [DiscreteMeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} (hf : Measurable f)
    {g : Ω → β} (hg : Measurable g) {h : α → γ} (hh : Measurable h) (κ : Kernel γ β)
    [IsMarkovKernel κ] (hpt : ∀ (ω₀ : Ω) (y : β),
      P {ω | f ω = f ω₀ ∧ g ω = y} = P {ω | f ω = f ω₀} * κ (h (f ω₀)) {y}) :
    P.map (fun ω ↦ (f ω, g ω)) = P.map f ⊗ₘ κ.comap h hh := by
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  rw [Measure.map_apply (hf.prodMk hg) (measurableSet_singleton (x, y)),
    show ({(x, y)} : Set (α × β)) = {x} ×ˢ {y} by ext ⟨a, b⟩; simp,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ ((κ.comap h hh).measurable_coe (measurableSet_singleton y)),
    Kernel.comap_apply, Measure.map_apply hf (measurableSet_singleton x),
    show (fun ω ↦ (f ω, g ω)) ⁻¹' ({x} ×ˢ {y}) = {ω | f ω = x ∧ g ω = y} by ext ω; simp,
    show f ⁻¹' {x} = {ω | f ω = x} by ext ω; simp, smul_eq_mul]
  by_cases hex : ∃ ω₀, f ω₀ = x
  · rcases hex with ⟨ω₀, rfl⟩; exact hpt ω₀ y
  · push Not at hex; rw [show {ω | f ω = x ∧ g ω = y} = ∅ by ext ω; simp [hex ω],
      show {ω | f ω = x} = ∅ by ext ω; simp [hex ω]]; simp
private lemma condExp_comap_fintype_ae_eq {Ω ζ : Type*} [MeasurableSpace Ω] [Finite ζ]
    [MeasurableSpace ζ] [DiscreteMeasurableSpace ζ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ζ} (hZ : Measurable Z) {h : Ω → ℝ} (hh : Integrable h μ) :
    μ[h | MeasurableSpace.comap Z inferInstance] =ᵐ[μ]
      fun ω ↦ (∫ ω' in Z ⁻¹' {Z ω}, h ω' ∂μ) / μ.real (Z ⁻¹' {Z ω}) := by
  classical
  have := Fintype.ofFinite ζ
  let g : ζ → ℝ := fun z ↦ (∫ ω' in Z ⁻¹' {z}, h ω' ∂μ) / μ.real (Z ⁻¹' {z})
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] (g ∘ Z) :=
    (measurable_of_countable g).stronglyMeasurable.comp_measurable (comap_measurable Z)
  have hg_int : Integrable (g ∘ Z) μ :=
    Integrable.of_bound (hg_sm.mono hZ.comap_le).aestronglyMeasurable (∑ z : ζ, |g z|)
      (ae_of_all μ fun ω ↦ (Real.norm_eq_abs _).trans_le
        (Finset.single_le_sum (fun z _ ↦ abs_nonneg (g z)) (Finset.mem_univ (Z ω))))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le hh
    (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable).symm
  rintro S ⟨U, _, rfl⟩ _; let F : Finset ζ := Finset.univ.filter (· ∈ U)
  have hdisj : Set.Pairwise (F : Set ζ)
      (Function.onFun Disjoint fun z ↦ Z ⁻¹' ({z} : Set ζ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmZ : ∀ z ∈ F, MeasurableSet (Z ⁻¹' ({z} : Set ζ)) :=
    fun z _ ↦ hZ (measurableSet_singleton z)
  rw [show Z ⁻¹' U = ⋃ z ∈ F, Z ⁻¹' {z} by ext ω; simp [F],
    integral_biUnion_finset F hmZ hdisj (fun _ _ ↦ hh.integrableOn),
    integral_biUnion_finset F hmZ hdisj (fun _ _ ↦ hg_int.integrableOn)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [setIntegral_congr_fun (f := g ∘ Z) (g := fun _ ↦ g z) (hZ (measurableSet_singleton z))
    (fun ω hω ↦ congrArg g (by simpa using hω)), setIntegral_const, smul_eq_mul]
  by_cases hz : μ.real (Z ⁻¹' {z}) = 0
  · rw [hz, zero_mul, setIntegral_measure_zero h ((ENNReal.toReal_eq_zero_iff _).mp hz
      |>.resolve_right (measure_ne_top μ _))]
  · exact mul_div_cancel₀ _ hz
private lemma condIndepFun_of_measure_mul_eq {Ω ζ α β : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [Finite ζ] [MeasurableSpace ζ] [DiscreteMeasurableSpace ζ]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ζ}
    (hZ : Measurable Z) {f : Ω → α} (hf : Measurable f) {g : Ω → β} (hg : Measurable g)
    (hmul : ∀ (z : ζ) {s : Set α} (_ : MeasurableSet s) {t : Set β} (_ : MeasurableSet t),
      μ ((f ⁻¹' s ∩ g ⁻¹' t) ∩ Z ⁻¹' {z}) * μ (Z ⁻¹' {z}) =
        μ (f ⁻¹' s ∩ Z ⁻¹' {z}) * μ (g ⁻¹' t ∩ Z ⁻¹' {z})) : f ⟂ᵢ[Z, hZ; μ] g := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hf hg]; intro s t hs ht
  have hind : ∀ {E : Set Ω} (hE : MeasurableSet E),
      μ⟦E | MeasurableSpace.comap Z inferInstance⟧ =ᵐ[μ]
        fun ω ↦ μ.real (E ∩ Z ⁻¹' {Z ω}) / μ.real (Z ⁻¹' {Z ω}) := fun {E} hE ↦ by
    filter_upwards [condExp_comap_fintype_ae_eq hZ
      (Integrable.indicator (integrable_const (1 : ℝ)) hE)] with ω hω
    rw [hω, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  filter_upwards [hind ((hf hs).inter (hg ht)), hind (hf hs), hind (hg ht)] with ω hst hs' ht'
  rw [hst, hs', ht', div_mul_div_comm]
  by_cases hz : μ.real (Z ⁻¹' {Z ω}) = 0
  · simp [hz]
  · rw [← mul_div_mul_right (μ.real ((f ⁻¹' s ∩ g ⁻¹' t) ∩ Z ⁻¹' {Z ω})) _ hz,
      show μ.real ((f ⁻¹' s ∩ g ⁻¹' t) ∩ Z ⁻¹' {Z ω}) * μ.real (Z ⁻¹' {Z ω}) =
        μ.real (f ⁻¹' s ∩ Z ⁻¹' {Z ω}) * μ.real (g ⁻¹' t ∩ Z ⁻¹' {Z ω}) by
        simp only [Measure.real, ← ENNReal.toReal_mul, hmul (Z ω) hs ht]]
lemma finUnif_condIndepFun_of_const {N : ℕ} [NeZero N] {ζ α β : Type*}
    [Finite ζ] [MeasurableSpace ζ] [DiscreteMeasurableSpace ζ]
    [MeasurableSpace α] [MeasurableSpace β]
    {Z : Fin N → ζ} (hZ : Measurable Z) {z₀ : ζ} (hZc : ∀ ω, Z ω = z₀)
    (f : Fin N → α) (g : Fin N → β) (hcard : ∀ (p : α → Bool) (q : β → Bool),
      (Finset.univ.filter fun ω ↦ p (f ω) && q (g ω)).card * N =
        (Finset.univ.filter fun ω ↦ p (f ω)).card * (Finset.univ.filter fun ω ↦ q (g ω)).card) :
    f ⟂ᵢ[Z, hZ; finUnif N] g := by
  classical
  refine condIndepFun_of_measure_mul_eq hZ (measurable_of_countable f)
    (measurable_of_countable g) fun z {s} _ {t} _ ↦ ?_
  by_cases hz : z = z₀
  · subst hz; simp only [show Z ⁻¹' ({z} : Set ζ) = Set.univ by ext ω; simp [hZc ω],
      Set.inter_univ, finUnif_apply]
    have hn := hcard (fun a ↦ decide (a ∈ s)) (fun y ↦ decide (y ∈ t))
    rw [show (Finset.univ.filter fun ω ↦ ω ∈ f ⁻¹' s ∩ g ⁻¹' t) =
          Finset.univ.filter fun ω ↦ decide (f ω ∈ s) && decide (g ω ∈ t) by ext ω; simp,
      show (Finset.univ.filter fun ω ↦ ω ∈ f ⁻¹' s) =
          Finset.univ.filter fun ω ↦ decide (f ω ∈ s) by ext ω; simp,
      show (Finset.univ.filter fun ω ↦ ω ∈ g ⁻¹' t) =
          Finset.univ.filter fun ω ↦ decide (g ω ∈ t) by ext ω; simp,
      show (Finset.univ.filter fun ω : Fin N ↦ ω ∈ Set.univ).card = N by simp]
    calc (N : ℝ≥0∞)⁻¹ *
            ↑(Finset.univ.filter fun ω ↦ decide (f ω ∈ s) && decide (g ω ∈ t)).card *
          ((N : ℝ≥0∞)⁻¹ * N)
        = (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹ *
            ↑((Finset.univ.filter fun ω ↦ decide (f ω ∈ s) && decide (g ω ∈ t)).card * N) := by
            push_cast; ring
      _ = (N : ℝ≥0∞)⁻¹ * ↑(Finset.univ.filter fun ω ↦ decide (f ω ∈ s)).card *
            ((N : ℝ≥0∞)⁻¹ * ↑(Finset.univ.filter fun ω ↦ decide (g ω ∈ t)).card) := by
            rw [hn]; push_cast; ring
  · rw [show Z ⁻¹' ({z} : Set ζ) = ∅ by ext ω; simp [hZc ω, Ne.symm hz]]; simp
private def reconstructTraj {S 𝒳 : Type*} [LE S]
    (stepFn : ℕ → LowerSet S × 𝒳 → Option S → LowerSet S × 𝒳) :
    (L : ℕ) → (LowerSet S × 𝒳) → (Fin L → Option S) → Traj S 𝒳 L
  | 0, z₀, _ => z₀
  | L + 1, z₀, act =>
      let t := reconstructTraj stepFn L z₀ (fun k : Fin L ↦ act k.castSucc)
      ((t, act (Fin.last L)), stepFn L (trajLast t) (act (Fin.last L)))
private lemma reconstructTraj_eq_trajAux {S 𝒳 Ω : Type*} [LE S]
    (stepFn : ℕ → LowerSet S × 𝒳 → Option S → LowerSet S × 𝒳)
    {Z : ℕ → Ω → LowerSet S × 𝒳} {A : ℕ → Ω → Option S}
    (hstep : ∀ b ω, Z (b + 1) ω = stepFn b (Z b ω) (A b ω)) (ω : Ω) :
    ∀ L : ℕ, reconstructTraj stepFn L (Z 0 ω) (fun k : Fin L ↦ A k.1 ω) = trajAux Z A L ω
  | 0 => rfl
  | L + 1 => by
      dsimp only [reconstructTraj, Fin.val_castSucc, Fin.val_last]
      rw [reconstructTraj_eq_trajAux stepFn hstep ω L, trajLast_trajAux, ← hstep L ω]; rfl
/-- Deterministic reduced-state transition inserting admissible actions into the ideal. -/
@[expose] noncomputable def detIdealStep {S 𝒳 : Type*} [PartialOrder S] (z : LowerSet S × 𝒳) :
    Option S → LowerSet S × 𝒳
  | none => z
  | some a => let _ : Decidable (a ∈ admissibleAdditions z.1) := Classical.propDecidable _
      if ha : a ∈ admissibleAdditions z.1 then (insertAdmissible z.1 a ha, z.2) else z
@[simp] lemma detIdealStep_none {S 𝒳 : Type*} [PartialOrder S] (z : LowerSet S × 𝒳) :
    detIdealStep z none = z := rfl
lemma detIdealStep_some_of_mem {S 𝒳 : Type*} [PartialOrder S] (z : LowerSet S × 𝒳)
    {a : S} (ha : a ∈ admissibleAdditions z.1) :
    detIdealStep z (some a) = (insertAdmissible z.1 a ha, z.2) := by
  dsimp only [detIdealStep]; rw [dite_eq_left ha]
private lemma getElem_mem_admissible_walkIdeal_take {S : Type*} [PartialOrder S]
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {b : ℕ} (hb : b < γ.length) :
    (γ.actions[b]'(γ.length_def ▸ hb)) ∈
      admissibleAdditions (walkIdeal I₀ (γ.actions.take b)) := by
  have hadm := γ.admissible; conv at hadm => rw [← List.take_append_drop b γ.actions,
    List.drop_eq_getElem_cons (γ.length_def ▸ hb)]
  rw [isAdmissibleFrom_append, isAdmissibleFrom_cons] at hadm; exact hadm.2.1
/-- Cumulative reward along a list of optional actions under edge field `g`. -/
noncomputable def evalOptActions {S : Type*} [PartialOrder S] (g : EdgeField S) :
    LowerSet S → List (Option S) → ℝ
  | _, [] => 0 | I, none :: oas => evalOptActions g I oas
  | I, some a :: oas =>
      let _ : Decidable (a ∈ admissibleAdditions I) := Classical.propDecidable _
      if ha : a ∈ admissibleAdditions I then
        g ⟨I, a, ha⟩ + evalOptActions g (insertAdmissible I a ha) oas
      else evalOptActions g I oas
@[simp] lemma evalOptActions_nil {S : Type*} [PartialOrder S] (g : EdgeField S)
    (I : LowerSet S) : evalOptActions g I [] = 0 := by
  rw [evalOptActions.eq_1]
@[simp] lemma evalOptActions_cons_none {S : Type*} [PartialOrder S] (g : EdgeField S)
    (I : LowerSet S) (oas : List (Option S)) :
    evalOptActions g I (none :: oas) = evalOptActions g I oas := by
  rw [evalOptActions.eq_2]
lemma evalOptActions_cons_some_of_mem {S : Type*} [PartialOrder S] (g : EdgeField S)
    (I : LowerSet S) {a : S} (ha : a ∈ admissibleAdditions I) (oas : List (Option S)) :
    evalOptActions g I (some a :: oas) =
      g ⟨I, a, ha⟩ + evalOptActions g (insertAdmissible I a ha) oas := by
  rw [evalOptActions.eq_3, dite_eq_left ha]
lemma evalOptActions_cons_some_of_notMem {S : Type*} [PartialOrder S] (g : EdgeField S)
    (I : LowerSet S) {a : S} (ha : a ∉ admissibleAdditions I) (oas : List (Option S)) :
    evalOptActions g I (some a :: oas) = evalOptActions g I oas := by
  rw [evalOptActions.eq_3, dite_eq_right ha]
lemma evalOptActions_zero {S : Type*} [PartialOrder S] (I : LowerSet S) :
    ∀ oas : List (Option S), evalOptActions (0 : EdgeField S) I oas = 0
  | [] => rfl | none :: oas => evalOptActions_zero I oas
  | some a :: oas => by
      classical
      by_cases ha : a ∈ admissibleAdditions I
      · rw [evalOptActions_cons_some_of_mem _ I ha, Pi.zero_apply, zero_add,
          evalOptActions_zero _ oas]
      · rw [evalOptActions_cons_some_of_notMem _ I ha, evalOptActions_zero I oas]
lemma evalOptActions_map_some_aux {S : Type*} [PartialOrder S] (g : EdgeField S) :
    ∀ (as : List S) {I J : LowerSet S} (γ : AdmissiblePath I J),
      γ.actions = as → evalOptActions g I (as.map some) = pathValuation g γ
  | [], I, J, γ, hact => by
      have hIJ : I = J := by have hend := γ.end_eq; rw [hact, walkIdeal_nil] at hend; exact hend
      subst hIJ; rw [show γ = AdmissiblePath.nil I by ext1; simpa [AdmissiblePath.nil_actions]
        using hact, pathValuation_nil]; rfl
  | a :: as, I, J, γ, hact => by
      have hadm := γ.admissible; rw [hact, isAdmissibleFrom_cons] at hadm
      rcases hadm with ⟨ha, has⟩; have hend := γ.end_eq
      rw [hact, walkIdeal_cons, stepIdeal_eq_insertAdmissible I a ha] at hend
      rw [stepIdeal_eq_insertAdmissible I a ha] at has
      let γ' : AdmissiblePath (insertAdmissible I a ha) J := ⟨as, has, hend⟩
      rw [List.map_cons, evalOptActions_cons_some_of_mem g I ha,
        evalOptActions_map_some_aux g as γ' rfl,
        show γ = AdmissiblePath.cons a ha γ' by ext1; simpa [AdmissiblePath.cons_actions, γ']
          using hact, pathValuation_cons]
section FinitePosetHelpers
variable {S 𝒳 : Type*} [PartialOrder S] [Finite S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
lemma propensity_disintegration_of_det_on_range {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → LowerSet S × 𝒳}
    (hZ : ∀ b, Measurable (Z b)) {A : ℕ → Ω → Option S} (hA : ∀ b, Measurable (A b))
    (κ : Kernel (LowerSet S × 𝒳) (Option S)) [IsMarkovKernel κ] {b : ℕ}
    (hdet : ∀ ω : Ω, κ (Z b ω) = Measure.dirac (A b ω))
    (heq : ∀ ω₁ ω₂ : Ω, Z b ω₁ = Z b ω₂ → A b ω₁ = A b ω₂) :
    P.map (fun ω ↦ (trajAux Z A b ω, A b ω)) =
      P.map (trajAux Z A b) ⊗ₘ κ.comap trajLast measurable_trajLast := by
  have : Countable (Traj S 𝒳 b) := countable_traj b
  have : DiscreteMeasurableSpace (Traj S 𝒳 b) := discreteMeasurableSpace_traj b
  refine map_prod_eq_compProd_comap_of_singleton (measurable_trajAux hZ hA b) (hA b)
    measurable_trajLast κ fun ω₀ oa ↦ ?_
  rw [trajLast_trajAux, hdet ω₀, Measure.dirac_apply' _ (measurableSet_singleton oa)]
  by_cases hoa : A b ω₀ = oa
  · subst hoa; rw [show {ω | trajAux Z A b ω = trajAux Z A b ω₀ ∧ A b ω = A b ω₀} =
        {ω | trajAux Z A b ω = trajAux Z A b ω₀} by
      ext ω; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro ht
      exact heq ω ω₀ (by simpa only [trajLast_trajAux] using congrArg trajLast ht),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
  · rw [show {ω | trajAux Z A b ω = trajAux Z A b ω₀ ∧ A b ω = oa} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro ht hAw
      exact hoa ((heq ω ω₀
        (by simpa only [trajLast_trajAux] using congrArg trajLast ht)).symm.trans hAw),
      measure_empty, Set.indicator_of_notMem hoa, mul_zero]
lemma pathInducedStateLaw_detIdealStep
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    (htr : ∀ b, transKernel b =
      mkCountableKernel fun p ↦ Measure.dirac (detIdealStep p.1 (some p.2)))
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) (z₀ : LowerSet S × 𝒳) (hz₀ : z₀.1 = I₀) :
    ∀ {b : ℕ}, b ≤ γ.length → pathInducedStateLaw transKernel γ z₀ b =
      Measure.dirac (walkIdeal I₀ (γ.actions.take b), z₀.2)
  | 0, _ => by rw [pathInducedStateLaw_zero, List.take_zero, walkIdeal_nil]
               rcases z₀ with ⟨I, x⟩; dsimp only at hz₀; subst hz₀; rfl
  | b + 1, hb => by
      have : ∀ k, IsMarkovKernel (transKernel k) := fun k ↦ by
        rw [htr k]; exact isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
      have hb_lt : b < γ.length := Nat.lt_of_succ_le hb
      have hadm_b := getElem_mem_admissible_walkIdeal_take γ hb_lt
      rw [pathInducedStateLaw_succ_of_lt transKernel γ z₀ hb_lt,
        pathInducedStateLaw_detIdealStep transKernel htr γ z₀ hz₀ (Nat.le_of_lt hb_lt),
        Measure.dirac_bind (Kernel.measurable _), sliceActionKernel_apply, htr b,
        mkCountableKernel_apply, detIdealStep_some_of_mem _ hadm_b,
        List.take_succ_eq_append_getElem (γ.length_def ▸ hb_lt), walkIdeal_append,
        walkIdeal_cons, walkIdeal_nil, stepIdeal_eq_insertAdmissible _ _ hadm_b]
lemma propensity_disintegration_of_flip {N : ℕ} [NeZero N]
    {Z : ℕ → Fin N → LowerSet S × 𝒳} (hZ : ∀ k, Measurable (Z k))
    {A : ℕ → Fin N → Option S} (hA : ∀ k, Measurable (A k)) {b : ℕ}
    (act : LowerSet S × 𝒳 → Bool → Option S) (coin : Fin N → Bool) (σ : Fin N ≃ Fin N)
    (hA_eq : ∀ ω, A b ω = act (Z b ω) (coin ω))
    (htraj_inv : ∀ ω, trajAux Z A b (σ ω) = trajAux Z A b ω)
    (hcoin_flip : ∀ ω, coin (σ ω) = !coin ω) :
    (finUnif N).map (fun ω ↦ (trajAux Z A b ω, A b ω)) =
      (finUnif N).map (trajAux Z A b) ⊗ₘ
        (mkCountableKernel fun z ↦
          twoPointMeasure (1 / 2) (1 / 2) (act z false) (act z true)).comap
          trajLast measurable_trajLast := by
  classical
  have : Countable (Traj S 𝒳 b) := countable_traj b
  have : DiscreteMeasurableSpace (Traj S 𝒳 b) := discreteMeasurableSpace_traj b
  let κ : Kernel (LowerSet S × 𝒳) (Option S) :=
    mkCountableKernel fun z ↦ twoPointMeasure (1 / 2) (1 / 2) (act z false) (act z true)
  have : IsMarkovKernel κ := isMarkovKernel_mkCountableKernel fun _ ↦
    isProbabilityMeasure_twoPointMeasure (ENNReal.add_halves 1) _ _
  refine map_prod_eq_compProd_comap_of_singleton (measurable_trajAux hZ hA b) (hA b)
    measurable_trajLast κ fun ω₀ oa ↦ ?_
  rw [trajLast_trajAux, mkCountableKernel_apply, twoPointMeasure_singleton]
  let E : Finset (Fin N) := Finset.univ.filter fun ω ↦ trajAux Z A b ω = trajAux Z A b ω₀
  let Ef : Finset (Fin N) := E.filter fun ω ↦ coin ω = false
  let Et : Finset (Fin N) := E.filter fun ω ↦ coin ω = true
  have hdisj : Disjoint Ef Et := Finset.disjoint_left.mpr fun ω h1 h2 ↦ by
    have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2
    rw [c1] at c2; cases c2
  have hE_union : E = Ef ∪ Et := by
    ext ω; simp only [E, Ef, Et, Finset.mem_union, Finset.mem_filter]; cases coin ω <;> tauto
  have hEt_map : Et = Ef.map σ.toEmbedding := by
    ext ω; simp only [Et, Ef, E, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    refine ⟨fun ⟨ht, hc⟩ ↦ ⟨σ.symm ω, ⟨?_, ?_⟩, σ.apply_symm_apply ω⟩,
      fun ⟨ω', ⟨ht, hc⟩, hσ⟩ ↦ hσ ▸ ⟨(htraj_inv ω').trans ht, by rw [hcoin_flip, hc]; rfl⟩⟩
    · have hinv := htraj_inv (σ.symm ω)
      rw [σ.apply_symm_apply] at hinv; exact hinv.symm.trans ht
    · have hfl := hcoin_flip (σ.symm ω); rw [σ.apply_symm_apply, hc] at hfl
      cases hcs : coin (σ.symm ω) <;> [rfl; (rw [hcs] at hfl; cases hfl)]
  have hEt_card : Et.card = Ef.card := by rw [hEt_map, Finset.card_map]
  have hE_card : E.card = 2 * Ef.card := by
    rw [hE_union, Finset.card_union_of_disjoint hdisj, hEt_card, two_mul]
  let Eoa := Finset.univ.filter fun ω ↦ trajAux Z A b ω = trajAux Z A b ω₀ ∧ A b ω = oa
  have hEoa_eq : Eoa = (Ef.filter fun _ ↦ oa = act (Z b ω₀) false) ∪
      (Et.filter fun _ ↦ oa = act (Z b ω₀) true) := by
    ext ω
    simp only [Eoa, Ef, Et, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨ht, ha⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [hA_eq ω,
        show Z b ω = Z b ω₀ by simpa [trajLast_trajAux] using congrArg trajLast ht] at ha
      cases hc : coin ω <;> [exact Or.inl ⟨⟨ht, rfl⟩, (hc ▸ ha).symm⟩;
        exact Or.inr ⟨⟨ht, rfl⟩, (hc ▸ ha).symm⟩]
    · rcases h with ⟨⟨ht, hc⟩, hoa⟩ | ⟨⟨ht, hc⟩, hoa⟩ <;> exact ⟨ht, by rw [hA_eq ω,
        show Z b ω = Z b ω₀ by simpa [trajLast_trajAux] using congrArg trajLast ht, hc, hoa]⟩
  have hfilt_const : ∀ (F : Finset (Fin N)) (P : Prop) [Decidable P],
      (F.filter fun _ ↦ P).card = if P then F.card else 0 :=
    fun F P _ ↦ by by_cases hP : P <;> simp [hP]
  have hEoa_card : Eoa.card = (if oa = act (Z b ω₀) false then Ef.card else 0) +
      (if oa = act (Z b ω₀) true then Ef.card else 0) := by
    rw [hEoa_eq, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ Ef) (Finset.filter_subset _ Et)),
      hfilt_const, hfilt_const, hEt_card]
  have hhalf : (2 : ℝ≥0∞) * ((Ef.card : ℝ≥0∞) * 2⁻¹) = (Ef.card : ℝ≥0∞) := by
    rw [← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  rw [finUnif_apply, finUnif_apply,
    show (Finset.univ.filter fun ω : Fin N ↦
      ω ∈ {ω | trajAux Z A b ω = trajAux Z A b ω₀ ∧ A b ω = oa}) = Eoa by ext ω; simp [Eoa],
    show (Finset.univ.filter fun ω : Fin N ↦
      ω ∈ {ω | trajAux Z A b ω = trajAux Z A b ω₀}) = E by ext ω; simp [E], hEoa_card, hE_card]
  by_cases h1 : oa = act (Z b ω₀) false <;> by_cases h2 : oa = act (Z b ω₀) true <;>
    simp [h1, h2, mul_add, mul_assoc, hhalf]
end FinitePosetHelpers

section TcDefs
/-- Joint state-action process `(Z_b, A_b)` for the two-coin finite causal model. -/
noncomputable def tcZA {S 𝒳 : Type*} [PartialOrder S] [Finite S] [Finite 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S) :
    ℕ → Fin (4 * Nat.card (LowerSet S × 𝒳)) → (LowerSet S × 𝒳) × Option S
  | 0, ω => let z₀ := (Finite.equivFin (LowerSet S × 𝒳)).symm ⟨ω.1 / 4, by omega⟩
      (z₀, act0 z₀ (decide ((ω.1 / 2) % 2 = 1)))
  | 1, ω => let z₁ := detIdealStep (tcZA act0 act1 detAct 0 ω).1 (tcZA act0 act1 detAct 0 ω).2
      (z₁, act1 z₁ (decide (ω.1 % 2 = 1)))
  | m + 2, ω =>
      let zm :=
        detIdealStep (tcZA act0 act1 detAct (m + 1) ω).1 (tcZA act0 act1 detAct (m + 1) ω).2
      (zm, detAct m zm)
lemma tcZA_zero_snd {S 𝒳 : Type*} [PartialOrder S] [Finite S] [Finite 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S)
    (ω : Fin (4 * Nat.card (LowerSet S × 𝒳))) :
    (tcZA act0 act1 detAct 0 ω).2 =
      act0 (tcZA act0 act1 detAct 0 ω).1 (decide ((ω.1 / 2) % 2 = 1)) := by
  rw [tcZA.eq_1]
lemma tcZA_one_fst {S 𝒳 : Type*} [PartialOrder S] [Finite S] [Finite 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S)
    (ω : Fin (4 * Nat.card (LowerSet S × 𝒳))) :
    (tcZA act0 act1 detAct 1 ω).1 =
      detIdealStep (tcZA act0 act1 detAct 0 ω).1 (tcZA act0 act1 detAct 0 ω).2 := by
  rw [tcZA.eq_2]
lemma tcZA_one_snd {S 𝒳 : Type*} [PartialOrder S] [Finite S] [Finite 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S)
    (ω : Fin (4 * Nat.card (LowerSet S × 𝒳))) :
    (tcZA act0 act1 detAct 1 ω).2 =
      act1 (tcZA act0 act1 detAct 1 ω).1 (decide (ω.1 % 2 = 1)) := by
  rw [tcZA.eq_2]
/-- Stage-dependent propensity kernel for the two-coin finite causal model. -/
noncomputable def tcPropensity {S 𝒳 : Type*} [PartialOrder S] [Finite S] [MeasurableSpace S]
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S) :
    ℕ → Kernel (LowerSet S × 𝒳) (Option S)
  | 0 => mkCountableKernel fun z ↦ twoPointMeasure (1 / 2) (1 / 2) (act0 z false) (act0 z true)
  | 1 => mkCountableKernel fun z ↦ twoPointMeasure (1 / 2) (1 / 2) (act1 z false) (act1 z true)
  | m + 2 => mkCountableKernel fun z ↦ Measure.dirac (detAct m z)
lemma tcPropensity_zero {S 𝒳 : Type*} [PartialOrder S] [Finite S] [MeasurableSpace S]
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S) :
    tcPropensity act0 act1 detAct 0 =
      mkCountableKernel fun z ↦ twoPointMeasure (1 / 2) (1 / 2) (act0 z false) (act0 z true) := by
  rw [tcPropensity.eq_1]
lemma tcPropensity_one {S 𝒳 : Type*} [PartialOrder S] [Finite S] [MeasurableSpace S]
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S) :
    tcPropensity act0 act1 detAct 1 =
      mkCountableKernel fun z ↦ twoPointMeasure (1 / 2) (1 / 2) (act1 z false) (act1 z true) := by
  rw [tcPropensity.eq_2]
lemma tcPropensity_add_two {S 𝒳 : Type*} [PartialOrder S] [Finite S] [MeasurableSpace S]
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S)
    (m : ℕ) :
    tcPropensity act0 act1 detAct (m + 2) =
      mkCountableKernel fun z ↦ Measure.dirac (detAct m z) := by
  rw [tcPropensity.eq_3]
instance isMarkov_tcPropensity {S 𝒳 : Type*} [PartialOrder S] [Finite S] [MeasurableSpace S]
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S) :
    ∀ b : ℕ, IsMarkovKernel (tcPropensity act0 act1 detAct b)
  | 0 => isMarkovKernel_mkCountableKernel fun _ ↦
      isProbabilityMeasure_twoPointMeasure (ENNReal.add_halves 1) _ _
  | 1 => isMarkovKernel_mkCountableKernel fun _ ↦
      isProbabilityMeasure_twoPointMeasure (ENNReal.add_halves 1) _ _
  | _ + 2 => isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
end TcDefs

section FinitePosetModels
variable {S 𝒳 : Type*} [PartialOrder S] [Fintype S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
lemma obsOutcomeReg_eq_setAverage_of_pos (M : LongitudinalCausalModel S 𝒳) (L : ℕ)
    {y : (LowerSet S × 𝒳) × (Fin L → Option S) × (LowerSet S × 𝒳)}
    (hy : M.P (obsEndKey M L ⁻¹' {y}) ≠ 0) :
    obsOutcomeReg M L y = ⨍ ω in obsEndKey M L ⁻¹' {y}, M.R_obs L ω ∂M.P := by
  have hset := setIntegral_condExp (M.measurable_obsEndKey L).comap_le (M.integrable_R_obs L)
    ⟨{y}, measurableSet_singleton y, rfl⟩
  have hcomp := obsOutcomeReg_comp_eq_condExp M L
  have hlhs : ∫ ω in obsEndKey M L ⁻¹' {y},
      M.P[M.R_obs L | MeasurableSpace.comap (obsEndKey M L) inferInstance] ω ∂M.P =
      M.P.real (obsEndKey M L ⁻¹' {y}) * obsOutcomeReg M L y := by
    rw [setIntegral_congr_fun (g := fun _ ↦ obsOutcomeReg M L y)
        ((M.measurable_obsEndKey L) (measurableSet_singleton y))
        (fun ω hω ↦ (congrFun hcomp ω).symm.trans
          (congrArg (obsOutcomeReg M L) (by simpa using hω))),
      setIntegral_const, smul_eq_mul]
  rw [setAverage_eq, smul_eq_mul, ← hset, hlhs, Measure.real, ← mul_assoc,
    inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hy, measure_ne_top _ _⟩), one_mul]
lemma trans_disintegration_of_det {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → LowerSet S × 𝒳} (hZ : ∀ b, Measurable (Z b))
    {A : ℕ → Ω → Option S} (hA : ∀ b, Measurable (A b))
    (stepFn : LowerSet S × 𝒳 → Option S → LowerSet S × 𝒳) {b : ℕ}
    (hstep : ∀ ω, Z (b + 1) ω = stepFn (Z b ω) (A b ω)) :
    P.map (fun ω ↦ ((trajAux Z A b ω, A b ω), Z (b + 1) ω)) =
      P.map (fun ω ↦ (trajAux Z A b ω, A b ω)) ⊗ₘ
        (stepKernel (mkCountableKernel fun p ↦ Measure.dirac (stepFn p.1 (some p.2)))
          (mkCountableKernel fun z ↦ Measure.dirac (stepFn z none))).comap
          (Prod.map trajLast id) (measurable_trajLast.prodMap measurable_id) := by
  have : Countable (Traj S 𝒳 b) := countable_traj b
  have : DiscreteMeasurableSpace (Traj S 𝒳 b) := discreteMeasurableSpace_traj b
  have : IsMarkovKernel (mkCountableKernel fun p : (LowerSet S × 𝒳) × S ↦
      Measure.dirac (stepFn p.1 (some p.2))) :=
    isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
  have : IsMarkovKernel (mkCountableKernel fun z : LowerSet S × 𝒳 ↦
      Measure.dirac (stepFn z none)) := isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
  refine map_prod_eq_compProd_comap_of_singleton ((measurable_trajAux hZ hA b).prodMk (hA b))
    (hZ (b + 1)) (measurable_trajLast.prodMap measurable_id) _ fun ω₀ z' ↦ ?_
  have hsk : stepKernel (mkCountableKernel fun p ↦ Measure.dirac (stepFn p.1 (some p.2)))
      (mkCountableKernel fun z ↦ Measure.dirac (stepFn z none)) (Z b ω₀, A b ω₀) =
      Measure.dirac (stepFn (Z b ω₀) (A b ω₀)) := by cases A b ω₀ <;> rfl
  simp only [Prod.map_apply, id_eq, trajLast_trajAux, hsk,
    Measure.dirac_apply' _ (measurableSet_singleton z')]
  by_cases hz : stepFn (Z b ω₀) (A b ω₀) = z'
  · subst hz; rw [show {ω | (trajAux Z A b ω, A b ω) = (trajAux Z A b ω₀, A b ω₀) ∧
        Z (b + 1) ω = stepFn (Z b ω₀) (A b ω₀)} =
        {ω | (trajAux Z A b ω, A b ω) = (trajAux Z A b ω₀, A b ω₀)} by
      ext ω; simp only [Set.mem_ofPred_eq, Prod.mk.injEq, and_iff_left_iff_imp]; rintro ⟨ht, ha⟩
      rw [hstep ω,
        show Z b ω = Z b ω₀ by simpa [trajLast_trajAux] using congrArg trajLast ht, ha],
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
  · rw [show {ω | (trajAux Z A b ω, A b ω) = (trajAux Z A b ω₀, A b ω₀) ∧ Z (b + 1) ω = z'} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Prod.mk.injEq,
        not_and]; rintro ⟨ht, ha⟩ hZ'
      exact hz (by rw [← hZ', hstep ω,
        show Z b ω = Z b ω₀ by simpa [trajLast_trajAux] using congrArg trajLast ht, ha]),
      measure_empty, Set.indicator_of_notMem hz, mul_zero]
private lemma condIndep_A_traj (M : LongitudinalCausalModel S 𝒳) (b : ℕ) :
    M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] M.traj b := by
  refine condIndepFun_of_measure_mul_eq (M.measurable_Z b) (M.measurable_A b)
    (M.measurable_traj b) fun z {s} hs {t} ht ↦ ?_
  have key : ∀ {W : Set (Traj S 𝒳 b)} (hW : MeasurableSet W),
      M.P ((M.A b ⁻¹' s ∩ M.traj b ⁻¹' W) ∩ M.Z b ⁻¹' {z}) =
        M.propensity b z s * M.P (M.traj b ⁻¹' W ∩ M.Z b ⁻¹' {z}) := fun {W} hW ↦ by
    let Wz : Set (Traj S 𝒳 b) := W ∩ trajLast (b := b) ⁻¹' {z}
    have hWz : MeasurableSet Wz :=
      hW.inter ((measurable_trajLast (b := b)) (measurableSet_singleton z))
    rw [show (M.A b ⁻¹' s ∩ M.traj b ⁻¹' W) ∩ M.Z b ⁻¹' {z} =
        (fun ω ↦ (trajAux M.Z M.A b ω, M.A b ω)) ⁻¹' (Wz ×ˢ s) by
        ext ω; simp only [Wz, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
          Set.mem_singleton_iff, trajLast_trajAux, LongitudinalCausalModel.traj_def]; tauto,
      ← Measure.map_apply ((measurable_trajAux M.measurable_Z M.measurable_A b).prodMk
        (M.measurable_A b)) (hWz.prod hs), M.propensity_disintegration b,
      Measure.compProd_apply_prod hWz hs,
      setLIntegral_congr_fun (g := fun _ ↦ M.propensity b z s) hWz
        (fun x hx ↦ by rw [Kernel.comap_apply, hx.2]),
      setLIntegral_const Wz _,
      Measure.map_apply (measurable_trajAux M.measurable_Z M.measurable_A b) hWz,
      show M.traj b ⁻¹' W ∩ M.Z b ⁻¹' {z} = trajAux M.Z M.A b ⁻¹' Wz by
        ext ω; simp [Wz, LongitudinalCausalModel.traj_def]]
  have huniv := key MeasurableSet.univ
  simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter] at huniv
  rw [key ht, huniv, mul_assoc, mul_comm (M.P (M.traj b ⁻¹' t ∩ M.Z b ⁻¹' {z})), ← mul_assoc]
lemma condExp_R_obs_eq_of_det_step (M : LongitudinalCausalModel S 𝒳)
    (stepFn : ℕ → LowerSet S × 𝒳 → Option S → LowerSet S × 𝒳)
    (hstep : ∀ b ω, M.Z (b + 1) ω = stepFn b (M.Z b ω) (M.A b ω)) (L : ℕ) :
    M.P[M.R_obs L | MeasurableSpace.comap
      (fun ω ↦ (M.Z L ω, fun k : Fin L ↦ M.A k.1 ω, M.Z 0 ω)) inferInstance] =ᵐ[M.P]
    M.P[M.R_obs L | MeasurableSpace.comap
      (fun ω ↦ (M.traj L ω, fun k : Fin L ↦ M.A k.1 ω)) inferInstance] := by
  let f₁ := fun ω ↦ (M.Z L ω, fun k : Fin L ↦ M.A k.1 ω, M.Z 0 ω)
  let f₂ := fun ω ↦ (M.traj L ω, fun k : Fin L ↦ M.A k.1 ω)
  let φ₁ : Traj S 𝒳 L × (Fin L → Option S) →
      (LowerSet S × 𝒳) × (Fin L → Option S) × (LowerSet S × 𝒳) :=
    fun p ↦ (trajLast p.1, p.2, trajHead p.1)
  have hφ₁ : Measurable φ₁ := (measurable_trajLast.comp measurable_fst).prodMk
    (measurable_snd.prodMk (measurable_trajHead.comp measurable_fst))
  have hf₁_eq : f₁ = φ₁ ∘ f₂ := funext fun ω ↦ Prod.ext
    (by change M.Z L ω = trajLast (M.traj L ω)
        rw [LongitudinalCausalModel.traj_def, trajLast_trajAux])
    (Prod.ext rfl (by change M.Z 0 ω = trajHead (M.traj L ω)
                      rw [LongitudinalCausalModel.traj_def, trajHead_trajAux]))
  let φ₂ : (LowerSet S × 𝒳) × (Fin L → Option S) × (LowerSet S × 𝒳) →
      Traj S 𝒳 L × (Fin L → Option S) := fun q ↦ (reconstructTraj stepFn L q.2.2 q.2.1, q.2.1)
  have hf₂_eq : f₂ = φ₂ ∘ f₁ := funext fun ω ↦ Prod.ext
    (by change M.traj L ω = reconstructTraj stepFn L (M.Z 0 ω) (fun k : Fin L ↦ M.A k.1 ω)
        rw [reconstructTraj_eq_trajAux stepFn hstep ω L, LongitudinalCausalModel.traj_def]) rfl
  rw [show MeasurableSpace.comap f₁ inferInstance = MeasurableSpace.comap f₂ inferInstance from
    le_antisymm
      (by rw [hf₁_eq, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hφ₁.comap_le)
      (by rw [hf₂_eq, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_of_countable φ₂).comap_le)]
omit [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] in
private lemma QValue_eq_const_of_pos [MeasurableSingletonClass 𝒳]
    (M : LongitudinalCausalModel S 𝒳) {I J : LowerSet S} (γ : AdmissiblePath I J)
    {z : LowerSet S × 𝒳} (hz : (M.P.map (M.Z 0)) {z} ≠ 0)
    {c : ℝ} (hc : ∀ ω, M.Z 0 ω = z → M.R_pot γ ω = c) :
    M.QValue γ z = c := by
  have hpos : M.P.real (M.Z 0 ⁻¹' {z}) ≠ 0 := by
    rw [Measure.real, ← Measure.map_apply (M.measurable_Z 0) (measurableSet_singleton z)]
    exact ENNReal.toReal_ne_zero.mpr ⟨hz, measure_ne_top _ _⟩
  rw [M.QValue_eq_setAverage_of_pos γ hz, setAverage_eq, smul_eq_mul,
    setIntegral_congr_fun ((M.measurable_Z 0) (measurableSet_singleton z)) (fun ω hω ↦ hc ω hω),
    setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
lemma isSupportedPath_of_detIdealStep (M : LongitudinalCausalModel S 𝒳)
    (htr : ∀ b, M.transKernel b =
      mkCountableKernel fun p ↦ Measure.dirac (detIdealStep p.1 (some p.2)))
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) (z₀ : LowerSet S × 𝒳) (hz₀ : z₀.1 = I₀)
    (hpos : ∀ (b : ℕ) (hb : b < γ.length),
      (γ.actions[b]'(γ.length_def ▸ hb)) ∈ admissibleAdditions (walkIdeal I₀ (γ.actions.take b)) →
      M.propensity b (walkIdeal I₀ (γ.actions.take b), z₀.2)
        {some (γ.actions[b]'(γ.length_def ▸ hb))} ≠ 0) : IsSupportedPath M z₀ γ := by
  rw [isSupportedPath_iff]; refine ⟨hz₀, fun b hb ↦ ?_⟩
  rw [pathInducedStateLaw_detIdealStep M.transKernel htr γ z₀ hz₀ (Nat.le_of_lt hb)]
  let zb : LowerSet S × 𝒳 := (walkIdeal I₀ (γ.actions.take b), z₀.2)
  have hp : 0 < (M.propensity b zb {some (γ.actions[b]'(γ.length_def ▸ hb))}).toReal :=
    ENNReal.toReal_pos
      (hpos b hb (getElem_mem_admissible_walkIdeal_take γ hb)) (measure_ne_top _ _)
  rw [ae_iff, Measure.dirac_apply' zb (DiscreteMeasurableSpace.forall_measurableSet _)]
  exact Set.indicator_of_notMem (fun hn ↦ (Set.mem_ofPred_eq.mp hn) hp) _
omit [Finite 𝒳] [DiscreteMeasurableSpace 𝒳] in
private lemma isConsistent_of_evalOptActions (M : LongitudinalCausalModel S 𝒳)
    (gOf : LowerSet S × 𝒳 → EdgeField S)
    (hobs : ∀ L ω, M.R_obs L ω =
      evalOptActions (gOf (M.Z 0 ω)) (M.Z 0 ω).1 ((List.finRange L).map fun k ↦ M.A k.1 ω))
    (hpot : ∀ {I J : LowerSet S} (γ : AdmissiblePath I J) (ω : M.Ω),
      M.R_pot γ ω = pathValuation (gOf (M.Z 0 ω)) γ) : IsConsistent M := by
  rw [isConsistent_iff]; intro I J γ ω hI hA
  have hlist : ((List.finRange γ.length).map fun k ↦ M.A k.1 ω) = γ.actions.map some :=
    List.ext_getElem (by simp [AdmissiblePath.length_def]) fun i hi1 _ ↦ by
      simp only [List.getElem_map, List.getElem_finRange]; exact hA ⟨i, by simpa using hi1⟩
  rw [hobs γ.length ω, hI, hlist, evalOptActions_map_some_aux (gOf (M.Z 0 ω)) γ.actions γ rfl,
    hpot γ ω]
/-- Construct a finite-state two-coin longitudinal causal model from stage actions and edge
fields. -/
noncomputable def mkTwoCoinCausalModel [Nonempty 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S)
    (gOf : LowerSet S × 𝒳 → EdgeField S) : LongitudinalCausalModel S 𝒳 :=
  have : Finite (LowerSet S) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have hKpos : 0 < Nat.card (LowerSet S × 𝒳) := Nat.card_pos
  have : NeZero (4 * Nat.card (LowerSet S × 𝒳)) := ⟨by omega⟩
  let Z := fun b ω ↦ (tcZA act0 act1 detAct b ω).1
  let A := fun b ω ↦ (tcZA act0 act1 detAct b ω).2
  { Ω := Fin (4 * Nat.card (LowerSet S × 𝒳)), P := finUnif (4 * Nat.card (LowerSet S × 𝒳))
    Z := Z, measurable_Z := fun b ↦ measurable_of_countable (Z b)
    A := A, measurable_A := fun b ↦ measurable_of_countable (A b)
    R_obs := fun L ω ↦
      evalOptActions (gOf (Z 0 ω)) (Z 0 ω).1 ((List.finRange L).map fun k ↦ A k.1 ω)
    measurable_R_obs := fun _ ↦ measurable_of_countable _, integrable_R_obs := fun _ ↦ .of_finite
    R_pot := fun γ ω ↦ pathValuation (gOf (Z 0 ω)) γ
    measurable_R_pot := fun _ ↦ measurable_of_countable _, integrable_R_pot := fun _ ↦ .of_finite
    propensity := tcPropensity act0 act1 detAct, isMarkov_propensity := inferInstance
    transKernel := fun _ ↦ mkCountableKernel fun p ↦ Measure.dirac (detIdealStep p.1 (some p.2))
    isMarkov_transKernel := fun _ ↦ isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
    idleKernel := fun _ ↦ mkCountableKernel fun z ↦ Measure.dirac (detIdealStep z none)
    isMarkov_idleKernel := fun _ ↦ isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
    propensity_disintegration
      | 0 => by
          let σ₀ : Fin (4 * Nat.card (LowerSet S × 𝒳)) ≃ Fin (4 * Nat.card (LowerSet S × 𝒳)) :=
            ⟨fun ω ↦ ⟨4 * (ω.1 / 4) + (ω.1 + 2) % 4, by omega⟩,
             fun ω ↦ ⟨4 * (ω.1 / 4) + (ω.1 + 2) % 4, by omega⟩,
             fun ω ↦ Fin.ext (by dsimp only; omega), fun ω ↦ Fin.ext (by dsimp only; omega)⟩
          exact propensity_disintegration_of_flip (fun k ↦ measurable_of_countable (Z k))
            (fun k ↦ measurable_of_countable (A k)) act0 (fun ω ↦ decide ((ω.1 / 2) % 2 = 1)) σ₀
            (fun _ ↦ rfl) (fun ω ↦ congrArg (Finite.equivFin (LowerSet S × 𝒳)).symm
              (Fin.ext (by dsimp [σ₀]; omega)))
            (fun ω ↦ by dsimp only [σ₀]; apply Bool.eq_iff_iff.mpr; simp; omega)
      | 1 => by
          let σ₁ : Fin (4 * Nat.card (LowerSet S × 𝒳)) ≃ Fin (4 * Nat.card (LowerSet S × 𝒳)) :=
            ⟨fun ω ↦ ⟨2 * (ω.1 / 2) + (1 - ω.1 % 2), by omega⟩,
             fun ω ↦ ⟨2 * (ω.1 / 2) + (1 - ω.1 % 2), by omega⟩,
             fun ω ↦ Fin.ext (by dsimp only; omega), fun ω ↦ Fin.ext (by dsimp only; omega)⟩
          refine propensity_disintegration_of_flip (fun j ↦ measurable_of_countable (Z j))
            (fun j ↦ measurable_of_countable (A j)) act1 (fun ω ↦ decide (ω.1 % 2 = 1)) σ₁
            (fun _ ↦ rfl) (fun ω ↦ ?_)
            (fun ω ↦ by dsimp only [σ₁]; apply Bool.eq_iff_iff.mpr; simp; omega)
          have hZ0 : Z 0 (σ₁ ω) = Z 0 ω :=
            congrArg (Finite.equivFin (LowerSet S × 𝒳)).symm (Fin.ext (by dsimp [σ₁]; omega))
          have hC0 : decide (((σ₁ ω).1 / 2) % 2 = 1) = decide ((ω.1 / 2) % 2 = 1) := by
            dsimp only [σ₁]; apply Bool.eq_iff_iff.mpr; simp; omega
          have hA0 : A 0 (σ₁ ω) = A 0 ω := by
            change act0 (Z 0 (σ₁ ω)) _ = act0 (Z 0 ω) _; rw [hZ0, hC0]
          change ((Z 0 (σ₁ ω), A 0 (σ₁ ω)), detIdealStep (Z 0 (σ₁ ω)) (A 0 (σ₁ ω))) =
            ((Z 0 ω, A 0 ω), detIdealStep (Z 0 ω) (A 0 ω))
          rw [hZ0, hA0]
      | m + 2 => propensity_disintegration_of_det_on_range (fun j ↦ measurable_of_countable (Z j))
          (fun j ↦ measurable_of_countable (A j)) (tcPropensity act0 act1 detAct (m + 2))
          (fun _ ↦ rfl) (fun _ _ hZeq ↦ congrArg (detAct m) hZeq)
    trans_disintegration := fun b ↦ trans_disintegration_of_det
      (fun j ↦ measurable_of_countable (Z j)) (fun j ↦ measurable_of_countable (A j))
      detIdealStep (by intro ω; cases b with | zero => rfl | succ k => cases k <;> rfl) }
lemma mkTwoCoinCausalModel_propensity [Nonempty 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S)
    (gOf : LowerSet S × 𝒳 → EdgeField S) :
    (mkTwoCoinCausalModel act0 act1 detAct gOf).propensity =
      tcPropensity act0 act1 detAct := by
  dsimp [mkTwoCoinCausalModel]
lemma mkTwoCoinCausalModel_transKernel [Nonempty 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S)
    (gOf : LowerSet S × 𝒳 → EdgeField S) :
    (mkTwoCoinCausalModel act0 act1 detAct gOf).transKernel =
      fun _ ↦ mkCountableKernel fun p ↦ Measure.dirac (detIdealStep p.1 (some p.2)) := by
  dsimp [mkTwoCoinCausalModel]
lemma obsLaw_mkTwoCoinCausalModel_congr [Nonempty 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S)
    (g₁ g₂ : LowerSet S × 𝒳 → EdgeField S)
    (hR : ∀ (L : ℕ) (ω : Fin (4 * Nat.card (LowerSet S × 𝒳))),
      evalOptActions (g₁ (tcZA act0 act1 detAct 0 ω).1) (tcZA act0 act1 detAct 0 ω).1.1
        ((List.finRange L).map fun k ↦ (tcZA act0 act1 detAct k.1 ω).2) =
      evalOptActions (g₂ (tcZA act0 act1 detAct 0 ω).1) (tcZA act0 act1 detAct 0 ω).1.1
        ((List.finRange L).map fun k ↦ (tcZA act0 act1 detAct k.1 ω).2)) :
    obsLaw (mkTwoCoinCausalModel act0 act1 detAct g₁) =
      obsLaw (mkTwoCoinCausalModel act0 act1 detAct g₂) := by
  rw [obsLaw_def, obsLaw_def]
  exact congrArg (Measure.map · _)
    (funext fun ω ↦ Prod.ext rfl (Prod.ext rfl (funext fun L ↦ hR L ω)))
lemma mkTwoCoinCausalModel_props [Nonempty 𝒳]
    (act0 act1 : LowerSet S × 𝒳 → Bool → Option S) (detAct : ℕ → LowerSet S × 𝒳 → Option S)
    (gOf : LowerSet S × 𝒳 → EdgeField S) :
    let M := mkTwoCoinCausalModel act0 act1 detAct gOf
    IsConsistent M ∧ HasReducedStateIgnorability M ∧ IsMarkovReducedState M ∧
    HasAdditiveStructuralMean M ∧ (∀ z : LowerSet S × 𝒳, (M.P.map (M.Z 0)) {z} ≠ 0) ∧
    (∀ (z : LowerSet S × 𝒳) {I J : LowerSet S} (γ : AdmissiblePath I J),
      M.QValue γ z = pathValuation (gOf z) γ) := by
  classical
  have : Finite (LowerSet S) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have hKpos : 0 < Nat.card (LowerSet S × 𝒳) := Nat.card_pos
  have : NeZero (4 * Nat.card (LowerSet S × 𝒳)) := ⟨by omega⟩
  let M := mkTwoCoinCausalModel act0 act1 detAct gOf
  have hMarkov : IsMarkovReducedState M := by
    refine ⟨fun b _ _ γ ↦ ?_, condExp_R_obs_eq_of_det_step M (fun _ ↦ detIdealStep) fun k _ ↦ by
      cases k with | zero => rfl | succ j => cases j <;> rfl⟩
    rw [show (fun ω ↦ (M.traj b ω, M.R_pot γ ω)) =
        (fun t : Traj S 𝒳 b ↦ (t, pathValuation (gOf (trajHead t)) γ)) ∘ M.traj b from
      funext fun ω ↦ Prod.ext rfl (by
        change pathValuation (gOf (M.Z 0 ω)) γ = pathValuation (gOf (trajHead (M.traj b ω))) γ
        rw [LongitudinalCausalModel.traj_def, trajHead_trajAux])]
    exact (condIndep_A_traj M b).comp measurable_id (measurable_id.prodMk
      ((measurable_of_countable fun z ↦ pathValuation (gOf z) γ).comp measurable_trajHead))
  have hpos : ∀ z : LowerSet S × 𝒳, (M.P.map (M.Z 0)) {z} ≠ 0 := fun z ↦ by
    rw [Measure.map_apply (M.measurable_Z 0) (measurableSet_singleton z)]
    let k := Finite.equivFin (LowerSet S × 𝒳) z
    have hk : k.1 < Nat.card (LowerSet S × 𝒳) := k.isLt
    let ω₀ : Fin (4 * Nat.card (LowerSet S × 𝒳)) := ⟨4 * k.1, by omega⟩
    have hω₀ : (tcZA act0 act1 detAct 0 ω₀).1 = z := by
      dsimp only [tcZA]
      rw [show (⟨ω₀.1 / 4, by omega⟩ : Fin (Nat.card (LowerSet S × 𝒳))) = k from
        Fin.ext (by dsimp [ω₀]; omega), Equiv.symm_apply_apply]
    exact finUnif_ne_zero_of_nonempty ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, hω₀⟩⟩
  have hQ : ∀ (z : LowerSet S × 𝒳) {I J : LowerSet S} (γ : AdmissiblePath I J),
      M.QValue γ z = pathValuation (gOf z) γ := fun z _ _ γ ↦
    QValue_eq_const_of_pos M γ (hpos z) fun ω hω ↦ congrArg (pathValuation · γ) (congrArg gOf hω)
  exact ⟨isConsistent_of_evalOptActions M gOf (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
    hMarkov.hasReducedStateIgnorability, hMarkov,
    (hasAdditiveStructuralMean_iff M).mpr fun z ↦ ⟨gOf z, fun γ ↦ hQ z γ⟩, hpos, hQ⟩
end FinitePosetModels
end FiniteToolkit

/-! ### Joint Intended-Domain Non-Vacuity Witness on `Bool × Bool` -/
section BoolProdWitness
private noncomputable def bpDetAct (I : LowerSet (Bool × Bool)) : Option (Bool × Bool) :=
  let _ : DecidablePred (· ∈ I) := Classical.decPred _
  if (false, false) ∉ I then some (false, false)
  else if (false, true) ∉ I then some (false, true)
  else if (true, false) ∉ I then some (true, false)
  else if (true, true) ∉ I then some (true, true) else none
private noncomputable def bpCoinAct (z : LowerSet (Bool × Bool) × Bool) (c : Bool) :
    Option (Bool × Bool) :=
  let _ : DecidableEq (LowerSet (Bool × Bool)) := Classical.decEq _
  if z.1 = boolProdDiamond.base then if c then some (false, true) else some (true, false)
  else bpDetAct z.1
private lemma bpDetAct_eq_some {I : LowerSet (Bool × Bool)} {a : Bool × Bool}
    (hne : I ≠ boolProdDiamond.base) (ha : a ∈ admissibleAdditions I) : bpDetAct I = some a := by
  have ⟨hna, hlt⟩ := (mem_admissibleAdditions_iff I a).mp ha; dsimp only [bpDetAct]
  rcases a with ⟨_ | _, _ | _⟩
  · simp [hna]
  · simp [hna, hlt (false, false) (by rw [lt_iff_le_not_ge]; decide)]
  · have hff : ((false, false) : Bool × Bool) ∈ I :=
      hlt (false, false) (by rw [lt_iff_le_not_ge]; decide)
    have hft : ((false, true) : Bool × Bool) ∈ I := by
      by_contra hft; apply hne; rw [boolProdDiamond_base_eq]; ext p
      have htt : ((true, true) : Bool × Bool) ∉ I :=
        fun htt ↦ hna (I.lower (show (true, false) ≤ (true, true) by decide) htt)
      change p ∈ I ↔ p ≤ (false, false)
      rcases p with ⟨_ | _, _ | _⟩ <;> simp [hff, hft, hna, htt]
    simp [hff, hft, hna]
  · simp [hlt (false, false) (by rw [lt_iff_le_not_ge]; decide),
      hlt (false, true) (by rw [lt_iff_le_not_ge]; decide),
      hlt (true, false) (by rw [lt_iff_le_not_ge]; decide), hna]
private lemma bp_mem_admissible_base_iff (a : Bool × Bool) :
    a ∈ admissibleAdditions boolProdDiamond.base ↔ a = (true, false) ∨ a = (false, true) := by
  refine ⟨fun ha ↦ ?_, fun h ↦ ?_⟩
  · have ha' := (mem_admissibleAdditions_iff _ a).mp ha; rw [boolProdDiamond_base_eq] at ha'
    rcases a with ⟨_ | _, _ | _⟩
    · exact absurd (le_rfl : (false, false) ≤ (false, false)) ha'.1
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact False.elim ((by decide : ¬ ((true, false) : Bool × Bool) ≤ (false, false))
        (ha'.2 (true, false) (by rw [lt_iff_le_not_ge]; decide)))
  · rcases h with rfl | rfl <;> [exact boolProdDiamond.fst_mem; exact boolProdDiamond.snd_mem]

/-- Concrete non-degenerate longitudinal causal model on the four-element diamond poset
`Bool × Bool` with binary context `Bool`, uniform positive initial-state support across all twelve
states in `LowerSet (Bool × Bool) × Bool`, randomized `1 / 2` diamond-branch propensities at
`boolProdDiamond.base`, deterministic ideal-addition transitions, and curvature-1 edge rewards
`boolProdCurvatureField`. -/
noncomputable def boolProdCausalModel : LongitudinalCausalModel.{0, 0, 0} (Bool × Bool) Bool :=
  mkTwoCoinCausalModel bpCoinAct bpCoinAct
    (fun _ z ↦ bpDetAct z.1) (fun _ ↦ boolProdCurvatureField)
private lemma bpCoinAct_of_eq_base {z : LowerSet (Bool × Bool) × Bool}
    (h : z.1 = boolProdDiamond.base) (c : Bool) :
    bpCoinAct z c = if c then some (false, true) else some (true, false) := by
  dsimp only [bpCoinAct]; rw [ite_eq_left h]
private lemma bpCoinAct_of_ne_base {z : LowerSet (Bool × Bool) × Bool}
    (h : z.1 ≠ boolProdDiamond.base) (c : Bool) : bpCoinAct z c = bpDetAct z.1 := by
  dsimp only [bpCoinAct]; rw [ite_eq_right h]
private lemma bpCoin_measure_ne_zero {K : LowerSet (Bool × Bool)} {a : Bool × Bool}
    (hadm : a ∈ admissibleAdditions K) (x : Bool) :
    twoPointMeasure (1 / 2) (1 / 2) (bpCoinAct (K, x) false) (bpCoinAct (K, x) true)
      {some a} ≠ 0 := by
  classical
  by_cases hK : K = boolProdDiamond.base
  · rcases (bp_mem_admissible_base_iff a).mp (hK ▸ hadm) with rfl | rfl
    · exact twoPointMeasure_half_ne_zero
        (Or.inl (bpCoinAct_of_eq_base (z := (K, x)) hK false).symm)
    · exact twoPointMeasure_half_ne_zero
        (Or.inr (bpCoinAct_of_eq_base (z := (K, x)) hK true).symm)
  · exact twoPointMeasure_half_ne_zero
      (Or.inl ((bpCoinAct_of_ne_base (z := (K, x)) hK false).trans
        (bpDetAct_eq_some hK hadm)).symm)
private lemma bp_isSupportedPath_of_base_or_bot {I₀ J : LowerSet (Bool × Bool)}
    (γ : AdmissiblePath I₀ J) (hI₀ : I₀ = boolProdDiamond.base ∧ γ.length ≤ 2 ∨ I₀ = ⊥)
    (x : Bool) : IsSupportedPath boolProdCausalModel (I₀, x) γ := by
  refine isSupportedPath_of_detIdealStep boolProdCausalModel
    (fun _ ↦ congrFun (mkTwoCoinCausalModel_transKernel bpCoinAct bpCoinAct
      (fun _ z ↦ bpDetAct z.1) (fun _ ↦ boolProdCurvatureField)) _)
    γ (I₀, x) rfl fun b hb hadm ↦ ?_
  match b with
  | 0 => exact bpCoin_measure_ne_zero hadm x
  | 1 => exact bpCoin_measure_ne_zero hadm x
  | m + 2 =>
      rcases hI₀ with ⟨_, hlen⟩ | rfl
      · omega
      · have hK_ne : walkIdeal ⊥ (γ.actions.take (m + 2)) ≠ boolProdDiamond.base := fun hK ↦ by
          have hlen_act : 2 ≤ γ.actions.length := by rw [← γ.length_def]; omega
          rcases hact : γ.actions with _ | ⟨a₀, _ | ⟨a₁, _⟩⟩ <;>
            try (simp [hact] at hlen_act; done)
          have hnd : a₀ ≠ a₁ := fun heq ↦ by
            have hnodup := γ.actions_nodup; rw [hact, List.nodup_cons] at hnodup
            exact hnodup.1 (heq ▸ List.mem_cons_self)
          have htake_adm : IsAdmissibleFrom (⊥ : LowerSet (Bool × Bool))
              (γ.actions.take (m + 2)) := by
            have hadm_all := γ.admissible
            conv at hadm_all => rw [← List.take_append_drop (m + 2) γ.actions]
            exact ((isAdmissibleFrom_append _ _ _).mp hadm_all).1
          have hm0 := (mem_walkIdeal_iff_of_isAdmissibleFrom htake_adm a₀).mpr
            (Or.inr (by simp [hact]))
          have hm1 := (mem_walkIdeal_iff_of_isAdmissibleFrom htake_adm a₁).mpr
            (Or.inr (by simp [hact]))
          rw [hK, boolProdDiamond_base_eq] at hm0 hm1
          have hle_ff : ∀ p : Bool × Bool, p ≤ (false, false) → p = (false, false) := fun p hp ↦ by
            rcases p with ⟨_ | _, _ | _⟩ <;> revert hp <;> decide
          exact hnd ((hle_ff a₀ hm0).trans (hle_ff a₁ hm1).symm)
        dsimp only [boolProdCausalModel]
        rw [mkTwoCoinCausalModel_propensity, tcPropensity_add_two, mkCountableKernel_apply,
          bpDetAct_eq_some hK_ne hadm]
        simp

/-- Joint intended-domain non-vacuity witness on `Bool × Bool`: `boolProdCausalModel`
simultaneously satisfies **C1** (`IsConsistent`), **C2** (`HasReducedStateIgnorability`),
standing reduced-state Markov sufficiency (`IsMarkovReducedState`), **C4**
(`HasAdditiveStructuralMean`), two-sided diamond support (**C3**) with nonzero local order effect
`localOrderEffect = 1` at `(boolProdDiamond.base, false)`, and positive-mass initial support,
reference-path support, reachable two-sided diamond support, and distinct path conditional values
`0` vs `1` at `(⊥, false)`. -/
theorem boolProdCausalModel_joint_witness :
    IsConsistent boolProdCausalModel ∧ HasReducedStateIgnorability boolProdCausalModel ∧
    IsMarkovReducedState boolProdCausalModel ∧ HasAdditiveStructuralMean boolProdCausalModel ∧
    (boolProdCausalModel.P.map (boolProdCausalModel.Z 0)) {(boolProdDiamond.base, false)} ≠ 0 ∧
    IsTwoSidedSupportedDiamond boolProdCausalModel (boolProdDiamond.base, false) boolProdDiamond ∧
    localOrderEffect boolProdCausalModel (boolProdDiamond.base, false) boolProdDiamond = 1 ∧
    localOrderEffect boolProdCausalModel (boolProdDiamond.base, false) boolProdDiamond ≠ 0 ∧
    (boolProdCausalModel.P.map (boolProdCausalModel.Z 0)) {(⊥, false)} ≠ 0 ∧
    IsSupportedPath boolProdCausalModel (⊥, false) (referencePath boolProdLinearExt ⊥ ⊤ bot_le) ∧
    IsReachableTwoSidedSupportedDiamond boolProdCausalModel (⊥, false) boolProdDiamond ∧
    boolProdCausalModel.QValue boolProdPath₁ (⊥, false) = 0 ∧
    boolProdCausalModel.QValue boolProdPath₂ (⊥, false) = 1 := by
  rcases mkTwoCoinCausalModel_props bpCoinAct bpCoinAct (fun _ z ↦ bpDetAct z.1)
    (fun _ ↦ boolProdCurvatureField) with ⟨hC1, hC2, hMarkov, hC4, hpos, hQ⟩
  have hQ' : ∀ (z : LowerSet (Bool × Bool) × Bool) {I J : LowerSet (Bool × Bool)}
      (γ : AdmissiblePath I J), boolProdCausalModel.QValue γ z =
        pathValuation boolProdCurvatureField γ := hQ
  rcases boolProd_curvature_decomposition_witness with ⟨hκ, _, href, hscore, _, _, _, hval₂⟩
  have hval₁ : pathValuation boolProdCurvatureField boolProdPath₁ = 0 := by
    rw [referenceScore_def, href] at hscore; exact hscore
  have hloc : localOrderEffect boolProdCausalModel (boolProdDiamond.base, false) boolProdDiamond =
      1 := by rw [localOrderEffect_def, hQ', hQ', ← diamondCurvature_eq_pathValuation_sub, hκ]
  exact ⟨hC1, hC2, hMarkov, hC4, hpos (boolProdDiamond.base, false),
    (isTwoSidedSupportedDiamond_iff _ _ _).mpr ⟨rfl,
      bp_isSupportedPath_of_base_or_bot _ (Or.inl ⟨rfl, le_rfl⟩) _,
      bp_isSupportedPath_of_base_or_bot _ (Or.inl ⟨rfl, le_rfl⟩) _⟩,
    hloc, hloc ▸ one_ne_zero, hpos (⊥, false), bp_isSupportedPath_of_base_or_bot _ (Or.inr rfl) _,
    (isReachableTwoSidedSupportedDiamond_iff _ _ _).mpr ⟨boolProdPrefix,
      bp_isSupportedPath_of_base_or_bot _ (Or.inr rfl) _,
      bp_isSupportedPath_of_base_or_bot _ (Or.inr rfl) _⟩,
    (hQ' (⊥, false) boolProdPath₁).trans hval₁, (hQ' (⊥, false) boolProdPath₂).trans hval₂⟩
end BoolProdWitness
end Papers.arxiv_2604_26472
