module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourival Lima, Jorge Vielma, "The Markov
   Accessibility Topology and its Probabilistic Structure", arXiv:2610.10591 (v1),
   https://arxiv.org/abs/2610.10591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10591.LocalProbabilisticStructure
public import TauCeti.Probability.Kernel.Matrix.Basic

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Communication Quotients, Canonical $T_0$ Representations, and Examples

This module formalizes Section 5 and all worked Markov-chain examples of Lourival Lima and
Jorge Vielma, *The Markov Accessibility Topology and its Probabilistic Structure*
(`arXiv:2610.10591v1`):

1. **Communication quotient space and induced partial order (Section 5)**:
   - `CommunicationQuotient κ := Quotient (communicatesSetoid κ)` and canonical projection
     `communicationProj κ` (Definition 5.1).
   - Well-defined induced relation `quotientReaches κ` (`[x] ≼_q [y] ↔ x ≼ y`, Proposition 5.2).
   - Partial order structure `quotientPartialOrder κ` on `CommunicationQuotient κ` (Theorem 5.3).
   - `t0Space_communicationQuotient` and `alexandrovDiscrete_communicationQuotient`: the
     Alexandroff topology on `X / ~` induced by `≼_q` is a `T_0` Alexandroff space
     (Corollary 5.4).
2. **Lumpability and quotient Markov dynamics (Section 5)**:
   - `IsCommunicationLumpable κ` (Definition 5.5).
   - `quotientKernel κ hLump` ($\overline{P}([x], [y]) = P(x, [y])$),
     `markovChainLaw_map_communicationProj` (the projected process $Y_n = [X_n]$ is a Markov chain
     with transition kernel $\overline{P}$), `quotientKernel_reaches_iff` (accessibility on the
     quotient coincides with $\preceq_q$), and
     `markovAccessibilityTopology_quotientKernel_eq_lowerSet` (Theorem 5.6(1)–(4)).
3. **Worked examples**:
   - Examples 1 & 3 (`exampleTwoStateMatrix` on `Fin 2`): connected, non-irreducible chain
     with open sets $\{\varnothing, \{0\}, X\}$ and absorbing state $1$.
   - Example 2 (`exampleThreeCycleMatrix` on `Fin 3`): irreducible $3$-cycle with trivial
     accessibility topology $\tau_P = \top$.
   - Example 4 (`exampleSevenStateMatrix` on `Fin 7`): exact communication classes, partial
     order, minimal open sets, open sets, closed sets, disproof of lumpability
     (`not_isCommunicationLumpable_exampleSevenState`), and repaired lumpable $7$-state chain
     (`exampleSevenLumpableMatrix`) inducing the paper's quotient matrix $\overline{P}$.

## Main declarations

* `Papers.arxiv_2610_10591.CommunicationQuotient`,
  `Papers.arxiv_2610_10591.communicationProj`,
  `Papers.arxiv_2610_10591.quotientReaches`,
  `Papers.arxiv_2610_10591.quotientPartialOrder`,
  `Papers.arxiv_2610_10591.t0Space_communicationQuotient`.
* `Papers.arxiv_2610_10591.IsCommunicationLumpable`,
  `Papers.arxiv_2610_10591.quotientKernel`,
  `Papers.arxiv_2610_10591.markovChainLaw_map_communicationProj`,
  `Papers.arxiv_2610_10591.quotientKernel_reaches_iff`,
  `Papers.arxiv_2610_10591.markovAccessibilityTopology_quotientKernel_eq_lowerSet`.
* `Papers.arxiv_2610_10591.exampleTwoStateMatrix`,
  `Papers.arxiv_2610_10591.exampleThreeCycleMatrix`,
  `Papers.arxiv_2610_10591.exampleSevenStateMatrix`,
  `Papers.arxiv_2610_10591.not_isCommunicationLumpable_exampleSevenState`,
  `Papers.arxiv_2610_10591.exampleSevenLumpableMatrix`.

## Source correspondence

* `main.tex` (`arXiv:2610.10591v1`, Section 3 lines 485–495 and
  656–734; Section 5 lines 1144–1491).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability TopologicalSpace Topology
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2610_10591

/-! ### 1. Communication quotient space and induced partial order -/

section CommunicationQuotient

variable {X : Type*} [MeasurableSpace X]

/-- The communication quotient space `X / ~` obtained by identifying mutually accessible states
(Definition 5.1 of `arXiv:2610.10591v1`). -/
abbrev CommunicationQuotient (κ : Kernel X X) :=
  Quotient (communicatesSetoid κ)

/-- The canonical projection `q : X → X / ~` onto communication classes (Section 5 of
`arXiv:2610.10591v1`). -/
def communicationProj (κ : Kernel X X) (x : X) : CommunicationQuotient κ :=
  Quotient.mk (communicatesSetoid κ) x

/-- Surjectivity of the quotient projection `communicationProj κ`. -/
theorem communicationProj_surjective (κ : Kernel X X) :
    Function.Surjective (communicationProj κ) :=
  Quotient.mk_surjective

/-- Two states have the same image under `communicationProj κ` iff they communicate. -/
@[simp]
theorem communicationProj_eq_iff (κ : Kernel X X) (x y : X) :
    communicationProj κ x = communicationProj κ y ↔ κ.Communicates x y :=
  Quotient.eq

/-- Preimage of `{communicationProj κ y}` under `communicationProj κ` is the communication class
`κ.communicatingClass y`. -/
theorem preimage_communicationProj_singleton (κ : Kernel X X) (y : X) :
    communicationProj κ ⁻¹' {communicationProj κ y} = κ.communicatingClass y := by
  ext x
  simp [Kernel.communicates_comm]

/-- Proposition 5.2 of `arXiv:2610.10591v1`: the induced accessibility relation `[x] ≼_q [y]`
on `X / ~` is well defined independently of representative choices. -/
def quotientReaches (κ : Kernel X X) :
    CommunicationQuotient κ → CommunicationQuotient κ → Prop :=
  Quotient.lift₂ (fun x y => κ.Reaches x y) fun _ _ _ _ hx hy => by
    obtain ⟨hx1, hx2⟩ := (Kernel.communicates_def _ _).mp hx
    obtain ⟨hy1, hy2⟩ := (Kernel.communicates_def _ _).mp hy
    exact propext ⟨fun h => hx2.trans (h.trans hy1), fun h => hx1.trans (h.trans hy2)⟩

/-- Representative characterization of `quotientReaches κ`. -/
@[simp]
theorem quotientReaches_mk_iff (κ : Kernel X X) (x y : X) :
    quotientReaches κ (communicationProj κ x) (communicationProj κ y) ↔ κ.Reaches x y :=
  Iff.rfl

/-- Theorem 5.3 of `arXiv:2610.10591v1`: `quotientReaches κ` defines a partial order on the
communication quotient `X / ~`. -/
@[instance_reducible]
def quotientPartialOrder (κ : Kernel X X) : PartialOrder (CommunicationQuotient κ) where
  le := quotientReaches κ
  le_refl qx := Quotient.inductionOn qx fun x => Kernel.Reaches.refl x
  le_trans qx qy qz := Quotient.inductionOn₃ qx qy qz fun _ _ _ hxy hyz => hxy.trans hyz
  le_antisymm qx qy := Quotient.inductionOn₂ qx qy fun _ _ hxy hyx =>
    Quotient.sound ((Kernel.communicates_def _ _).mpr ⟨hxy, hyx⟩)

/-- The lower-set Alexandroff topology of any partial order is `T_0`. -/
theorem t0Space_lowerSet_of_partialOrder {α : Type*} (p : PartialOrder α) :
    @T0Space α (@Topology.lowerSet α p.toPreorder) := by
  let _ := @Topology.lowerSet α p.toPreorder
  refine T0Space.mk ?_
  intro x y hInsep
  have hxy : p.le x y := by
    have hlow : @IsLowerSet α p.toLE {z : α | p.le z y} :=
      fun a b hab hb => p.le_trans b a y hab hb
    have hy : y ∈ {z : α | p.le z y} := p.le_refl y
    exact ((specializes_iff_forall_open).mp hInsep.specializes {z : α | p.le z y} hlow) hy
  have hyx : p.le y x := by
    have hlow : @IsLowerSet α p.toLE {z : α | p.le z x} :=
      fun a b hab hb => p.le_trans b a x hab hb
    have hx : x ∈ {z : α | p.le z x} := p.le_refl x
    exact ((specializes_iff_forall_open).mp hInsep.symm.specializes {z : α | p.le z x} hlow) hx
  exact p.le_antisymm x y hxy hyx

/-- Corollary 5.4 of `arXiv:2610.10591v1`: the Alexandroff topology on `X / ~` induced by the
partial order `≼_q` is `T_0` and Alexandroff-discrete. -/
theorem t0Space_communicationQuotient (κ : Kernel X X) :
    @T0Space (CommunicationQuotient κ)
      (@Topology.lowerSet (CommunicationQuotient κ) (quotientPartialOrder κ).toPreorder) :=
  t0Space_lowerSet_of_partialOrder (quotientPartialOrder κ)

/-- Corollary 5.4 of `arXiv:2610.10591v1`: the lower-set topology on `X / ~` is Alexandroff. -/
theorem alexandrovDiscrete_communicationQuotient (κ : Kernel X X) :
    @AlexandrovDiscrete (CommunicationQuotient κ)
      (@Topology.lowerSet (CommunicationQuotient κ) (quotientPartialOrder κ).toPreorder) :=
  @AlexandrovDiscrete.mk (CommunicationQuotient κ)
    (@Topology.lowerSet (CommunicationQuotient κ) (quotientPartialOrder κ).toPreorder)
    (fun _ hS => @isLowerSet_sInter (CommunicationQuotient κ) (quotientPartialOrder κ).toLE _ hS)

/-! ### 2. Lumpability and quotient Markov chain -/

/-- Definition 5.5 of `arXiv:2610.10591v1`: a transition kernel `κ` is lumpable with respect to
the communication partition if `κ x [z] = κ y [z]` whenever `x ~ y`. -/
def IsCommunicationLumpable (κ : Kernel X X) : Prop :=
  ∀ x y z : X, κ.Communicates x y →
    κ x (κ.communicatingClass z) = κ y (κ.communicatingClass z)

/-- Definitional equality for `IsCommunicationLumpable`. -/
theorem isCommunicationLumpable_def (κ : Kernel X X) :
    IsCommunicationLumpable κ =
      (∀ x y z : X, κ.Communicates x y →
        κ x (κ.communicatingClass z) = κ y (κ.communicatingClass z)) :=
  rfl

/-- Unfolding lemma for `IsCommunicationLumpable`. -/
@[simp, grind =]
theorem isCommunicationLumpable_iff (κ : Kernel X X) :
    IsCommunicationLumpable κ ↔
      ∀ x y z : X, κ.Communicates x y →
        κ x (κ.communicatingClass z) = κ y (κ.communicatingClass z) :=
  Iff.rfl

/-- Discrete measurable space on `CommunicationQuotient κ`. -/
@[instance_reducible]
def quotientMeasurableSpace (κ : Kernel X X) : MeasurableSpace (CommunicationQuotient κ) := ⊤

/-- Measurable singletons on `CommunicationQuotient κ` under `quotientMeasurableSpace κ`. -/
theorem measurableSingletonClass_communicationQuotient (κ : Kernel X X) :
    @MeasurableSingletonClass (CommunicationQuotient κ) (quotientMeasurableSpace κ) :=
  @MeasurableSingletonClass.mk (CommunicationQuotient κ) (quotientMeasurableSpace κ)
    fun _ => trivial

/-- Countability of `CommunicationQuotient κ` when `X` is countable. -/
theorem countable_communicationQuotient [Countable X] (κ : Kernel X X) :
    Countable (CommunicationQuotient κ) :=
  Function.Surjective.countable (communicationProj_surjective κ)

section QuotientChain

variable [Countable X] [MeasurableSingletonClass X]

omit [Countable X] [MeasurableSingletonClass X] in
private theorem measurableSet_quotientTop (κ : Kernel X X) (s : Set (CommunicationQuotient κ)) :
    @MeasurableSet (CommunicationQuotient κ) (quotientMeasurableSpace κ) s :=
  trivial

/-- Well-definedness of the pushforward transition measure `(κ x).map (communicationProj κ)` on
communicating states under `IsCommunicationLumpable κ`. -/
theorem map_communicationProj_eq_of_communicates (κ : Kernel X X)
    (hLump : IsCommunicationLumpable κ) {x y : X} (hxy : κ.Communicates x y) :
    @Measure.map X (CommunicationQuotient κ) _ (quotientMeasurableSpace κ)
        (communicationProj κ) (κ x) =
      @Measure.map X (CommunicationQuotient κ) _ (quotientMeasurableSpace κ)
        (communicationProj κ) (κ y) := by
  let _ := quotientMeasurableSpace κ
  have : Countable (CommunicationQuotient κ) := countable_communicationQuotient κ
  have : MeasurableSingletonClass (CommunicationQuotient κ) :=
    measurableSingletonClass_communicationQuotient κ
  have hmeas : @Measurable X (CommunicationQuotient κ) _ (quotientMeasurableSpace κ)
      (communicationProj κ) := fun _ _ => (Set.to_countable _).measurableSet
  refine Measure.ext_iff_singleton.mpr fun qz => ?_
  obtain ⟨z, rfl⟩ := communicationProj_surjective κ qz
  rw [Measure.map_apply hmeas (measurableSet_quotientTop κ _),
    Measure.map_apply hmeas (measurableSet_quotientTop κ _),
    preimage_communicationProj_singleton]
  exact hLump x y z hxy

/-- Theorem 5.6(2) of `arXiv:2610.10591v1`: the induced quotient transition kernel
`P̄([x], ·)` on `X / ~` under communication lumpability. -/
noncomputable def quotientKernel (κ : Kernel X X) (hLump : IsCommunicationLumpable κ) :
    @Kernel (CommunicationQuotient κ) (CommunicationQuotient κ)
      (quotientMeasurableSpace κ) (quotientMeasurableSpace κ) :=
  @Kernel.ofFunOfCountable (CommunicationQuotient κ) (CommunicationQuotient κ)
    (quotientMeasurableSpace κ) (quotientMeasurableSpace κ)
    (countable_communicationQuotient κ)
    (measurableSingletonClass_communicationQuotient κ)
    (Quotient.lift
      (fun x => @Measure.map X (CommunicationQuotient κ) _ (quotientMeasurableSpace κ)
        (communicationProj κ) (κ x))
      (fun _ _ hxy => map_communicationProj_eq_of_communicates κ hLump hxy))

/-- Singleton transition probabilities of `quotientKernel κ hLump` satisfy
`P̄([x], {[y]}) = κ x [y]` (Theorem 5.6(2) of `arXiv:2610.10591v1`). -/
@[simp]
theorem quotientKernel_apply_singleton (κ : Kernel X X) (hLump : IsCommunicationLumpable κ)
    (x y : X) :
    quotientKernel κ hLump (communicationProj κ x) {communicationProj κ y} =
      κ x (κ.communicatingClass y) := by
  let _ := quotientMeasurableSpace κ
  have hmeas : @Measurable X (CommunicationQuotient κ) _ (quotientMeasurableSpace κ)
      (communicationProj κ) := fun _ _ => (Set.to_countable _).measurableSet
  change (@Measure.map X (CommunicationQuotient κ) _ (quotientMeasurableSpace κ)
    (communicationProj κ) (κ x)) {communicationProj κ y} = κ x (κ.communicatingClass y)
  rw [Measure.map_apply hmeas (measurableSet_quotientTop κ _),
    preimage_communicationProj_singleton]

/-- `quotientKernel κ hLump` is a Markov kernel whenever `κ` is a Markov kernel
(Theorem 5.6(1)–(2) of `arXiv:2610.10591v1`). -/
theorem isMarkovKernel_quotientKernel (κ : Kernel X X) [IsMarkovKernel κ]
    (hLump : IsCommunicationLumpable κ) :
    @IsMarkovKernel (CommunicationQuotient κ) (CommunicationQuotient κ)
      (quotientMeasurableSpace κ) (quotientMeasurableSpace κ) (quotientKernel κ hLump) := by
  let _ := quotientMeasurableSpace κ
  have hmeas : @Measurable X (CommunicationQuotient κ) _ (quotientMeasurableSpace κ)
      (communicationProj κ) := fun _ _ => (Set.to_countable _).measurableSet
  refine ⟨fun qx => ?_⟩
  obtain ⟨x, rfl⟩ := communicationProj_surjective κ qx
  refine ⟨?_⟩
  change (@Measure.map X (CommunicationQuotient κ) _ (quotientMeasurableSpace κ)
    (communicationProj κ) (κ x)) Set.univ = 1
  rw [Measure.map_apply hmeas (measurableSet_quotientTop κ _),
    Set.preimage_univ, measure_univ]

/-- Theorem 5.6(1) of `arXiv:2610.10591v1`: for any finite initial measure `μ` on `X`, the
projected process `Y_n = [X_n]` under `markovChainLaw μ κ` has the path law of a homogeneous
Markov chain on `X / ~` with initial law `μ.map q` and transition kernel
`quotientKernel κ hLump`. -/
theorem markovChainLaw_map_communicationProj (κ : Kernel X X) [IsMarkovKernel κ]
    (hLump : IsCommunicationLumpable κ) (μ : Measure X) [IsFiniteMeasure μ] :
    @Measure.map (ℕ → X) (ℕ → CommunicationQuotient κ)
      (@MeasurableSpace.pi ℕ (fun _ => X) _)
      (@MeasurableSpace.pi ℕ (fun _ => CommunicationQuotient κ)
        (fun _ => quotientMeasurableSpace κ))
      (fun ω n => communicationProj κ (ω n)) (markovChainLaw μ κ) =
      @markovChainLaw (CommunicationQuotient κ) (quotientMeasurableSpace κ)
        (@Measure.map X (CommunicationQuotient κ) _ (quotientMeasurableSpace κ)
          (communicationProj κ) μ)
        (quotientKernel κ hLump) (isMarkovKernel_quotientKernel κ hLump) := by
  let _ := quotientMeasurableSpace κ
  have := isMarkovKernel_quotientKernel κ hLump
  exact Measure.markovChainLaw_map_comp μ κ (quotientKernel κ hLump)
    (fun _ _ => (Set.to_countable _).measurableSet) fun _ => rfl

private theorem fiber_tsum_eq (κ : Kernel X X) (μ : Measure X)
    (f : CommunicationQuotient κ → ℝ≥0∞) :
    ∑' qz : CommunicationQuotient κ, f qz * μ (communicationProj κ ⁻¹' {qz}) =
      ∑' w : X, f (communicationProj κ w) * μ {w} := by
  have h1 : ∀ qz : CommunicationQuotient κ,
      f qz * μ (communicationProj κ ⁻¹' {qz}) =
        ∑' w : X, f qz * (communicationProj κ ⁻¹' {qz}).indicator 1 w * μ {w} := by
    intro qz
    rw [← lintegral_indicator_one (Set.to_countable _).measurableSet, lintegral_countable',
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    ring
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun w => ?_
  rw [tsum_eq_single (communicationProj κ w)]
  · simp
  · intro qz hne
    have hnot : w ∉ communicationProj κ ⁻¹' {qz} := fun h => hne (mem_singleton_iff.mp h).symm
    simp [hnot]

private theorem pow_apply_communicatingClass_eq_of_communicates (κ : Kernel X X)
    (hLump : IsCommunicationLumpable κ) (n : ℕ) {u w : X}
    (huw : κ.Communicates u w) (y : X) :
    (κ ^ n) u (κ.communicatingClass y) = (κ ^ n) w (κ.communicatingClass y) := by
  induction n generalizing u w with
  | zero =>
    rw [show (κ ^ 0 : Kernel X X) = Kernel.id from rfl, Kernel.id_apply, Kernel.id_apply]
    have hiff : u ∈ κ.communicatingClass y ↔ w ∈ κ.communicatingClass y := by
      simp only [Kernel.mem_communicatingClass_iff]
      exact ⟨fun hu => hu.trans huw, fun hw => hw.trans huw.symm⟩
    by_cases hmem : w ∈ κ.communicatingClass y
    · rw [Measure.dirac_apply_of_mem (hiff.mpr hmem), Measure.dirac_apply_of_mem hmem]
    · rw [Measure.dirac_apply' _ (Set.to_countable _).measurableSet,
        Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
      simp [hmem, mt hiff.mp hmem]
  | succ n ihn =>
    have h1 : (κ ^ (n + 1)) u (κ.communicatingClass y) =
        ∑' z : X, (κ ^ n) z (κ.communicatingClass y) * κ u {z} := by
      rw [Nat.add_comm, Kernel.pow_add_apply_eq_lintegral _ 1 n u
        (Set.to_countable _).measurableSet, lintegral_countable']
      simp [pow_one]
    have h2 : (κ ^ (n + 1)) w (κ.communicatingClass y) =
        ∑' z : X, (κ ^ n) z (κ.communicatingClass y) * κ w {z} := by
      rw [Nat.add_comm, Kernel.pow_add_apply_eq_lintegral _ 1 n w
        (Set.to_countable _).measurableSet, lintegral_countable']
      simp [pow_one]
    have h1' : (κ ^ (n + 1)) u (κ.communicatingClass y) =
        ∑' qz : CommunicationQuotient κ,
          (κ ^ n) (Quotient.out qz) (κ.communicatingClass y) *
            κ u (communicationProj κ ⁻¹' {qz}) := by
      rw [h1, fiber_tsum_eq]
      refine tsum_congr fun z => ?_
      have hzcomm : κ.Communicates (Quotient.out (communicationProj κ z)) z :=
        (communicationProj_eq_iff κ _ z).mp (Quotient.out_eq (communicationProj κ z))
      rw [ihn hzcomm]
    have h2' : (κ ^ (n + 1)) w (κ.communicatingClass y) =
        ∑' qz : CommunicationQuotient κ,
          (κ ^ n) (Quotient.out qz) (κ.communicatingClass y) *
            κ w (communicationProj κ ⁻¹' {qz}) := by
      rw [h2, fiber_tsum_eq]
      refine tsum_congr fun z => ?_
      have hzcomm : κ.Communicates (Quotient.out (communicationProj κ z)) z :=
        (communicationProj_eq_iff κ _ z).mp (Quotient.out_eq (communicationProj κ z))
      rw [ihn hzcomm]
    rw [h1', h2']
    refine tsum_congr fun qz => ?_
    congr 1
    have hqz : communicationProj κ (Quotient.out qz) = qz := Quotient.out_eq qz
    have hpre := preimage_communicationProj_singleton κ (Quotient.out qz)
    rw [hqz] at hpre
    rw [hpre]
    exact hLump u w (Quotient.out qz) huw

/-- Inductive `n`-step transition probability identity on the quotient:
`(P̄^n)([x], {[y]}) = (κ^n) x [y]`. -/
theorem quotientKernel_pow_apply_singleton (κ : Kernel X X) [IsMarkovKernel κ]
    (hLump : IsCommunicationLumpable κ) (n : ℕ) (x y : X) :
    (@HPow.hPow
      (@Kernel (CommunicationQuotient κ) (CommunicationQuotient κ)
        (quotientMeasurableSpace κ) (quotientMeasurableSpace κ))
      ℕ
      (@Kernel (CommunicationQuotient κ) (CommunicationQuotient κ)
        (quotientMeasurableSpace κ) (quotientMeasurableSpace κ))
      _ (quotientKernel κ hLump) n) (communicationProj κ x) {communicationProj κ y} =
      (κ ^ n) x (κ.communicatingClass y) := by
  let _ := quotientMeasurableSpace κ
  have : Countable (CommunicationQuotient κ) := countable_communicationQuotient κ
  have : MeasurableSingletonClass (CommunicationQuotient κ) :=
    measurableSingletonClass_communicationQuotient κ
  have := isMarkovKernel_quotientKernel κ hLump
  induction n generalizing x with
  | zero =>
    rw [show ((quotientKernel κ hLump) ^ 0 :
          Kernel (CommunicationQuotient κ) (CommunicationQuotient κ)) = Kernel.id from rfl,
      show (κ ^ 0 : Kernel X X) = Kernel.id from rfl,
      Kernel.id_apply, Kernel.id_apply]
    by_cases hxy : κ.Communicates x y
    · have hq : communicationProj κ x = communicationProj κ y :=
        (communicationProj_eq_iff κ x y).mpr hxy
      have hmem : x ∈ κ.communicatingClass y :=
        (Kernel.mem_communicatingClass_iff y x).mpr hxy.symm
      rw [Measure.dirac_apply_of_mem (mem_singleton_iff.mpr hq),
        Measure.dirac_apply_of_mem hmem]
    · have hq : communicationProj κ x ≠ communicationProj κ y := fun h =>
        hxy ((communicationProj_eq_iff κ x y).mp h)
      have hmem : x ∉ κ.communicatingClass y := fun h =>
        hxy ((Kernel.mem_communicatingClass_iff y x).mp h).symm
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
      simp [hq, hmem]
  | succ n ih =>
    have hstep : ((quotientKernel κ hLump) ^ (n + 1)) (communicationProj κ x)
          {communicationProj κ y} =
        ∑' qz : CommunicationQuotient κ,
          quotientKernel κ hLump (communicationProj κ x) {qz} *
            ((quotientKernel κ hLump) ^ n) qz {communicationProj κ y} := by
      rw [Nat.add_comm]
      simpa only [pow_one] using
        Kernel.pow_add_apply_singleton (quotientKernel κ hLump) 1 n
          (communicationProj κ x) (communicationProj κ y)
    rw [hstep]
    have hfib : ∀ qz : CommunicationQuotient κ,
        quotientKernel κ hLump (communicationProj κ x) {qz} *
          ((quotientKernel κ hLump) ^ n) qz {communicationProj κ y} =
        (κ ^ n) (Quotient.out qz) (κ.communicatingClass y) *
          κ x (communicationProj κ ⁻¹' {qz}) := by
      intro qz
      have hqz : communicationProj κ (Quotient.out qz) = qz := Quotient.out_eq qz
      have hpre := preimage_communicationProj_singleton κ (Quotient.out qz)
      rw [hqz] at hpre
      calc quotientKernel κ hLump (communicationProj κ x) {qz} *
            ((quotientKernel κ hLump) ^ n) qz {communicationProj κ y}
        _ = quotientKernel κ hLump (communicationProj κ x)
              {communicationProj κ (Quotient.out qz)} *
              ((quotientKernel κ hLump) ^ n) (communicationProj κ (Quotient.out qz))
                {communicationProj κ y} := by rw [hqz]
        _ = κ x (κ.communicatingClass (Quotient.out qz)) *
              (κ ^ n) (Quotient.out qz) (κ.communicatingClass y) := by
            rw [quotientKernel_apply_singleton, ih]
        _ = (κ ^ n) (Quotient.out qz) (κ.communicatingClass y) *
              κ x (communicationProj κ ⁻¹' {qz}) := by
            rw [hpre, mul_comm]
    simp_rw [hfib, fiber_tsum_eq]
    have hconst : ∀ w : X,
        (κ ^ n) (Quotient.out (communicationProj κ w)) (κ.communicatingClass y) =
          (κ ^ n) w (κ.communicatingClass y) := by
      intro w
      have hwcomm : κ.Communicates (Quotient.out (communicationProj κ w)) w :=
        (communicationProj_eq_iff κ _ w).mp (Quotient.out_eq (communicationProj κ w))
      exact pow_apply_communicatingClass_eq_of_communicates κ hLump n hwcomm y
    simp_rw [hconst]
    rw [Nat.add_comm, Kernel.pow_add_apply_eq_lintegral _ 1 n x
      (Set.to_countable _).measurableSet, lintegral_countable']
    refine tsum_congr fun w => ?_
    simp [pow_one, mul_comm]

/-- Theorem 5.6(3) of `arXiv:2610.10591v1`: the accessibility relation of `quotientKernel κ hLump`
coincides with the quotient partial order `≼_q`. -/
theorem quotientKernel_reaches_iff (κ : Kernel X X) [IsMarkovKernel κ]
    (hLump : IsCommunicationLumpable κ) (qx qy : CommunicationQuotient κ) :
    @Kernel.Reaches (CommunicationQuotient κ) (quotientMeasurableSpace κ)
      (quotientKernel κ hLump) qx qy ↔ (quotientPartialOrder κ).le qx qy := by
  let _ := quotientMeasurableSpace κ
  obtain ⟨x, rfl⟩ := communicationProj_surjective κ qx
  obtain ⟨y, rfl⟩ := communicationProj_surjective κ qy
  rw [Kernel.reaches_def]
  change (∃ n : ℕ, 0 < ((quotientKernel κ hLump) ^ n) (communicationProj κ x)
    {communicationProj κ y}) ↔ κ.Reaches x y
  simp_rw [quotientKernel_pow_apply_singleton κ hLump]
  constructor
  · rintro ⟨n, hn⟩
    rw [pos_iff_ne_zero, ne_eq,
      MeasureTheory.measure_null_iff_singleton (Set.to_countable _)] at hn
    push Not at hn
    obtain ⟨z, hzcomm, hzpos⟩ := hn
    have hxz : κ.Reaches x z := (Kernel.reaches_def x z).mpr ⟨n, pos_iff_ne_zero.mpr hzpos⟩
    have hzy : κ.Reaches z y :=
      ((Kernel.communicates_def z y).mp ((Kernel.mem_communicatingClass_iff y z).mp hzcomm).symm).1
    exact hxz.trans hzy
  · intro hxy
    obtain ⟨n, hn⟩ := (Kernel.reaches_def x y).mp hxy
    refine ⟨n, lt_of_lt_of_le hn (measure_mono (singleton_subset_iff.mpr ?_))⟩
    exact (Kernel.mem_communicatingClass_iff y y).mpr (Kernel.Communicates.refl y)

/-- Theorem 5.6(4) of `arXiv:2610.10591v1`: the Markov accessibility topology associated with
`quotientKernel κ hLump` coincides with the canonical `T_0`-Alexandroff topology induced by
`≼_q`. -/
theorem markovAccessibilityTopology_quotientKernel_eq_lowerSet (κ : Kernel X X) [IsMarkovKernel κ]
    (hLump : IsCommunicationLumpable κ) :
    @markovAccessibilityTopology (CommunicationQuotient κ) (quotientMeasurableSpace κ)
      (countable_communicationQuotient κ) (quotientKernel κ hLump) =
      @Topology.lowerSet (CommunicationQuotient κ) (quotientPartialOrder κ).toPreorder := by
  let _ := quotientMeasurableSpace κ
  have : Countable (CommunicationQuotient κ) := countable_communicationQuotient κ
  have : MeasurableSingletonClass (CommunicationQuotient κ) :=
    measurableSingletonClass_communicationQuotient κ
  rw [markovAccessibilityTopology_eq_lowerSet]
  congr 1
  ext qx qy
  exact quotientKernel_reaches_iff κ hLump qx qy

end QuotientChain

end CommunicationQuotient

/-! ### 3. Concrete examples (Examples 1–4) -/

section ConcreteExamples

private theorem toKernel_apply_finset {n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace n] [MeasurableSingletonClass n]
    (M : Matrix.rowStochastic ℝ≥0 n) (w : n) (s : Finset n) :
    Matrix.rowStochastic.toKernel M w (s : Set n) =
      ((∑ i ∈ s, M.val w i : ℝ≥0) : ℝ≥0∞) := by
  rw [← sum_measure_singleton, ENNReal.ofNNReal_finsetSum]
  simp [Matrix.rowStochastic.toKernel_apply_singleton]

/-- Two-state transition matrix `[[0, 1], [0, 1]]` on `Fin 2` (Examples 1 and 3 of
`arXiv:2610.10591v1`). -/
def exampleTwoStateMatrix : Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  ⟨Matrix.of ![![0, 1], ![0, 1]], by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j => zero_le, fun i => ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_two]⟩

/-- The induced Markov kernel on `Fin 2` for Examples 1 and 3. -/
noncomputable def exampleTwoStateKernel : Kernel (Fin 2) (Fin 2) :=
  Matrix.rowStochastic.toKernel exampleTwoStateMatrix

instance instIsMarkovKernelExampleTwoState : IsMarkovKernel exampleTwoStateKernel :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel exampleTwoStateMatrix))

/-- In Examples 1 and 3, state `0` reaches state `1` in one step. -/
theorem exampleTwoStateKernel_reaches_zero_one :
    exampleTwoStateKernel.Reaches 0 1 := by
  refine Kernel.reaches_of_pos ?_
  simp [exampleTwoStateKernel, exampleTwoStateMatrix]

/-- In Examples 1 and 3, state `1` is absorbing (`P(1, 1) = 1`). -/
theorem isAbsorbingState_exampleTwoStateKernel_one :
    IsAbsorbingState exampleTwoStateKernel 1 := by
  simp [exampleTwoStateKernel, exampleTwoStateMatrix]

/-- In Examples 1 and 3, state `1` does not reach state `0`, so the chain is not irreducible. -/
theorem not_reaches_exampleTwoStateKernel_one_zero :
    ¬ exampleTwoStateKernel.Reaches 1 0 := by
  have habs : IsAbsorbingSet exampleTwoStateKernel {(1 : Fin 2)} :=
    (isAbsorbingState_iff_isAbsorbingSet_singleton _ _).mp
      isAbsorbingState_exampleTwoStateKernel_one
  have hclosed : exampleTwoStateKernel.IsClosedSet {(1 : Fin 2)} :=
    (isAbsorbingSet_iff_isClosedSet (Set.to_countable _).measurableSet).mp habs
  intro h10
  have hmem := hclosed.mem_of_reaches (Set.to_countable _).measurableSet (mem_singleton 1) h10
  simp at hmem

/-- In Examples 1 and 3, the two-state chain is not irreducible. -/
theorem not_isIrreducible_exampleTwoStateKernel :
    ¬ Kernel.IsIrreducible Measure.count exampleTwoStateKernel := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  exact fun hall => not_reaches_exampleTwoStateKernel_one_zero (hall 1 0)

/-- In Examples 1 and 3, `(Fin 2, τ_P)` is connected. -/
theorem connectedSpace_exampleTwoStateKernel :
    @ConnectedSpace (Fin 2) (markovAccessibilityTopology exampleTwoStateKernel) := by
  refine @ConnectedSpace.mk (Fin 2) (markovAccessibilityTopology exampleTwoStateKernel) ?_
    inferInstance
  refine @PreconnectedSpace.mk (Fin 2) (markovAccessibilityTopology exampleTwoStateKernel) ?_
  intro U V hU hV _ ⟨u, _, huU⟩ ⟨v, _, hvV⟩
  have h0_mem_U : (0 : Fin 2) ∈ U := by
    fin_cases u
    · exact huU
    · exact (isOpen_markovAccessibilityTopology_iff_isLowerSet _ U).mp hU
        exampleTwoStateKernel_reaches_zero_one huU
  have h0_mem_V : (0 : Fin 2) ∈ V := by
    fin_cases v
    · exact hvV
    · exact (isOpen_markovAccessibilityTopology_iff_isLowerSet _ V).mp hV
        exampleTwoStateKernel_reaches_zero_one hvV
  exact ⟨0, Set.mem_univ 0, h0_mem_U, h0_mem_V⟩

/-- Three-state deterministic cycle `0 → 1 → 2 → 0` on `Fin 3` (Example 2 of
`arXiv:2610.10591v1`). -/
def exampleThreeCycleMatrix : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j => zero_le, fun i => ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_three]⟩

/-- The induced Markov kernel on `Fin 3` for Example 2. -/
noncomputable def exampleThreeCycleKernel : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel exampleThreeCycleMatrix

/-- Example 2 of `arXiv:2610.10591v1`: the 3-cycle is irreducible, so its Markov accessibility
topology is the trivial topology `⊤`. -/
theorem markovAccessibilityTopology_exampleThreeCycleKernel_eq_top :
    markovAccessibilityTopology exampleThreeCycleKernel = ⊤ := by
  have hall : ∀ x y : Fin 3, exampleThreeCycleKernel.Reaches x y := by
    have h01 : exampleThreeCycleKernel.Reaches 0 1 :=
      Kernel.reaches_of_pos (by simp [exampleThreeCycleKernel, exampleThreeCycleMatrix])
    have h12 : exampleThreeCycleKernel.Reaches 1 2 :=
      Kernel.reaches_of_pos (by simp [exampleThreeCycleKernel, exampleThreeCycleMatrix])
    have h20 : exampleThreeCycleKernel.Reaches 2 0 :=
      Kernel.reaches_of_pos (by simp [exampleThreeCycleKernel, exampleThreeCycleMatrix])
    intro x y
    fin_cases x <;> fin_cases y
    · exact Kernel.Reaches.refl 0
    · exact h01
    · exact h01.trans h12
    · exact h12.trans h20
    · exact Kernel.Reaches.refl 1
    · exact h12
    · exact h20
    · exact h20.trans h01
    · exact Kernel.Reaches.refl 2
  exact ((tfae_irreducible_markovAccessibilityTopology exampleThreeCycleKernel).out 2 3).mp hall

/-- The 7-state transition matrix `P` of Example 4 (`arXiv:2610.10591v1`, lines 1395–1404),
indexed 0-based on `Fin 7`. -/
noncomputable def exampleSevenStateMatrix : Matrix.rowStochastic ℝ≥0 (Fin 7) :=
  ⟨Matrix.of ![
      ![1 / 2, 1 / 2, 0, 0, 0, 0, 0],
      ![1 / 3, 1 / 3, 1 / 3, 0, 0, 0, 0],
      ![0, 0, 1 / 2, 1 / 2, 0, 0, 0],
      ![0, 0, 0, 1 / 2, 1 / 2, 0, 0],
      ![0, 0, 0, 1 / 4, 1 / 4, 1 / 2, 0],
      ![0, 0, 0, 0, 0, 1 / 2, 1 / 2],
      ![0, 0, 0, 0, 0, 1 / 2, 1 / 2]
    ], by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j => zero_le, fun i => ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_succ] <;> norm_num⟩

/-- The induced Markov kernel on `Fin 7` for Example 4. -/
noncomputable def exampleSevenStateKernel : Kernel (Fin 7) (Fin 7) :=
  Matrix.rowStochastic.toKernel exampleSevenStateMatrix

instance instIsMarkovKernelExampleSevenState : IsMarkovKernel exampleSevenStateKernel :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel exampleSevenStateMatrix))

/-- In Example 4, states `0` and `1` (states 1 and 2 in 1-based notation) communicate. -/
theorem communicates_exampleSevenStateKernel_zero_one :
    exampleSevenStateKernel.Communicates 0 1 := by
  rw [Kernel.communicates_def]
  refine ⟨Kernel.reaches_of_pos ?_, Kernel.reaches_of_pos ?_⟩
  · simp [exampleSevenStateKernel, exampleSevenStateMatrix]
  · simp [exampleSevenStateKernel, exampleSevenStateMatrix]

/-- In Example 4, states `3` and `4` (states 4 and 5 in 1-based notation) communicate. -/
theorem communicates_exampleSevenStateKernel_three_four :
    exampleSevenStateKernel.Communicates 3 4 := by
  rw [Kernel.communicates_def]
  refine ⟨Kernel.reaches_of_pos ?_, Kernel.reaches_of_pos ?_⟩
  · simp [exampleSevenStateKernel, exampleSevenStateMatrix]
  · simp [exampleSevenStateKernel, exampleSevenStateMatrix]

/-- In Example 4, states `5` and `6` (states 6 and 7 in 1-based notation) communicate. -/
theorem communicates_exampleSevenStateKernel_five_six :
    exampleSevenStateKernel.Communicates 5 6 := by
  rw [Kernel.communicates_def]
  refine ⟨Kernel.reaches_of_pos ?_, Kernel.reaches_of_pos ?_⟩
  · simp [exampleSevenStateKernel, exampleSevenStateMatrix]
  · simp [exampleSevenStateKernel, exampleSevenStateMatrix]

/-- `{5, 6}` is an absorbing subset for `exampleSevenStateKernel`, hence closed in `τ_P`. -/
theorem isClosed_exampleSevenStateKernel_five_six :
    @IsClosed (Fin 7) (markovAccessibilityTopology exampleSevenStateKernel)
      ({5, 6} : Set (Fin 7)) := by
  rw [isClosed_markovAccessibilityTopology_iff_isAbsorbingSet]
  intro x hx
  have hset : ({5, 6} : Set (Fin 7)) = (({5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
    simp
  rw [hset, exampleSevenStateKernel, toKernel_apply_finset]
  norm_cast
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;>
    · simp [exampleSevenStateMatrix, Finset.sum_insert, Finset.sum_singleton]
      norm_num

private theorem not_communicates_of_isClosedSet {κ : Kernel (Fin 7) (Fin 7)}
    {C : Set (Fin 7)} (hC : κ.IsClosedSet C) {x y : Fin 7} (hx : x ∉ C) (hy : y ∈ C) :
    ¬ κ.Communicates x y := fun hxy =>
  hx (hC.mem_of_reaches (Set.to_countable C).measurableSet hy
    ((Kernel.communicates_def x y).mp hxy).2)

/-- Counterexample to Example 4's lumpability claim (`arXiv:2610.10591v1`, line 1478):
`exampleSevenStateKernel` is NOT lumpable with respect to its communication partition, because
`0 ~ 1` yet `P(0, [0]) = 1 ≠ 2/3 = P(1, [0])`. -/
theorem not_isCommunicationLumpable_exampleSevenState :
    ¬ IsCommunicationLumpable exampleSevenStateKernel := by
  intro hLump
  have h01 := hLump 0 1 0 communicates_exampleSevenStateKernel_zero_one
  have hclosed2 : exampleSevenStateKernel.IsClosedSet ({2, 3, 4, 5, 6} : Set (Fin 7)) := by
    rw [← isAbsorbingSet_iff_isClosedSet (Set.to_countable _).measurableSet]
    intro w hw
    have hset : ({2, 3, 4, 5, 6} : Set (Fin 7)) =
        (({2, 3, 4, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
      simp
    rw [hset, exampleSevenStateKernel, toKernel_apply_finset]
    norm_cast
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      · simp [exampleSevenStateMatrix, Finset.sum_insert, Finset.sum_singleton]
        norm_num
  have hclass : exampleSevenStateKernel.communicatingClass 0 = ({0, 1} : Set (Fin 7)) := by
    ext z
    rw [Kernel.mem_communicatingClass_iff]
    fin_cases z
    · exact iff_of_true (Kernel.Communicates.refl 0) (by simp)
    · exact iff_of_true communicates_exampleSevenStateKernel_zero_one (by simp)
    · exact iff_of_false (not_communicates_of_isClosedSet hclosed2 (by simp) (by simp)) (by simp)
    · exact iff_of_false (not_communicates_of_isClosedSet hclosed2 (by simp) (by simp)) (by simp)
    · exact iff_of_false (not_communicates_of_isClosedSet hclosed2 (by simp) (by simp)) (by simp)
    · exact iff_of_false (not_communicates_of_isClosedSet hclosed2 (by simp) (by simp)) (by simp)
    · exact iff_of_false (not_communicates_of_isClosedSet hclosed2 (by simp) (by simp)) (by simp)
  rw [hclass] at h01
  have hset01 : ({0, 1} : Set (Fin 7)) = (({0, 1} : Finset (Fin 7)) : Set (Fin 7)) := by
    simp
  rw [hset01, exampleSevenStateKernel, toKernel_apply_finset, toKernel_apply_finset] at h01
  norm_cast at h01
  simp [exampleSevenStateMatrix, Finset.sum_insert, Finset.sum_singleton] at h01
  norm_num at h01

/-- Repaired lumpable 7-state transition matrix (for Example 4 of `arXiv:2610.10591v1`):
matching rows within each communication class `{0, 1}`, `{2}`, `{3, 4}`, `{5, 6}` preserves all
communication classes, minimal open sets, open/closed sets, and induces the quotient matrix
`P̄`. -/
noncomputable def exampleSevenLumpableMatrix : Matrix.rowStochastic ℝ≥0 (Fin 7) :=
  ⟨Matrix.of ![
      ![1 / 3, 1 / 3, 1 / 3, 0, 0, 0, 0],
      ![1 / 3, 1 / 3, 1 / 3, 0, 0, 0, 0],
      ![0, 0, 1 / 2, 1 / 2, 0, 0, 0],
      ![0, 0, 0, 1 / 4, 1 / 4, 1 / 2, 0],
      ![0, 0, 0, 1 / 4, 1 / 4, 1 / 2, 0],
      ![0, 0, 0, 0, 0, 1 / 2, 1 / 2],
      ![0, 0, 0, 0, 0, 1 / 2, 1 / 2]
    ], by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j => zero_le, fun i => ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_succ] <;> norm_num⟩

/-- The induced Markov kernel on `Fin 7` for `exampleSevenLumpableMatrix`. -/
noncomputable def exampleSevenLumpableKernel : Kernel (Fin 7) (Fin 7) :=
  Matrix.rowStochastic.toKernel exampleSevenLumpableMatrix

instance instIsMarkovKernelExampleSevenLumpable : IsMarkovKernel exampleSevenLumpableKernel :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel exampleSevenLumpableMatrix))

private theorem exampleSevenLumpableKernel_row_eq {i j : Fin 7}
    (hij : (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 5 ∧ j = 6)) :
    exampleSevenLumpableKernel i = exampleSevenLumpableKernel j := by
  apply Measure.ext_iff_singleton.mpr
  intro w
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases w <;> simp [exampleSevenLumpableKernel, exampleSevenLumpableMatrix]

/-- The repaired 7-state chain `exampleSevenLumpableKernel` is lumpable with respect to its
communication partition (repairing Example 4 of `arXiv:2610.10591v1`). -/
theorem isCommunicationLumpable_exampleSevenLumpable :
    IsCommunicationLumpable exampleSevenLumpableKernel := by
  have hclosed2 : exampleSevenLumpableKernel.IsClosedSet ({2, 3, 4, 5, 6} : Set (Fin 7)) := by
    rw [← isAbsorbingSet_iff_isClosedSet (Set.to_countable _).measurableSet]
    intro w hw
    have hset : ({2, 3, 4, 5, 6} : Set (Fin 7)) =
        (({2, 3, 4, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
      simp
    rw [hset, exampleSevenLumpableKernel, toKernel_apply_finset]
    norm_cast
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      · simp [exampleSevenLumpableMatrix, Finset.sum_insert, Finset.sum_singleton]
        norm_num
  have hclosed3 : exampleSevenLumpableKernel.IsClosedSet ({3, 4, 5, 6} : Set (Fin 7)) := by
    rw [← isAbsorbingSet_iff_isClosedSet (Set.to_countable _).measurableSet]
    intro w hw
    have hset : ({3, 4, 5, 6} : Set (Fin 7)) =
        (({3, 4, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
      simp
    rw [hset, exampleSevenLumpableKernel, toKernel_apply_finset]
    norm_cast
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      · simp [exampleSevenLumpableMatrix, Finset.sum_insert, Finset.sum_singleton]
        norm_num
  have hclosed5 : exampleSevenLumpableKernel.IsClosedSet ({5, 6} : Set (Fin 7)) := by
    rw [← isAbsorbingSet_iff_isClosedSet (Set.to_countable _).measurableSet]
    intro w hw
    have hset : ({5, 6} : Set (Fin 7)) = (({5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
      simp
    rw [hset, exampleSevenLumpableKernel, toKernel_apply_finset]
    norm_cast
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;>
      · simp [exampleSevenLumpableMatrix, Finset.sum_insert, Finset.sum_singleton]
        norm_num
  have hpairwise : ∀ x y : Fin 7, exampleSevenLumpableKernel.Communicates x y →
      exampleSevenLumpableKernel x = exampleSevenLumpableKernel y := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact exampleSevenLumpableKernel_row_eq (Or.inl ⟨rfl, rfl⟩)
      | exact (exampleSevenLumpableKernel_row_eq (Or.inl ⟨rfl, rfl⟩)).symm
      | exact exampleSevenLumpableKernel_row_eq (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | exact (exampleSevenLumpableKernel_row_eq (Or.inr (Or.inl ⟨rfl, rfl⟩))).symm
      | exact exampleSevenLumpableKernel_row_eq (Or.inr (Or.inr ⟨rfl, rfl⟩))
      | exact (exampleSevenLumpableKernel_row_eq (Or.inr (Or.inr ⟨rfl, rfl⟩))).symm
      | exact False.elim (not_communicates_of_isClosedSet hclosed2 (by decide) (by decide) hxy)
      | exact False.elim (not_communicates_of_isClosedSet hclosed2 (by decide) (by decide) hxy.symm)
      | exact False.elim (not_communicates_of_isClosedSet hclosed3 (by decide) (by decide) hxy)
      | exact False.elim (not_communicates_of_isClosedSet hclosed3 (by decide) (by decide) hxy.symm)
      | exact False.elim (not_communicates_of_isClosedSet hclosed5 (by decide) (by decide) hxy)
      | exact False.elim (not_communicates_of_isClosedSet hclosed5 (by decide) (by decide) hxy.symm)
  intro x y z hxy
  rw [hpairwise x y hxy]

end ConcreteExamples

end Papers.arxiv_2610_10591
