module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02255.BanditChannel
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Measurability of Clean and Actuation Execution Traces

Measurability predicates and trace/estimator measurability theorems for clean best-arm
identification algorithms and noisy-actuation protocols from Merve Karakas, Osama Hanna,
Lin F. Yang, and Christina Fragouli, *"Best-Arm Identification with Noisy Actuation"*,
`arXiv:2604.02255v1` (`isit2026/isit_version.tex`, Sections 2–3).

## Main declarations

- **Algorithm and protocol measurability predicates**:
  `IsMeasurableCleanAlg`, `isMeasurableCleanAlg_def`, `IsMeasurableProtocol`,
  `isMeasurableProtocol_def`.
- **General measurability combinators**:
  `measurable_of_countable_fibers`, `measurable_of_fintype_domain`, `measurable_snoc_history`,
  `measurable_snoc_symbols`, `measurable_eval_fintype`, `measurable_option_sum_step`.
- **Trace and final-estimate measurability**:
  `measurable_cleanTrace`, `measurableSet_cleanEstimate_eq_some`, `measurable_actuationTrace`,
  `measurableSet_actuationEstimate_eq_some`.

## Source correspondence

- `isit2026/isit_version.tex` (`arXiv:2604.02255v1`):
  - Section `\label{sec:problem}` and `\label{sec:channel-model}`: measurability of execution
    histories and stopping decisions for `CleanBAIAlgorithm` and `ActuationProtocol`.

## Formalization Notes

None in the measurability definitions and lemmas formalized in this module.
-/

@[expose] public section

open scoped Finset BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_02255

section MeasurabilityHelpers

/-- Any function into a countable measurable space is measurable whenever each singleton fiber is
measurable. -/
lemma measurable_of_countable_fibers {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] {f : α → β} (hf : ∀ b : β, MeasurableSet (f ⁻¹' {b})) : Measurable f := by
  intro s _
  have hpre : f ⁻¹' s = ⋃ b ∈ s, f ⁻¹' {b} := by ext x; simp
  rw [hpre]
  exact MeasurableSet.biUnion s.to_countable fun b _ ↦ hf b

/-- Measurability predicate for clean BAI algorithms `CleanBAIAlgorithm K U`. -/
def IsMeasurableCleanAlg {K : ℕ} {U : Type*} [MeasurableSpace U]
    (alg : CleanBAIAlgorithm K U) : Prop :=
  ∀ t : ℕ, Measurable (fun p : U × (Fin t → Fin K × ℝ) ↦ alg.decide t p.1 p.2)

/-- Definitional unfolding of `IsMeasurableCleanAlg`. -/
lemma isMeasurableCleanAlg_def {K : ℕ} {U : Type*} [MeasurableSpace U]
    (alg : CleanBAIAlgorithm K U) :
    IsMeasurableCleanAlg alg ↔
      ∀ t : ℕ, Measurable (fun p : U × (Fin t → Fin K × ℝ) ↦ alg.decide t p.1 p.2) := Iff.rfl

/-- Measurability predicate for actuation protocols `ActuationProtocol K U`. -/
def IsMeasurableProtocol {K : ℕ} {U : Type*} [MeasurableSpace U]
    (P : ActuationProtocol K U) : Prop :=
  ∀ t : ℕ, Measurable (fun p : U × (Fin t → Fin K × ℝ) ↦ P.learner t p.1 p.2)

/-- Definitional unfolding of `IsMeasurableProtocol`. -/
lemma isMeasurableProtocol_def {K : ℕ} {U : Type*} [MeasurableSpace U]
    (P : ActuationProtocol K U) :
    IsMeasurableProtocol P ↔
      ∀ t : ℕ, Measurable (fun p : U × (Fin t → Fin K × ℝ) ↦ P.learner t p.1 p.2) := Iff.rfl

/-- Every function out of a finite measurable space with measurable singletons is measurable. -/
lemma measurable_of_fintype_domain {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f := by
  intro s _
  exact (Set.toFinite (f ⁻¹' s)).measurableSet

/-- Measurability of `Fin.snoc` on arm-reward histories. -/
lemma measurable_snoc_history {K : ℕ} (t : ℕ) :
    Measurable (fun p : (Fin t → Fin K × ℝ) × (Fin K × ℝ) ↦
      Fin.snoc (α := fun _ ↦ Fin K × ℝ) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Measurability of `Fin.snoc` on channel symbol histories. -/
lemma measurable_snoc_symbols {K : ℕ} (t : ℕ) :
    Measurable (fun p : (Fin t → Fin K) × Fin K ↦
      Fin.snoc (α := fun _ ↦ Fin K) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Measurability of evaluation `(i, f) ↦ f i` on a finite index type `ι`. -/
lemma measurable_eval_fintype {ι β : Type*} [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace β] :
    Measurable (fun p : ι × (ι → β) ↦ p.2 p.1) := by
  cases nonempty_fintype ι
  intro S hS
  have hpre : (fun p : ι × (ι → β) ↦ p.2 p.1) ⁻¹' S =
      ⋃ i ∈ (Finset.univ : Finset ι), ({i} : Set ι) ×ˢ ((fun f : ι → β ↦ f i) ⁻¹' S) := by
    ext ⟨i, f⟩
    simp
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun i _ ↦
    (measurableSet_singleton i).prod (hS.preimage (measurable_pi_apply i))

/-- Measurability of branching on an `Option H` value paired with auxiliary data `Z`, followed
by a `Sum A B` decision rule. -/
lemma measurable_option_sum_step {X H Z A B R : Type*}
    [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace Z]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace R]
    {getOpt : X → Option H} (hopt : Measurable getOpt)
    {getZ : X → Z} (hz : Measurable getZ)
    (dflt : R)
    {dec : H × Z → A ⊕ B} (hdec : Measurable dec)
    {f₁ : A × (H × Z) → R} (hf₁ : Measurable f₁)
    {f₂ : B × (H × Z) → R} (hf₂ : Measurable f₂) :
    Measurable (fun x : X ↦
      Option.elim (getOpt x) dflt fun h ↦
        match dec (h, getZ x) with
        | Sum.inl a => f₁ (a, (h, getZ x))
        | Sum.inr b => f₂ (b, (h, getZ x))) := by
  classical
  let g : H × Z → R := fun hz_val ↦
    match dec hz_val with
    | Sum.inl a => f₁ (a, hz_val)
    | Sum.inr b => f₂ (b, hz_val)
  have hg : Measurable g := by
    intro S hS
    have h1_meas : MeasurableSet ((dec ⁻¹' Set.range Sum.inl) ∩ (g ⁻¹' S)) := by
      rcases isEmpty_or_nonempty A with hA | hA
      · have hempty : dec ⁻¹' Set.range (Sum.inl : A → A ⊕ B) = ∅ := by
          ext hz_val; simp
        rw [hempty, Set.empty_inter]
        exact MeasurableSet.empty
      · let a₀ : A := hA.some
        let inlMap : A ⊕ B → A := Sum.elim id (fun _ : B ↦ a₀)
        have h_inl : Measurable inlMap := measurable_id.sumElim measurable_const
        have heq : (dec ⁻¹' Set.range Sum.inl) ∩ (g ⁻¹' S) =
            (dec ⁻¹' Set.range Sum.inl) ∩
              ((fun hz_val ↦ (inlMap (dec hz_val), hz_val)) ⁻¹' (f₁ ⁻¹' S)) := by
          ext hz_val
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_range, inlMap, g]
          cases dec hz_val <;> simp
        rw [heq]
        have hrange_inl : MeasurableSet (Set.range (Sum.inl : A → A ⊕ B)) := by
          rw [measurableSet_sum_iff]
          constructor <;> simp
        exact (hrange_inl.preimage hdec).inter
          ((hS.preimage hf₁).preimage (Measurable.prodMk (h_inl.comp hdec) measurable_id))
    have h2_meas : MeasurableSet ((dec ⁻¹' Set.range Sum.inr) ∩ (g ⁻¹' S)) := by
      rcases isEmpty_or_nonempty B with hB | hB
      · have hempty : dec ⁻¹' Set.range (Sum.inr : B → A ⊕ B) = ∅ := by
          ext hz_val; simp
        rw [hempty, Set.empty_inter]
        exact MeasurableSet.empty
      · let b₀ : B := hB.some
        let inrMap : A ⊕ B → B := Sum.elim (fun _ : A ↦ b₀) id
        have h_inr : Measurable inrMap := measurable_const.sumElim measurable_id
        have heq : (dec ⁻¹' Set.range Sum.inr) ∩ (g ⁻¹' S) =
            (dec ⁻¹' Set.range Sum.inr) ∩
              ((fun hz_val ↦ (inrMap (dec hz_val), hz_val)) ⁻¹' (f₂ ⁻¹' S)) := by
          ext hz_val
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_range, inrMap, g]
          cases dec hz_val <;> simp
        rw [heq]
        have hrange_inr : MeasurableSet (Set.range (Sum.inr : B → A ⊕ B)) := by
          rw [measurableSet_sum_iff]
          constructor <;> simp
        exact (hrange_inr.preimage hdec).inter
          ((hS.preimage hf₂).preimage (Measurable.prodMk (h_inr.comp hdec) measurable_id))
    have hunion : g ⁻¹' S =
        ((dec ⁻¹' Set.range Sum.inl) ∩ (g ⁻¹' S)) ∪
        ((dec ⁻¹' Set.range Sum.inr) ∩ (g ⁻¹' S)) := by
      ext hz_val
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_range]
      cases dec hz_val <;> simp
    rw [hunion]
    exact h1_meas.union h2_meas
  intro S hS
  let F : X → R := fun x ↦
    Option.elim (getOpt x) dflt fun h ↦
      match dec (h, getZ x) with
      | Sum.inl a => f₁ (a, (h, getZ x))
      | Sum.inr b => f₂ (b, (h, getZ x))
  have hnone_meas : MeasurableSet ((getOpt ⁻¹' {none}) ∩ (F ⁻¹' S)) := by
    have heq : (getOpt ⁻¹' {none}) ∩ (F ⁻¹' S) =
        (getOpt ⁻¹' {none}) ∩ (if dflt ∈ S then Set.univ else ∅) := by
      ext x
      simp only [F, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ho, hF⟩
        have hmem : dflt ∈ S := by rwa [ho, Option.elim_none] at hF
        simp [ho, hmem]
      · rintro ⟨ho, hd⟩
        split_ifs at hd with hmem
        · refine ⟨ho, ?_⟩
          rw [ho, Option.elim_none]
          exact hmem
        · exact False.elim hd
    rw [heq]
    refine (Option.measurableSet_none.preimage hopt).inter ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  have hsome_meas : MeasurableSet ((getOpt ⁻¹' Set.range Option.some) ∩ (F ⁻¹' S)) := by
    rcases isEmpty_or_nonempty H with hH | hH
    · have hempty : getOpt ⁻¹' Set.range (Option.some : H → Option H) = ∅ := by
        ext x; simp
      rw [hempty, Set.empty_inter]
      exact MeasurableSet.empty
    · let h₀ : H := hH.some
      let getDMap : Option H → H := fun o ↦ Option.getD o h₀
      have hgetD : Measurable getDMap := by
        intro T hT
        have hpreT : getDMap ⁻¹' T =
            (Option.some '' T) ∪ (if h₀ ∈ T then {none} else ∅) := by
          ext o
          cases o with
          | none => by_cases hc : h₀ ∈ T <;> simp [getDMap, hc]
          | some a => simp [getDMap]
        rw [hpreT]
        refine (Option.measurableEmbedding_some.measurableSet_image.mpr hT).union ?_
        split_ifs
        · exact Option.measurableSet_none
        · exact MeasurableSet.empty
      have heq : (getOpt ⁻¹' Set.range Option.some) ∩ (F ⁻¹' S) =
          (getOpt ⁻¹' Set.range Option.some) ∩
            ((fun x ↦ (getDMap (getOpt x), getZ x)) ⁻¹' (g ⁻¹' S)) := by
        ext x
        simp only [F, g, getDMap, Set.mem_inter_iff, Set.mem_preimage, Set.mem_range]
        cases getOpt x <;> simp
      rw [heq]
      exact ((Option.measurableEmbedding_some.measurableSet_range).preimage hopt).inter
        ((hS.preimage hg).preimage (Measurable.prodMk (hgetD.comp hopt) hz))
  have hunion : F ⁻¹' S =
      ((getOpt ⁻¹' {none}) ∩ (F ⁻¹' S)) ∪
      ((getOpt ⁻¹' Set.range Option.some) ∩ (F ⁻¹' S)) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_range]
    cases getOpt x <;> simp
  rw [hunion]
  exact hnone_meas.union hsome_meas

/-- Singleton measurability in `Option α` when singletons in `α` are measurable. -/
lemma measurableSet_singleton_option {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : Option α) : MeasurableSet ({x} : Set (Option α)) := by
  cases x with
  | none => exact Option.measurableSet_none
  | some a =>
    have heq : ({some a} : Set (Option α)) = Option.some '' ({a} : Set α) := by ext y; simp
    rw [heq]
    exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton a)

/-- Measurability of `cleanTrace` in `(u, ω)`. -/
lemma measurable_cleanTrace {K : ℕ} {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm K U} (halg : IsMeasurableCleanAlg alg) (t : ℕ) :
    Measurable (fun p : U × CleanOmega K ↦ cleanTrace alg p.1 p.2 t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hcomp : (fun p : U × CleanOmega K ↦ cleanTrace alg p.1 p.2 (t + 1)) =
        fun p : U × CleanOmega K ↦
          Option.elim (cleanTrace alg p.1 p.2 t) none fun h ↦
            match alg.decide t p.1 h with
            | Sum.inl a => some (Fin.snoc (α := fun _ ↦ Fin K × ℝ) h (a, p.2 t a))
            | Sum.inr _ => none := by
      refine funext fun ⟨u, ω⟩ ↦ ?_
      rw [cleanTrace_succ]
      cases cleanTrace alg u ω t with
      | none => simp only [Option.elim_none]
      | some h =>
        simp only [Option.elim_some]
        cases alg.decide t u h <;> rfl
    rw [hcomp]
    have heval : Measurable (fun ax : Fin K × ((Fin t → Fin K × ℝ) × (U × (Fin K → ℝ))) ↦
        ax.2.2.2 ax.1) :=
      measurable_eval_fintype.comp
        (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hstep := measurable_option_sum_step ih
      (measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd))
      none
      ((halg t).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
      (Option.measurable_some.comp ((measurable_snoc_history t).comp
        ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk heval))))
      (f₂ := fun _ ↦ none) measurable_const
    convert hstep using 1
    ext ⟨u, ω⟩
    cases cleanTrace alg u ω t with
    | none => simp only [Option.elim_none]
    | some h =>
      simp only [Option.elim_some, Function.comp_apply]
      cases alg.decide t u h <;> rfl

/-- Measurability of `{p | cleanEstimate alg p.1 p.2 = some aHat}`. -/
lemma measurableSet_cleanEstimate_eq_some {K : ℕ} {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm K U} (halg : IsMeasurableCleanAlg alg) (aHat : Fin K) :
    MeasurableSet {p : U × CleanOmega K | cleanEstimate alg p.1 p.2 = some aHat} := by
  let stepOut : ℕ → U × CleanOmega K → Option (Fin K) := fun t p ↦
    Option.elim (cleanTrace alg p.1 p.2 t) none fun h ↦
      match alg.decide t p.1 h with
      | Sum.inl _ => none
      | Sum.inr a => some a
  have hstep_meas : ∀ t : ℕ, Measurable (stepOut t) := fun t ↦ by
    have hstep := measurable_option_sum_step (measurable_cleanTrace halg t) measurable_id none
      ((halg t).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
      (f₁ := fun _ ↦ none) measurable_const
      (Option.measurable_some.comp measurable_fst)
    convert hstep using 1
    ext ⟨u, ω⟩
    dsimp only [stepOut]
    cases cleanTrace alg u ω t with
    | none => simp only [Option.elim_none]
    | some h =>
      simp only [Option.elim_some, Function.comp_apply, id_eq]
      cases alg.decide t u h <;> rfl
  have heq : {p : U × CleanOmega K | cleanEstimate alg p.1 p.2 = some aHat} =
      ⋃ t : ℕ, stepOut t ⁻¹' {some aHat} := by
    ext ⟨u, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      classical
      rw [cleanEstimate_def] at h
      split_ifs at h with hex
      · have hspec := Nat.find_spec hex
        set t := Nat.find hex
        rcases hspec with ⟨h_tr, htr, a', hdec⟩
        refine ⟨t, ?_⟩
        dsimp only [stepOut] at h ⊢
        rw [htr] at h ⊢
        simp only [Option.elim_some] at h ⊢
        rw [hdec] at h ⊢
        exact h
    · rintro ⟨t, ht⟩
      dsimp only [stepOut] at ht
      cases htr : cleanTrace alg u ω t with
      | none => rw [htr] at ht; simp at ht
      | some h_tr =>
        rw [htr] at ht
        simp only [Option.elim_some] at ht
        cases hdec : alg.decide t u h_tr with
        | inl _ => rw [hdec] at ht; simp at ht
        | inr a =>
          rw [hdec] at ht
          simp only [Option.some.injEq] at ht
          subst ht
          exact cleanEstimate_eq_of_stoppedAt alg u ω htr hdec
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    (measurableSet_singleton_option (some aHat)).preimage (hstep_meas t)

/-- Measurability of `actuationTrace` in `(u, ω)`. -/
lemma measurable_actuationTrace {K : ℕ} {U : Type*} [MeasurableSpace U]
    {P : ActuationProtocol K U} (hP : IsMeasurableProtocol P) (t : ℕ) :
    Measurable (fun p : U × ActuationOmega K ↦ actuationTrace P p.1 p.2 t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hcomp : (fun p : U × ActuationOmega K ↦ actuationTrace P p.1 p.2 (t + 1)) =
        fun p : U × ActuationOmega K ↦
          Option.elim (actuationTrace P p.1 p.2 t) none fun hy ↦
            match P.learner t p.1 hy.1 with
            | Sum.inl cmd =>
              let y' := Fin.snoc (α := fun _ ↦ Fin K) hy.2 ((p.2 t).1 cmd)
              some (Fin.snoc (α := fun _ ↦ Fin K × ℝ) hy.1 (cmd, (p.2 t).2 (P.agent t y')), y')
            | Sum.inr _ => none := by
      refine funext fun ⟨u, ω⟩ ↦ ?_
      rw [actuationTrace_succ]
      cases actuationTrace P u ω t with
      | none => simp only [Option.elim_none]
      | some hy =>
        simp only [Option.elim_some]
        cases P.learner t u hy.1 <;> rfl
    rw [hcomp]
    have hyNew : Measurable (fun ax : Fin K ×
        (((Fin t → Fin K × ℝ) × (Fin t → Fin K)) × (U × ActuationStep K)) ↦
        ax.2.2.2.1 ax.1) :=
      measurable_eval_fintype.comp
        (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp measurable_snd))))
    have hy' : Measurable (fun ax : Fin K ×
        (((Fin t → Fin K × ℝ) × (Fin t → Fin K)) × (U × ActuationStep K)) ↦
        Fin.snoc (α := fun _ ↦ Fin K) ax.2.1.2 (ax.2.2.2.1 ax.1)) :=
      (measurable_snoc_symbols t).comp
        ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk hyNew)
    have haTilde : Measurable (fun ax : Fin K ×
        (((Fin t → Fin K × ℝ) × (Fin t → Fin K)) × (U × ActuationStep K)) ↦
        P.agent t (Fin.snoc (α := fun _ ↦ Fin K) ax.2.1.2 (ax.2.2.2.1 ax.1))) :=
      (measurable_of_fintype_domain (P.agent t)).comp hy'
    have hrNew : Measurable (fun ax : Fin K ×
        (((Fin t → Fin K × ℝ) × (Fin t → Fin K)) × (U × ActuationStep K)) ↦
        ax.2.2.2.2 (P.agent t (Fin.snoc (α := fun _ ↦ Fin K) ax.2.1.2 (ax.2.2.2.1 ax.1)))) :=
      measurable_eval_fintype.comp
        (haTilde.prodMk (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp measurable_snd))))
    have hsnocH : Measurable (fun ax : Fin K ×
        (((Fin t → Fin K × ℝ) × (Fin t → Fin K)) × (U × ActuationStep K)) ↦
        Fin.snoc (α := fun _ ↦ Fin K × ℝ) ax.2.1.1 (ax.1, ax.2.2.2.2
          (P.agent t (Fin.snoc (α := fun _ ↦ Fin K) ax.2.1.2 (ax.2.2.2.1 ax.1))))) :=
      (measurable_snoc_history t).comp
        ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.prodMk hrNew))
    have hstep := measurable_option_sum_step ih
      (measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd))
      none
      ((hP t).comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst)))
      (Option.measurable_some.comp (hsnocH.prodMk hy'))
      (f₂ := fun _ ↦ none) measurable_const
    convert hstep using 1
    ext ⟨u, ω⟩
    cases actuationTrace P u ω t with
    | none => simp only [Option.elim_none]
    | some hy =>
      simp only [Option.elim_some, Function.comp_apply]
      cases P.learner t u hy.1 <;> rfl

/-- Measurability of `{p | actuationEstimate P p.1 p.2 = some aHat}`. -/
lemma measurableSet_actuationEstimate_eq_some {K : ℕ} {U : Type*} [MeasurableSpace U]
    {P : ActuationProtocol K U} (hP : IsMeasurableProtocol P) (aHat : Fin K) :
    MeasurableSet {p : U × ActuationOmega K | actuationEstimate P p.1 p.2 = some aHat} := by
  let stepOut : ℕ → U × ActuationOmega K → Option (Fin K) := fun t p ↦
    Option.elim (actuationTrace P p.1 p.2 t) none fun hy ↦
      match P.learner t p.1 hy.1 with
      | Sum.inl _ => none
      | Sum.inr a => some a
  have hstep_meas : ∀ t : ℕ, Measurable (stepOut t) := fun t ↦ by
    have hstep := measurable_option_sum_step (measurable_actuationTrace hP t) measurable_id none
      ((hP t).comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst)))
      (f₁ := fun _ ↦ none) measurable_const
      (Option.measurable_some.comp measurable_fst)
    convert hstep using 1
    ext ⟨u, ω⟩
    dsimp only [stepOut]
    cases actuationTrace P u ω t with
    | none => simp only [Option.elim_none]
    | some hy =>
      simp only [Option.elim_some, Function.comp_apply, id_eq]
      cases P.learner t u hy.1 <;> rfl
  have heq : {p : U × ActuationOmega K | actuationEstimate P p.1 p.2 = some aHat} =
      ⋃ t : ℕ, stepOut t ⁻¹' {some aHat} := by
    ext ⟨u, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      classical
      rw [actuationEstimate_def] at h
      split_ifs at h with hex
      · have hspec := Nat.find_spec hex
        set t := Nat.find hex
        rcases hspec with ⟨h_tr, y_tr, htr, a', hdec⟩
        refine ⟨t, ?_⟩
        dsimp only [stepOut] at h ⊢
        rw [htr] at h ⊢
        simp only [Option.elim_some] at h ⊢
        rw [hdec] at h ⊢
        exact h
    · rintro ⟨t, ht⟩
      dsimp only [stepOut] at ht
      cases htr : actuationTrace P u ω t with
      | none => rw [htr] at ht; simp at ht
      | some hy =>
        rcases hy with ⟨h_tr, y_tr⟩
        rw [htr] at ht
        simp only [Option.elim_some] at ht
        cases hdec : P.learner t u h_tr with
        | inl _ => rw [hdec] at ht; simp at ht
        | inr a =>
          rw [hdec] at ht
          simp only [Option.some.injEq] at ht
          subst ht
          exact actuationEstimate_eq_of_stoppedAt P u ω htr hdec
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    (measurableSet_singleton_option (some aHat)).preimage (hstep_meas t)

end MeasurabilityHelpers

end Papers.arxiv_2604_02255
