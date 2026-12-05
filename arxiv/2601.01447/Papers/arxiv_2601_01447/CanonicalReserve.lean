module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.PointProcess.EpigraphExploration
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2601_01447.ReserveModel
public import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Probability.Renewal.Exponential.Basic

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Canonical Product-Space Realization of the Annuity Reserve Model

Constructs a canonical filtered probability space `CanonicalReserveOmega` carrying a standard
Brownian motion obtained by gluing countably many unit-interval Wiener paths and an independent
marked Poisson random measure of positive annuity jumps with rate $\lambda$ and mark law $\nu$,
proving `canonicalReserveModel_isValid` and `exists_validReserveModel` for Platon Promyslov's
*"On the integro-differential equation arising in the ruin problem for annuity payment models"*
(`arXiv:2601.01447`).

## Main declarations

* `Papers.arxiv_2601_01447.CanonicalReserveOmega`,
  `Papers.arxiv_2601_01447.canonicalJumpMeasure`,
  `Papers.arxiv_2601_01447.canonicalJumpFiltration`,
  `Papers.arxiv_2601_01447.canonicalReserveModel`,
  `Papers.arxiv_2601_01447.canonicalReserveModel_isValid`,
  `Papers.arxiv_2601_01447.exists_validReserveModel`.

## Source correspondence

* Section 1, eqs. (1)–(2): `CanonicalReserveOmega`, `canonicalReserveModel`,
  `canonicalReserveModel_isValid`, `exists_validReserveModel`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447
/-! ### 4. Canonical Product Space Construction -/

/-- Canonical product sample space `(ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ≥0 × ℝ)` carrying a
countable sequence of unit-interval Wiener paths (glued into standard Brownian motion on `[0, ∞)`)
and an i.i.d. sequence of `(Exp(1) interarrival, jump size)` pairs. -/
abbrev CanonicalReserveOmega : Type :=
  (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ≥0 × ℝ)

lemma measurable_measure_restrict {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) :
    Measurable (fun μ : Measure X ↦ μ.restrict A) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have h1 : (fun μ : Measure X ↦ (μ.restrict A) S) = fun μ ↦ μ (S ∩ A) := by
    ext μ; exact Measure.restrict_apply hS
  rw [h1]
  exact Measure.measurable_coe (hS.inter hA)

private lemma indep_comap_of_measurePreserving {Ω Ω' A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (mA : MeasurableSpace A) (mB : MeasurableSpace B)
    {P : Measure Ω} {P' : Measure Ω'} {f : Ω → Ω'} (hf : MeasurePreserving f P P')
    (g : Ω' → A) (h : Ω' → B)
    (hg : @Measurable Ω' A _ mA g) (hh : @Measurable Ω' B _ mB h)
    (hgh : Indep (.comap g mA) (.comap h mB) P') :
    Indep (.comap (g ∘ f) mA) (.comap (h ∘ f) mB) P := by
  rw [Indep_iff] at hgh ⊢
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  have h1 : (g ∘ f) ⁻¹' s = f ⁻¹' (g ⁻¹' s) := rfl
  have h2 : (h ∘ f) ⁻¹' t = f ⁻¹' (h ⁻¹' t) := rfl
  rw [h1, h2, ← Set.preimage_inter,
    ← Measure.map_apply hf.measurable ((hg hs).inter (hh ht)),
    ← Measure.map_apply hf.measurable (hg hs),
    ← Measure.map_apply hf.measurable (hh ht), hf.map_eq]
  exact hgh (g ⁻¹' s) (h ⁻¹' t) ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩

private lemma indep_sup_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m₁ m₂ m₃ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h13 : Indep m₁ m₃ μ) (h2_13 : Indep m₂ (m₁ ⊔ m₃) μ) :
    Indep (m₁ ⊔ m₂) m₃ μ := by
  let S : Set (Set Ω) :=
    {s | ∃ A B, @MeasurableSet Ω m₁ A ∧ @MeasurableSet Ω m₂ B ∧ A ∩ B = s}
  have hpi : IsPiSystem S := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, @MeasurableSet.inter _ m₁ A₁ A₂ hA₁ hA₂,
      @MeasurableSet.inter _ m₂ B₁ B₂ hB₁ hB₂, (inter_inter_inter_comm A₁ B₁ A₂ B₂).symm⟩
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom S := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, univ, hA, @MeasurableSet.univ _ m₂, inter_univ A⟩
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨univ, B, @MeasurableSet.univ _ m₁, hB, univ_inter B⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact @MeasurableSet.inter _ (m₁ ⊔ m₂) A B
        (@le_sup_left (MeasurableSpace Ω) _ m₁ m₂ A hA)
        (@le_sup_right (MeasurableSpace Ω) _ m₁ m₂ B hB)
  let S₃ : Set (Set Ω) := {C | @MeasurableSet Ω m₃ C}
  have hpi₃ : IsPiSystem S₃ := fun A hA B hB _ ↦ @MeasurableSet.inter _ m₃ A B hA hB
  have hgen₃ : m₃ = MeasurableSpace.generateFrom S₃ := by
    ext U; exact ⟨fun h ↦ MeasurableSpace.measurableSet_generateFrom h,
      fun h ↦ MeasurableSpace.generateFrom_le (fun V hV ↦ hV) U h⟩
  refine IndepSets.indep (sup_le hm₁ hm₂) hm₃ hpi hpi₃ hgen hgen₃ ?_
  rintro _ C ⟨A, B, hA, hB, rfl⟩ hC
  refine ae_of_all _ fun _ ↦ ?_
  have h13' : μ (A ∩ C) = μ A * μ C := by simpa using h13 A C hA hC
  have h2_13_AC : μ (B ∩ (A ∩ C)) = μ B * μ (A ∩ C) := by
    simpa using h2_13 B (A ∩ C) hB
      (@MeasurableSet.inter _ (m₁ ⊔ m₃) A C
        (@le_sup_left (MeasurableSpace Ω) _ m₁ m₃ A hA)
        (@le_sup_right (MeasurableSpace Ω) _ m₁ m₃ C hC))
  have h2_13_A : μ (B ∩ A) = μ B * μ A := by
    simpa using h2_13 B A hB (@le_sup_left (MeasurableSpace Ω) _ m₁ m₃ A hA)
  dsimp only [Kernel.const_apply]
  rw [show (A ∩ B) ∩ C = B ∩ (A ∩ C) from inter_comm A B ▸ inter_assoc B A C,
    h2_13_AC, h13', inter_comm A B, h2_13_A]
  ring

/-- Canonical marked compound Poisson arrival measure on `ℕ → ℝ≥0 × ℝ` with rate `p.lam`. -/
def canonicalJumpMeasure (p : AnnuityParams) (w : ℕ → ℝ≥0 × ℝ) : Measure (ℝ≥0 × ℝ) :=
  markedRenewalArrivalMeasure (fun n w' ↦ (w' n).1 / p.lam.toNNReal) (fun n w' ↦ (w' n).2) w

theorem canonicalJumpMeasure_def (p : AnnuityParams) :
    canonicalJumpMeasure p =
      markedRenewalArrivalMeasure (fun n w' ↦ (w' n).1 / p.lam.toNNReal)
        (fun n w' ↦ (w' n).2) := rfl

@[simp, grind =]
theorem canonicalJumpMeasure_apply (p : AnnuityParams) (w : ℕ → ℝ≥0 × ℝ) :
    canonicalJumpMeasure p w =
      markedRenewalArrivalMeasure (fun n w' ↦ (w' n).1 / p.lam.toNNReal)
        (fun n w' ↦ (w' n).2) w := rfl

lemma measurable_canonicalJumpMeasure (p : AnnuityParams) :
    Measurable (canonicalJumpMeasure p) :=
  measurable_markedRenewalArrivalMeasure
    (fun n ↦ (measurable_fst.comp (measurable_pi_apply n)).div_const _)
    (fun n ↦ measurable_snd.comp (measurable_pi_apply n))

/-- Restriction of `canonicalJumpMeasure p` to the time window `[0, t] × ℝ`. -/
def jumpRestrictMap (p : AnnuityParams) (t : ℝ≥0) (w : ℕ → ℝ≥0 × ℝ) : Measure (ℝ≥0 × ℝ) :=
  (canonicalJumpMeasure p w).restrict (Iic t ×ˢ (univ : Set ℝ))

lemma measurable_jumpRestrictMap (p : AnnuityParams) (t : ℝ≥0) :
    Measurable (jumpRestrictMap p t) :=
  (measurable_measure_restrict (measurableSet_Iic.prod MeasurableSet.univ)).comp
    (measurable_canonicalJumpMeasure p)

/-- Natural filtration of `canonicalJumpMeasure p` on `ℕ → ℝ≥0 × ℝ`. -/
def canonicalJumpFiltration (p : AnnuityParams) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ≥0 × ℝ)) where
  seq t := MeasurableSpace.comap (jumpRestrictMap p t)
    (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ)))
  mono' s t hst := by
    have hcomp : jumpRestrictMap p s =
        (fun μ : Measure (ℝ≥0 × ℝ) ↦ μ.restrict (Iic s ×ˢ (univ : Set ℝ))) ∘
          jumpRestrictMap p t := by
      funext w
      exact (Measure.restrict_restrict_of_subset
        (prod_mono (Iic_subset_Iic.mpr hst) Subset.rfl)).symm
    have hm : Measurable (fun μ : Measure (ℝ≥0 × ℝ) ↦ μ.restrict (Iic s ×ˢ (univ : Set ℝ))) :=
      measurable_measure_restrict (measurableSet_Iic.prod MeasurableSet.univ)
    dsimp only; rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le hm)
  le' t := Measurable.comap_le (measurable_jumpRestrictMap p t)

private lemma lintegral_finset_prod_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ (s : Finset ℕ) (g : ℕ → α → ℝ≥0∞), (∀ i ∈ s, Measurable (g i)) →
      (∫⁻ x : ℕ → α, ∏ i ∈ s, g i (x i) ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) =
        ∏ i ∈ s, ∫⁻ z : α, g i z ∂μ := by
  classical
  let Q : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hstep : ∀ (a : ℕ) (H : (ℕ → α) → ℝ≥0∞), Measurable H →
      (∀ U : Set α, MeasurableSet U →
        (∫⁻ x, U.indicator (1 : α → ℝ≥0∞) (x a) * H x ∂Q) = μ U * ∫⁻ x, H x ∂Q) →
      ∀ f : α → ℝ≥0∞, Measurable f →
        (∫⁻ x, f (x a) * H x ∂Q) = (∫⁻ z, f z ∂μ) * ∫⁻ x, H x ∂Q := by
    intro a H hH hU f hf
    refine @Measurable.ennreal_induction α _
      (fun g ↦ (∫⁻ x, g (x a) * H x ∂Q) = (∫⁻ z, g z ∂μ) * ∫⁻ x, H x ∂Q)
      (fun c U hU_meas ↦ ?_) (fun g₁ g₂ _ hg₁ _ ih₁ ih₂ ↦ ?_)
      (fun g hg hg_mono ih ↦ ?_) f hf
    · have h1 : (fun x : ℕ → α ↦ U.indicator (fun _ ↦ c) (x a) * H x) =
          fun x ↦ c * (U.indicator (1 : α → ℝ≥0∞) (x a) * H x) := funext fun x ↦ by
        by_cases hx : x a ∈ U <;> simp [hx]
      rw [h1, lintegral_const_mul (f := fun x : ℕ → α ↦ U.indicator (1 : α → ℝ≥0∞) (x a) * H x) c
        ((Measurable.comp (measurable_const.indicator hU_meas) (measurable_pi_apply a)).mul hH),
        hU U hU_meas, lintegral_indicator_const hU_meas, ← mul_assoc]
    · have h1 : (∫⁻ x : ℕ → α, (g₁ + g₂) (x a) * H x ∂Q) =
          ∫⁻ x : ℕ → α, g₁ (x a) * H x + g₂ (x a) * H x ∂Q :=
        lintegral_congr fun x ↦ add_mul (g₁ (x a)) (g₂ (x a)) (H x)
      have h2 : (∫⁻ x : ℕ → α, g₁ (x a) * H x + g₂ (x a) * H x ∂Q) =
          (∫⁻ x : ℕ → α, g₁ (x a) * H x ∂Q) + ∫⁻ x : ℕ → α, g₂ (x a) * H x ∂Q :=
        lintegral_add_left ((Measurable.comp hg₁ (measurable_pi_apply a)).mul hH) _
      have h3 : (∫⁻ z : α, (g₁ + g₂) z ∂μ) = (∫⁻ z : α, g₁ z ∂μ) + ∫⁻ z : α, g₂ z ∂μ :=
        lintegral_add_left hg₁ g₂
      rw [h1, h2, h3, ih₁, ih₂, add_mul]
    · change (∫⁻ x : ℕ → α, (⨆ n, g n (x a)) * H x ∂Q) = (∫⁻ z : α, ⨆ n, g n z ∂μ) * ∫⁻ x, H x ∂Q
      simp_rw [ENNReal.iSup_mul]
      rw [lintegral_iSup (f := fun n (x : ℕ → α) ↦ g n (x a) * H x)
        (fun n ↦ (Measurable.comp (hg n) (measurable_pi_apply a)).mul hH)
        (fun m n hmn x ↦ mul_le_mul_left (hg_mono hmn (x a)) (H x)),
        lintegral_iSup hg hg_mono, ENNReal.iSup_mul]
      exact iSup_congr ih
  have hgen : ∀ (s T : Finset ℕ), Disjoint s T →
      ∀ (g : ℕ → α → ℝ≥0∞), (∀ i ∈ s, Measurable (g i)) →
      ∀ (V : ℕ → Set α), (∀ j ∈ T, MeasurableSet (V j)) →
        (∫⁻ x : ℕ → α, (∏ i ∈ s, g i (x i)) * (∏ j ∈ T, (V j).indicator 1 (x j)) ∂Q) =
          (∏ i ∈ s, ∫⁻ z : α, g i z ∂μ) * (∏ j ∈ T, μ (V j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro T _ g _ V hV
      simp only [Finset.prod_empty, one_mul]
      have hpi : (fun x : ℕ → α ↦ ∏ j ∈ T, (V j).indicator (1 : α → ℝ≥0∞) (x j)) =
          (Set.pi (T : Set ℕ) V).indicator 1 := by
        ext x
        by_cases hx : ∀ j ∈ T, x j ∈ V j
        · rw [indicator_of_mem hx]
          exact Finset.prod_eq_one fun j hj ↦ indicator_of_mem (hx j hj) _
        · have hex : ∃ j ∈ T, x j ∉ V j := by push Not at hx; exact hx
          obtain ⟨j, hjT, hjx⟩ := hex
          rw [indicator_of_notMem (fun h : x ∈ Set.pi (T : Set ℕ) V ↦ hjx (h j hjT)),
            Finset.prod_eq_zero hjT (indicator_of_notMem hjx _)]
      rw [hpi, lintegral_indicator_one (MeasurableSet.pi T.countable_toSet hV),
        Measure.infinitePi_pi _ hV]
    | insert a s ha ih =>
      intro T hdisj g hg V hV
      have haT : a ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
      have hdisj_s : Disjoint s T := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hdisj
      have hdisj_T : Disjoint s (insert a T) :=
        Finset.disjoint_insert_right.mpr ⟨ha, hdisj_s⟩
      have hH_meas : Measurable
          (fun x : ℕ → α ↦ (∏ i ∈ s, g i (x i)) * (∏ j ∈ T, (V j).indicator 1 (x j))) :=
        (Finset.measurable_prod s fun i hi ↦
          (hg i (Finset.mem_insert_of_mem hi)).comp (measurable_pi_apply i)).mul
          (Finset.measurable_prod T fun j hj ↦
            (measurable_const.indicator (hV j hj)).comp (measurable_pi_apply j))
      have hrew : ∀ x : ℕ → α,
          (∏ i ∈ insert a s, g i (x i)) * (∏ j ∈ T, (V j).indicator (1 : α → ℝ≥0∞) (x j)) =
            g a (x a) * ((∏ i ∈ s, g i (x i)) * (∏ j ∈ T, (V j).indicator 1 (x j))) := by
        intro x; rw [Finset.prod_insert ha, mul_assoc]
      simp_rw [hrew]
      rw [hstep a _ hH_meas (fun U hU ↦ ?_) (g a) (hg a (Finset.mem_insert_self a s)),
        ih T hdisj_s _ (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) V hV,
        Finset.prod_insert ha, mul_assoc]
      have hrewU : ∀ x : ℕ → α,
          U.indicator (1 : α → ℝ≥0∞) (x a) *
              ((∏ i ∈ s, g i (x i)) * (∏ j ∈ T, (V j).indicator 1 (x j))) =
            (∏ i ∈ s, g i (x i)) *
              (∏ j ∈ insert a T, (if j = a then U else V j).indicator 1 (x j)) := by
        intro x
        rw [Finset.prod_insert haT, ite_eq_left rfl]
        have hprodT : (∏ j ∈ T, (if j = a then U else V j).indicator (1 : α → ℝ≥0∞) (x j)) =
            ∏ j ∈ T, (V j).indicator 1 (x j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [ite_eq_right (fun hja : j = a ↦ haT (hja ▸ hj))]
        rw [hprodT]; ring
      simp_rw [hrewU]
      have hV' : ∀ j ∈ insert a T, MeasurableSet (if j = a then U else V j) := fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · simp [hU]
        · rw [ite_eq_right (fun hja : j = a ↦ haT (hja ▸ hjT))]; exact hV j hjT
      rw [ih (insert a T) hdisj_T _ (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (fun j ↦ if j = a then U else V j) hV',
        Finset.prod_insert haT, ite_eq_left rfl,
        ih T hdisj_s _ (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) V hV]
      have hprod_eq : (∏ j ∈ T, μ (if j = a then U else V j)) = ∏ j ∈ T, μ (V j) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_right (fun hja : j = a ↦ haT (hja ▸ hj))]
      rw [hprod_eq]; ring
  intro s g hg
  have h1 := hgen s ∅ (Finset.disjoint_empty_right s) g hg (fun _ ↦ univ)
    (fun _ _ ↦ MeasurableSet.univ)
  simpa using h1

private lemma indepFun_fst_snd_infinitePi_prod {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure β) [IsProbabilityMeasure μ₂] :
    IndepFun (fun w : ℕ → α × β ↦ fun n ↦ (w n).1)
      (fun w : ℕ → α × β ↦ fun n ↦ (w n).2)
      (Measure.infinitePi fun _ : ℕ ↦ μ₁.prod μ₂) := by
  let Q₁ : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ₁
  let Q₂ : Measure (ℕ → β) := Measure.infinitePi fun _ : ℕ ↦ μ₂
  let zip : (ℕ → α) × (ℕ → β) → (ℕ → α × β) := fun p n ↦ (p.1 n, p.2 n)
  let unzip : (ℕ → α × β) → (ℕ → α) × (ℕ → β) := fun w ↦ (fun n ↦ (w n).1, fun n ↦ (w n).2)
  have hzip_meas : Measurable zip := Measurable.of_eval fun n ↦
    ((measurable_pi_apply (X := fun _ : ℕ ↦ α) n).comp measurable_fst).prodMk
      ((measurable_pi_apply (X := fun _ : ℕ ↦ β) n).comp measurable_snd)
  have hunzip_meas : Measurable unzip :=
    (Measurable.of_eval fun n ↦ measurable_fst.comp (measurable_pi_apply n)).prod
      (Measurable.of_eval fun n ↦ measurable_snd.comp (measurable_pi_apply n))
  have hP_eq : (Q₁.prod Q₂).map zip = Measure.infinitePi fun _ : ℕ ↦ μ₁.prod μ₂ := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    have hpi_meas : MeasurableSet (Set.pi (s : Set ℕ) t) :=
      MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
    rw [Measure.map_apply hzip_meas hpi_meas, Measure.prod_apply (hzip_meas hpi_meas)]
    have hinner : (fun x : ℕ → α ↦ (Measure.infinitePi fun _ : ℕ ↦ μ₂)
        (Prod.mk x ⁻¹' (zip ⁻¹' Set.pi (s : Set ℕ) t))) =
        fun x : ℕ → α ↦ ∏ i ∈ s, μ₂ (Prod.mk (x i) ⁻¹' t i) := funext fun x ↦ by
      rw [show Prod.mk x ⁻¹' (zip ⁻¹' Set.pi (s : Set ℕ) t) =
          Set.pi (s : Set ℕ) (fun i ↦ Prod.mk (x i) ⁻¹' t i) by ext y; simp [zip],
        Measure.infinitePi_pi _ fun _ _ ↦ measurable_prodMk_left (ht _)]
    rw [hinner, lintegral_finset_prod_infinitePi μ₁ s _ fun i _ ↦
      measurable_measure_prodMk_left (ht i)]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.prod_apply (ht i)).symm
  have hmap_unzip : (Measure.infinitePi fun _ : ℕ ↦ μ₁.prod μ₂).map unzip = Q₁.prod Q₂ := by
    rw [← hP_eq, Measure.map_map hunzip_meas hzip_meas,
      show unzip ∘ zip = id by ext p <;> rfl, Measure.map_id]
  have hmap_1 : (Measure.infinitePi fun _ : ℕ ↦ μ₁.prod μ₂).map (fun w n ↦ (w n).1) = Q₁ := by
    rw [show (fun w : ℕ → α × β ↦ fun n ↦ (w n).1) = Prod.fst ∘ unzip from rfl,
      ← Measure.map_map measurable_fst hunzip_meas, hmap_unzip,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_2 : (Measure.infinitePi fun _ : ℕ ↦ μ₁.prod μ₂).map (fun w n ↦ (w n).2) = Q₂ := by
    rw [show (fun w : ℕ → α × β ↦ fun n ↦ (w n).2) = Prod.snd ∘ unzip from rfl,
      ← Measure.map_map measurable_snd hunzip_meas, hmap_unzip,
      Measure.map_snd_prod, measure_univ, one_smul]
  rw [← hmap_1, ← hmap_2] at hmap_unzip
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (Measurable.of_eval fun n ↦ measurable_fst.comp (measurable_pi_apply n)).aemeasurable
    (Measurable.of_eval fun n ↦ measurable_snd.comp (measurable_pi_apply n)).aemeasurable).mpr
    hmap_unzip

/-- Canonical `ReserveModel` on `CanonicalReserveOmega` with parameters `p` and jump-size
measure `ν`. -/
def canonicalReserveModel (p : AnnuityParams) (ν : Measure ℝ) :
    ReserveModel CanonicalReserveOmega where
  P := stdWienerInfinitePi.prod (Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure 1).prod ν)
  ℱ :=
    let hmW : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱW : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
      Filtration.natural gluedWienerProcess hmW
    let ℱJ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ≥0 × ℝ)) :=
      canonicalJumpFiltration p
    { seq := fun t ↦ (ℱW t).comap Prod.fst ⊔ (ℱJ t).comap Prod.snd
      mono' := fun _ _ hst ↦ sup_le_sup
        (fun _ ⟨u, hu, hu'⟩ ↦ ⟨u, ℱW.mono hst u hu, hu'⟩)
        (fun _ ⟨u, hu, hu'⟩ ↦ ⟨u, ℱJ.mono hst u hu, hu'⟩)
      le' := fun t ↦ sup_le
        (fun _ ⟨u, hu, hu'⟩ ↦ hu' ▸ measurable_fst (ℱW.le t u hu))
        (fun _ ⟨u, hu, hu'⟩ ↦ hu' ▸ measurable_snd (ℱJ.le t u hu)) }
  W t ω := gluedWienerProcess t ω.1
  jumpMeasure ω := canonicalJumpMeasure p ω.2

/-- The canonical reserve model `canonicalReserveModel p ν` satisfies `IsValidReserveModel p ν`
whenever `hp : IsValidAnnuityParams p` and `hν : IsValidJumpMeasure ν`. -/
theorem canonicalReserveModel_isValid {p : AnnuityParams} {ν : Measure ℝ}
    (hp : IsValidAnnuityParams p) (hν : IsValidJumpMeasure ν) :
    IsValidReserveModel p ν (canonicalReserveModel p ν) := by
  classical
  have := hν.isProbabilityMeasure
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let m := canonicalReserveModel p ν
  let P₁ : Measure (ℕ → C(unitInterval, ℝ)) := stdWienerInfinitePi
  let P₂ : Measure (ℕ → ℝ≥0 × ℝ) := Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure 1).prod ν
  have hmP_eq : m.P = P₁.prod P₂ := rfl
  have hP_prob : IsProbabilityMeasure m.P := by rw [hmP_eq]; infer_instance
  let hmW : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱW : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
    Filtration.natural gluedWienerProcess hmW
  let ℱJ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ≥0 × ℝ)) :=
    canonicalJumpFiltration p
  have hW_adapted : Adapted m.ℱ m.W := fun t ↦ by
    dsimp only [m, canonicalReserveModel, ℱW]
    exact ((Filtration.stronglyAdapted_natural hmW t).measurable.comp
      (comap_measurable Prod.fst)).mono le_sup_left le_rfl
  have hW_zero : ∀ ω, m.W 0 ω = 0 := fun ω ↦ gluedWienerProcess_zero ω.1
  have hW_cont : ∀ ω, Continuous (fun t ↦ m.W t ω) := fun ω ↦ continuous_gluedWienerProcess ω.1
  have hfst_mp : MeasurePreserving (Prod.fst : CanonicalReserveOmega → _) (P₁.prod P₂) P₁ :=
    measurePreserving_fst
  have hsnd_mp : MeasurePreserving (Prod.snd : CanonicalReserveOmega → _) (P₁.prod P₂) P₂ :=
    measurePreserving_snd
  have hW_sub_eq : ∀ s t : ℝ≥0,
      m.W t - m.W s = (gluedWienerProcess t - gluedWienerProcess s) ∘ Prod.fst :=
    fun _ _ ↦ rfl
  have hW_law : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      HasLaw (m.W t - m.W s) (gaussianReal 0 (t - s)) m.P := fun s t hst ↦ by
    have h1 : HasLaw (gluedWienerProcess t - gluedWienerProcess s) (gaussianReal 0 (t - s)) P₁ :=
      hasLaw_sub_gluedWienerProcess hst
    rw [hmP_eq, hW_sub_eq s t]
    exact h1.comp hfst_mp.hasLaw
  have hind_fst_snd :
      Indep (.comap (Prod.fst : CanonicalReserveOmega → _) inferInstance)
        (.comap (Prod.snd : CanonicalReserveOmega → _) inferInstance) m.P := by
    rw [hmP_eq, Indep_iff]
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    rw [show Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B by ext ⟨x, y⟩; simp,
      show Prod.fst ⁻¹' A = A ×ˢ univ by ext ⟨x, y⟩; simp,
      show Prod.snd ⁻¹' B = univ ×ˢ B by ext ⟨x, y⟩; simp,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
      one_mul, mul_one]
  have hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (m.W t - m.W s) inferInstance) (m.ℱ s) m.P := by
    intro s t hst
    have hpre : IsFilteredPreBrownianReal ℱW gluedWienerProcess P₁ :=
      isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmW
    have hind_W : Indep ((ℱW s).comap Prod.fst) (.comap (m.W t - m.W s) inferInstance) m.P := by
      have h1 : Indep (.comap id (ℱW s))
          (.comap (gluedWienerProcess t - gluedWienerProcess s) inferInstance) P₁ := by
        simpa [MeasurableSpace.comap_id] using (hpre.indep_sub hst).symm
      rw [hmP_eq, hW_sub_eq s t]
      exact indep_comap_of_measurePreserving (ℱW s) inferInstance hfst_mp
        id (gluedWienerProcess t - gluedWienerProcess s)
        (ℱW.le s) ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)) h1
    have hm_sub : Measurable (m.W t - m.W s) := by
      rw [hW_sub_eq s t]
      exact ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)).comp
        measurable_fst
    have hle_fst : .comap (m.W t - m.W s) inferInstance ⊔ (ℱW s).comap Prod.fst ≤
        .comap (Prod.fst : CanonicalReserveOmega → _) inferInstance := by
      refine sup_le ?_ (fun _ ⟨u, hu, hu'⟩ ↦ ⟨u, ℱW.le s u hu, hu'⟩)
      rintro v ⟨u, hu, rfl⟩
      exact ⟨(gluedWienerProcess t - gluedWienerProcess s) ⁻¹' u,
        ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)) hu, rfl⟩
    have hind_J : Indep ((ℱJ s).comap Prod.snd)
        (.comap (m.W t - m.W s) inferInstance ⊔ (ℱW s).comap Prod.fst) m.P :=
      indep_of_indep_of_le_left
        (indep_of_indep_of_le_right hind_fst_snd.symm hle_fst)
        (fun _ ⟨u, hu, hu'⟩ ↦ ⟨u, (canonicalJumpFiltration p).le s u hu, hu'⟩)
    have hsup : Indep ((ℱW s).comap Prod.fst ⊔ (ℱJ s).comap Prod.snd)
        (.comap (m.W t - m.W s) inferInstance) m.P :=
      indep_sup_of_indep
        (fun _ ⟨u, hu, hu'⟩ ↦ hu' ▸ measurable_fst (ℱW.le s u hu))
        (fun _ ⟨u, hu, hu'⟩ ↦ hu' ▸ measurable_snd ((canonicalJumpFiltration p).le s u hu))
        (Measurable.comap_le hm_sub) hind_W (by rw [sup_comm]; exact hind_J)
    exact hsup.symm
  have hW_fbm : IsFilteredPreBrownianReal m.ℱ m.W m.P :=
    hW_adapted.isFilteredPreBrownianReal (.of_forall hW_zero) hW_law hW_indep
  let N₀ : (ℕ → ℝ≥0 × ℝ) → Measure (ℝ≥0 × ℝ) :=
    markedRenewalArrivalMeasure (fun n w ↦ (w n).1) (fun n w ↦ (w n).2)
  have hN₀ : IsPoissonRandomMeasure P₂ N₀ (nnvolume.prod ν) := by
    refine isPoissonRandomMeasure_markedRenewalArrival
      (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
      ((TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ (nnrealExpMeasure 1).prod ν)).comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst))
      (fun n ↦ ?_)
      (fun n ↦ measurable_snd.comp (measurable_pi_apply n))
      ((TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ (nnrealExpMeasure 1).prod ν)).comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd))
      (fun n ↦ ((measurePreserving_snd :
          MeasurePreserving Prod.snd ((nnrealExpMeasure 1).prod ν) ν).comp
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (nnrealExpMeasure 1).prod ν) n)).hasLaw)
      (indepFun_fst_snd_infinitePi_prod (nnrealExpMeasure 1) ν)
    have hmp1 : MeasurePreserving (fun w : ℕ → ℝ≥0 × ℝ ↦ (w n).1) P₂ (nnrealExpMeasure 1) :=
      (measurePreserving_fst : MeasurePreserving Prod.fst ((nnrealExpMeasure 1).prod ν)
        (nnrealExpMeasure 1)).comp
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (nnrealExpMeasure 1).prod ν) n)
    have hmap_exp : (nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
      rw [nnrealExpMeasure_def,
        Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
      exact (Measure.map_congr
        ((ae_pos_expMeasure 1).mono fun x hx ↦ Real.coe_toNNReal x hx.le)).trans Measure.map_id
    rw [← hmap_exp]
    exact (hasLaw_map (P := nnrealExpMeasure 1)
      NNReal.continuous_coe.measurable.aemeasurable).comp hmp1.hasLaw
  let r : ℝ≥0 := p.lam.toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr hp.lam_pos
  have hcoe_r : (r : ℝ≥0∞) = ENNReal.ofReal p.lam := by
    conv_rhs => rw [← Real.coe_toNNReal p.lam hp.lam_pos.le]
    exact ENNReal.ofReal_coe_nnreal.symm
  have hmap_N₀ : ∀ w : ℕ → ℝ≥0 × ℝ,
      canonicalJumpMeasure p w = (N₀ w).map (Prod.map (· / r) id) := by
    intro w
    simp only [canonicalJumpMeasure, N₀, markedRenewalArrivalMeasure_def]
    have hmap_meas : Measurable (Prod.map (· / r) (id : ℝ → ℝ)) :=
      (measurable_fst.div_const r).prodMk measurable_snd
    rw [Measure.map_sum hmap_meas.aemeasurable]
    congr 1; ext k; rw [Measure.map_dirac' hmap_meas]
    congr 2; ext1
    · simp [arrival_def, Finset.sum_div, r]
    · rfl
  have hmap_intensity :
      (nnvolume.prod ν).map (Prod.map (· / r) (id : ℝ → ℝ)) =
        ((ENNReal.ofReal p.lam • nnvolume).prod ν) := by
    have hdiv_meas : Measurable (fun x : ℝ≥0 ↦ x / r) := measurable_id.div_const r
    rw [← Measure.map_prod_map _ _ hdiv_meas measurable_id, Measure.map_id, ← hcoe_r]
    congr 1
    have hpre : ∀ t : ℝ≥0, (fun x : ℝ≥0 ↦ x / r) ⁻¹' Iic t = Iic (r * t) := fun t ↦ by
      ext x; simp only [mem_preimage, mem_Iic, div_le_iff₀ hr, mul_comm]
    refine Measure.ext_of_generateFrom_of_iUnion (range (Iic : ℝ≥0 → Set ℝ≥0))
      (fun n : ℕ ↦ Iic (n : ℝ≥0))
      (by rw [← borel_eq_generateFrom_Iic, ← BorelSpace.measurable_eq])
      (by simpa only [image_univ] using isPiSystem_image_Iic (univ : Set ℝ≥0))
      (iUnion_eq_univ_iff.mpr fun s ↦ ⟨⌈(s : ℝ)⌉₊, by exact_mod_cast Nat.le_ceil (s : ℝ)⟩)
      (fun n ↦ ⟨n, rfl⟩)
      (fun n ↦ by
        rw [Measure.map_apply hdiv_meas measurableSet_Iic, hpre n, nnvolume_Iic]
        exact ENNReal.coe_ne_top) ?_
    rintro _ ⟨t, rfl⟩
    rw [Measure.map_apply hdiv_meas measurableSet_Iic, hpre t, smul_apply, smul_eq_mul,
      nnvolume_Iic, nnvolume_Iic, ENNReal.coe_mul]
  have hJ₀_prm : IsPoissonRandomMeasure P₂ (canonicalJumpMeasure p)
      ((ENNReal.ofReal p.lam • nnvolume).prod ν) := by
    have hmap_meas : Measurable (Prod.map (· / r) (id : ℝ → ℝ)) :=
      (measurable_fst.div_const r).prodMk measurable_snd
    have h1 := hN₀.map hmap_meas
    rw [hmap_intensity] at h1
    simpa only [← hmap_N₀] using h1
  have hjm_eq : m.jumpMeasure = canonicalJumpMeasure p ∘ Prod.snd := rfl
  have hJ_meas : Measurable m.jumpMeasure :=
    (measurable_canonicalJumpMeasure p).comp hsnd_mp.measurable
  have hJ_prm : IsPoissonRandomMeasure m.P m.jumpMeasure
      ((ENNReal.ofReal p.lam • nnvolume).prod ν) := by
    have hmap_eq : Measure.map m.jumpMeasure m.P = Measure.map (canonicalJumpMeasure p) P₂ := by
      rw [hmP_eq, hjm_eq, ← Measure.map_map (measurable_canonicalJumpMeasure p) hsnd_mp.measurable,
        hsnd_mp.map_eq]
    have hident : IdentDistrib (canonicalJumpMeasure p) m.jumpMeasure P₂ m.P :=
      ⟨(measurable_canonicalJumpMeasure p).aemeasurable, hJ_meas.aemeasurable, hmap_eq.symm⟩
    exact hJ₀_prm.of_identDistrib hJ_meas hident
  have hJ_adapted : ∀ t : ℝ≥0,
      Measurable[m.ℱ t] (fun ω ↦ (m.jumpMeasure ω).restrict (Iic t ×ˢ (univ : Set ℝ))) := fun t ↦ by
    dsimp only [m, canonicalReserveModel]
    exact ((comap_measurable (jumpRestrictMap p t)).comp (comap_measurable Prod.snd)).mono
      le_sup_right le_rfl
  have hind_JW : IndepFun m.jumpMeasure (fun ω t ↦ m.W t ω) m.P := by
    dsimp only [m, canonicalReserveModel]
    exact ((IndepFun_iff_Indep _ _ _).mpr hind_fst_snd.symm).comp
      (measurable_canonicalJumpMeasure p) (Measurable.of_eval measurable_gluedWienerProcess)
  have hind_post : ∀ s : ℝ≥0,
      Indep (.comap (fun ω ↦ (m.jumpMeasure ω).restrict (Ioi s ×ˢ (univ : Set ℝ)))
        (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ)))) (m.ℱ s) m.P := by
    intro s
    have hdisj : Disjoint (Ioi s ×ˢ (univ : Set ℝ)) (Iic s ×ˢ (univ : Set ℝ)) :=
      Set.disjoint_iff.mpr fun q ⟨hq1, hq2⟩ ↦ hq1.1.not_ge hq2.1
    have hind_post_J : Indep ((ℱJ s).comap Prod.snd)
        (.comap (fun ω ↦ (m.jumpMeasure ω).restrict (Ioi s ×ˢ (univ : Set ℝ)))
          (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ)))) m.P := by
      have h1 : Indep (ℱJ s)
          (.comap (fun w ↦ (canonicalJumpMeasure p w).restrict (Ioi s ×ˢ (univ : Set ℝ)))
            (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ)))) P₂ :=
        ((IndepFun_iff_Indep
          (fun w ↦ (canonicalJumpMeasure p w).restrict (Ioi s ×ˢ (univ : Set ℝ)))
          (jumpRestrictMap p s) P₂).mp
          (hJ₀_prm.indepFun_restrict (measurableSet_Ioi.prod MeasurableSet.univ)
            (measurableSet_Iic.prod MeasurableSet.univ) hdisj)).symm
      rw [hmP_eq]
      exact indep_comap_of_measurePreserving
        (MeasurableSpace.comap (jumpRestrictMap p s)
          (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ))))
        (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ))) hsnd_mp
        id (fun w ↦ (canonicalJumpMeasure p w).restrict (Ioi s ×ˢ (univ : Set ℝ)))
        ((canonicalJumpFiltration p).le s)
        ((measurable_measure_restrict (measurableSet_Ioi.prod MeasurableSet.univ)).comp
          (measurable_canonicalJumpMeasure p))
        (by rw [MeasurableSpace.comap_id]; exact h1)
    have hm_post : Measurable (fun ω ↦ (m.jumpMeasure ω).restrict (Ioi s ×ˢ (univ : Set ℝ))) :=
      (measurable_measure_restrict (measurableSet_Ioi.prod MeasurableSet.univ)).comp hJ_meas
    have hle_snd : .comap (fun ω ↦ (m.jumpMeasure ω).restrict (Ioi s ×ˢ (univ : Set ℝ)))
          (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ))) ⊔ (ℱJ s).comap Prod.snd ≤
        .comap (Prod.snd : CanonicalReserveOmega → _) inferInstance := by
      refine sup_le ?_ (fun _ ⟨u, hu, hu'⟩ ↦ ⟨u, (canonicalJumpFiltration p).le s u hu, hu'⟩)
      rintro v ⟨u, hu, rfl⟩
      exact ⟨(fun w ↦ (canonicalJumpMeasure p w).restrict (Ioi s ×ˢ (univ : Set ℝ))) ⁻¹' u,
        ((measurable_measure_restrict (measurableSet_Ioi.prod MeasurableSet.univ)).comp
          (measurable_canonicalJumpMeasure p)) hu, rfl⟩
    have hind_W : Indep ((ℱW s).comap Prod.fst)
        (.comap (fun ω ↦ (m.jumpMeasure ω).restrict (Ioi s ×ˢ (univ : Set ℝ)))
          (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ))) ⊔ (ℱJ s).comap Prod.snd)
        m.P :=
      indep_of_indep_of_le_left
        (indep_of_indep_of_le_right hind_fst_snd hle_snd)
        (fun _ ⟨u, hu, hu'⟩ ↦ ⟨u, ℱW.le s u hu, hu'⟩)
    have hsup : Indep ((ℱJ s).comap Prod.snd ⊔ (ℱW s).comap Prod.fst)
        (.comap (fun ω ↦ (m.jumpMeasure ω).restrict (Ioi s ×ˢ (univ : Set ℝ)))
          (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ)))) m.P :=
      indep_sup_of_indep
        (fun _ ⟨u, hu, hu'⟩ ↦ hu' ▸ measurable_snd ((canonicalJumpFiltration p).le s u hu))
        (fun _ ⟨u, hu, hu'⟩ ↦ hu' ▸ measurable_fst (ℱW.le s u hu))
        (Measurable.comap_le hm_post) hind_post_J (by rw [sup_comm]; exact hind_W)
    rw [sup_comm] at hsup
    exact hsup.symm
  exact ⟨hP_prob, hW_fbm, hW_cont, hW_zero, hJ_prm, hJ_adapted, hind_JW, hind_post⟩

/-- Existence of a valid stochastic reserve model for any admissible parameters `p` and
jump-size distribution `ν`. -/
theorem exists_validReserveModel {p : AnnuityParams} {ν : Measure ℝ}
    (hp : IsValidAnnuityParams p) (hν : IsValidJumpMeasure ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (m : ReserveModel Ω), IsValidReserveModel p ν m :=
  ⟨CanonicalReserveOmega, inferInstance, canonicalReserveModel p ν,
    canonicalReserveModel_isValid hp hν⟩

end Papers.arxiv_2601_01447

end

end
