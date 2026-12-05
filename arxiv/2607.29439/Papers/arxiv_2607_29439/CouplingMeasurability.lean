module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Daniel Stiebel, "When does
   admission control reduce congestion? A stochastic ordering approach", arXiv:2607.29439,
   https://arxiv.org/abs/2607.29439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29439.CouplingDominance
public import Papers.arxiv_2607_29439.Uniqueness

/-!
# Borel Measurability and Causal Prefix Simulators for the Coupling Construction

Borel measurability of the inductively coupled primitives (`cplY`, `cplS`, `cplJ`, `cplI`,
`cplJump`, `cplWorkload`, `cplStoppedWorkload`) and finite-horizon causal simulator functions
(`cplSimHist`, `simTuple4`, `obs_sim_helper`, `Q_base_meas_and_le`, `measurable_baseSimPrimitives`)
for Section 6.2 of `arXiv:2607.29439` (`SyS.tex`, lines 1445–1491, 1546–1826) under standard Lean
axioms.

## Main declarations

- `comap_Q_type_le`, `comap_Q_base_le`, `Q_base_meas_and_le`, `measurable_baseSimPrimitives`.
- `cplSimStep`, `cplSimHist`, `cplSimHist_prefix`, `cplSimHist_eq_of_eq`.
- `boundedKth`, `measurable_boundedKth`, `boundedKth_eq`.
- `measurable_cplY`, `measurable_cplS`, `measurable_cplJ`, `measurable_cplI`, `measurable_cplJump`,
  `measurable_cplWorkload`, `measurable_cplStoppedWorkload`.
- `SimDom4`, `simTY4`, `simHZ4`, `simHist4`, `simYN4`, `simJN4`, `simIN4`, `simTuple4`, `simObs4`,
  `obs_sim_helper`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439v1`):
- Section 6.1–6.2 coupling primitives and causal measurability (`SyS.tex`, lines 1445–1575):
  `measurable_cplY`, `measurable_cplS`, `measurable_cplJ`, `measurable_cplI`, `measurable_cplJump`,
  `measurable_cplWorkload`, `measurable_cplStoppedWorkload`, `obs_sim_helper`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Part 1: Sigma-Algebra Containment and Probability Helpers -/

private lemma comap_prod3_le {Ω α β γ : Type*} (m₀ : MeasurableSpace Ω)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : Ω → α} {g : Ω → β} {h : Ω → γ}
    (hf : Measurable[m₀] f) (hg : Measurable[m₀] g) (hh : Measurable[m₀] h) :
    MeasurableSpace.comap (fun ω ↦ (f ω, g ω, h ω)) inferInstance ≤ m₀ :=
  @Measurable.comap_le Ω (α × β × γ) m₀ inferInstance _
    (@Measurable.prodMk Ω m₀ α (β × γ) _ _ f (fun ω ↦ (g ω, h ω)) hf
      (@Measurable.prodMk Ω m₀ β γ _ _ g h hg hh))

private lemma measurable_pi_le {Ω ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (m₀ : MeasurableSpace Ω) {f : Ω → (i : ι) → α i}
    (hf : ∀ i, Measurable[m₀] (fun ω ↦ f ω i)) : Measurable[m₀] f :=
  (@measurable_pi_iff Ω ι α m₀ _ f).mpr hf

private lemma measurable_of_comap_le' {Ω α : Type*} (m₀ : MeasurableSpace Ω)
    [mα : MeasurableSpace α] {f : Ω → α} (h : MeasurableSpace.comap f mα ≤ m₀) :
    Measurable[m₀] f :=
  @Measurable.of_comap_le Ω α m₀ mα f h

theorem comap_Q_type_le {Ω YType : Type*} [MeasurableSpace YType]
    (T : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → YType) (S : ℕ → Ω → ℝ) (n : ℕ) :
    MeasurableSpace.comap
      (fun ω ↦ (fun k ↦ T k ω, fun j : Fin n ↦ S j.1 ω, fun j : Fin n ↦ Y j.1 ω))
      inferInstance ≤ baselineTypePastSigma T Y S n := by
  rw [baselineTypePastSigma_def]
  refine comap_prod3_le _
    (measurable_pi_le _ fun k ↦ (measurable_apply_arrivalSigma T k).mono
      (le_sup_left.trans le_sup_left) le_rfl)
    (measurable_pi_le _ fun j : Fin n ↦ measurable_of_comap_le' _
      ((le_iSup (fun r : Fin n ↦ MeasurableSpace.comap (S r.1) inferInstance) j).trans
        (le_sup_right.trans le_sup_left)))
    (measurable_pi_le _ fun j : Fin n ↦ measurable_of_comap_le' _
      ((le_iSup (fun r : Fin n ↦ MeasurableSpace.comap (Y r.1) inferInstance) j).trans
        le_sup_right))

theorem comap_Q_base_le {Ω YType : Type*} [MeasurableSpace YType]
    (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (T : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → YType) (S : ℕ → Ω → ℝ) (m : ℕ) :
    MeasurableSpace.comap (fun ω ↦ (fun k ↦ T k ω,
      truncateBefore (T m ω) (workloadPath x (fun k ↦ T k ω)
        (baselineJumpRec x Φ (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω))),
      fun j : Fin (m + 1) ↦ Y j.1 ω)) inferInstance ≤ baselineServicePastSigma x Φ T Y S m := by
  rw [baselineServicePastSigma_def]
  refine comap_prod3_le _
    (measurable_pi_le _ fun k ↦ (measurable_apply_arrivalSigma T k).mono
      (le_sup_left.trans le_sup_left) le_rfl)
    (measurable_of_comap_le' _ (le_sup_right.trans le_sup_left))
    (measurable_pi_le _ fun j : Fin (m + 1) ↦ measurable_of_comap_le' _
      ((le_iSup (fun r : Fin (m + 1) ↦ MeasurableSpace.comap (Y r.1) inferInstance) j).trans
        le_sup_right))

private lemma ite_eq_then {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    ite p a b = a := ite_eq_left hp

private lemma ite_eq_else {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬ p) :
    ite p a b = b := ite_eq_right hp

theorem nonEmpty_of_prob_H {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ} (B : BaselineModel Ω YType H Ψ Φ x) : Nonempty YType := by
  by_contra! h
  have h1 : H Set.univ = 1 := @measure_univ _ _ H B.hH
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set YType), measure_empty] at h1
  exact zero_ne_one h1

theorem isProbabilityMeasure_psi0 {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ} (B : BaselineModel Ω YType H Ψ Φ x)
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) : IsProbabilityMeasure Ψ₀ := by
  rcases nonEmpty_of_prob_H B with ⟨y₀⟩
  rw [← hΨ₀ y₀]; exact B.hΨ.isProbabilityMeasure y₀

theorem isProbabilityMeasure_couplingMeasure {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ} (B : BaselineModel Ω YType H Ψ Φ x)
    (Ψ₀ : Measure ℝ) [IsProbabilityMeasure Ψ₀] : IsProbabilityMeasure (couplingMeasure B Ψ₀) := by
  have := B.isProb; have := B.hH
  have : IsProbabilityMeasure (couplingAuxMeasure H Ψ₀) := by
    rw [couplingAuxMeasure_def]; infer_instance
  rw [couplingMeasure_def]; infer_instance

theorem card_fin_filter_eq_cplJoinCount {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ} (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (ωc : CouplingSpace Ω YType) (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun r : Fin n ↦
      cplI B g r.1 ωc && cplJ B g r.1 ωc).card = cplJoinCount B g ωc n := by
  induction n with
  | zero => simp [cplJoinCount_zero]
  | succ m ih =>
    rw [Finset.card_filter, Fin.sum_univ_castSucc, cplJoinCount_succ, ← ih, Finset.card_filter]
    simp only [Fin.val_castSucc, Fin.val_last]

theorem card_filter_le_of_prefix {n j : ℕ} (hj : j ≤ n)
    (P : Fin n → Bool) (Q : Fin j → Bool) (hQ : ∀ r : Fin j, Q r = P ⟨r.1, r.2.trans_le hj⟩) :
    (Finset.univ.filter fun r ↦ Q r = true).card ≤
      (Finset.univ.filter fun r ↦ P r = true).card := by
  let e : Fin j ↪ Fin n := ⟨fun r ↦ ⟨r.1, r.2.trans_le hj⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  rw [← Finset.card_map e]
  exact Finset.card_le_card fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨r, hr, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    change P ⟨r.1, r.2.trans_le hj⟩ = true
    rwa [← hQ r]

theorem card_filter_lt_of_prefix_and_last {n j : ℕ} (hj : j < n)
    (P : Fin n → Bool) (Q : Fin j → Bool) (hQ : ∀ r : Fin j, Q r = P ⟨r.1, r.2.trans hj⟩)
    (hlast : P ⟨j, hj⟩ = true) :
    (Finset.univ.filter fun r ↦ Q r = true).card <
      (Finset.univ.filter fun r ↦ P r = true).card := by
  let e : Fin j ↪ Fin n := ⟨fun r ↦ ⟨r.1, r.2.trans hj⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hnot : ⟨j, hj⟩ ∉ (Finset.univ.filter fun r ↦ Q r = true).map e := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨r, _, he⟩
    have : r.1 = j := Fin.mk.inj he; omega
  have hsub : insert ⟨j, hj⟩ ((Finset.univ.filter fun r ↦ Q r = true).map e) ⊆
      Finset.univ.filter fun r ↦ P r = true := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa [Finset.mem_filter] using hlast
    · rcases Finset.mem_map.mp hx with ⟨r, hr, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      change P ⟨r.1, r.2.trans hj⟩ = true
      rwa [← hQ r]
  have hcard := (Finset.card_insert_of_notMem hnot).symm.trans_le (Finset.card_le_card hsub)
  rw [Finset.card_map] at hcard; omega

/-! ### Part 2: Finite-Prefix Simulator and Borel Measurability of Coupled Primitives -/

section PrefixSimulators

variable {Ω : Type*} [MeasurableSpace Ω]
  {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
  {Φ : YType → ℝ≥0 → Bool} {x : ℝ}

/-- Single causal step of the finite-prefix coupling simulator computing
`(y_j, s_j, j_j, i_j, u_j)` from prefix history `hist : Fin j → ...`. -/
noncomputable def cplSimStep {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (τ : ℕ → ℝ≥0) (yBase : ℕ → YType) (sBase : ℕ → ℝ) (uncCnt kthIdx : ℕ → ℕ)
    (tY : ℕ → YType) (tS hZ : ℕ → ℝ) (j : ℕ)
    (hist : Fin j → YType × ℝ × Bool × Bool × ℝ) :
    YType × ℝ × Bool × Bool × ℝ :=
  let uPrev : Fin j → ℝ := fun k ↦ (hist k).2.2.2.2
  let uPad : ℕ → ℝ := fun k ↦ if hk : k < j then max (uPrev ⟨k, hk⟩) 0 else 0
  let kJoin : ℕ := ((Finset.univ : Finset (Fin j)).filter fun k ↦
    (hist k).2.2.2.1 && (hist k).2.2.1).card
  let mJoin : ℕ := uncCnt j
  let alive : Prop := IsValidArrivalSeq τ ∧ (τ j : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ uPad)
  let y_j : YType := @ite YType (alive ∧ mJoin = kJoin) (Classical.propDecidable _) (yBase j) (tY j)
  let j_j : Bool := g j (τ, truncatedWorkloadFromPrefix x j (τ, uPrev), hZ j)
  let i_j : Bool := Φ y_j (Real.toNNReal (preJumpWorkload x τ uPad j))
  let s_j : ℝ :=
    @ite ℝ (alive ∧ (i_j && j_j) = true) (Classical.propDecidable _)
      (if mJoin = kJoin then sBase j
      else @ite ℝ (kJoin < mJoin ∧ kJoin < j) (Classical.propDecidable _)
        (sBase (kthIdx kJoin)) (tS j))
      (tS j)
  (y_j, s_j, j_j, i_j, if i_j && j_j then max s_j 0 else 0)

/-- Number of joining customers strictly before `n` in prefix history `hist`. -/
noncomputable def simCntOf {YType : Type*} {n : ℕ}
    (hist : Fin n → YType × ℝ × Bool × Bool × ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun k ↦ (hist k).2.2.2.1 && (hist k).2.2.1).card

theorem simCntOf_def {YType : Type*} {n : ℕ} (hist : Fin n → YType × ℝ × Bool × Bool × ℝ) :
    simCntOf hist =
      ((Finset.univ : Finset (Fin n)).filter fun k ↦ (hist k).2.2.2.1 && (hist k).2.2.1).card := by
  rfl

/-- Zero-padded jump sequence extracted from finite prefix history `hist`. -/
noncomputable def simUPadOf {YType : Type*} {n : ℕ}
    (hist : Fin n → YType × ℝ × Bool × Bool × ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then max (hist ⟨k, hk⟩).2.2.2.2 0 else 0

theorem simUPadOf_apply {YType : Type*} {n : ℕ} (hist : Fin n → YType × ℝ × Bool × Bool × ℝ)
    (k : ℕ) : simUPadOf hist k = if hk : k < n then max (hist ⟨k, hk⟩).2.2.2.2 0 else 0 := by
  rfl

/-- Alive predicate at index `n` determined by arrival sequence `τ` and prefix history `hist`. -/
def simAliveOf {YType : Type*} {n : ℕ} (x : ℝ) (τ : ℕ → ℝ≥0)
    (hist : Fin n → YType × ℝ × Bool × Bool × ℝ) : Prop :=
  IsValidArrivalSeq τ ∧ (τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ (simUPadOf hist))

theorem simAliveOf_iff {YType : Type*} {n : ℕ} (x : ℝ) (τ : ℕ → ℝ≥0)
    (hist : Fin n → YType × ℝ × Bool × Bool × ℝ) :
    simAliveOf x τ hist ↔
      IsValidArrivalSeq τ ∧ (τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ (simUPadOf hist)) :=
  Iff.rfl

theorem cplSimStep_fst {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (τ : ℕ → ℝ≥0) (yBase : ℕ → YType) (sBase : ℕ → ℝ) (uncCnt kthIdx : ℕ → ℕ)
    (tY : ℕ → YType) (tS hZ : ℕ → ℝ) (j : ℕ)
    (hist : Fin j → YType × ℝ × Bool × Bool × ℝ) :
    (cplSimStep x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ j hist).1 =
      @ite YType (simAliveOf x τ hist ∧ uncCnt j = simCntOf hist) (Classical.propDecidable _)
        (yBase j) (tY j) := by
  rfl

theorem cplSimStep_snd_fst {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (τ : ℕ → ℝ≥0) (yBase : ℕ → YType) (sBase : ℕ → ℝ) (uncCnt kthIdx : ℕ → ℕ)
    (tY : ℕ → YType) (tS hZ : ℕ → ℝ) (j : ℕ)
    (hist : Fin j → YType × ℝ × Bool × Bool × ℝ) :
    (cplSimStep x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ j hist).2.1 =
      let st := cplSimStep x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ j hist
      @ite ℝ (simAliveOf x τ hist ∧ (st.2.2.2.1 && st.2.2.1) = true) (Classical.propDecidable _)
        (if uncCnt j = simCntOf hist then sBase j
        else @ite ℝ (simCntOf hist < uncCnt j ∧ simCntOf hist < j) (Classical.propDecidable _)
          (sBase (kthIdx (simCntOf hist))) (tS j))
        (tS j) := by
  rfl

theorem cplSimStep_snd_snd_fst {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (τ : ℕ → ℝ≥0) (yBase : ℕ → YType) (sBase : ℕ → ℝ) (uncCnt kthIdx : ℕ → ℕ)
    (tY : ℕ → YType) (tS hZ : ℕ → ℝ) (j : ℕ)
    (hist : Fin j → YType × ℝ × Bool × Bool × ℝ) :
    (cplSimStep x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ j hist).2.2.1 =
      g j (τ, truncatedWorkloadFromPrefix x j (τ, fun k ↦ (hist k).2.2.2.2), hZ j) := by
  rfl

theorem cplSimStep_snd_snd_snd_fst {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (τ : ℕ → ℝ≥0) (yBase : ℕ → YType) (sBase : ℕ → ℝ) (uncCnt kthIdx : ℕ → ℕ)
    (tY : ℕ → YType) (tS hZ : ℕ → ℝ) (j : ℕ)
    (hist : Fin j → YType × ℝ × Bool × Bool × ℝ) :
    (cplSimStep x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ j hist).2.2.2.1 =
      Φ (cplSimStep x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ j hist).1
        (Real.toNNReal (preJumpWorkload x τ (simUPadOf hist) j)) := by
  rfl

theorem cplSimStep_snd_snd_snd_snd {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (τ : ℕ → ℝ≥0) (yBase : ℕ → YType) (sBase : ℕ → ℝ) (uncCnt kthIdx : ℕ → ℕ)
    (tY : ℕ → YType) (tS hZ : ℕ → ℝ) (j : ℕ)
    (hist : Fin j → YType × ℝ × Bool × Bool × ℝ) :
    (cplSimStep x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ j hist).2.2.2.2 =
      let st := cplSimStep x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ j hist
      if st.2.2.2.1 && st.2.2.1 then max st.2.1 0 else 0 := by
  rfl

/-- Finite-prefix history built recursively by `cplSimStep` up to horizon `m`. -/
noncomputable def cplSimHist {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (τ : ℕ → ℝ≥0) (yBase : ℕ → YType) (sBase : ℕ → ℝ) (uncCnt kthIdx : ℕ → ℕ)
    (tY : ℕ → YType) (tS hZ : ℕ → ℝ) :
    (m : ℕ) → Fin m → YType × ℝ × Bool × Bool × ℝ
  | 0 => Fin.elim0
  | m + 1 =>
    let hist := cplSimHist x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ m
    Fin.snoc hist (cplSimStep x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ m hist)

theorem cplSimHist_zero {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (τ : ℕ → ℝ≥0) (yBase : ℕ → YType) (sBase : ℕ → ℝ) (uncCnt kthIdx : ℕ → ℕ)
    (tY : ℕ → YType) (tS hZ : ℕ → ℝ) :
    cplSimHist x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ 0 = Fin.elim0 := by
  rfl

theorem cplSimHist_succ {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (τ : ℕ → ℝ≥0) (yBase : ℕ → YType) (sBase : ℕ → ℝ) (uncCnt kthIdx : ℕ → ℕ)
    (tY : ℕ → YType) (tS hZ : ℕ → ℝ) (m : ℕ) :
    cplSimHist x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ (m + 1) =
      let hist := cplSimHist x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ m
      Fin.snoc hist (cplSimStep x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ m hist) := by
  rfl

theorem cplSimHist_prefix {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (τ : ℕ → ℝ≥0) (yBase : ℕ → YType) (sBase : ℕ → ℝ) (uncCnt kthIdx : ℕ → ℕ)
    (tY : ℕ → YType) (tS hZ : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) (k : Fin m) :
    cplSimHist x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ m k =
      cplSimHist x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ n ⟨k.1, k.2.trans_le hmn⟩ := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ (k.2.trans_le hmn)).elim
  | succ u ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hle : m ≤ u := Nat.lt_succ_iff.mp hlt
      refine (ih hle).trans ?_
      rw [cplSimHist, ← Fin.castSucc_mk u k.1 (k.2.trans_le hle)]
      exact (Fin.snoc_castSucc
        (α := fun _ ↦ YType × ℝ × Bool × Bool × ℝ) _ _ ⟨k.1, k.2.trans_le hle⟩).symm

theorem simAliveOf_iff_cplAlive (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) {n : ℕ}
    {hist : Fin n → YType × ℝ × Bool × Bool × ℝ} {ωc : CouplingSpace Ω YType}
    (hsim : hist = fun k : Fin n ↦
      (cplY B g k.1 ωc, cplS B g k.1 ωc, cplJ B g k.1 ωc, cplI B g k.1 ωc, cplJump B g k.1 ωc)) :
    simAliveOf x (fun k ↦ B.T k ωc.1) hist ↔ cplAlive B g n ωc := by
  simp only [simAliveOf, cplAlive_iff_full]
  exact and_congr_right fun hτ ↦ le_zeroHitTime_workloadPath_congr B.hx.le hτ
    (fun r ↦ by by_cases hr : r < n <;> simp [simUPadOf, hr])
    (fun r ↦ cplJump_nonneg B g r ωc) fun r hr ↦ by
      simp [simUPadOf, hr, hsim, max_eq_left (cplJump_nonneg B g r ωc)]

theorem simI_of_eq (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) {n : ℕ}
    {hist : Fin n → YType × ℝ × Bool × Bool × ℝ} {ωc : CouplingSpace Ω YType} {yN : YType}
    (hsim : hist = fun k : Fin n ↦
      (cplY B g k.1 ωc, cplS B g k.1 ωc, cplJ B g k.1 ωc, cplI B g k.1 ωc, cplJump B g k.1 ωc))
    (hy : yN = cplY B g n ωc) :
    Φ yN (Real.toNNReal (preJumpWorkload x (fun k ↦ B.T k ωc.1) (simUPadOf hist) n)) =
      cplI B g n ωc := by
  rw [hy, cplI_eq_ctrlJoinRec, ctrlJoinRec_eq,
    show ctrlJumpRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc)
      (fun k ↦ cplS B g k ωc) (fun k ↦ cplJ B g k ωc) = fun k ↦ cplJump B g k ωc from
      funext fun k ↦ (cplJump_eq_ctrlJumpRec B g k ωc).symm]
  congr 2; exact preJumpWorkload_congr x (fun _ _ ↦ rfl) fun r hr ↦ by
    simp [simUPadOf, hr, hsim, max_eq_left (cplJump_nonneg B g r ωc)]

theorem simJ_of_eq (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) {n : ℕ}
    {hist : Fin n → YType × ℝ × Bool × Bool × ℝ} {ωc : CouplingSpace Ω YType} {zN : ℝ}
    (hsim : hist = fun k : Fin n ↦
      (cplY B g k.1 ωc, cplS B g k.1 ωc, cplJ B g k.1 ωc, cplI B g k.1 ωc, cplJump B g k.1 ωc))
    (hz : zN = hatZ n ωc) :
    g n (fun k ↦ B.T k ωc.1, truncatedWorkloadFromPrefix x n
      (fun k ↦ B.T k ωc.1, fun k ↦ (hist k).2.2.2.2), zN) = cplJ B g n ωc := by
  rw [cplJ_eq_prefix]
  refine congrArg (g n) (Prod.ext rfl (Prod.ext ?_ hz))
  exact congrArg (fun u ↦ truncatedWorkloadFromPrefix x n (fun k ↦ B.T k ωc.1, u))
    (funext fun k ↦ by simp [hsim])

theorem cplSimHist_eq_of_eq (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (ωc : CouplingSpace Ω YType)
    {τ : ℕ → ℝ≥0} {yBase : ℕ → YType} {sBase : ℕ → ℝ} {uncCnt kthIdx : ℕ → ℕ}
    {tY : ℕ → YType} {tS hZ : ℕ → ℝ} (m : ℕ) (hτ : τ = fun k ↦ B.T k ωc.1)
    (hyB : ∀ j < m, (cplAlive B g j ωc ∧ uncontrolledJoinCount B ωc.1 j = cplJoinCount B g ωc j) →
      yBase j = B.Y j ωc.1)
    (hsB : ∀ j < m, (cplAlive B g j ωc ∧ (cplI B g j ωc && cplJ B g j ωc) = true ∧
      uncontrolledJoinCount B ωc.1 j = cplJoinCount B g ωc j) → sBase j = B.S j ωc.1)
    (hsK : ∀ j < m, (cplAlive B g j ωc ∧ (cplI B g j ωc && cplJ B g j ωc) = true ∧
      cplJoinCount B g ωc j < uncontrolledJoinCount B ωc.1 j) →
      sBase (kthIdx (cplJoinCount B g ωc j)) =
        B.S (kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j)) ωc.1)
    (hunc_eq : ∀ j < m, uncCnt j = cplJoinCount B g ωc j ↔
      uncontrolledJoinCount B ωc.1 j = cplJoinCount B g ωc j)
    (hunc_lt : ∀ j < m, cplJoinCount B g ωc j < uncCnt j ↔
      cplJoinCount B g ωc j < uncontrolledJoinCount B ωc.1 j)
    (htY : ∀ j < m, tY j = tildeY j ωc) (htS : ∀ j < m, tS j = tildeS j ωc)
    (hhZ : ∀ j < m, hZ j = hatZ j ωc) :
    cplSimHist x Φ g τ yBase sBase uncCnt kthIdx tY tS hZ m =
      fun k : Fin m ↦ (cplY B g k.1 ωc, cplS B g k.1 ωc, cplJ B g k.1 ωc,
        cplI B g k.1 ωc, cplJump B g k.1 ωc) := by
  classical
  subst hτ
  induction m with
  | zero => exact funext fun k ↦ k.elim0
  | succ j ih =>
    have hprev := ih
      (fun r hr ↦ hyB r (Nat.lt_succ_of_lt hr)) (fun r hr ↦ hsB r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hsK r (Nat.lt_succ_of_lt hr)) (fun r hr ↦ hunc_eq r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hunc_lt r (Nat.lt_succ_of_lt hr)) (fun r hr ↦ htY r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ htS r (Nat.lt_succ_of_lt hr)) (fun r hr ↦ hhZ r (Nat.lt_succ_of_lt hr))
    refine funext fun k ↦ ?_
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · simp [cplSimHist, hprev]
    · simp only [cplSimHist, Fin.snoc_last, hprev]
      let prev := fun r : Fin j ↦ (cplY B g r.1 ωc, cplS B g r.1 ωc, cplJ B g r.1 ωc,
        cplI B g r.1 ωc, cplJump B g r.1 ωc)
      let st := cplSimStep x Φ g (fun k ↦ B.T k ωc.1) yBase sBase uncCnt kthIdx tY tS hZ j prev
      have hcnt : simCntOf prev = cplJoinCount B g ωc j :=
        card_fin_filter_eq_cplJoinCount B g ωc j
      have halive := simAliveOf_iff_cplAlive B g (rfl : prev = prev)
      have hy_eq : st.1 = cplY B g j ωc := by
        dsimp only [st]; rw [cplSimStep_fst, hcnt, cplY_eq]
        by_cases hc : cplAlive B g j ωc ∧ uncontrolledJoinCount B ωc.1 j = cplJoinCount B g ωc j
        · rw [@ite_eq_then _ _ (Classical.propDecidable _) _ _
              ⟨halive.mpr hc.1, (hunc_eq j (lt_add_one j)).mpr hc.2⟩,
            ite_eq_then hc, hyB j (lt_add_one j) hc]
        · have hc' : ¬ (simAliveOf x (fun k ↦ B.T k ωc.1) prev ∧
              uncCnt j = cplJoinCount B g ωc j) :=
            fun h ↦ hc ⟨halive.mp h.1, (hunc_eq j (lt_add_one j)).mp h.2⟩
          rw [@ite_eq_else _ _ (Classical.propDecidable _) _ _ hc',
            ite_eq_else hc, htY j (lt_add_one j)]
      have hj_eq : st.2.2.1 = cplJ B g j ωc :=
        simJ_of_eq B g (rfl : prev = prev) (hhZ j (lt_add_one j))
      have hi_eq : st.2.2.2.1 = cplI B g j ωc := simI_of_eq B g (rfl : prev = prev) hy_eq
      have hs_eq : st.2.1 = cplS B g j ωc := by
        dsimp only [st]; rw [cplSimStep_snd_fst]; dsimp only
        have hij : ((cplSimStep x Φ g (fun k ↦ B.T k ωc.1) yBase sBase uncCnt kthIdx tY tS hZ j
              prev).2.2.2.1 &&
            (cplSimStep x Φ g (fun k ↦ B.T k ωc.1) yBase sBase uncCnt kthIdx tY tS hZ j
              prev).2.2.1) = (cplI B g j ωc && cplJ B g j ωc) :=
          congrArg₂ (· && ·) hi_eq hj_eq
        rw [hij, hcnt, cplS_eq]
        by_cases h1 : cplAlive B g j ωc ∧ (cplI B g j ωc && cplJ B g j ωc) = true
        · rw [@ite_eq_then _ _ (Classical.propDecidable _) _ _ ⟨halive.mpr h1.1, h1.2⟩,
            ite_eq_then h1]
          by_cases h2 : uncontrolledJoinCount B ωc.1 j = cplJoinCount B g ωc j
          · rw [ite_eq_then ((hunc_eq j (lt_add_one j)).mpr h2), ite_eq_then h2,
              hsB j (lt_add_one j) ⟨h1.1, h1.2, h2⟩]
          · have h2' : uncCnt j ≠ cplJoinCount B g ωc j :=
              fun h ↦ h2 ((hunc_eq j (lt_add_one j)).mp h)
            rw [ite_eq_else h2', ite_eq_else h2]
            by_cases h3 : cplJoinCount B g ωc j < uncontrolledJoinCount B ωc.1 j
            · have h3' : cplJoinCount B g ωc j < uncCnt j := (hunc_lt j (lt_add_one j)).mpr h3
              rw [@ite_eq_then _ _ (Classical.propDecidable _) _ _
                  ⟨h3', h3.trans_le (uncontrolledJoinCount_le B ωc.1 j)⟩,
                ite_eq_then h3, hsK j (lt_add_one j) ⟨h1.1, h1.2, h3⟩]
            · have h3' : ¬ (cplJoinCount B g ωc j < uncCnt j ∧ cplJoinCount B g ωc j < j) :=
                fun h ↦ h3 ((hunc_lt j (lt_add_one j)).mp h.1)
              rw [@ite_eq_else _ _ (Classical.propDecidable _) _ _ h3',
                ite_eq_else h3, htS j (lt_add_one j)]
        · have h1' : ¬ (simAliveOf x (fun k ↦ B.T k ωc.1) prev ∧
              (cplI B g j ωc && cplJ B g j ωc) = true) := fun h ↦ h1 ⟨halive.mp h.1, h.2⟩
          rw [@ite_eq_else _ _ (Classical.propDecidable _) _ _ h1',
            ite_eq_else h1, htS j (lt_add_one j)]
      have hu_eq : st.2.2.2.2 = cplJump B g j ωc := by
        change (if st.2.2.2.1 && st.2.2.1 then max st.2.1 0 else 0) = _
        rw [hi_eq, hj_eq, hs_eq, cplJump_eq_step]
      exact Prod.ext hy_eq (Prod.ext hs_eq (Prod.ext hj_eq (Prod.ext hi_eq hu_eq)))

/-- Horizon-`n` truncated `k`-th uncontrolled join index computed from prefix counts `bUnc`. -/
def boundedKth {α : Type*} (bUnc : ℕ → α → ℕ) (n k : ℕ) (a : α) : ℕ :=
  ∑ r ∈ Finset.range n, if bUnc (r + 1) a ≤ k then 1 else 0

theorem boundedKth_def {α : Type*} (bUnc : ℕ → α → ℕ) (n k : ℕ) (a : α) :
    boundedKth bUnc n k a = ∑ r ∈ Finset.range n, if bUnc (r + 1) a ≤ k then 1 else 0 := by
  rfl

theorem measurable_boundedKth {α : Type*} [MeasurableSpace α]
    (bUnc : ℕ → α → ℕ) (n : ℕ) (hbUnc : ∀ r ≤ n, Measurable (bUnc r)) (k : ℕ) :
    Measurable (boundedKth bUnc n k) :=
  Finset.measurable_sum _ fun r hr ↦ Measurable.ite
    (measurableSet_le (hbUnc (r + 1) (Finset.mem_range.mp hr)) measurable_const)
    measurable_const measurable_const

theorem boundedKth_eq {α : Type*} (bUnc : ℕ → α → ℕ) (n : ℕ)
    (B : BaselineModel Ω YType H Ψ Φ x) (a : α) (ω : Ω)
    (hb : ∀ r ≤ n, bUnc r a = uncontrolledJoinCount B ω r)
    {j k : ℕ} (hj : j ≤ n) (hk : k < uncontrolledJoinCount B ω j) :
    boundedKth bUnc n k a = kthUncontrolledJoinIdx B ω k := by
  have hkl : kthUncontrolledJoinIdx B ω k < j := kthUncontrolledJoinIdx_lt B ω hk
  have hln : kthUncontrolledJoinIdx B ω k < n := hkl.trans_le hj
  have hsp := (kthUncontrolledJoinIdx_eq_iff_of_lt B ω hkl).mp ⟨rfl, hk⟩
  have h1 : uncontrolledJoinCount B ω (kthUncontrolledJoinIdx B ω k + 1) = k + 1 := by
    rw [uncontrolledJoinCount_succ, hsp.1, hsp.2]; simp
  have hset : (Finset.range n).filter (fun r ↦ bUnc (r + 1) a ≤ k) =
      Finset.range (kthUncontrolledJoinIdx B ω k) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hrn, hle⟩ ↦ ?_, fun hr ↦ ⟨hr.trans hln, ?_⟩⟩
    · rw [hb (r + 1) hrn] at hle; by_contra! hge
      have hmono := h1 ▸ monotone_uncontrolledJoinCount B ω (Nat.succ_le_succ hge)
      rw [Nat.succ_eq_add_one] at hmono; omega
    · rw [hb (r + 1) (hr.trans hln)]
      have hmono := monotone_uncontrolledJoinCount B ω (Nat.succ_le_of_lt hr)
      rw [Nat.succ_eq_add_one] at hmono; omega
  rw [boundedKth, ← Finset.card_filter, hset, Finset.card_range]

omit [TopologicalSpace YType] [BorelSpace YType] in
theorem measurable_simCnt_uPad_alive {α : Type*} [MeasurableSpace α]
    (x : ℝ) {τ : α → ℕ → ℝ≥0} (hτ : Measurable τ)
    {n : ℕ} {hist : α → Fin n → YType × ℝ × Bool × Bool × ℝ} (hh : Measurable hist) :
    Measurable (fun a ↦ simCntOf (hist a)) ∧
      Measurable (fun a ↦ simUPadOf (hist a)) ∧
      MeasurableSet {a : α | simAliveOf x (τ a) (hist a)} := by
  have hcnt : Measurable (fun a ↦ simCntOf (hist a)) := by
    rw [show (fun a ↦ simCntOf (hist a)) = fun a ↦ ∑ k : Fin n,
        if (hist a k).2.2.2.1 && (hist a k).2.2.1 then 1 else 0 from
      funext fun a ↦ Finset.card_filter _ _]
    exact Finset.measurable_sum _ fun k _ ↦ Measurable.ite
      (((measurable_of_countable (fun b : Bool × Bool ↦ b.1 && b.2)).comp
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          ((measurable_pi_apply k).comp hh))))).prodMk
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
            ((measurable_pi_apply k).comp hh)))))) (MeasurableSet.singleton true))
      measurable_const measurable_const
  have huPad : Measurable (fun a ↦ simUPadOf (hist a)) := measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k < n
    · rw [show (fun a ↦ simUPadOf (hist a) k) = fun a ↦ max (hist a ⟨k, hk⟩).2.2.2.2 0 from
        funext fun _ ↦ by simp [simUPadOf, hk]]
      exact (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp hh))))).max measurable_const
    · rw [show (fun a ↦ simUPadOf (hist a) k) = fun _ ↦ 0 from
        funext fun _ ↦ by simp [simUPadOf, hk]]; exact measurable_const
  exact ⟨hcnt, huPad, (measurableSet_isValidArrivalSeq.preimage hτ).inter (measurableSet_le
    (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply n).comp hτ))
    ((measurable_zeroHitTime_workloadPath x).comp (hτ.prodMk huPad)))⟩

omit [TopologicalSpace YType] [BorelSpace YType] in
theorem measurable_cplSimHist {α : Type*} [MeasurableSpace α]
    {x : ℝ} {Φ : YType → ℝ≥0 → Bool} (hΦ : Measurable (Function.uncurry Φ))
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    {τ : α → ℕ → ℝ≥0} {yBase : ℕ → α → YType} {sBase : ℕ → α → ℝ}
    {uncCnt kthIdx : ℕ → α → ℕ} {tY : ℕ → α → YType} {tS hZ : ℕ → α → ℝ} (hτ : Measurable τ) :
    ∀ m : ℕ, (∀ j < m, Measurable (yBase j)) → (∀ j < m, Measurable (sBase j)) →
      (∀ j < m, Measurable (uncCnt j)) →
      (∀ j < m, ∀ k < j, Measurable (fun a ↦ sBase (kthIdx k a) a)) →
      (∀ j < m, Measurable (tY j)) → (∀ j < m, Measurable (tS j)) →
      (∀ j < m, Measurable (hZ j)) →
      Measurable (fun a ↦ cplSimHist x Φ g (τ a) (fun j ↦ yBase j a) (fun j ↦ sBase j a)
        (fun j ↦ uncCnt j a) (fun k ↦ kthIdx k a) (fun j ↦ tY j a) (fun j ↦ tS j a)
        (fun j ↦ hZ j a) m) := by
  classical
  intro m hyB hsB hunc hsK htY htS hhZ
  induction m with
  | zero => exact measurable_pi_iff.mpr fun k ↦ k.elim0
  | succ j ih =>
    have hhist := ih (fun r hr ↦ hyB r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hsB r (Nat.lt_succ_of_lt hr)) (fun r hr ↦ hunc r (Nat.lt_succ_of_lt hr))
      (fun r hr k hk ↦ hsK r (Nat.lt_succ_of_lt hr) k hk)
      (fun r hr ↦ htY r (Nat.lt_succ_of_lt hr)) (fun r hr ↦ htS r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hhZ r (Nat.lt_succ_of_lt hr))
    let histFn : α → Fin j → YType × ℝ × Bool × Bool × ℝ := fun a ↦
      cplSimHist x Φ g (τ a) (fun r ↦ yBase r a) (fun r ↦ sBase r a) (fun r ↦ uncCnt r a)
        (fun k ↦ kthIdx k a) (fun r ↦ tY r a) (fun r ↦ tS r a) (fun r ↦ hZ r a) j
    rcases measurable_simCnt_uPad_alive x hτ hhist with ⟨hkJoin, huPad, halive⟩
    have huPrev : Measurable (fun a (k : Fin j) ↦ (histFn a k).2.2.2.2) :=
      measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp ((measurable_pi_apply k).comp hhist))))
    let st := fun a ↦ cplSimStep x Φ g (τ a) (fun r ↦ yBase r a) (fun r ↦ sBase r a)
      (fun r ↦ uncCnt r a) (fun k ↦ kthIdx k a) (fun r ↦ tY r a) (fun r ↦ tS r a)
      (fun r ↦ hZ r a) j (histFn a)
    have hy_m : Measurable (fun a ↦ (st a).1) := Measurable.ite
      (halive.inter (measurableSet_eq_fun (hunc j (lt_add_one j)) hkJoin))
      (hyB j (lt_add_one j)) (htY j (lt_add_one j))
    have hj_m : Measurable (fun a ↦ (st a).2.2.1) := (hg j).comp (hτ.prodMk
      (((measurable_truncatedWorkloadFromPrefix x j).comp (hτ.prodMk huPrev)).prodMk
        (hhZ j (lt_add_one j))))
    have hi_m : Measurable (fun a ↦ (st a).2.2.2.1) := hΦ.comp (hy_m.prodMk
      (measurable_real_toNNReal.comp ((measurable_preJumpWorkload x j).comp (hτ.prodMk huPad))))
    have hij_m : MeasurableSet {a : α | ((st a).2.2.2.1 && (st a).2.2.1) = true} :=
      ((measurable_of_countable (fun b : Bool × Bool ↦ b.1 && b.2)).comp
        (hi_m.prodMk hj_m)) (MeasurableSet.singleton true)
    have hkIdx_s : Measurable (fun a ↦
        @ite ℝ (simCntOf (histFn a) < uncCnt j a ∧ simCntOf (histFn a) < j)
          (Classical.propDecidable _)
          (sBase (kthIdx (simCntOf (histFn a)) a) a) (tS j a)) := by
      let fIdx : ℕ → α → ℝ := fun k a ↦ if hk : k < j then sBase (kthIdx k a) a else tS j a
      have hfIdx : ∀ k, Measurable (fIdx k) := fun k ↦ by
        by_cases hk : k < j <;> simp only [fIdx, hk, ↓reduceDIte]
        · exact hsK j (lt_add_one j) k hk
        · exact htS j (lt_add_one j)
      have hcomb := (measurable_from_prod_countable_right
        (f := fun q : ℕ × α ↦ fIdx q.1 q.2) hfIdx).comp (hkJoin.prodMk measurable_id)
      rw [show (fun a ↦ @ite ℝ (simCntOf (histFn a) < uncCnt j a ∧ simCntOf (histFn a) < j)
            (Classical.propDecidable _)
            (sBase (kthIdx (simCntOf (histFn a)) a) a) (tS j a)) =
          {a | simCntOf (histFn a) < uncCnt j a ∧ simCntOf (histFn a) < j}.piecewise
            (fun a ↦ fIdx (simCntOf (histFn a)) a) (tS j) from funext fun a ↦ by
        by_cases h : simCntOf (histFn a) < uncCnt j a ∧ simCntOf (histFn a) < j <;>
          simp [Set.piecewise, h, fIdx]]
      exact Measurable.piecewise
        ((measurableSet_lt hkJoin (hunc j (lt_add_one j))).inter
          (measurableSet_lt hkJoin measurable_const)) hcomb (htS j (lt_add_one j))
    have hs_m : Measurable (fun a ↦ (st a).2.1) := Measurable.ite (halive.inter hij_m)
      (Measurable.ite (measurableSet_eq_fun (hunc j (lt_add_one j)) hkJoin)
        (hsB j (lt_add_one j)) hkIdx_s) (htS j (lt_add_one j))
    have hu_m : Measurable (fun a ↦ (st a).2.2.2.2) :=
      Measurable.ite hij_m (hs_m.max measurable_const) measurable_const
    refine measurable_pi_iff.mpr fun k ↦ ?_
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · simp only [cplSimHist, Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp hhist
    · simp only [cplSimHist, Fin.snoc_last]
      exact hy_m.prodMk (hs_m.prodMk (hj_m.prodMk (hi_m.prodMk hu_m)))

private lemma measurable_cplPrefix (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ k, Measurable (g k)) (n : ℕ) :
    Measurable (cplY B g n) ∧ Measurable (cplS B g n) ∧ Measurable (cplJ B g n) ∧
      Measurable (cplI B g n) ∧ Measurable (cplJump B g n) := by
  let m := n + 1
  let τ : CouplingSpace Ω YType → ℕ → ℝ≥0 := fun ωc k ↦ B.T k ωc.1
  let uncCnt : ℕ → CouplingSpace Ω YType → ℕ := fun k ωc ↦ uncontrolledJoinCount B ωc.1 k
  let bKth : ℕ → CouplingSpace Ω YType → ℕ := fun k ωc ↦ boundedKth uncCnt m k ωc
  have hT_pi : Measurable τ := measurable_pi_iff.mpr fun k ↦ (B.hT_meas k).comp measurable_fst
  have hunc_m : ∀ k, Measurable (uncCnt k) := fun k ↦
    (measurable_uncontrolledJoinCount B k).comp measurable_fst
  have hsK_m : ∀ j < m, ∀ k < j, Measurable (fun ωc ↦ B.S (bKth k ωc) ωc.1) := fun _ _ k _ ↦
    (measurable_from_prod_countable_right
      (f := fun p : ℕ × CouplingSpace Ω YType ↦ B.S p.1 p.2.1)
      fun l ↦ (B.hS_meas l).comp measurable_fst).comp
      ((measurable_boundedKth uncCnt m (fun r _ ↦ hunc_m r) k).prodMk measurable_id)
  have hsim := measurable_cplSimHist (x := x) B.hΦ hg hT_pi m
    (fun k _ ↦ (B.hY_meas k).comp measurable_fst) (fun k _ ↦ (B.hS_meas k).comp measurable_fst)
    (fun k _ ↦ hunc_m k) hsK_m (fun k _ ↦ measurable_tildeY k) (fun k _ ↦ measurable_tildeS k)
    (fun k _ ↦ measurable_hatZ k)
  have hEq : (fun ωc ↦ cplSimHist x Φ g (τ ωc) (fun j ↦ B.Y j ωc.1) (fun j ↦ B.S j ωc.1)
      (fun j ↦ uncCnt j ωc) (fun k ↦ bKth k ωc) (fun j ↦ tildeY j ωc) (fun j ↦ tildeS j ωc)
      (fun j ↦ hatZ j ωc) m (Fin.last n)) =
      fun ωc ↦ (cplY B g n ωc, cplS B g n ωc, cplJ B g n ωc, cplI B g n ωc, cplJump B g n ωc) := by
    ext1 ωc
    rw [cplSimHist_eq_of_eq B g ωc m rfl (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun j hj hcond ↦ by
        simp only [bKth]
        rw [boundedKth_eq uncCnt m B ωc ωc.1 (fun _ _ ↦ rfl) hj.le hcond.2.2])
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    rfl
  have hlast : Measurable (fun ωc ↦
      (cplY B g n ωc, cplS B g n ωc, cplJ B g n ωc, cplI B g n ωc, cplJump B g n ωc)) := by
    rw [← hEq]; exact (measurable_pi_apply (Fin.last n)).comp hsim
  exact ⟨measurable_fst.comp hlast, measurable_fst.comp (measurable_snd.comp hlast),
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hlast)),
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hlast))),
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hlast)))⟩

theorem measurable_cplY (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    Measurable (cplY B g n) := (measurable_cplPrefix B hg n).1

theorem measurable_cplS (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    Measurable (cplS B g n) := (measurable_cplPrefix B hg n).2.1

theorem measurable_cplJ (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    Measurable (cplJ B g n) := (measurable_cplPrefix B hg n).2.2.1

theorem measurable_cplI (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    Measurable (cplI B g n) := (measurable_cplPrefix B hg n).2.2.2.1

theorem measurable_cplJump (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    Measurable (cplJump B g n) := (measurable_cplPrefix B hg n).2.2.2.2

theorem measurable_cplWorkload (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n)) :
    Measurable (cplWorkload B g) := by
  rw [show cplWorkload B g = fun ωc ↦ workloadPath x (fun k ↦ B.T k ωc.1)
      (fun k ↦ cplJump B g k ωc) from funext (cplWorkload_def B g)]
  exact (measurable_workloadPath x).comp
    ((measurable_pi_iff.mpr fun k ↦ (B.hT_meas k).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_cplJump B hg k))

theorem measurable_cplStoppedWorkload (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n)) :
    Measurable (cplStoppedWorkload B g) := by
  rw [show cplStoppedWorkload B g = stopAtZeroMap ∘ cplWorkload B g from
    funext (cplStoppedWorkload_def B g)]
  exact measurable_stopAtZeroMap.comp (measurable_cplWorkload B hg)

/-! ### Part 3: Four-Component Observation Simulator and Baseline-Past Factorizations -/

/-- Horizon-`n` factorization domain carrying `Ω`, past auxiliary triples, `tildeY n`, and `hatZ n`
(or `tildeS n` when `useHatZ = false`). -/
abbrev SimDom4 (Ω YType : Type*) (n : ℕ) :=
  Ω × (Fin n → YType × ℝ × ℝ) × YType × ℝ

/-- Auxiliary customer-type coordinate extracted from `SimDom4`. -/
def simTY4 {Ω YType : Type*} (n j : ℕ) (q : SimDom4 Ω YType n) : YType :=
  if hj : j < n then (q.2.1 ⟨j, hj⟩).1 else q.2.2.1

theorem simTY4_apply {Ω YType : Type*} (n j : ℕ) (q : SimDom4 Ω YType n) :
    simTY4 n j q = if hj : j < n then (q.2.1 ⟨j, hj⟩).1 else q.2.2.1 := by
  rfl

/-- Auxiliary uniform-randomizer coordinate extracted from `SimDom4`. -/
def simHZ4 {Ω YType : Type*} (n : ℕ) (useHatZ : Bool) (j : ℕ)
    (q : SimDom4 Ω YType n) : ℝ :=
  if hj : j < n then (q.2.1 ⟨j, hj⟩).2.2 else if useHatZ then q.2.2.2 else 0

theorem simHZ4_apply {Ω YType : Type*} (n : ℕ) (useHatZ : Bool) (j : ℕ)
    (q : SimDom4 Ω YType n) :
    simHZ4 n useHatZ j q =
      if hj : j < n then (q.2.1 ⟨j, hj⟩).2.2 else if useHatZ then q.2.2.2 else 0 := by
  rfl

/-- Prefix history evaluated on `SimDom4` for proving **(Â3)** and **(Â4)** measurability. -/
noncomputable def simHist4 (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (n : ℕ) (useHatZ : Bool)
    (q : SimDom4 Ω YType n) : Fin n → YType × ℝ × Bool × Bool × ℝ :=
  cplSimHist x Φ g (fun k ↦ B.T k q.1) (fun j ↦ B.Y j q.1) (fun j ↦ B.S j q.1)
    (fun j ↦ uncontrolledJoinCount B q.1 j)
    (fun k ↦ boundedKth (fun r q ↦ uncontrolledJoinCount B q.1 r) n k q)
    (fun j ↦ simTY4 n j q) (fun j ↦ if hj : j < n then (q.2.1 ⟨j, hj⟩).2.1 else q.2.2.2)
    (fun j ↦ simHZ4 n useHatZ j q) n

/-- Simulated `n`-th coupled customer type on `SimDom4`. -/
noncomputable def simYN4 (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (n : ℕ) (useHatZ : Bool)
    (q : SimDom4 Ω YType n) : YType := by
  classical
  let sh := simHist4 B g n useHatZ q
  exact if simAliveOf x (fun k ↦ B.T k q.1) sh ∧
      uncontrolledJoinCount B q.1 n = simCntOf sh
    then B.Y n q.1 else simTY4 n n q

/-- Simulated `n`-th admission decision on `SimDom4`. -/
noncomputable def simJN4 (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (n : ℕ) (useHatZ : Bool)
    (q : SimDom4 Ω YType n) : Bool :=
  g n (fun k ↦ B.T k q.1, truncatedWorkloadFromPrefix x n
    (fun k ↦ B.T k q.1, fun k : Fin n ↦ (simHist4 B g n useHatZ q k).2.2.2.2),
    simHZ4 n useHatZ n q)

/-- Simulated `n`-th joining decision on `SimDom4`. -/
noncomputable def simIN4 (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (n : ℕ) (useHatZ : Bool)
    (q : SimDom4 Ω YType n) : Bool :=
  Φ (simYN4 B g n useHatZ q)
    (Real.toNNReal (preJumpWorkload x (fun k ↦ B.T k q.1)
      (simUPadOf (simHist4 B g n useHatZ q)) n))

/-- Simulated 4-tuple `(T, WTrunc, Y_{≤ n}, Z_{≤ n})` on `SimDom4`. -/
noncomputable def simTuple4 (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (n : ℕ) (useHatZ : Bool)
    (q : SimDom4 Ω YType n) :
    (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) × (Fin (n + 1) → ℝ) :=
  (fun k ↦ B.T k q.1,
    truncatedWorkloadFromPrefix x n
      (fun k ↦ B.T k q.1, fun k : Fin n ↦ (simHist4 B g n useHatZ q k).2.2.2.2),
    fun k : Fin (n + 1) ↦
      if hk : k.1 < n then (simHist4 B g n useHatZ q ⟨k.1, hk⟩).1 else simYN4 B g n useHatZ q,
    fun k : Fin (n + 1) ↦ simHZ4 n useHatZ k.1 q)

theorem simTuple4_apply (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (n : ℕ) (useHatZ : Bool)
    (q : SimDom4 Ω YType n) :
    simTuple4 B g n useHatZ q =
      (fun k ↦ B.T k q.1,
        truncatedWorkloadFromPrefix x n
          (fun k ↦ B.T k q.1, fun k : Fin n ↦ (simHist4 B g n useHatZ q k).2.2.2.2),
        fun k : Fin (n + 1) ↦
          if hk : k.1 < n then (simHist4 B g n useHatZ q ⟨k.1, hk⟩).1 else simYN4 B g n useHatZ q,
        fun k : Fin (n + 1) ↦ simHZ4 n useHatZ k.1 q) := by
  rfl

/-- Canonical projection from `CouplingSpace Ω YType` to `SimDom4 Ω YType n`. -/
def simObs4 (n : ℕ) (useHatZ : Bool) (ωc : CouplingSpace Ω YType) :
    SimDom4 Ω YType n :=
  (ωc.1, (fun k : Fin n ↦ ωc.2 k.1), tildeY n ωc, if useHatZ then hatZ n ωc else tildeS n ωc)

omit [MeasurableSpace Ω] [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType] in
theorem simObs4_def (n : ℕ) (useHatZ : Bool) :
    simObs4 (Ω := Ω) (YType := YType) n useHatZ = fun ωc ↦
      (ωc.1, (fun k : Fin n ↦ ωc.2 k.1), tildeY n ωc,
        if useHatZ then hatZ n ωc else tildeS n ωc) := by
  rfl

omit [MeasurableSpace Ω] [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType] in
theorem simObs4_apply (n : ℕ) (useHatZ : Bool) (ωc : CouplingSpace Ω YType) :
    simObs4 n useHatZ ωc =
      (ωc.1, (fun k : Fin n ↦ ωc.2 k.1), tildeY n ωc,
        if useHatZ then hatZ n ωc else tildeS n ωc) := by
  rfl

omit [MeasurableSpace Ω] [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType] in
theorem simObs4_fst (n : ℕ) (useHatZ : Bool) (ωc : CouplingSpace Ω YType) :
    (simObs4 n useHatZ ωc).1 = ωc.1 := by
  rfl

theorem obs_sim_helper (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ k, Measurable (g k))
    (n : ℕ) (useHatZ : Bool) :
    Measurable (fun q : SimDom4 Ω YType n ↦ fun k ↦ B.T k q.1) ∧
      Measurable (simHist4 B g n useHatZ) ∧
      Measurable (fun q ↦ simCntOf (simHist4 B g n useHatZ q)) ∧
      MeasurableSet {q | simAliveOf x (fun k ↦ B.T k q.1) (simHist4 B g n useHatZ q)} ∧
      (∀ j ≤ n, Measurable (simHZ4 (Ω := Ω) (YType := YType) n useHatZ j)) ∧
      Measurable (simYN4 B g n useHatZ) ∧ Measurable (simJN4 B g n useHatZ) ∧
      Measurable (simIN4 B g n useHatZ) ∧ Measurable (simTuple4 B g n useHatZ) ∧
      (∀ ωc, simHist4 B g n useHatZ (simObs4 n useHatZ ωc) = fun k : Fin n ↦
        (cplY B g k.1 ωc, cplS B g k.1 ωc, cplJ B g k.1 ωc, cplI B g k.1 ωc, cplJump B g k.1 ωc)) ∧
      (∀ ωc,
        (simAliveOf x (fun k ↦ B.T k (simObs4 n useHatZ ωc).1)
            (simHist4 B g n useHatZ (simObs4 n useHatZ ωc)) ↔ cplAlive B g n ωc) ∧
          simYN4 B g n useHatZ (simObs4 n useHatZ ωc) = cplY B g n ωc ∧
          (useHatZ = true →
            simJN4 B g n useHatZ (simObs4 n useHatZ ωc) = cplJ B g n ωc ∧
            simIN4 B g n useHatZ (simObs4 n useHatZ ωc) = cplI B g n ωc)) := by
  classical
  have hτ4 : Measurable (fun q : SimDom4 Ω YType n ↦ fun k ↦ B.T k q.1) :=
    measurable_pi_iff.mpr fun k ↦ (B.hT_meas k).comp measurable_fst
  have hy4 : ∀ j, Measurable (fun q : SimDom4 Ω YType n ↦ B.Y j q.1) :=
    fun j ↦ (B.hY_meas j).comp measurable_fst
  have hs4 : ∀ j, Measurable (fun q : SimDom4 Ω YType n ↦ B.S j q.1) :=
    fun j ↦ (B.hS_meas j).comp measurable_fst
  have hb4 : ∀ r, Measurable (fun q : SimDom4 Ω YType n ↦ uncontrolledJoinCount B q.1 r) :=
    fun r ↦ (measurable_uncontrolledJoinCount B r).comp measurable_fst
  have htY4 : ∀ j ≤ n, Measurable (simTY4 (Ω := Ω) (YType := YType) n j) := fun j hj ↦ by
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [show simTY4 (Ω := Ω) (YType := YType) n j = fun q ↦ (q.2.1 ⟨j, hlt⟩).1 from
        funext fun q ↦ by simp [simTY4, hlt]]
      exact measurable_fst.comp
        ((measurable_pi_apply (⟨j, hlt⟩ : Fin n)).comp (measurable_fst.comp measurable_snd))
    · rw [show simTY4 (Ω := Ω) (YType := YType) j j = fun q ↦ q.2.2.1 from
        funext fun q ↦ by simp [simTY4]]
      exact measurable_fst.comp (measurable_snd.comp measurable_snd)
  have htS4 : ∀ j < n, Measurable (fun q : SimDom4 Ω YType n ↦
      if hj : j < n then (q.2.1 ⟨j, hj⟩).2.1 else q.2.2.2) := fun j hj ↦ by
    simp only [hj, ↓reduceDIte]
    exact measurable_fst.comp (measurable_snd.comp
      ((measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp (measurable_fst.comp measurable_snd)))
  have hhZ4 : ∀ j ≤ n, Measurable (simHZ4 (Ω := Ω) (YType := YType) n useHatZ j) := fun j hj ↦ by
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [show simHZ4 (Ω := Ω) (YType := YType) n useHatZ j = fun q ↦ (q.2.1 ⟨j, hlt⟩).2.2 from
        funext fun q ↦ by simp [simHZ4, hlt]]
      exact measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply (⟨j, hlt⟩ : Fin n)).comp (measurable_fst.comp measurable_snd)))
    · rw [show simHZ4 (Ω := Ω) (YType := YType) j useHatZ j =
        fun q ↦ if useHatZ then q.2.2.2 else 0 from funext fun q ↦ by simp [simHZ4]]
      by_cases hu : useHatZ <;> simp only [hu, Bool.false_eq_true, ↓reduceIte]
      · exact measurable_snd.comp (measurable_snd.comp measurable_snd)
      · exact measurable_const
  have hsK_m : ∀ j < n, ∀ k < j, Measurable (fun q : SimDom4 Ω YType n ↦
      B.S (boundedKth (fun r q ↦ uncontrolledJoinCount B q.1 r) n k q) q.1) :=
    fun _ _ k _ ↦ (measurable_from_prod_countable_right
      (f := fun p : ℕ × SimDom4 Ω YType n ↦ B.S p.1 p.2.1) hs4).comp
      ((measurable_boundedKth _ n (fun r _ ↦ hb4 r) k).prodMk measurable_id)
  have hsim_m : Measurable (simHist4 B g n useHatZ) := measurable_cplSimHist B.hΦ hg hτ4 n
    (fun j _ ↦ hy4 j) (fun j _ ↦ hs4 j) (fun j _ ↦ hb4 j) hsK_m
    (fun j hj ↦ htY4 j hj.le) htS4 (fun j hj ↦ hhZ4 j hj.le)
  rcases measurable_simCnt_uPad_alive x hτ4 hsim_m with ⟨hcnt_m, huPad_m, halive_m⟩
  have hyN_m : Measurable (simYN4 B g n useHatZ) := by
    rw [show simYN4 B g n useHatZ =
        ({q | simAliveOf x (fun k ↦ B.T k q.1) (simHist4 B g n useHatZ q)} ∩
          {q | uncontrolledJoinCount B q.1 n = simCntOf (simHist4 B g n useHatZ q)}).piecewise
          (fun q ↦ B.Y n q.1) (simTY4 n n) from by
      ext q; dsimp only [simYN4, Set.piecewise]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]]
    exact Measurable.piecewise (halive_m.inter (measurableSet_eq_fun (hb4 n) hcnt_m))
      (hy4 n) (htY4 n le_rfl)
  have huPrev_m : Measurable (fun q (k : Fin n) ↦ (simHist4 B g n useHatZ q k).2.2.2.2) :=
    measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp ((measurable_pi_apply k).comp hsim_m))))
  have htrunc_m : Measurable (fun q ↦ truncatedWorkloadFromPrefix x n
      (fun k ↦ B.T k q.1, fun k : Fin n ↦ (simHist4 B g n useHatZ q k).2.2.2.2)) :=
    (measurable_truncatedWorkloadFromPrefix x n).comp (hτ4.prodMk huPrev_m)
  have hjN_m : Measurable (simJN4 B g n useHatZ) :=
    (hg n).comp (hτ4.prodMk (htrunc_m.prodMk (hhZ4 n le_rfl)))
  have hiN_m : Measurable (simIN4 B g n useHatZ) :=
    B.hΦ.comp (hyN_m.prodMk (measurable_real_toNNReal.comp
      ((measurable_preJumpWorkload x n).comp (hτ4.prodMk huPad_m))))
  have htup4_m : Measurable (simTuple4 B g n useHatZ) := hτ4.prodMk (htrunc_m.prodMk
    ((measurable_pi_iff.mpr fun k : Fin (n + 1) ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hlt | heq
      · simp only [hlt, ↓reduceDIte]
        exact measurable_fst.comp ((measurable_pi_apply (⟨k.1, hlt⟩ : Fin n)).comp hsim_m)
      · simp only [heq, lt_irrefl, ↓reduceDIte]; exact hyN_m).prodMk
      (measurable_pi_iff.mpr fun k : Fin (n + 1) ↦ hhZ4 k.1 (Nat.lt_succ_iff.mp k.2))))
  have hsim_eq : ∀ ωc, simHist4 B g n useHatZ (simObs4 n useHatZ ωc) = fun k : Fin n ↦
      (cplY B g k.1 ωc, cplS B g k.1 ωc, cplJ B g k.1 ωc, cplI B g k.1 ωc, cplJump B g k.1 ωc) :=
    fun ωc ↦ cplSimHist_eq_of_eq B g ωc n rfl (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun j hj hcond ↦ by
        change B.S (boundedKth (fun r q ↦ uncontrolledJoinCount B q.1 r) n
          (cplJoinCount B g ωc j) (simObs4 n useHatZ ωc)) ωc.1 = _
        rw [boundedKth_eq (fun r q ↦ uncontrolledJoinCount B q.1 r) n B
          (simObs4 n useHatZ ωc) ωc.1 (fun _ _ ↦ rfl) hj.le hcond.2.2])
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
      (fun j hj ↦ by simp [simObs4, simTY4, hj, tildeY_apply])
      (fun j hj ↦ by simp [simObs4, hj, tildeS_apply])
      (fun j hj ↦ by simp [simObs4, simHZ4, hj, hatZ_apply])
  refine ⟨hτ4, hsim_m, hcnt_m, halive_m, hhZ4, hyN_m, hjN_m, hiN_m, htup4_m, hsim_eq, fun ωc ↦ ?_⟩
  have hc1 : simCntOf (simHist4 B g n useHatZ (simObs4 n useHatZ ωc)) =
      cplJoinCount B g ωc n := by
    simp only [simCntOf, hsim_eq]; exact card_fin_filter_eq_cplJoinCount B g ωc n
  have ha1 := simAliveOf_iff_cplAlive B g (hsim_eq ωc)
  have hy_eq : simYN4 B g n useHatZ (simObs4 n useHatZ ωc) = cplY B g n ωc := by
    dsimp only [simYN4]
    rw [cplY_eq, hc1, simObs4_fst]
    by_cases hc : cplAlive B g n ωc ∧ uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n
    · rw [ite_eq_then ⟨ha1.mpr hc.1, hc.2⟩, ite_eq_then hc]
    · rw [ite_eq_else fun h ↦ hc ⟨ha1.mp h.1, h.2⟩, ite_eq_else hc]
      simp [simTY4, simObs4, tildeY_apply]
  refine ⟨ha1, hy_eq, fun huse ↦ ?_⟩
  have hj_eq : simJN4 B g n useHatZ (simObs4 n useHatZ ωc) = cplJ B g n ωc := by
    subst huse
    exact simJ_of_eq B g (hsim_eq ωc) (by simp [simHZ4, simObs4, hatZ_apply])
  exact ⟨hj_eq, simI_of_eq B g (hsim_eq ωc) hy_eq⟩

theorem Q_base_meas_and_le (B : BaselineModel Ω YType H Ψ Φ x) (m : ℕ) :
    let Qm : Ω → (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (m + 1) → YType) := fun ω ↦
      (fun k ↦ B.T k ω, truncateBefore (B.T m ω) (B.workload ω), fun j : Fin (m + 1) ↦ B.Y j.1 ω)
    Measurable Qm ∧
      MeasurableSpace.comap Qm inferInstance ≤ baselineServicePastSigma x Φ B.T B.Y B.S m := by
  intro Qm
  have hQ_m : Measurable Qm := (measurable_pi_iff.mpr B.hT_meas).prodMk
    ((measurable_uncurry_truncateBefore.comp ((B.hT_meas m).prodMk B.measurable_workload)).prodMk
      (measurable_pi_iff.mpr fun j : Fin (m + 1) ↦ B.hY_meas j.1))
  have hQm_eq : Qm = fun ω ↦ (fun k ↦ B.T k ω,
      truncateBefore (B.T m ω) (workloadPath x (fun k ↦ B.T k ω)
        (baselineJumpRec x Φ (fun k ↦ B.T k ω) (fun k ↦ B.Y k ω) (fun k ↦ B.S k ω))),
      fun j : Fin (m + 1) ↦ B.Y j.1 ω) := funext fun ω ↦ by
    dsimp only [Qm]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    rw [B.workload_apply]
    exact congrArg (truncateBefore (B.T m ω))
      (congrArg (workloadPath x (fun k ↦ B.T k ω)) (funext fun k ↦ B.jump_def k ω))
  exact ⟨hQ_m, hQm_eq ▸ comap_Q_base_le x Φ B.T B.Y B.S m⟩

end PrefixSimulators

theorem measurable_baseSimPrimitives {YType : Type*} [MeasurableSpace YType]
    (x : ℝ) {Φ : YType → ℝ≥0 → Bool} (hΦ : Measurable (Function.uncurry Φ))
    (m : ℕ) (y₀ : YType) :
    let DomBase := ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (m + 1) → YType)) × CouplingAux YType
    let uB : DomBase → ℕ → ℝ := fun q j ↦ recoverJumpFromTruncated q.1.1 q.1.2.1 j
    let decB : DomBase → ℕ → Bool := fun q j ↦ Φ (if hj : j < m + 1 then q.1.2.2 ⟨j, hj⟩ else y₀)
      (Real.toNNReal (preJumpWorkload x q.1.1 (uB q) j))
    let uncB : ℕ → DomBase → ℕ := fun r q ↦ ((Finset.range r).filter fun j ↦ decB q j).card
    (∀ j, Measurable (fun q ↦ uB q j)) ∧ (∀ j, Measurable (fun q ↦ decB q j)) ∧
      (∀ r, Measurable (uncB r)) := by
  intro DomBase uB decB uncB
  have huB : ∀ j, Measurable (fun q : DomBase ↦ uB q j) := fun j ↦
    (measurable_recoverJumpFromTruncated j).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hdecB : ∀ j, Measurable (fun q : DomBase ↦ decB q j) := fun j ↦ by
    have hyj : Measurable (fun q : DomBase ↦ if hj : j < m + 1 then q.1.2.2 ⟨j, hj⟩ else y₀) := by
      by_cases hj : j < m + 1
      · simp only [hj, ↓reduceDIte]
        exact (measurable_pi_apply (⟨j, hj⟩ : Fin (m + 1))).comp
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
      · simp only [hj, ↓reduceDIte, measurable_const]
    exact hΦ.comp (hyj.prodMk (measurable_real_toNNReal.comp ((measurable_preJumpWorkload x j).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr huB)))))
  have huncB : ∀ r, Measurable (uncB r) := fun r ↦ by
    simp only [uncB, Finset.card_filter]
    exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      ((hdecB j) (MeasurableSet.singleton true)) measurable_const measurable_const
  exact ⟨huB, hdecB, huncB⟩

end Papers.arxiv_2607_29439
