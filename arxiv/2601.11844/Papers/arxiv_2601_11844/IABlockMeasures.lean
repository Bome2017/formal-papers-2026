module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Papers.arxiv_2601_11844.CoopChannelDefs
public import Papers.arxiv_2601_11844.IAConstellation

import Mathlib.Data.Fintype.BigOperators
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# IA Stream-Coordinate Index Packaging & Block-Product Measure Equivalence

Index types (`CoordIdx`, `MsgFiber`, `iaMsgCard`, `coordRxCol`) and measure-preserving
equivalences splitting cooperative message alphabets and `(l * iaBlockLen K η)`-slot fading and
noise measures into `l` i.i.d. IA blocks for `IACodingBridge`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. Coordinate Index Packaging & Uniform Product Measure Splitting -/

/-- Stream-monomial coordinate index `(s, α)` transmitted across one IA block of length
`iaBlockLen K η`. -/
abbrev CoordIdx (K η : ℕ) : Type :=
  Σ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η)

/-- Exact count of stream-monomial coordinates: `K * sigBlockCount K η`. -/
theorem card_coordIdx {K η : ℕ} (hK : 5 ≤ K) :
    Fintype.card (CoordIdx K η) = K * sigBlockCount K η := by
  rw [Fintype.card_sigma]
  have hterm : ∀ s : StreamIdx K,
      Fintype.card (IntfEffIdx K s.1.1 → Fin η) = η ^ intfCoeffCount K := fun s ↦ by
    rw [Fintype.card_fun, Fintype.card_fin, card_intfEffIdx hK s.1]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_streamIdx hK,
    sigBlockCount_def]
  ring

/-- Fiber of stream-monomial coordinates belonging to cooperative message `m`. -/
abbrev MsgFiber (K η : ℕ) (hK : 5 ≤ K) (m : CoopMsgIdx K (halfLoad K)) : Type :=
  {p : CoordIdx K η // p.1.toCoopMsg hK = m}

/-- Receiver column index `i : Fin (iaBlockLen K η)` allocated to desired stream coordinate `p`. -/
def coordRxCol {K η : ℕ} (hK : 5 ≤ K) (p : CoordIdx K η) : Fin (iaBlockLen K η) :=
  rxColEquiv hK p.1.2.1.1 (Sum.inl ⟨⟨p.1, rfl⟩, p.2⟩)

lemma coordRxCol_def {K η : ℕ} (hK : 5 ≤ K) (p : CoordIdx K η) :
    coordRxCol hK p = rxColEquiv hK p.1.2.1.1 (Sum.inl ⟨⟨p.1, rfl⟩, p.2⟩) := by
  rfl

/-- Cooperative message alphabet cardinality `∏ p ∈ fiber m, M_p p` packing all stream-monomial
coordinates belonging to message `m`. -/
def iaMsgCard {K η : ℕ} (hK : 5 ≤ K) (M_p : CoordIdx K η → ℕ)
    (m : CoopMsgIdx K (halfLoad K)) : ℕ :=
  ∏ p : MsgFiber K η hK m, M_p p.1

lemma iaMsgCard_def {K η : ℕ} (hK : 5 ≤ K) (M_p : CoordIdx K η → ℕ)
    (m : CoopMsgIdx K (halfLoad K)) :
    iaMsgCard hK M_p m = ∏ p : MsgFiber K η hK m, M_p p.1 := by
  rfl

lemma one_le_iaMsgCard {K η : ℕ} (hK : 5 ≤ K) {M_p : CoordIdx K η → ℕ}
    (hM : ∀ p, 1 ≤ M_p p) (m : CoopMsgIdx K (halfLoad K)) :
    1 ≤ iaMsgCard hK M_p m := by
  rw [iaMsgCard_def]
  exact Finset.prod_pos fun p _ ↦ Nat.succ_le_iff.mp (hM p.1)

/-- Packing equivalence between `Fin (iaMsgCard hK M_p m)` and coordinatewise messages in the
fiber of `m`. -/
def iaFiberEquiv {K η : ℕ} (hK : 5 ≤ K) (M_p : CoordIdx K η → ℕ)
    (m : CoopMsgIdx K (halfLoad K)) :
    Fin (iaMsgCard hK M_p m) ≃ (∀ p : MsgFiber K η hK m, Fin (M_p p.1)) := by
  classical
  exact (Fintype.equivFinOfCardEq (by simp [iaMsgCard_def, Fintype.card_pi])).symm

private def coordSigmaEquiv {K η : ℕ} (hK : 5 ≤ K) :
    CoordIdx K η ≃ Σ m : CoopMsgIdx K (halfLoad K), MsgFiber K η hK m where
  toFun p := ⟨p.1.toCoopMsg hK, ⟨p, rfl⟩⟩
  invFun q := q.2.1
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨m, ⟨p, hp⟩⟩
    subst hp
    rfl

/-- Global packing equivalence between cooperative messages `(m ↦ Fin (iaMsgCard ... m))` and
stream-coordinate messages `(p ↦ Fin (M_p p))`. -/
def iaMsgSpaceEquiv {K η : ℕ} (hK : 5 ≤ K) (M_p : CoordIdx K η → ℕ) :
    (∀ m : CoopMsgIdx K (halfLoad K), Fin (iaMsgCard hK M_p m)) ≃
      (∀ p : CoordIdx K η, Fin (M_p p)) where
  toFun msg p := (iaFiberEquiv hK M_p (p.1.toCoopMsg hK) (msg (p.1.toCoopMsg hK))) ⟨p, rfl⟩
  invFun w m := (iaFiberEquiv hK M_p m).symm fun p ↦ w p.1
  left_inv msg := funext fun m ↦ by
    have hfn : (fun p : MsgFiber K η hK m ↦
        (iaFiberEquiv hK M_p (p.1.1.toCoopMsg hK) (msg (p.1.1.toCoopMsg hK))) ⟨p.1, rfl⟩) =
        iaFiberEquiv hK M_p m (msg m) := by
      ext ⟨p, hp⟩
      subst hp
      rfl
    dsimp only
    rw [hfn, (iaFiberEquiv hK M_p m).symm_apply_apply]
  right_inv w := funext fun p ↦
    congrArg (fun f ↦ f ⟨p, rfl⟩) ((iaFiberEquiv hK M_p _).apply_symm_apply _)

@[simp]
lemma iaMsgSpaceEquiv_apply {K η : ℕ} (hK : 5 ≤ K) (M_p : CoordIdx K η → ℕ)
    (msg : ∀ m : CoopMsgIdx K (halfLoad K), Fin (iaMsgCard hK M_p m)) (p : CoordIdx K η) :
    iaMsgSpaceEquiv hK M_p msg p =
      (iaFiberEquiv hK M_p (p.1.toCoopMsg hK) (msg (p.1.toCoopMsg hK))) ⟨p, rfl⟩ := by
  rfl

lemma measure_eq_of_singleton_eq_ia {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ₁ μ₂ : Measure α}
    (hsing : ∀ x : α, μ₁ {x} = μ₂ {x}) : μ₁ = μ₂ := by
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ hsing x

private lemma coopMsgMeasure_map_iaMsgSpaceEquiv {K η : ℕ} (hK : 5 ≤ K)
    (M_p : CoordIdx K η → ℕ) (hM : ∀ p, 1 ≤ M_p p) :
    (coopMsgMeasure (iaMsgCard hK M_p) (one_le_iaMsgCard hK hM)).map (iaMsgSpaceEquiv hK M_p) =
      Measure.pi fun p : CoordIdx K η ↦
        (@PMF.uniformFintype (Fin (M_p p)) inferInstance ⟨⟨0, hM p⟩⟩).toMeasure := by
  refine measure_eq_of_singleton_eq_ia fun w ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w)]
  have hpre :
      (iaMsgSpaceEquiv hK M_p) ⁻¹' ({w} : Set (∀ p : CoordIdx K η, Fin (M_p p))) =
        {(iaMsgSpaceEquiv hK M_p).symm w} := by
    ext msg
    simp [Equiv.eq_symm_apply]
  rw [hpre]
  have hsing1 :
      coopMsgMeasure (iaMsgCard hK M_p) (one_le_iaMsgCard hK hM)
          {(iaMsgSpaceEquiv hK M_p).symm w} =
        ∏ m : CoopMsgIdx K (halfLoad K), (iaMsgCard hK M_p m : ℝ≥0∞)⁻¹ := by
    rw [coopMsgMeasure_def]
    have hs : ({(iaMsgSpaceEquiv hK M_p).symm w} : Set _) =
        Set.univ.pi fun m ↦ ({(iaMsgSpaceEquiv hK M_p).symm w m} : Set _) := by
      ext x; simp [Set.mem_pi, funext_iff]
    rw [hs, Measure.pi_pi]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    let _ : Nonempty (Fin (iaMsgCard hK M_p m)) := ⟨⟨0, one_le_iaMsgCard hK hM m⟩⟩
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_fin]
  have hsing2 :
      (Measure.pi fun p : CoordIdx K η ↦
          (@PMF.uniformFintype (Fin (M_p p)) inferInstance ⟨⟨0, hM p⟩⟩).toMeasure) {w} =
        ∏ p : CoordIdx K η, (M_p p : ℝ≥0∞)⁻¹ := by
    have hs : ({w} : Set _) = Set.univ.pi fun p ↦ ({w p} : Set _) := by
      ext x; simp [Set.mem_pi, funext_iff]
    rw [hs, Measure.pi_pi]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    let _ : Nonempty (Fin (M_p p)) := ⟨⟨0, hM p⟩⟩
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_fin]
  rw [hsing1, hsing2]
  have hprod_m :
      (∏ m : CoopMsgIdx K (halfLoad K), (iaMsgCard hK M_p m : ℝ≥0∞)⁻¹) =
        ∏ m : CoopMsgIdx K (halfLoad K), ∏ p : MsgFiber K η hK m, (M_p p.1 : ℝ≥0∞)⁻¹ := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [iaMsgCard_def, Nat.cast_prod,
      ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)]
  rw [hprod_m]
  symm
  rw [← (coordSigmaEquiv hK).symm.prod_comp (fun p ↦ (M_p p : ℝ≥0∞)⁻¹), Fintype.prod_sigma]
  rfl

/-- Projecting `coopMsgMeasure` onto a single coordinate `p₀ : CoordIdx K η` preserves the uniform
probability distribution on `Fin (M_p p₀)`. -/
lemma measurePreserving_coordEval {K η : ℕ} (hK : 5 ≤ K) (M_p : CoordIdx K η → ℕ)
    (hM : ∀ p, 1 ≤ M_p p) (p₀ : CoordIdx K η) :
    MeasurePreserving (fun msg : ∀ m : CoopMsgIdx K (halfLoad K), Fin (iaMsgCard hK M_p m) ↦
        iaMsgSpaceEquiv hK M_p msg p₀)
      (coopMsgMeasure (iaMsgCard hK M_p) (one_le_iaMsgCard hK hM))
      ((@PMF.uniformFintype (Fin (M_p p₀)) inferInstance ⟨⟨0, hM p₀⟩⟩).toMeasure) := by
  let _ : ∀ p : CoordIdx K η, IsProbabilityMeasure
      ((@PMF.uniformFintype (Fin (M_p p)) inferInstance ⟨⟨0, hM p⟩⟩).toMeasure) := fun p ↦
    PMF.toMeasure.isProbabilityMeasure _
  have h1 : MeasurePreserving (iaMsgSpaceEquiv hK M_p)
      (coopMsgMeasure (iaMsgCard hK M_p) (one_le_iaMsgCard hK hM))
      (Measure.pi fun p : CoordIdx K η ↦
        (@PMF.uniformFintype (Fin (M_p p)) inferInstance ⟨⟨0, hM p⟩⟩).toMeasure) :=
    ⟨Measurable.of_discrete, coopMsgMeasure_map_iaMsgSpaceEquiv hK M_p hM⟩
  have h2 := measurePreserving_eval
    (fun p : CoordIdx K η ↦
      (@PMF.uniformFintype (Fin (M_p p)) inferInstance ⟨⟨0, hM p⟩⟩).toMeasure) p₀
  exact h2.comp h1

/-! ### 2. Block-Splitting Measure Preservation for Fading and Noise -/

/-- Extract block `b : Fin l` of length `B` from a `(l * B)`-slot sequence. -/
def blockSlice {α : Type*} {l B : ℕ} (f : Fin (l * B) → α) (b : Fin l) : Fin B → α :=
  fun t₀ ↦ f (finProdFinEquiv (b, t₀))

@[simp]
lemma blockSlice_apply {α : Type*} {l B : ℕ} (f : Fin (l * B) → α) (b : Fin l) (t₀ : Fin B) :
    blockSlice f b t₀ = f (finProdFinEquiv (b, t₀)) := by
  rfl

lemma measurable_blockSlice {α : Type*} [MeasurableSpace α] {l B : ℕ} (b : Fin l) :
    Measurable (fun f : Fin (l * B) → α ↦ blockSlice f b) :=
  Measurable.of_eval fun t₀ ↦ measurable_pi_apply (finProdFinEquiv (b, t₀))

private lemma measurePreserving_pi_blockSlice {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] (l B : ℕ) :
    MeasurePreserving (fun f : Fin (l * B) → α ↦ fun b : Fin l ↦ blockSlice f b)
      (Measure.pi fun _ : Fin (l * B) ↦ ρ)
      (Measure.pi fun _ : Fin l ↦ Measure.pi fun _ : Fin B ↦ ρ) := by
  let e : (Σ _ : Fin l, Fin B) ≃ Fin (l * B) :=
    (Equiv.sigmaEquivProd (Fin l) (Fin B)).trans finProdFinEquiv
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (l * B) ↦ ρ) e).symm
  have h2 := TauCeti.measurePreserving_piCurry (fun (_ : Fin l) (_ : Fin B) ↦ ρ)
  refine ⟨Measurable.of_eval fun b ↦ measurable_blockSlice b, ?_⟩
  have hfn :
      (fun f : Fin (l * B) → α ↦ fun b : Fin l ↦ blockSlice f b) =
        ⇑(MeasurableEquiv.piCurry fun (_ : Fin l) (_ : Fin B) ↦ α) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (l * B) ↦ α) e).symm := by
    funext f b t₀
    rfl
  rw [hfn]
  exact (h2.comp h1).map_eq

private lemma measurePreserving_prod_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
  ⟨measurable_swap, Measure.prod_swap⟩

private lemma measurePreserving_prod_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ₁ : Measure α) (ρ₂ : Measure β) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    ∀ l : ℕ,
      MeasurePreserving
        (fun xy : (Fin l → α) × (Fin l → β) ↦ fun b : Fin l ↦ (xy.1 b, xy.2 b))
        ((Measure.pi fun _ : Fin l ↦ ρ₁).prod (Measure.pi fun _ : Fin l ↦ ρ₂))
        (Measure.pi fun _ : Fin l ↦ ρ₁.prod ρ₂)
  | 0 => by
    refine ⟨Measurable.of_eval fun b ↦ Fin.elim0 b, ?_⟩
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, _⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        rwa [show y = x from funext fun b ↦ Fin.elim0 b]
      rw [hs, Measure.map_apply (Measurable.of_eval fun b ↦ Fin.elim0 b) MeasurableSet.univ]
      simp
  | l + 1 => by
    let π₁ := Measure.pi fun _ : Fin l ↦ ρ₁
    let π₂ := Measure.pi fun _ : Fin l ↦ ρ₂
    have hA := measurePreserving_piFinSuccAbove (fun _ : Fin (l + 1) ↦ ρ₁) 0
    have hB := measurePreserving_piFinSuccAbove (fun _ : Fin (l + 1) ↦ ρ₂) 0
    have hAB := (measurePreserving_piFinSuccAbove (fun _ : Fin (l + 1) ↦ ρ₁.prod ρ₂) 0).symm
    have h1 := measurePreserving_prodAssoc ρ₁ π₁ (ρ₂.prod π₂)
    have h2 := (measurePreserving_prodAssoc π₁ ρ₂ π₂).symm
    have h3 := (measurePreserving_prod_swap π₁ ρ₂).prod (MeasurePreserving.id π₂)
    have h4 := measurePreserving_prodAssoc ρ₂ π₁ π₂
    have h5 := (MeasurePreserving.id ρ₁).prod (h4.comp (h3.comp h2))
    have h6 := (measurePreserving_prodAssoc ρ₁ ρ₂ (π₁.prod π₂)).symm
    have hswap := h6.comp (h5.comp h1)
    have hind := measurePreserving_prod_pi ρ₁ ρ₂ l
    have hstep := hAB.comp (((MeasurePreserving.id (ρ₁.prod ρ₂)).prod hind).comp
      (hswap.comp (hA.prod hB)))
    refine ⟨Measurable.of_eval fun b ↦
      (measurable_pi_apply b).comp measurable_fst |>.prodMk
        ((measurable_pi_apply b).comp measurable_snd), ?_⟩
    have hfn :
        (fun xy : (Fin (l + 1) → α) × (Fin (l + 1) → β) ↦ fun b : Fin (l + 1) ↦ (xy.1 b, xy.2 b)) =
          ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) ↦ α × β) 0).symm ∘
            (Prod.map id
              (fun xy : (Fin l → α) × (Fin l → β) ↦ fun b : Fin l ↦ (xy.1 b, xy.2 b))) ∘
              (⇑MeasurableEquiv.prodAssoc.symm ∘
                  Prod.map id (⇑MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id ∘
                    ⇑MeasurableEquiv.prodAssoc.symm) ∘
                    ⇑MeasurableEquiv.prodAssoc) ∘
                Prod.map ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) ↦ α) 0)
                  ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) ↦ β) 0) := by
      funext ⟨x, y⟩ b
      change (x b, y b) =
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) ↦ α × β) 0).symm
          ((x 0, y 0), fun j : Fin l ↦ (Fin.tail x j, Fin.tail y j))) b
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      refine Fin.cases ?_ (fun j ↦ ?_) b <;> rfl
    rw [hfn]
    exact hstep.map_eq

/-- Splitting `l * B` time slots of fading and noise into `l` i.i.d. length-`B` blocks is
measure-preserving. -/
lemma measurePreserving_blockFZ {K l B : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    MeasurePreserving
      (fun hz : ChannelRealization K (l * B) × (Fin (l * B) → Fin K → ℂ) ↦
        fun b : Fin l ↦ (blockSlice hz.1 b, blockSlice hz.2 b))
      ((channelFadingMeasure K (l * B) μ).prod (channelNoiseMeasure K (l * B)))
      (Measure.pi fun _ : Fin l ↦
        (channelFadingMeasure K B μ).prod (channelNoiseMeasure K B)) := by
  have : IsProbabilityMeasure (complexFadingMeasure μ) := isProbabilityMeasure_complexFadingMeasure
  have : IsProbabilityMeasure (channelFadingMeasure K B μ) :=
    isProbabilityMeasure_channelFadingMeasure K B
  have : IsProbabilityMeasure (channelFadingMeasure K (l * B) μ) :=
    isProbabilityMeasure_channelFadingMeasure K (l * B)
  have hF : MeasurePreserving
      (fun f : ChannelRealization K (l * B) ↦ fun b : Fin l ↦ blockSlice f b)
      (channelFadingMeasure K (l * B) μ)
      (Measure.pi fun _ : Fin l ↦ channelFadingMeasure K B μ) := by
    simp only [channelFadingMeasure_def]
    exact measurePreserving_pi_blockSlice
      (Measure.pi fun _ : OffDiagPair K ↦ complexFadingMeasure μ) l B
  have hZ : MeasurePreserving
      (fun z : Fin (l * B) → Fin K → ℂ ↦ fun b : Fin l ↦ blockSlice z b)
      (channelNoiseMeasure K (l * B))
      (Measure.pi fun _ : Fin l ↦ channelNoiseMeasure K B) := by
    simp only [channelNoiseMeasure_def]
    exact measurePreserving_pi_blockSlice (Measure.pi fun _ : Fin K ↦ stdComplexGaussian) l B
  have hP := measurePreserving_prod_pi
    (channelFadingMeasure K B μ) (channelNoiseMeasure K B) l
  exact hP.comp (hF.prod hZ)

/-- Underlying probability measure of `dmcExtend l W x` equals the `l`-fold product measure
of `W (x b)`. -/
lemma dmcExtend_toMeasure_eq_pi {X Y : Type*} [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (l : ℕ) (W : DiscreteChannel X Y) (x : Fin l → X) :
    (dmcExtend l W x).toMeasure = Measure.pi fun b : Fin l ↦ (W (x b)).toMeasure := by
  refine measure_eq_of_singleton_eq_ia fun y ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), dmcExtend_apply,
    PMF.pi_apply]
  have hs : ({y} : Set (Fin l → Y)) = Set.univ.pi fun b ↦ ({y b} : Set Y) := by
    ext z; simp [Set.mem_pi, funext_iff]
  rw [hs, Measure.pi_pi]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end Papers.arxiv_2601_11844
