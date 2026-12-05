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

public import Papers.arxiv_2601_11844.ChannelBasics

import Mathlib.Data.Fintype.BigOperators

/-!
# IVA Bit-Splitting, Time-Slot Embeddings, and Remainder Sub-Block Padding

Provides finite uniform product measure utilities, time-slot projection lemmas for
`channelFadingMeasure` and `channelNoiseMeasure`, and the remainder sub-block padding lemma
`exists_paddedSubCode` used to convert non-cooperative sub-IVA MapReduce shuffle codes into general
IVA-length combinatorial MapReduce shuffle codes.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. Finite Uniform Product Measure and Time-Slot Projection Helpers -/

private lemma measure_eq_of_singleton_eq_pad {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ₁ μ₂ : Measure α}
    (hsing : ∀ x : α, μ₁ {x} = μ₂ {x}) : μ₁ = μ₂ := by
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ hsing x

lemma integrable_uniform_prod_iff {V Ω : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace Ω]
    (ρ : Measure V) [IsProbabilityMeasure ρ] (hpos : ∀ v : V, ρ {v} ≠ 0)
    (ν : Measure Ω) [SFinite ν] {f : V × Ω → ℝ}
    (hf : ∀ v : V, AEStronglyMeasurable (fun ω ↦ f (v, ω)) ν) :
    Integrable f (ρ.prod ν) ↔ ∀ v : V, Integrable (fun ω ↦ f (v, ω)) ν := by
  let _ := Fintype.ofFinite V
  have hm : AEStronglyMeasurable f (ρ.prod ν) := by
    have hsum :
        f = fun p ↦ ∑ v : V, ({v} ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ f (v, q.2)) p := by
      ext ⟨v0, ω⟩
      rw [Finset.sum_eq_single v0]
      · simp
      · intro v _ hne
        simp [Set.indicator_of_notMem, hne.symm]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum _ fun v _ ↦ ?_
    exact ((hf v).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator
      ((measurableSet_singleton v).prod MeasurableSet.univ)
  constructor
  · intro hint v
    have hae : ∀ᵐ x ∂ρ, Integrable (fun ω ↦ f (x, ω)) ν :=
      ((MeasureTheory.integrable_prod_iff hm).mp hint).1
    by_contra hnot
    have hsub : ({v} : Set V) ⊆ {x : V | ¬ Integrable (fun ω ↦ f (x, ω)) ν} := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rwa [hx]
    have hnull : ρ {v} = 0 := measure_mono_null hsub (ae_iff.mp hae)
    exact hpos v hnull
  · intro hall
    refine (MeasureTheory.integrable_prod_iff hm).mpr ⟨Filter.Eventually.of_forall hall, ?_⟩
    exact Integrable.of_finite (f := fun v ↦ ∫ ω, ‖f (v, ω)‖ ∂ν)

lemma integral_uniform_prod {V Ω : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace Ω]
    (ρ : Measure V) (ν : Measure Ω) [IsFiniteMeasure ν]
    {f : V × Ω → ℝ} (hf : Integrable f (ρ.prod ν)) :
    ∫ p, f p ∂(ρ.prod ν) = ∑ v : V, ρ.real {v} * ∫ ω, f (v, ω) ∂ν := by
  rw [integral_prod f hf, integral_fintype hf.integral_prod_left]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [smul_eq_mul]

lemma measureReal_uniform_prod {V Ω : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace Ω]
    (ρ : Measure V) [IsFiniteMeasure ρ] (ν : Measure Ω) [IsFiniteMeasure ν]
    {S : Set (V × Ω)} (hS : MeasurableSet S) :
    (ρ.prod ν).real S = ∑ v : V, ρ.real {v} * ν.real {ω | (v, ω) ∈ S} := by
  rw [Measure.real, Measure.prod_apply hS]
  have hfin : ∀ v : V, ν (Prod.mk v ⁻¹' S) ≠ ⊤ := fun _ ↦ measure_ne_top _ _
  have hlin : ∫⁻ v, ν (Prod.mk v ⁻¹' S) ∂ρ =
      ∑ v : V, ρ {v} * ν (Prod.mk v ⁻¹' S) := by
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [mul_comm]
  rw [hlin, ENNReal.toReal_sum fun v _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (hfin v)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ENNReal.toReal_mul]
  rfl

lemma ivaJointMeasure_singleton {K M A : ℕ} (v : Fin K → Fin M → Fin A → Bool) :
    ivaJointMeasure K M A {v} =
      ((Fintype.card (Fin K → Fin M → Fin A → Bool) : ℝ≥0∞))⁻¹ := by
  rw [ivaJointMeasure_def]
  have hsing : ({v} : Set (Fin K → Fin M → Fin A → Bool)) =
      Set.univ.pi fun k ↦ Set.univ.pi fun p ↦ ({v k p} : Set (Fin A → Bool)) := by
    ext x
    simp [Set.mem_pi, funext_iff]
  rw [hsing, Measure.pi_pi]
  have hrow : ∀ k : Fin K,
      (Measure.pi fun _ : Fin M ↦ (PMF.uniformFintype (Fin A → Bool)).toMeasure)
        (Set.univ.pi fun p ↦ ({v k p} : Set (Fin A → Bool))) =
      ∏ _p : Fin M, (Fintype.card (Fin A → Bool) : ℝ≥0∞)⁻¹ := by
    intro k
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply]
  simp_rw [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard :
      Fintype.card (Fin K → Fin M → Fin A → Bool) = (Fintype.card (Fin A → Bool)) ^ (M * K) := by
    simp [Fintype.card_pi, pow_mul]
  rw [hcard, Nat.cast_pow, ENNReal.inv_pow, ← pow_mul, mul_comm M K]

lemma ivaJointMeasure_singleton_ne_zero {K M A : ℕ}
    (v : Fin K → Fin M → Fin A → Bool) : ivaJointMeasure K M A {v} ≠ 0 := by
  rw [ivaJointMeasure_singleton]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Splitting equivalence partitioning `A`-bit IVAs into `B₁`-bit prefixes and `B₂`-bit suffixes
whenever `B₁ + B₂ = A`. -/
def ivaSplitEquiv {K M A B₁ B₂ : ℕ} (h : B₁ + B₂ = A) :
    (Fin K → Fin M → Fin A → Bool) ≃
      (Fin K → Fin M → Fin B₁ → Bool) × (Fin K → Fin M → Fin B₂ → Bool) :=
  let eIdx : Fin B₁ ⊕ Fin B₂ ≃ Fin A := finSumFinEquiv.trans (finCongr h)
  { toFun := fun v ↦
      (fun k p i ↦ v k p (eIdx (Sum.inl i)), fun k p j ↦ v k p (eIdx (Sum.inr j)))
    invFun := fun vp k p x ↦ Sum.elim (vp.1 k p) (vp.2 k p) (eIdx.symm x)
    left_inv := fun v ↦ by
      ext k p x
      rcases hx : eIdx.symm x with i | j
      · have h' : x = eIdx (Sum.inl i) := eIdx.symm_apply_eq.mp hx
        simp [h']
      · have h' : x = eIdx (Sum.inr j) := eIdx.symm_apply_eq.mp hx
        simp [h']
    right_inv := fun vp ↦ by
      ext k p i <;> simp }

@[simp]
lemma ivaSplitEquiv_apply_fst {K M A B₁ B₂ : ℕ} (h : B₁ + B₂ = A)
    (v : Fin K → Fin M → Fin A → Bool) (k : Fin K) (p : Fin M) (i : Fin B₁) :
    (ivaSplitEquiv h v).1 k p i = v k p ((finSumFinEquiv.trans (finCongr h)) (Sum.inl i)) := by
  rfl

@[simp]
lemma ivaSplitEquiv_apply_snd {K M A B₁ B₂ : ℕ} (h : B₁ + B₂ = A)
    (v : Fin K → Fin M → Fin A → Bool) (k : Fin K) (p : Fin M) (j : Fin B₂) :
    (ivaSplitEquiv h v).2 k p j = v k p ((finSumFinEquiv.trans (finCongr h)) (Sum.inr j)) := by
  rfl

@[simp]
lemma ivaSplitEquiv_symm_apply_inl {K M A B₁ B₂ : ℕ} (h : B₁ + B₂ = A)
    (v₁ : Fin K → Fin M → Fin B₁ → Bool) (v₂ : Fin K → Fin M → Fin B₂ → Bool)
    (k : Fin K) (p : Fin M) (i : Fin B₁) :
    (ivaSplitEquiv h).symm (v₁, v₂) k p (Fin.cast h (Fin.castAdd B₂ i)) =
      v₁ k p i := by
  have heq : Fin.cast h (Fin.castAdd B₂ i) = (finSumFinEquiv.trans (finCongr h)) (Sum.inl i) :=
    rfl
  rw [heq]
  simp [ivaSplitEquiv]

@[simp]
lemma ivaSplitEquiv_symm_apply_inr {K M A B₁ B₂ : ℕ} (h : B₁ + B₂ = A)
    (v₁ : Fin K → Fin M → Fin B₁ → Bool) (v₂ : Fin K → Fin M → Fin B₂ → Bool)
    (k : Fin K) (p : Fin M) (j : Fin B₂) :
    (ivaSplitEquiv h).symm (v₁, v₂) k p (Fin.cast h (Fin.natAdd B₁ j)) =
      v₂ k p j := by
  have heq : Fin.cast h (Fin.natAdd B₁ j) = (finSumFinEquiv.trans (finCongr h)) (Sum.inr j) :=
    rfl
  rw [heq]
  simp [ivaSplitEquiv]

lemma ivaJointMeasure_map_ivaSplitEquiv {K M A B₁ B₂ : ℕ} (h : B₁ + B₂ = A) :
    (ivaJointMeasure K M A).map (ivaSplitEquiv h) =
      (ivaJointMeasure K M B₁).prod (ivaJointMeasure K M B₂) := by
  refine measure_eq_of_singleton_eq_pad fun vp ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton vp)]
  have hpre :
      (ivaSplitEquiv h) ⁻¹' ({vp} : Set _) = {(ivaSplitEquiv h).symm vp} := by
    ext v
    simp [Equiv.eq_symm_apply]
  rw [hpre, ivaJointMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ivaJointMeasure_singleton, ivaJointMeasure_singleton]
  have hcard :
      Fintype.card (Fin K → Fin M → Fin A → Bool) =
        Fintype.card (Fin K → Fin M → Fin B₁ → Bool) *
          Fintype.card (Fin K → Fin M → Fin B₂ → Bool) := by
    rw [Fintype.card_congr (ivaSplitEquiv h), Fintype.card_prod]
  rw [hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
    (Or.inr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))]

private lemma pi_map_fin_emb {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] {n N : ℕ} (ι : Fin n ↪ Fin N) :
    (Measure.pi fun _ : Fin N ↦ ρ).map (fun x i ↦ x (ι i)) = Measure.pi fun _ : Fin n ↦ ρ := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun x : Fin N → α ↦ fun i : Fin n ↦ x (ι i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (ι i)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun x : Fin N → α ↦ fun i : Fin n ↦ x (ι i)) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun j : Fin N ↦
          if hj : ∃ i : Fin n, ι i = j then s hj.choose else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx j
      split_ifs with hj
      · simpa [hj.choose_spec] using hx hj.choose
      · trivial
    · intro hx i
      have hj : ∃ i' : Fin n, ι i' = ι i := ⟨i, rfl⟩
      have heq : hj.choose = i := ι.injective hj.choose_spec
      have hxi := hx (ι i)
      simp only [hj, ↓reduceDIte, heq] at hxi
      exact hxi
  rw [hpre, Measure.pi_pi]
  have hprod :
      (∏ j : Fin N,
          ρ (if hj : ∃ i : Fin n, ι i = j then s hj.choose else Set.univ)) =
        ∏ i : Fin n, ρ (s i) := by
    calc
      (∏ j : Fin N, ρ (if hj : ∃ i : Fin n, ι i = j then s hj.choose else Set.univ))
          = ∏ j : Fin N,
              if hj : ∃ i : Fin n, ι i = j then ρ (s hj.choose) else 1 := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp [measure_univ]
      _ = ∏ j ∈ Finset.image ι Finset.univ,
            if hj : ∃ i : Fin n, ι i = j then ρ (s hj.choose) else 1 := by
            refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
            intro j _ hj
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
            simp [hj]
      _ = ∏ i : Fin n, ρ (s i) := by
            rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ ι.injective h)]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            split_ifs with hj'
            · exact congrArg (fun k ↦ ρ (s k)) (ι.injective hj'.choose_spec)
            · exact False.elim (hj' ⟨i, rfl⟩)
  exact hprod

lemma channelFadingMeasure_map_emb {K n N : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (ι : Fin n ↪ Fin N) :
    (channelFadingMeasure K N μ).map (fun H t ↦ H (ι t)) = channelFadingMeasure K n μ := by
  let _ : IsProbabilityMeasure (complexFadingMeasure μ) := isProbabilityMeasure_complexFadingMeasure
  rw [channelFadingMeasure_def, channelFadingMeasure_def]
  exact pi_map_fin_emb _ ι

lemma channelNoiseMeasure_map_emb {K n N : ℕ} (ι : Fin n ↪ Fin N) :
    (channelNoiseMeasure K N).map (fun Z t ↦ Z (ι t)) = channelNoiseMeasure K n := by
  rw [channelNoiseMeasure_def, channelNoiseMeasure_def]
  exact pi_map_fin_emb _ ι

/-! ### 2. Remainder Sub-Block Padding via Averaging and Zero-Padding -/

private lemma sum_equiv_prod_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : γ ≃ α × β) (f : γ → ℝ) :
    (∑ b : β, ∑ a : α, f (e.symm (a, b))) = ∑ c : γ, f c := by
  rw [← Fintype.sum_prod_type_right (fun p : α × β ↦ f (e.symm p)), e.symm.sum_comp]

private lemma sum_dite_lt {n N : ℕ} (hle : n ≤ N) (f : Fin n → ℝ) :
    (∑ t : Fin N, if ht : t.1 < n then f ⟨t.1, ht⟩ else 0) = ∑ t : Fin n, f t := by
  let g : Fin N → ℝ := fun t ↦ if ht : t.1 < n then f ⟨t.1, ht⟩ else 0
  let ι : Fin n ↪ Fin N :=
    ⟨fun t ↦ ⟨t.1, lt_of_lt_of_le t.2 hle⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  change (∑ t : Fin N, g t) = ∑ t : Fin n, f t
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image ι Finset.univ))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ ι.injective h)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [g, ι]
    split_ifs with ht
    · rfl
    · exact False.elim (ht t.2)
  · intro t _ ht
    dsimp [g]
    split_ifs with hlt
    · exact False.elim (ht (Finset.mem_image.mpr ⟨⟨t.1, hlt⟩, Finset.mem_univ _, rfl⟩))
    · rfl

/-- Given a reliable `(r * A_sub)`-bit MapReduce shuffle code of blocklength `n` and
`rem ≤ r * A_sub`, extracts a `rem`-bit MapReduce shuffle code of blocklength `2 * K * n`
satisfying the same power constraint `P` and error probability at most `2 * ε`. -/
lemma exists_paddedSubCode {K M r A_sub n rem : ℕ}
    (hK : 1 ≤ K) {assign : FileAssignment K M}
    (c : MapReduceShuffleCode K M (r * A_sub) n assign) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {P : ℝ} (hP : 0 < P) (hcPow : c.SatisfiesPower μ P)
    (hrem : rem ≤ r * A_sub) {ε : ℝ} (hε : 0 < ε) (hcErr : c.errorProb μ < ε) :
    ∃ c_rem : MapReduceShuffleCode K M rem (2 * K * n) assign,
      c_rem.SatisfiesPower μ P ∧ c_rem.errorProb μ ≤ 2 * ε := by
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  let _ : IsProbabilityMeasure (channelFadingMeasure K (2 * K * n) μ) :=
    isProbabilityMeasure_channelFadingMeasure K (2 * K * n)
  let d : ℕ := r * A_sub - rem
  have hd : rem + d = r * A_sub := Nat.add_sub_of_le hrem
  let eIdx : Fin rem ⊕ Fin d ≃ Fin (r * A_sub) := finSumFinEquiv.trans (finCongr hd)
  let V_rem := Fin K → Fin M → Fin rem → Bool
  let V_pad := Fin K → Fin M → Fin d → Bool
  let V_full := Fin K → Fin M → Fin (r * A_sub) → Bool
  let eSplit : V_full ≃ V_rem × V_pad := ivaSplitEquiv hd
  let ν : Measure (ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
    (channelFadingMeasure K n μ).prod (channelNoiseMeasure K n)
  let _ : IsProbabilityMeasure ν := inferInstance
  have hcP := (c.satisfiesPower_iff μ P).mp hcPow
  have hcP_int : ∀ (u : Fin K) (t : Fin n),
      Integrable (fun ω ↦ ‖c.txSignal ω u t‖ ^ 2) ((ivaJointMeasure K M (r * A_sub)).prod ν) := by
    intro u t
    rw [← shuffleSampleMeasure_def]
    exact hcP.2.1 u t
  have hint_full : ∀ (u : Fin K) (t : Fin n) (v : V_full),
      Integrable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
        ‖c.txSignal (v, ω_ch) u t‖ ^ 2) ν := by
    intro u t v
    have hm : ∀ v0 : V_full,
        AEStronglyMeasurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
          ‖c.txSignal (v0, ω_ch) u t‖ ^ 2) ν := by
      intro v0
      have htx : Measurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
          c.txSignal (v0, ω_ch) u t) := by
        have heq :
            (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
                c.txSignal (v0, ω_ch) u t) =
              fun ω_ch ↦ c.enc u (localIvas assign v0 u) ω_ch.1 t := by
          ext ω_ch
          rw [MapReduceShuffleCode.txSignal_apply]
        rw [heq]
        exact ((measurable_pi_apply t).comp (c.measurable_enc u _)).comp measurable_fst
      exact ((continuous_pow 2).comp continuous_norm).measurable.comp htx |>.aestronglyMeasurable
    have hiff := integrable_uniform_prod_iff (ivaJointMeasure K M (r * A_sub))
      ivaJointMeasure_singleton_ne_zero ν (f := fun ω ↦ ‖c.txSignal ω u t‖ ^ 2) hm
    exact hiff.mp (hcP_int u t) v
  let E_u : Fin K → V_full → ℝ := fun u v ↦
    ∑ t : Fin n, ∫ ω_ch, ‖c.txSignal (v, ω_ch) u t‖ ^ 2 ∂ν
  have hE_nn : ∀ u v, 0 ≤ E_u u v := fun u v ↦
    Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hE_sum_v : ∀ u : Fin K,
      (∑ v : V_full, (ivaJointMeasure K M (r * A_sub)).real {v} * E_u u v) ≤ (n : ℝ) * P := by
    intro u
    calc
      (∑ v : V_full, (ivaJointMeasure K M (r * A_sub)).real {v} * E_u u v)
          = ∑ t : Fin n, ∑ v : V_full,
              (ivaJointMeasure K M (r * A_sub)).real {v} *
                ∫ ω_ch, ‖c.txSignal (v, ω_ch) u t‖ ^ 2 ∂ν := by
            simp_rw [E_u, Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ t : Fin n,
            ∫ ω, ‖c.txSignal ω u t‖ ^ 2 ∂shuffleSampleMeasure K M (r * A_sub) n μ := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [shuffleSampleMeasure_def]
            exact (integral_uniform_prod (ivaJointMeasure K M (r * A_sub)) ν (hcP_int u t)).symm
      _ ≤ (n : ℝ) * P := hcP.2.2 u
  let errSet : V_full → Set (ChannelRealization K n × (Fin n → Fin K → ℂ)) := fun v ↦
    {ω_ch | ∃ (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
      c.dec k p hp (localIvas assign v k) (c.rxSignal (v, ω_ch) k) ω_ch.1 ≠ v k p}
  have herrSet_meas : ∀ v : V_full, MeasurableSet (errSet v) := by
    intro v
    have hset_eq :
        errSet v =
          ⋃ (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
            {ω_ch |
              c.dec k p hp (localIvas assign v k) (c.rxSignal (v, ω_ch) k) ω_ch.1 ≠ v k p} := by
      ext ω_ch
      simp [errSet]
    rw [hset_eq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun p ↦
      MeasurableSet.iUnion fun hp ↦ ?_
    have hrx : Measurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
        c.rxSignal (v, ω_ch) k) := by
      have hsum :
          (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦ c.rxSignal (v, ω_ch) k) =
            fun ω_ch t ↦
              (∑ k' : {k' : Fin K // k' ≠ k},
                ω_ch.1 t ⟨(k, k'.1), k'.2.symm⟩ *
                  c.enc k'.1 (localIvas assign v k'.1) ω_ch.1 t) + ω_ch.2 t k := by
        ext ω_ch t
        simp [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply,
          MapReduceShuffleCode.txSignal_apply]
      rw [hsum]
      refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
        Measurable.mul ?_ ?_) (by fun_prop)
      · fun_prop
      · exact ((measurable_pi_apply t).comp (c.measurable_enc k'.1 _)).comp measurable_fst
    have hdec_m : Measurable (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
        c.dec k p hp (localIvas assign v k) (c.rxSignal (v, ω_ch) k) ω_ch.1) :=
      (c.measurable_dec k p hp _).comp (hrx.prodMk measurable_fst)
    exact hdec_m (measurableSet_singleton (v k p)).compl
  have herrSet_full_meas :
      MeasurableSet
        {ω : V_full × (ChannelRealization K n × (Fin n → Fin K → ℂ)) |
          ω.2 ∈ errSet ω.1} := by
    have heq :
        {ω : V_full × (ChannelRealization K n × (Fin n → Fin K → ℂ)) | ω.2 ∈ errSet ω.1} =
          ⋃ v : V_full, ({v} : Set V_full) ×ˢ errSet v := by
      ext ⟨v0, ω_ch⟩
      simp
    rw [heq]
    exact MeasurableSet.iUnion fun v ↦ (measurableSet_singleton v).prod (herrSet_meas v)
  let err : V_full → ℝ := fun v ↦ ν.real (errSet v)
  have herr_nn : ∀ v, 0 ≤ err v := fun _ ↦ measureReal_nonneg
  have herr_sum_v :
      (∑ v : V_full, (ivaJointMeasure K M (r * A_sub)).real {v} * err v) = c.errorProb μ := by
    rw [c.errorProb_def, shuffleSampleMeasure_def]
    exact (measureReal_uniform_prod (ivaJointMeasure K M (r * A_sub)) ν herrSet_full_meas).symm
  let avgE : Fin K → V_pad → ℝ := fun u v_pad ↦
    ∑ v_rem : V_rem, (ivaJointMeasure K M rem).real {v_rem} * E_u u (eSplit.symm (v_rem, v_pad))
  let avgErr : V_pad → ℝ := fun v_pad ↦
    ∑ v_rem : V_rem, (ivaJointMeasure K M rem).real {v_rem} * err (eSplit.symm (v_rem, v_pad))
  have havgE_nn : ∀ u v_pad, 0 ≤ avgE u v_pad := fun u v_pad ↦
    Finset.sum_nonneg fun v_rem _ ↦ mul_nonneg measureReal_nonneg (hE_nn u _)
  have havgErr_nn : ∀ v_pad, 0 ≤ avgErr v_pad := fun v_pad ↦
    Finset.sum_nonneg fun v_rem _ ↦ mul_nonneg measureReal_nonneg (herr_nn _)
  have hsing_mul : ∀ (v_rem : V_rem) (v_pad : V_pad),
      (ivaJointMeasure K M (r * A_sub)).real {eSplit.symm (v_rem, v_pad)} =
        (ivaJointMeasure K M rem).real {v_rem} * (ivaJointMeasure K M d).real {v_pad} := by
    intro v_rem v_pad
    have hmap := congrArg (fun ρ ↦ ρ.real {(v_rem, v_pad)})
      (ivaJointMeasure_map_ivaSplitEquiv (K := K) (M := M) hd)
    have hlhs :
        ((ivaJointMeasure K M (r * A_sub)).map eSplit).real {(v_rem, v_pad)} =
          (ivaJointMeasure K M (r * A_sub)).real {eSplit.symm (v_rem, v_pad)} := by
      rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        Measure.real]
      congr 2
      ext v
      simp [eSplit, Equiv.eq_symm_apply]
    have hrhs :
        ((ivaJointMeasure K M rem).prod (ivaJointMeasure K M d)).real {(v_rem, v_pad)} =
          (ivaJointMeasure K M rem).real {v_rem} * (ivaJointMeasure K M d).real {v_pad} := by
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
      rfl
    rw [hlhs, hrhs] at hmap
    exact hmap
  have havgE_sum : ∀ u : Fin K,
      (∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * avgE u v_pad) ≤ (n : ℝ) * P := by
    intro u
    let fE : V_full → ℝ := fun v ↦ (ivaJointMeasure K M (r * A_sub)).real {v} * E_u u v
    calc
      (∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * avgE u v_pad)
          = ∑ v_pad : V_pad, ∑ v_rem : V_rem, fE (eSplit.symm (v_rem, v_pad)) := by
            refine Finset.sum_congr rfl fun v_pad _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v_rem _ ↦ ?_
            dsimp only [fE]
            rw [hsing_mul v_rem v_pad]
            ring
      _ = ∑ v : V_full, fE v := sum_equiv_prod_right eSplit fE
      _ ≤ (n : ℝ) * P := hE_sum_v u
  have havgErr_sum :
      (∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * avgErr v_pad) = c.errorProb μ := by
    let fErr : V_full → ℝ := fun v ↦ (ivaJointMeasure K M (r * A_sub)).real {v} * err v
    calc
      (∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * avgErr v_pad)
          = ∑ v_pad : V_pad, ∑ v_rem : V_rem, fErr (eSplit.symm (v_rem, v_pad)) := by
            refine Finset.sum_congr rfl fun v_pad _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v_rem _ ↦ ?_
            dsimp only [fErr]
            rw [hsing_mul v_rem v_pad]
            ring
      _ = ∑ v : V_full, fErr v := sum_equiv_prod_right eSplit fErr
      _ = c.errorProb μ := herr_sum_v
  have hsum_pad_one : ∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} = 1 := by
    have hfin : ∑ v_pad : V_pad, (ivaJointMeasure K M d) {v_pad} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    have hto := congrArg ENNReal.toReal hfin
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, ENNReal.toReal_one] at hto
    exact hto
  have hv_pad_ex : ∃ v_pad : V_pad,
      (∀ u : Fin K, avgE u v_pad ≤ 2 * (K : ℝ) * (n : ℝ) * P) ∧ avgErr v_pad ≤ 2 * ε := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have havgErr_lt :
          (∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * avgErr v_pad) < ε :=
        havgErr_sum.trans_lt hcErr
      by_contra hnot
      push Not at hnot
      have hge : ∀ v_pad : V_pad, ε ≤ avgErr v_pad := by
        intro v_pad
        rcases le_or_gt ε (avgErr v_pad) with hle | hlt
        · exact hle
        · have hbound : ∀ u : Fin K, avgE u v_pad ≤ 2 * (K : ℝ) * (0 : ℕ) * P := by
            intro u
            simp [E_u, avgE]
          exact False.elim (not_lt_of_ge (hnot v_pad hbound).le (hlt.trans (by linarith)))
      have hsum_ge : ε ≤ ∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * avgErr v_pad := by
        calc
          ε = ∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * ε := by
                rw [← Finset.sum_mul, hsum_pad_one, one_mul]
          _ ≤ ∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * avgErr v_pad :=
                Finset.sum_le_sum fun v_pad _ ↦
                  mul_le_mul_of_nonneg_left (hge v_pad) measureReal_nonneg
      linarith
    · let den : ℝ := 2 * (K : ℝ) * (n : ℝ) * P
      have hden : 0 < den := by
        have hK1 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
        have hn1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        positivity
      let Φ : V_pad → ℝ := fun v_pad ↦ (∑ u : Fin K, avgE u v_pad) / den + avgErr v_pad / (2 * ε)
      have hΦ_lt : (∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * Φ v_pad) < 1 := by
        have hsum_u :
            (∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * ∑ u : Fin K, avgE u v_pad) ≤
              (K : ℝ) * ((n : ℝ) * P) := by
          calc
            (∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * ∑ u : Fin K, avgE u v_pad)
                = ∑ u : Fin K, ∑ v_pad : V_pad,
                    (ivaJointMeasure K M d).real {v_pad} * avgE u v_pad := by
                  simp_rw [Finset.mul_sum]
                  exact Finset.sum_comm
            _ ≤ ∑ _u : Fin K, (n : ℝ) * P := Finset.sum_le_sum fun u _ ↦ havgE_sum u
            _ = (K : ℝ) * ((n : ℝ) * P) := by simp
        calc
          (∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * Φ v_pad)
              = (∑ v_pad : V_pad,
                    (ivaJointMeasure K M d).real {v_pad} * ∑ u : Fin K, avgE u v_pad) / den +
                  (∑ v_pad : V_pad,
                    (ivaJointMeasure K M d).real {v_pad} * avgErr v_pad) / (2 * ε) := by
                simp_rw [Φ, mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
          _ ≤ ((K : ℝ) * ((n : ℝ) * P)) / den + c.errorProb μ / (2 * ε) := by
                gcongr
                exact havgErr_sum.le
          _ < 1 / 2 + ε / (2 * ε) := by
                have hhalf : ((K : ℝ) * ((n : ℝ) * P)) / den = 1 / 2 := by
                  dsimp [den]
                  field_simp [hden.ne']
                rw [hhalf]
                gcongr
          _ = 1 := by
                have hhalf2 : ε / (2 * ε) = 1 / 2 := by field_simp [hε.ne']
                linarith
      have hex : ∃ v_pad : V_pad, Φ v_pad < 1 := by
        by_contra hnot
        push Not at hnot
        have hge : 1 ≤ ∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * Φ v_pad := by
          calc
            1 = ∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * 1 := by
                  rw [← Finset.sum_mul, hsum_pad_one, one_mul]
            _ ≤ ∑ v_pad : V_pad, (ivaJointMeasure K M d).real {v_pad} * Φ v_pad :=
                  Finset.sum_le_sum fun v_pad _ ↦
                    mul_le_mul_of_nonneg_left (hnot v_pad) measureReal_nonneg
        linarith
      obtain ⟨v_pad, hv⟩ := hex
      refine ⟨v_pad, fun u ↦ ?_, ?_⟩
      · have h1 : (∑ u' : Fin K, avgE u' v_pad) / den < 1 :=
          lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (havgErr_nn v_pad) (by positivity))) hv
        have h2 : avgE u v_pad ≤ ∑ u' : Fin K, avgE u' v_pad :=
          Finset.single_le_sum (fun u' _ ↦ havgE_nn u' v_pad) (Finset.mem_univ u)
        exact h2.trans ((div_lt_one hden).mp h1).le
      · have h1 : avgErr v_pad / (2 * ε) < 1 :=
          lt_of_le_of_lt (le_add_of_nonneg_left
            (div_nonneg (Finset.sum_nonneg fun u' _ ↦ havgE_nn u' v_pad) hden.le)) hv
        exact ((div_lt_one (by positivity)).mp h1).le
  obtain ⟨v_pad, hE_pad, hErr_pad⟩ := hv_pad_ex
  have hn_le : n ≤ 2 * K * n := by
    have hK2 : 1 ≤ 2 * K := by omega
    simpa using Nat.mul_le_mul_right n hK2
  let ι : Fin n ↪ Fin (2 * K * n) :=
    ⟨fun t ↦ ⟨t.1, lt_of_lt_of_le t.2 hn_le⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let projH : ChannelRealization K (2 * K * n) → ChannelRealization K n := fun H t ↦ H (ι t)
  let projZ : (Fin (2 * K * n) → Fin K → ℂ) → (Fin n → Fin K → ℂ) := fun Z t ↦ Z (ι t)
  let liftLoc : ∀ {k : Fin K},
      (Fin K → {p : Fin M // p ∈ assign k} → Fin rem → Bool) →
      (Fin K → {p : Fin M // p ∈ assign k} → Fin (r * A_sub) → Bool) :=
    fun {_} loc q p ↦ Sum.elim (loc q p) (v_pad q p.1) ∘ eIdx.symm
  have hlift_eq : ∀ (v_rem : V_rem) (k : Fin K),
      liftLoc (localIvas assign v_rem k) = localIvas assign (eSplit.symm (v_rem, v_pad)) k := by
    intro v_rem k
    ext q p x
    dsimp only [liftLoc]
    rw [localIvas_apply, Function.comp_apply, localIvas_apply]
    rcases hx : eIdx.symm x with i | j
    · have h' : x = eIdx (Sum.inl i) := eIdx.symm_apply_eq.mp hx
      rw [Sum.elim_inl, h']
      exact (ivaSplitEquiv_symm_apply_inl hd v_rem v_pad q p.1 i).symm
    · have h' : x = eIdx (Sum.inr j) := eIdx.symm_apply_eq.mp hx
      rw [Sum.elim_inr, h']
      exact (ivaSplitEquiv_symm_apply_inr hd v_rem v_pad q p.1 j).symm
  let c_rem : MapReduceShuffleCode K M rem (2 * K * n) assign :=
    { enc := fun k loc H t ↦
        if ht : t.1 < n then c.enc k (liftLoc loc) (projH H) ⟨t.1, ht⟩ else 0
      measurable_enc := fun k loc ↦ by
        refine Measurable.of_eval fun t ↦ ?_
        split_ifs with ht
        · exact ((measurable_pi_apply ⟨t.1, ht⟩).comp (c.measurable_enc k _)).comp
            (Measurable.of_eval fun s ↦ measurable_pi_apply (ι s))
        · exact measurable_const
      dec := fun k p hp loc Y H j ↦
        c.dec k p hp (liftLoc loc) (fun t ↦ Y (ι t)) (projH H)
          (eIdx (Sum.inl j))
      measurable_dec := fun k p hp loc ↦ by
        have hmY : Measurable (fun q : (Fin (2 * K * n) → ℂ) × ChannelRealization K (2 * K * n) ↦
            ((fun t ↦ q.1 (ι t)), projH q.2)) :=
          (Measurable.of_eval fun t ↦ (measurable_pi_apply (ι t)).comp measurable_fst).prodMk
            ((Measurable.of_eval fun t ↦ measurable_pi_apply (ι t)).comp measurable_snd)
        have hcomp :
            Function.uncurry
                (fun Y H (j : Fin rem) ↦
                  c.dec k p hp (liftLoc loc) (fun t ↦ Y (ι t)) (projH H)
                    (eIdx (Sum.inl j))) =
              (fun (w : Fin (r * A_sub) → Bool) (j : Fin rem) ↦ w (eIdx (Sum.inl j))) ∘
                Function.uncurry (c.dec k p hp (liftLoc loc)) ∘
                (fun q : (Fin (2 * K * n) → ℂ) × ChannelRealization K (2 * K * n) ↦
                  ((fun t ↦ q.1 (ι t)), projH q.2)) := rfl
        rw [hcomp]
        exact Measurable.of_discrete.comp ((c.measurable_dec k p hp _).comp hmY) }
  have hprojH_meas : Measurable projH := Measurable.of_eval fun s ↦ measurable_pi_apply (ι s)
  have hprojZ_meas : Measurable projZ := Measurable.of_eval fun s ↦ measurable_pi_apply (ι s)
  have hmap_ν :
      ((channelFadingMeasure K (2 * K * n) μ).prod (channelNoiseMeasure K (2 * K * n))).map
          (Prod.map projH projZ) = ν := by
    rw [← Measure.map_prod_map _ _ hprojH_meas hprojZ_meas,
      channelFadingMeasure_map_emb ι, channelNoiseMeasure_map_emb ι]
  refine ⟨c_rem, ?_, ?_⟩
  · rw [MapReduceShuffleCode.satisfiesPower_iff]
    let ν2 := (channelFadingMeasure K (2 * K * n) μ).prod (channelNoiseMeasure K (2 * K * n))
    have htx_eq : ∀ (u : Fin K) (t : Fin (2 * K * n)) (v_rem : V_rem)
        (ω_ch : ChannelRealization K (2 * K * n) × (Fin (2 * K * n) → Fin K → ℂ)),
        ‖c_rem.txSignal (v_rem, ω_ch) u t‖ ^ 2 =
          if ht : t.1 < n then
            ‖c.txSignal (eSplit.symm (v_rem, v_pad), (projH ω_ch.1, projZ ω_ch.2)) u ⟨t.1, ht⟩‖ ^ 2
          else 0 := by
      intro u t v_rem ω_ch
      rw [MapReduceShuffleCode.txSignal_apply]
      dsimp only [c_rem]
      rw [hlift_eq]
      split_ifs with ht
      · rw [MapReduceShuffleCode.txSignal_apply]
      · simp
    have hint_rem : ∀ (u : Fin K) (t : Fin (2 * K * n)) (v_rem : V_rem),
        Integrable (fun ω_ch ↦ ‖c_rem.txSignal (v_rem, ω_ch) u t‖ ^ 2) ν2 := by
      intro u t v_rem
      simp_rw [htx_eq u t v_rem]
      split_ifs with ht
      · have hcomp :
            (fun ω_ch : ChannelRealization K (2 * K * n) × (Fin (2 * K * n) → Fin K → ℂ) ↦
              ‖c.txSignal (eSplit.symm (v_rem, v_pad), (projH ω_ch.1, projZ ω_ch.2)) u
                ⟨t.1, ht⟩‖ ^ 2) =
              (fun ω_ch : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
                ‖c.txSignal (eSplit.symm (v_rem, v_pad), ω_ch) u ⟨t.1, ht⟩‖ ^ 2) ∘
                Prod.map projH projZ := rfl
        rw [hcomp]
        have hi := hint_full u ⟨t.1, ht⟩ (eSplit.symm (v_rem, v_pad))
        rw [← hmap_ν] at hi
        exact (integrable_map_measure hi.aestronglyMeasurable
          (hprojH_meas.prodMap hprojZ_meas).aemeasurable).mp hi
      · exact integrable_zero _ _ _
    refine ⟨hP.le, fun u t ↦ ?_, fun u ↦ ?_⟩
    · rw [shuffleSampleMeasure_def]
      exact (integrable_uniform_prod_iff (ivaJointMeasure K M rem)
        ivaJointMeasure_singleton_ne_zero ν2 (f := fun ω ↦ ‖c_rem.txSignal ω u t‖ ^ 2)
        fun v_rem ↦ (hint_rem u t v_rem).aestronglyMeasurable).mpr (hint_rem u t)
    · have hsum_rem :
          (∑ t : Fin (2 * K * n),
              ∫ ω, ‖c_rem.txSignal ω u t‖ ^ 2 ∂shuffleSampleMeasure K M rem (2 * K * n) μ) =
            avgE u v_pad := by
        calc
          (∑ t : Fin (2 * K * n),
              ∫ ω, ‖c_rem.txSignal ω u t‖ ^ 2 ∂shuffleSampleMeasure K M rem (2 * K * n) μ)
              = ∑ t : Fin (2 * K * n), ∑ v_rem : V_rem,
                  (ivaJointMeasure K M rem).real {v_rem} *
                    ∫ ω_ch, ‖c_rem.txSignal (v_rem, ω_ch) u t‖ ^ 2 ∂ν2 := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [shuffleSampleMeasure_def]
                exact integral_uniform_prod (ivaJointMeasure K M rem) ν2
                  ((integrable_uniform_prod_iff (ivaJointMeasure K M rem)
                    ivaJointMeasure_singleton_ne_zero ν2
                    (f := fun ω ↦ ‖c_rem.txSignal ω u t‖ ^ 2)
                    fun v_rem ↦ (hint_rem u t v_rem).aestronglyMeasurable).mpr (hint_rem u t))
          _ = ∑ v_rem : V_rem, (ivaJointMeasure K M rem).real {v_rem} *
                ∑ t : Fin (2 * K * n),
                  ∫ ω_ch, ‖c_rem.txSignal (v_rem, ω_ch) u t‖ ^ 2 ∂ν2 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v_rem _ ↦ ?_
                rw [Finset.mul_sum]
          _ = ∑ v_rem : V_rem, (ivaJointMeasure K M rem).real {v_rem} *
                E_u u (eSplit.symm (v_rem, v_pad)) := by
                refine Finset.sum_congr rfl fun v_rem _ ↦ ?_
                congr 1
                have hsplit1 :
                    (∑ t : Fin (2 * K * n),
                        ∫ ω_ch, ‖c_rem.txSignal (v_rem, ω_ch) u t‖ ^ 2 ∂ν2) =
                      ∑ t : Fin (2 * K * n),
                        if ht : t.1 < n then
                          ∫ ω_ch, ‖c.txSignal (eSplit.symm (v_rem, v_pad), ω_ch) u
                            ⟨t.1, ht⟩‖ ^ 2 ∂ν
                        else 0 := by
                  refine Finset.sum_congr rfl fun t _ ↦ ?_
                  simp_rw [htx_eq u t v_rem]
                  split_ifs with ht
                  · have hint_orig := hint_full u ⟨t.1, ht⟩ (eSplit.symm (v_rem, v_pad))
                    rw [← hmap_ν] at hint_orig ⊢
                    exact (integral_map (hprojH_meas.prodMap hprojZ_meas).aemeasurable
                      hint_orig.aestronglyMeasurable).symm
                  · simp
                rw [hsplit1]
                exact sum_dite_lt hn_le
                  (fun t ↦ ∫ ω_ch, ‖c.txSignal (eSplit.symm (v_rem, v_pad), ω_ch) u t‖ ^ 2 ∂ν)
      rw [hsum_rem]
      calc
        avgE u v_pad ≤ 2 * (K : ℝ) * (n : ℝ) * P := hE_pad u
        _ = ((2 * K * n : ℕ) : ℝ) * P := by push_cast; ring
  · refine le_trans ?_ hErr_pad
    rw [c_rem.errorProb_def, shuffleSampleMeasure_def]
    let ν2 := (channelFadingMeasure K (2 * K * n) μ).prod (channelNoiseMeasure K (2 * K * n))
    have hrx_eq : ∀ (v_rem : V_rem)
        (ω_ch : ChannelRealization K (2 * K * n) × (Fin (2 * K * n) → Fin K → ℂ)) (k : Fin K)
        (t : Fin n),
        c_rem.rxSignal (v_rem, ω_ch) k (ι t) =
          c.rxSignal (eSplit.symm (v_rem, v_pad), (projH ω_ch.1, projZ ω_ch.2)) k t := by
      intro v_rem ω_ch k t
      simp only [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply,
        MapReduceShuffleCode.txSignal_apply]
      congr 1
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      dsimp only [c_rem, ι, projH]
      split_ifs with hlt
      · rw [hlift_eq]
        rfl
      · exact False.elim (hlt t.2)
    have hset_meas :
        MeasurableSet
          {ω : V_rem × (ChannelRealization K (2 * K * n) × (Fin (2 * K * n) → Fin K → ℂ)) |
            ∃ (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
              c_rem.dec k p hp (localIvas assign ω.1 k) (c_rem.rxSignal ω k) ω.2.1 ≠
                ω.1 k p} := by
      have hset_eq :
          {ω : V_rem × (ChannelRealization K (2 * K * n) × (Fin (2 * K * n) → Fin K → ℂ)) |
            ∃ (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
              c_rem.dec k p hp (localIvas assign ω.1 k) (c_rem.rxSignal ω k) ω.2.1 ≠
                ω.1 k p} =
            ⋃ (v_rem : V_rem) (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
              ({v_rem} : Set V_rem) ×ˢ
                {ω_ch : ChannelRealization K (2 * K * n) × (Fin (2 * K * n) → Fin K → ℂ) |
                  c_rem.dec k p hp (localIvas assign v_rem k) (c_rem.rxSignal (v_rem, ω_ch) k)
                    ω_ch.1 ≠ v_rem k p} := by
        ext ⟨v0, ω_ch⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨k, p, hp, ha⟩
          exact ⟨v0, k, p, hp, rfl, ha⟩
        · rintro ⟨v_rem, k, p, hp, rfl, ha⟩
          exact ⟨k, p, hp, ha⟩
      rw [hset_eq]
      refine MeasurableSet.iUnion fun v_rem ↦ MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun hp ↦ ?_
      refine (measurableSet_singleton v_rem).prod ?_
      have hrx_m : Measurable
          (fun ω_ch : ChannelRealization K (2 * K * n) × (Fin (2 * K * n) → Fin K → ℂ) ↦
            c_rem.rxSignal (v_rem, ω_ch) k) := by
        have hsum :
            (fun ω_ch : ChannelRealization K (2 * K * n) × (Fin (2 * K * n) → Fin K → ℂ) ↦
                c_rem.rxSignal (v_rem, ω_ch) k) =
              fun ω_ch t ↦
                (∑ k' : {k' : Fin K // k' ≠ k},
                  ω_ch.1 t ⟨(k, k'.1), k'.2.symm⟩ *
                    c_rem.enc k'.1 (localIvas assign v_rem k'.1) ω_ch.1 t) + ω_ch.2 t k := by
          ext ω_ch t
          simp [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply,
            MapReduceShuffleCode.txSignal_apply]
        rw [hsum]
        refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
          Measurable.mul ?_ ?_) (by fun_prop)
        · fun_prop
        · exact ((measurable_pi_apply t).comp (c_rem.measurable_enc k'.1 _)).comp measurable_fst
      have hdec_m : Measurable
          (fun ω_ch : ChannelRealization K (2 * K * n) × (Fin (2 * K * n) → Fin K → ℂ) ↦
            c_rem.dec k p hp (localIvas assign v_rem k) (c_rem.rxSignal (v_rem, ω_ch) k)
              ω_ch.1) :=
        (c_rem.measurable_dec k p hp _).comp (hrx_m.prodMk measurable_fst)
      exact hdec_m (measurableSet_singleton (v_rem k p)).compl
    rw [measureReal_uniform_prod (ivaJointMeasure K M rem) ν2 hset_meas]
    refine Finset.sum_le_sum fun v_rem _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have hmap_err : err (eSplit.symm (v_rem, v_pad)) =
        ν2.real ((Prod.map projH projZ) ⁻¹' errSet (eSplit.symm (v_rem, v_pad))) := by
      dsimp only [err]
      rw [← hmap_ν, Measure.real, Measure.map_apply (hprojH_meas.prodMap hprojZ_meas)
        (herrSet_meas _)]
      rfl
    rw [hmap_err]
    refine measureReal_mono ?_
    rintro ω_ch ⟨k, p, hp, hne⟩
    refine ⟨k, p, hp, ?_⟩
    intro heq
    apply hne
    dsimp only
    ext j
    have hcon := congrArg (fun f : Fin (r * A_sub) → Bool ↦ f (eIdx (Sum.inl j))) heq
    dsimp only [Prod.map] at hcon
    have hdec_eq :
        c_rem.dec k p hp (localIvas assign v_rem k) (c_rem.rxSignal (v_rem, ω_ch) k) ω_ch.1 j =
          c.dec k p hp (localIvas assign (eSplit.symm (v_rem, v_pad)) k)
            (c.rxSignal (eSplit.symm (v_rem, v_pad), (projH ω_ch.1, projZ ω_ch.2)) k)
            (projH ω_ch.1) (eIdx (Sum.inl j)) := by
      dsimp only [c_rem]
      rw [hlift_eq]
      congr 2
      ext t
      exact hrx_eq v_rem ω_ch k t
    have hv_eq : (eSplit.symm (v_rem, v_pad)) k p (eIdx (Sum.inl j)) = v_rem k p j :=
      ivaSplitEquiv_symm_apply_inl hd v_rem v_pad k p j
    rw [hdec_eq, hcon, hv_eq]

end Papers.arxiv_2601_11844
