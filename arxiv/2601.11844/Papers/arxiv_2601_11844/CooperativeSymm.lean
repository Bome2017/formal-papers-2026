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

public import Papers.arxiv_2601_11844.ChannelNDTMonotonicity
public import Papers.arxiv_2601_11844.PrecodingAssignment

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Cooperative Code Permutations and Time-Slot Padding

Provides node-permutation equivariance and zero-padding constructions for `CoopBlockCode`:

1. **`permCoopBlockCode` & `permCoopBlockCode_satisfiesPower_and_errorProb`**: permutes nodes via
   `σ : Equiv.Perm (Fin K)` while preserving `channelFadingMeasure`, `channelNoiseMeasure`, power
   satisfaction, and joint error probability.
2. **`padCoopBlockCode` & `padCoopBlockCode_satisfiesPower_and_errorProb`**: zero-pads a
   blocklength-`n` `CoopBlockCode` to blocklength `q * n` (`1 ≤ q`), scaling down the average
   power budget from `P₀` to `P` whenever `P₀ ≤ q * P` while preserving error probability.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. Channel Permutation Invariance and `CoopBlockCode` Permutations -/

private def permOffDiag {K : ℕ} (σ : Equiv.Perm (Fin K)) : OffDiagPair K ≃ OffDiagPair K where
  toFun p := ⟨(σ p.1.1, σ p.1.2), fun h ↦ p.2 (σ.injective h)⟩
  invFun p := ⟨(σ.symm p.1.1, σ.symm p.1.2), fun h ↦ p.2 (σ.symm.injective h)⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma channelFadingMeasure_perm {K n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (σ : Equiv.Perm (Fin K)) :
    (channelFadingMeasure K n μ).map (fun (H : ChannelRealization K n) t p ↦
        H t (permOffDiag σ p)) =
      channelFadingMeasure K n μ := by
  let _ : IsProbabilityMeasure (complexFadingMeasure μ) := isProbabilityMeasure_complexFadingMeasure
  let _ : ∀ _ : Fin n, IsProbabilityMeasure
      (Measure.pi fun _ : OffDiagPair K ↦ complexFadingMeasure μ) := fun _ ↦ inferInstance
  let ρ : Measure (OffDiagPair K → ℂ) := Measure.pi fun _ : OffDiagPair K ↦ complexFadingMeasure μ
  have hrow :
      ρ.map (fun (f : OffDiagPair K → ℂ) p ↦ f (permOffDiag σ p)) = ρ := by
    have heq : (fun (f : OffDiagPair K → ℂ) p ↦ f (permOffDiag σ p)) =
        MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (permOffDiag σ).symm := by
      ext f p
      rw [MeasurableEquiv.coe_piCongrLeft]
      nth_rw 2 [← (permOffDiag σ).symm_apply_apply p]
      exact (Equiv.piCongrLeft_apply_apply (fun _ ↦ ℂ) (permOffDiag σ).symm f
        (permOffDiag σ p)).symm
    rw [heq]
    exact (measurePreserving_piCongrLeft (fun _ : OffDiagPair K ↦ complexFadingMeasure μ)
      (permOffDiag σ).symm).map_eq
  rw [channelFadingMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (H : ChannelRealization K n) t p ↦ H t (permOffDiag σ p)) :=
    Measurable.of_eval fun t ↦ Measurable.of_eval fun p ↦
      (measurable_pi_apply (permOffDiag σ p)).comp (measurable_pi_apply t)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun (H : ChannelRealization K n) t p ↦ H t (permOffDiag σ p)) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun t ↦ (fun f : OffDiagPair K → ℂ ↦ fun p ↦ f (permOffDiag σ p)) ⁻¹' s t := by
    ext H
    simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← Measure.map_apply (Measurable.of_eval fun p ↦ measurable_pi_apply (permOffDiag σ p)) (hs t),
    hrow]

private lemma channelNoiseMeasure_perm {K n : ℕ} (σ : Equiv.Perm (Fin K)) :
    (channelNoiseMeasure K n).map (fun (Z : Fin n → Fin K → ℂ) t k ↦ Z t (σ k)) =
      channelNoiseMeasure K n := by
  let ρ : Measure (Fin K → ℂ) := Measure.pi fun _ : Fin K ↦ stdComplexGaussian
  have hrow : ρ.map (fun (f : Fin K → ℂ) k ↦ f (σ k)) = ρ := by
    have heq : (fun (f : Fin K → ℂ) k ↦ f (σ k)) =
        MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) σ.symm := by
      ext f k
      rw [MeasurableEquiv.coe_piCongrLeft]
      nth_rw 2 [← σ.symm_apply_apply k]
      exact (Equiv.piCongrLeft_apply_apply (fun _ ↦ ℂ) σ.symm f (σ k)).symm
    rw [heq]
    exact (measurePreserving_piCongrLeft (fun _ : Fin K ↦ stdComplexGaussian) σ.symm).map_eq
  rw [channelNoiseMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (Z : Fin n → Fin K → ℂ) t k ↦ Z t (σ k)) :=
    Measurable.of_eval fun t ↦ Measurable.of_eval fun k ↦
      (measurable_pi_apply (σ k)).comp (measurable_pi_apply t)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun (Z : Fin n → Fin K → ℂ) t k ↦ Z t (σ k)) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun t ↦ (fun f : Fin K → ℂ ↦ fun k ↦ f (σ k)) ⁻¹' s t := by
    ext Z
    simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← Measure.map_apply (Measurable.of_eval fun k ↦ measurable_pi_apply (σ k)) (hs t), hrow]

/-- Permutation action of `Equiv.Perm (Fin K)` on cooperative message indices `(k, T)`. -/
@[expose]
def permCoopMsgIdx {K r : ℕ} (σ : Equiv.Perm (Fin K)) :
    CoopMsgIdx K r ≃ CoopMsgIdx K r where
  toFun m :=
    ⟨(σ m.1.1, m.1.2.image σ),
      mem_rSubsets_iff.mpr ((Finset.card_image_of_injective _ σ.injective).trans
        (mem_rSubsets_iff.mp m.2.1)),
      fun h ↦ by
        obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
        exact m.2.2 (σ.injective heq ▸ hx)⟩
  invFun m :=
    ⟨(σ.symm m.1.1, m.1.2.image σ.symm),
      mem_rSubsets_iff.mpr ((Finset.card_image_of_injective _ σ.symm.injective).trans
        (mem_rSubsets_iff.mp m.2.1)),
      fun h ↦ by
        obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
        exact m.2.2 (σ.symm.injective heq ▸ hx)⟩
  left_inv m := Subtype.ext (Prod.ext (σ.symm_apply_apply m.1.1) (by ext x; simp))
  right_inv m := Subtype.ext (Prod.ext (σ.apply_symm_apply m.1.1) (by ext x; simp))

@[simp]
lemma permCoopMsgIdx_fst {K r : ℕ} (σ : Equiv.Perm (Fin K)) (m : CoopMsgIdx K r) :
    (permCoopMsgIdx σ m).1.1 = σ m.1.1 := by
  rfl

@[simp]
lemma permCoopMsgIdx_snd {K r : ℕ} (σ : Equiv.Perm (Fin K)) (m : CoopMsgIdx K r) :
    (permCoopMsgIdx σ m).1.2 = m.1.2.image σ := by
  rfl

@[simp]
lemma permCoopMsgIdx_symm_fst {K r : ℕ} (σ : Equiv.Perm (Fin K)) (m : CoopMsgIdx K r) :
    ((permCoopMsgIdx σ).symm m).1.1 = σ.symm m.1.1 := by
  rfl

@[simp]
lemma permCoopMsgIdx_symm_snd {K r : ℕ} (σ : Equiv.Perm (Fin K)) (m : CoopMsgIdx K r) :
    ((permCoopMsgIdx σ).symm m).1.2 = m.1.2.image σ.symm := by
  rfl

lemma mem_permCoopMsgIdx_snd_iff {K r : ℕ} (σ : Equiv.Perm (Fin K))
    (m : CoopMsgIdx K r) (u : Fin K) :
    u ∈ (permCoopMsgIdx σ m).1.2 ↔ σ.symm u ∈ m.1.2 := by
  simp only [permCoopMsgIdx_snd, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [σ.symm_apply_apply] using hx
  · intro hx
    exact ⟨σ.symm u, hx, σ.apply_symm_apply u⟩

lemma permCoopMsgIdx_mul {K r : ℕ} (τ σ : Equiv.Perm (Fin K)) (m : CoopMsgIdx K r) :
    permCoopMsgIdx (τ * σ) m = permCoopMsgIdx τ (permCoopMsgIdx σ m) := by
  apply Subtype.ext
  apply Prod.ext
  · simp
  · ext x
    simp [Finset.mem_image]

lemma permCoopMsgIdx_symm_mul {K r : ℕ} (τ σ : Equiv.Perm (Fin K))
    (m : CoopMsgIdx K r) :
    (permCoopMsgIdx (τ * σ)).symm m =
      (permCoopMsgIdx σ).symm ((permCoopMsgIdx τ).symm m) := by
  rw [Equiv.symm_apply_eq, permCoopMsgIdx_mul]
  simp

private lemma coopMsgMeasure_perm {K r : ℕ} (L : CoopMsgIdx K r → ℕ) (hL : ∀ m, 1 ≤ L m)
    (σ : Equiv.Perm (Fin K)) :
    (coopMsgMeasure (fun m ↦ L ((permCoopMsgIdx σ).symm m)) (fun _ ↦ hL _)).map
        (fun (msg : ∀ m : CoopMsgIdx K r, Fin (L ((permCoopMsgIdx σ).symm m)))
            (m : CoopMsgIdx K r) ↦
          Fin.cast (congrArg L ((permCoopMsgIdx σ).symm_apply_apply m))
            (msg (permCoopMsgIdx σ m))) =
      coopMsgMeasure L hL := by
  let L' : CoopMsgIdx K r → ℕ := fun m ↦ L ((permCoopMsgIdx σ).symm m)
  let hL' : ∀ m, 1 ≤ L' m := fun m ↦ hL _
  have hval : ∀ {g : ∀ m, Fin (L' m)} {a b : CoopMsgIdx K r}, a = b → (g a).1 = (g b).1 := by
    rintro g a b rfl
    rfl
  have hval' : ∀ {g : ∀ m, Fin (L m)} {a b : CoopMsgIdx K r}, a = b → (g a).1 = (g b).1 := by
    rintro g a b rfl
    rfl
  let e : (∀ m, Fin (L' m)) ≃ (∀ m, Fin (L m)) :=
    { toFun := fun msg m ↦
        Fin.cast (congrArg L ((permCoopMsgIdx σ).symm_apply_apply m)) (msg (permCoopMsgIdx σ m))
      invFun := fun msg m ↦ msg ((permCoopMsgIdx σ).symm m)
      left_inv := fun msg ↦ funext fun m ↦ Fin.ext (hval ((permCoopMsgIdx σ).apply_symm_apply m))
      right_inv := fun msg ↦ funext fun m ↦
        Fin.ext (hval' ((permCoopMsgIdx σ).symm_apply_apply m)) }
  have hsing : ∀ msg : ∀ m, Fin (L m),
      ((coopMsgMeasure L' hL').map e) {msg} = coopMsgMeasure L hL {msg} := by
    intro msg
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton msg)]
    have hpre : e ⁻¹' ({msg} : Set _) = {e.symm msg} := by
      ext x
      simp [Equiv.eq_symm_apply]
    rw [hpre, coopMsgMeasure_def, coopMsgMeasure_def]
    have hs1 : ({e.symm msg} : Set _) = Set.univ.pi fun m ↦ {(e.symm msg) m} := by
      ext x; simp [Set.mem_pi, funext_iff]
    have hs2 : ({msg} : Set _) = Set.univ.pi fun m ↦ {msg m} := by
      ext x; simp [Set.mem_pi, funext_iff]
    rw [hs1, hs2, Measure.pi_pi, Measure.pi_pi]
    have hterm : ∀ m : CoopMsgIdx K r,
        (@PMF.uniformFintype (Fin (L' m)) inferInstance ⟨⟨0, hL' m⟩⟩).toMeasure {(e.symm msg) m} =
          (L' m : ℝ≥0∞)⁻¹ := by
      intro m
      let _ : Nonempty (Fin (L' m)) := ⟨⟨0, hL' m⟩⟩
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_fin]
    have hterm2 : ∀ m : CoopMsgIdx K r,
        (@PMF.uniformFintype (Fin (L m)) inferInstance ⟨⟨0, hL m⟩⟩).toMeasure {msg m} =
          (L m : ℝ≥0∞)⁻¹ := by
      intro m
      let _ : Nonempty (Fin (L m)) := ⟨⟨0, hL m⟩⟩
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_fin]
    simp_rw [hterm, hterm2]
    exact (permCoopMsgIdx σ).symm.prod_comp (fun m ↦ (L m : ℝ≥0∞)⁻¹)
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ hsing x

/-- Permuted cooperative block code obtained by relabelling nodes via `σ : Equiv.Perm (Fin K)`. -/
def permCoopBlockCode {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L) (σ : Equiv.Perm (Fin K)) :
    CoopBlockCode K r n (fun m ↦ L ((permCoopMsgIdx σ).symm m)) where
  enc u loc H t :=
    code.enc (σ.symm u)
      (fun m ↦
        have hm' : u ∈ (permCoopMsgIdx σ m.1).1.2 :=
          (mem_permCoopMsgIdx_snd_iff σ m.1 u).mpr m.2
        Fin.cast (congrArg L ((permCoopMsgIdx σ).symm_apply_apply m.1))
          (loc ⟨permCoopMsgIdx σ m.1, hm'⟩))
      (fun s p ↦ H s (permOffDiag σ p)) t
  measurable_enc u _ := by
    refine ((code.measurable_enc (σ.symm u) _).comp ?_)
    exact Measurable.of_eval fun s ↦ Measurable.of_eval fun p ↦
      (measurable_pi_apply (permOffDiag σ p)).comp (measurable_pi_apply s)
  dec m loc Y H :=
    code.dec ((permCoopMsgIdx σ).symm m)
      (fun m' ↦
        have hm' : m.1.1 ∈ (permCoopMsgIdx σ m'.1).1.2 := by
          rw [mem_permCoopMsgIdx_snd_iff]
          exact m'.2
        Fin.cast (congrArg L ((permCoopMsgIdx σ).symm_apply_apply m'.1))
          (loc ⟨permCoopMsgIdx σ m'.1, hm'⟩))
      Y (fun s p ↦ H s (permOffDiag σ p))
  measurable_dec m _ := by
    have hmH1 :
        Measurable (fun H : ChannelRealization K n ↦ fun s p ↦ H s (permOffDiag σ p)) :=
      Measurable.of_eval fun s ↦ Measurable.of_eval fun p ↦
        (measurable_pi_apply (permOffDiag σ p)).comp (measurable_pi_apply s)
    exact (code.measurable_dec ((permCoopMsgIdx σ).symm m) _).comp
      (measurable_fst.prodMk (hmH1.comp measurable_snd))

lemma permCoopBlockCode_satisfiesPower_and_errorProb {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (hL : ∀ m, 1 ≤ L m) (code : CoopBlockCode K r n L) (σ : Equiv.Perm (Fin K))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : ℝ} (hPow : code.SatisfiesPower hL μ P) :
    (permCoopBlockCode code σ).SatisfiesPower (fun _ ↦ hL _) μ P ∧
      (permCoopBlockCode code σ).errorProb (fun _ ↦ hL _) μ = code.errorProb hL μ := by
  let L' : CoopMsgIdx K r → ℕ := fun m ↦ L ((permCoopMsgIdx σ).symm m)
  let hL' : ∀ m, 1 ≤ L' m := fun m ↦ hL _
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  let _ : IsProbabilityMeasure (coopSampleMeasure n L hL μ) :=
    isProbabilityMeasure_coopSampleMeasure n L hL
  let _ : IsProbabilityMeasure (coopSampleMeasure n L' hL' μ) :=
    isProbabilityMeasure_coopSampleMeasure n L' hL'
  let mapMsg : (∀ m, Fin (L' m)) → (∀ m, Fin (L m)) :=
    fun msg m ↦
      Fin.cast (congrArg L ((permCoopMsgIdx σ).symm_apply_apply m)) (msg (permCoopMsgIdx σ m))
  let mapH : ChannelRealization K n → ChannelRealization K n :=
    fun H s p ↦ H s (permOffDiag σ p)
  let mapZ : (Fin n → Fin K → ℂ) → (Fin n → Fin K → ℂ) :=
    fun Z s k ↦ Z s (σ k)
  let Φ :
      ((∀ m, Fin (L' m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) →
      ((∀ m, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
    Prod.map mapMsg (Prod.map mapH mapZ)
  have hmapH_m : Measurable mapH :=
    Measurable.of_eval fun s ↦ Measurable.of_eval fun p ↦
      (measurable_pi_apply (permOffDiag σ p)).comp (measurable_pi_apply s)
  have hmapZ_m : Measurable mapZ :=
    Measurable.of_eval fun s ↦ Measurable.of_eval fun k ↦
      (measurable_pi_apply (σ k)).comp (measurable_pi_apply s)
  have hΦ_meas : Measurable Φ := Measurable.of_discrete.prodMap (hmapH_m.prodMap hmapZ_m)
  have hΦ_map :
      (coopSampleMeasure n L' hL' μ).map Φ = coopSampleMeasure n L hL μ := by
    rw [coopSampleMeasure_def, coopSampleMeasure_def,
      ← Measure.map_prod_map _ _ Measurable.of_discrete (hmapH_m.prodMap hmapZ_m),
      ← Measure.map_prod_map _ _ hmapH_m hmapZ_m,
      coopMsgMeasure_perm L hL σ, channelFadingMeasure_perm σ, channelNoiseMeasure_perm σ]
  have htx : ∀ ω (u : Fin K),
      (permCoopBlockCode code σ).txSignal ω u = code.txSignal (Φ ω) (σ.symm u) := by
    intro ω u
    rw [CoopBlockCode.txSignal_apply, CoopBlockCode.txSignal_apply]
    dsimp only [permCoopBlockCode, Φ, mapMsg, mapH]
    rfl
  have hrx : ∀ ω (k : Fin K),
      (permCoopBlockCode code σ).rxSignal ω k = code.rxSignal (Φ ω) (σ.symm k) := by
    intro ω k
    ext s
    simp only [CoopBlockCode.rxSignal_apply, channelOutput_apply]
    have hsum :
        (∑ k' : {k' : Fin K // k' ≠ k},
            ω.2.1 s ⟨(k, k'.1), k'.2.symm⟩ * (permCoopBlockCode code σ).txSignal ω k'.1 s) =
          ∑ j' : {j' : Fin K // j' ≠ σ.symm k},
            (Φ ω).2.1 s ⟨(σ.symm k, j'.1), j'.2.symm⟩ * code.txSignal (Φ ω) j'.1 s := by
      let e : {k' : Fin K // k' ≠ k} ≃ {j' : Fin K // j' ≠ σ.symm k} :=
        { toFun := fun k' ↦ ⟨σ.symm k'.1, fun h ↦ k'.2 (by
            have h' := congrArg σ h
            rwa [σ.apply_symm_apply, σ.apply_symm_apply] at h')⟩
          invFun := fun j' ↦ ⟨σ j'.1, fun h ↦ j'.2 (by
            have h' := congrArg σ.symm h
            simpa [σ.symm_apply_apply] using h')⟩
          left_inv := fun k' ↦ Subtype.ext (σ.apply_symm_apply k'.1)
          right_inv := fun j' ↦ Subtype.ext (σ.symm_apply_apply j'.1) }
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hH_eq :
          ω.2.1 s ⟨(k, (e.symm j').1), (e.symm j').2.symm⟩ =
            (Φ ω).2.1 s ⟨(σ.symm k, j'.1), j'.2.symm⟩ := by
        dsimp only [Φ, mapH, permOffDiag, e]
        exact congrArg (ω.2.1 s) (Subtype.ext (Prod.ext (σ.apply_symm_apply k).symm rfl))
      have he1 : (e.symm j').1 = σ j'.1 := rfl
      rw [hH_eq, he1, htx ω (σ j'.1), σ.symm_apply_apply]
    have hZ : ω.2.2 s k = (Φ ω).2.2 s (σ.symm k) := by
      dsimp only [Φ, mapZ]
      exact congrArg (ω.2.2 s) (σ.apply_symm_apply k).symm
    rw [hsum, hZ]
  have hP := (code.satisfiesPower_iff hL μ P).mp hPow
  constructor
  · rw [CoopBlockCode.satisfiesPower_iff]
    refine ⟨hP.1, fun u t ↦ ?_, fun u ↦ ?_⟩
    · have hcomp :
          (fun ω ↦ ‖(permCoopBlockCode code σ).txSignal ω u t‖ ^ 2) =
            (fun ω' ↦ ‖code.txSignal ω' (σ.symm u) t‖ ^ 2) ∘ Φ := by
        ext ω
        exact congrArg (fun z ↦ ‖z t‖ ^ 2) (htx ω u)
      rw [hcomp]
      have hi := hP.2.1 (σ.symm u) t
      rw [← hΦ_map] at hi
      exact (integrable_map_measure hi.aestronglyMeasurable hΦ_meas.aemeasurable).mp hi
    · calc
        ∑ t : Fin n, ∫ ω, ‖(permCoopBlockCode code σ).txSignal ω u t‖ ^ 2
            ∂coopSampleMeasure n L' hL' μ
            = ∑ t : Fin n, ∫ ω', ‖code.txSignal ω' (σ.symm u) t‖ ^ 2
                ∂coopSampleMeasure n L hL μ := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              have hi := hP.2.1 (σ.symm u) t
              rw [← hΦ_map] at hi ⊢
              rw [integral_map hΦ_meas.aemeasurable hi.aestronglyMeasurable]
              refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
              exact congrArg (fun z ↦ ‖z t‖ ^ 2) (htx ω u)
        _ ≤ (n : ℝ) * P := hP.2.2 (σ.symm u)
  · rw [CoopBlockCode.errorProb_def, CoopBlockCode.errorProb_def, ← hΦ_map]
    let E : Set ((∀ m, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
      {ω' | ∃ m : CoopMsgIdx K r,
        code.dec m (fun m' ↦ ω'.1 m'.1) (code.rxSignal ω' m.1.1) ω'.2.1 ≠ ω'.1 m}
    have hE_meas : MeasurableSet E := by
      have heq :
          E = ⋃ (msg : ∀ m, Fin (L m)) (m : CoopMsgIdx K r),
            ({msg} : Set _) ×ˢ
              {p : ChannelRealization K n × (Fin n → Fin K → ℂ) |
                code.dec m (fun m' ↦ msg m'.1) (code.rxSignal (msg, p) m.1.1) p.1 ≠ msg m} := by
        ext ⟨msg0, p0⟩
        simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨m, hm⟩; exact ⟨msg0, m, rfl, hm⟩
        · rintro ⟨msg, m, rfl, hm⟩; exact ⟨m, hm⟩
      rw [heq]
      refine MeasurableSet.iUnion fun msg ↦ MeasurableSet.iUnion fun m ↦ ?_
      refine (measurableSet_singleton msg).prod ?_
      have hrx_m : Measurable (fun p : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
          code.rxSignal (msg, p) m.1.1) := by
        have hsum :
            (fun p : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
                code.rxSignal (msg, p) m.1.1) =
              fun p t ↦
                (∑ k' : {k' : Fin K // k' ≠ m.1.1},
                  p.1 t ⟨(m.1.1, k'.1), k'.2.symm⟩ *
                    code.enc k'.1 (fun m' ↦ msg m'.1) p.1 t) + p.2 t m.1.1 := by
          ext p t
          simp [CoopBlockCode.rxSignal_apply, channelOutput_apply, CoopBlockCode.txSignal_apply]
        rw [hsum]
        refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
          Measurable.mul ?_ ?_) (by fun_prop)
        · fun_prop
        · exact ((measurable_pi_apply t).comp (code.measurable_enc k'.1 _)).comp measurable_fst
      exact ((code.measurable_dec m _).comp (hrx_m.prodMk measurable_fst))
        (measurableSet_singleton (msg m)).compl
    have hdec_val : ∀ {m₁ m₂ : CoopMsgIdx K r} (_hm : m₁ = m₂)
        (loc₁ : ∀ m' : {m' : CoopMsgIdx K r // m₁.1.1 ∈ m'.1.2}, Fin (L m'.1))
        (loc₂ : ∀ m' : {m' : CoopMsgIdx K r // m₂.1.1 ∈ m'.1.2}, Fin (L m'.1))
        (_hloc : ∀ m' h₁ h₂, (loc₁ ⟨m', h₁⟩).1 = (loc₂ ⟨m', h₂⟩).1)
        {Y₁ Y₂ : Fin n → ℂ} (_hY : Y₁ = Y₂) {H₁ H₂ : ChannelRealization K n} (_hH : H₁ = H₂),
        (code.dec m₁ loc₁ Y₁ H₁).1 = (code.dec m₂ loc₂ Y₂ H₂).1 := by
      rintro m₁ m₂ rfl loc₁ loc₂ hloc Y₁ Y₂ rfl H₁ H₂ rfl
      have hloc_eq : loc₁ = loc₂ := funext fun ⟨m', h'⟩ ↦ Fin.ext (hloc m' h' h')
      rw [hloc_eq]
    rw [Measure.real, Measure.real, Measure.map_apply hΦ_meas hE_meas]
    congr 2
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨(permCoopMsgIdx σ).symm m, ?_⟩
      intro heq
      apply hm
      have hrx_m :
          (permCoopBlockCode code σ).rxSignal ω m.1.1 =
            code.rxSignal (Φ ω) ((permCoopMsgIdx σ).symm m).1.1 := by
        rw [hrx ω m.1.1, permCoopMsgIdx_symm_fst]
      have hv := hdec_val (m₁ := (permCoopMsgIdx σ).symm m) (m₂ := (permCoopMsgIdx σ).symm m) rfl
        (fun m' ↦ Fin.cast (congrArg L ((permCoopMsgIdx σ).symm_apply_apply m'.1))
          (ω.1 (permCoopMsgIdx σ m'.1)))
        (fun m' ↦ (Φ ω).1 m'.1) (fun _ _ _ ↦ rfl) hrx_m
        (H₁ := (Φ ω).2.1) (H₂ := (Φ ω).2.1) rfl
      have hmsg_eq : ((Φ ω).1 ((permCoopMsgIdx σ).symm m)).1 = (ω.1 m).1 := by
        change (ω.1 (permCoopMsgIdx σ ((permCoopMsgIdx σ).symm m))).1 = (ω.1 m).1
        rw [(permCoopMsgIdx σ).apply_symm_apply m]
      exact Fin.ext (hv.trans ((congrArg Fin.val heq).trans hmsg_eq))
    · rintro ⟨m0, hm0⟩
      refine ⟨permCoopMsgIdx σ m0, ?_⟩
      intro heq
      apply hm0
      have hrx_m := hrx ω (permCoopMsgIdx σ m0).1.1
      have hrx_m' :
          (permCoopBlockCode code σ).rxSignal ω (permCoopMsgIdx σ m0).1.1 =
            code.rxSignal (Φ ω) m0.1.1 := by
        rw [hrx_m]
        exact congrArg (code.rxSignal (Φ ω)) (σ.symm_apply_apply m0.1.1)
      have hv := hdec_val (m₁ := (permCoopMsgIdx σ).symm (permCoopMsgIdx σ m0)) (m₂ := m0)
        ((permCoopMsgIdx σ).symm_apply_apply m0)
        (fun m' ↦ Fin.cast (congrArg L ((permCoopMsgIdx σ).symm_apply_apply m'.1))
          (ω.1 (permCoopMsgIdx σ m'.1)))
        (fun m' ↦ (Φ ω).1 m'.1) (fun _ _ _ ↦ rfl) hrx_m'
        (H₁ := (Φ ω).2.1) (H₂ := (Φ ω).2.1) rfl
      have hval := congrArg Fin.val heq
      exact Fin.ext (hv.symm.trans hval)

/-! ### 2. Indexed Concatenation of `CoopBlockCode`s and Padding -/

private def padSlotEmb (n q : ℕ) (hq : 1 ≤ q) : Fin n ↪ Fin (q * n) :=
  ⟨fun s ↦ ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_mul_of_pos_left n hq)⟩,
    fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

/-- Zero-padded version of a `CoopBlockCode` stretching blocklength `n` to `q * n` (`1 ≤ q`). -/
def padCoopBlockCode {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L) {q : ℕ} (hq : 1 ≤ q) :
    CoopBlockCode K r (q * n) L where
  enc u loc H t :=
    if ht : t.1 < n then code.enc u loc (fun s ↦ H (padSlotEmb n q hq s)) ⟨t.1, ht⟩ else 0
  measurable_enc u _ := by
    refine Measurable.of_eval fun t ↦ ?_
    split_ifs with ht
    · exact ((measurable_pi_apply ⟨t.1, ht⟩).comp (code.measurable_enc u _)).comp
        (Measurable.of_eval fun s ↦ measurable_pi_apply (padSlotEmb n q hq s))
    · exact measurable_const
  dec m loc Y H :=
    code.dec m loc (fun s ↦ Y (padSlotEmb n q hq s)) (fun s ↦ H (padSlotEmb n q hq s))
  measurable_dec m _ := by
    have hm :
        Measurable (fun q0 : (Fin (q * n) → ℂ) × ChannelRealization K (q * n) ↦
          ((fun s ↦ q0.1 (padSlotEmb n q hq s)), (fun s ↦ q0.2 (padSlotEmb n q hq s)))) :=
      (Measurable.of_eval fun s ↦
          (measurable_pi_apply (padSlotEmb n q hq s)).comp measurable_fst).prodMk
        (Measurable.of_eval fun s ↦
          (measurable_pi_apply (padSlotEmb n q hq s)).comp measurable_snd)
    exact (code.measurable_dec m _).comp hm

lemma padCoopBlockCode_satisfiesPower_and_errorProb {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (hL : ∀ m, 1 ≤ L m) (code : CoopBlockCode K r n L) {q : ℕ} (hq : 1 ≤ q)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {P₀ P : ℝ} (hP : 0 ≤ P)
    (hPow : code.SatisfiesPower hL μ P₀) (hP_le : P₀ ≤ (q : ℝ) * P) :
    (padCoopBlockCode code hq).SatisfiesPower hL μ P ∧
      (padCoopBlockCode code hq).errorProb hL μ = code.errorProb hL μ := by
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  let _ : IsProbabilityMeasure (channelFadingMeasure K (q * n) μ) :=
    isProbabilityMeasure_channelFadingMeasure K (q * n)
  let _ : IsProbabilityMeasure (coopSampleMeasure n L hL μ) :=
    isProbabilityMeasure_coopSampleMeasure n L hL
  let _ : IsProbabilityMeasure (coopSampleMeasure (q * n) L hL μ) :=
    isProbabilityMeasure_coopSampleMeasure (q * n) L hL
  let ι := padSlotEmb n q hq
  let projH : ChannelRealization K (q * n) → ChannelRealization K n := fun H s ↦ H (ι s)
  let projZ : (Fin (q * n) → Fin K → ℂ) → (Fin n → Fin K → ℂ) := fun Z s ↦ Z (ι s)
  let mapΦ :
      ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K (q * n) ×
        (Fin (q * n) → Fin K → ℂ)) →
      ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
    Prod.map id (Prod.map projH projZ)
  have hprojH_m : Measurable projH := Measurable.of_eval fun s ↦ measurable_pi_apply (ι s)
  have hprojZ_m : Measurable projZ := Measurable.of_eval fun s ↦ measurable_pi_apply (ι s)
  have hmap_m : Measurable mapΦ := measurable_id.prodMap (hprojH_m.prodMap hprojZ_m)
  have hmap_eq : (coopSampleMeasure (q * n) L hL μ).map mapΦ = coopSampleMeasure n L hL μ := by
    rw [coopSampleMeasure_def, coopSampleMeasure_def,
      ← Measure.map_prod_map _ _ measurable_id (hprojH_m.prodMap hprojZ_m),
      ← Measure.map_prod_map _ _ hprojH_m hprojZ_m,
      Measure.map_id, channelFadingMeasure_map_emb ι, channelNoiseMeasure_map_emb ι]
  have hP0 := (code.satisfiesPower_iff hL μ P₀).mp hPow
  have htx_eq : ∀ ω u (t : Fin (q * n)),
      (padCoopBlockCode code hq).txSignal ω u t =
        if ht : t.1 < n then code.txSignal (mapΦ ω) u ⟨t.1, ht⟩ else 0 := by
    intro ω u t
    rw [CoopBlockCode.txSignal_apply]
    dsimp only [padCoopBlockCode]
    split_ifs with ht
    · rw [CoopBlockCode.txSignal_apply]
      rfl
    · rfl
  constructor
  · rw [CoopBlockCode.satisfiesPower_iff]
    refine ⟨hP, fun u t ↦ ?_, fun u ↦ ?_⟩
    · simp_rw [htx_eq]
      split_ifs with ht
      · have hcomp :
            (fun ω ↦ ‖code.txSignal (mapΦ ω) u ⟨t.1, ht⟩‖ ^ 2) =
              (fun ω' ↦ ‖code.txSignal ω' u ⟨t.1, ht⟩‖ ^ 2) ∘ mapΦ := rfl
        rw [hcomp]
        have hi := hP0.2.1 u ⟨t.1, ht⟩
        rw [← hmap_eq] at hi
        exact (integrable_map_measure hi.aestronglyMeasurable hmap_m.aemeasurable).mp hi
      · simp
    · have hsum_eq :
          (∑ t : Fin (q * n), ∫ ω, ‖(padCoopBlockCode code hq).txSignal ω u t‖ ^ 2
              ∂coopSampleMeasure (q * n) L hL μ) =
            ∑ s : Fin n, ∫ ω', ‖code.txSignal ω' u s‖ ^ 2 ∂coopSampleMeasure n L hL μ := by
        have hterm : ∀ t : Fin (q * n),
            (∫ ω, ‖(padCoopBlockCode code hq).txSignal ω u t‖ ^ 2
                ∂coopSampleMeasure (q * n) L hL μ) =
              if ht : t.1 < n then
                ∫ ω', ‖code.txSignal ω' u ⟨t.1, ht⟩‖ ^ 2 ∂coopSampleMeasure n L hL μ
              else 0 := by
          intro t
          simp_rw [htx_eq]
          split_ifs with ht
          · have hi := hP0.2.1 u ⟨t.1, ht⟩
            rw [← hmap_eq] at hi ⊢
            exact (integral_map hmap_m.aemeasurable hi.aestronglyMeasurable).symm
          · simp
        simp_rw [hterm]
        let g : Fin (q * n) → ℝ := fun t ↦
          if ht : t.1 < n then
            ∫ ω', ‖code.txSignal ω' u ⟨t.1, ht⟩‖ ^ 2 ∂coopSampleMeasure n L hL μ
          else 0
        change (∑ t : Fin (q * n), g t) = _
        have hle : n ≤ q * n := Nat.le_mul_of_pos_left n hq
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image ι Finset.univ))]
        · rw [Finset.sum_image (fun a _ b _ h ↦ ι.injective h)]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp [g, ι, padSlotEmb]
          split_ifs with hs
          · rfl
          · exact False.elim (hs s.2)
        · intro t _ ht
          dsimp [g]
          split_ifs with hlt
          · exact False.elim (ht (Finset.mem_image.mpr ⟨⟨t.1, hlt⟩, Finset.mem_univ _, rfl⟩))
          · rfl
      rw [hsum_eq]
      calc
        ∑ s : Fin n, ∫ ω', ‖code.txSignal ω' u s‖ ^ 2 ∂coopSampleMeasure n L hL μ
            ≤ (n : ℝ) * P₀ := hP0.2.2 u
        _ ≤ (n : ℝ) * ((q : ℝ) * P) := mul_le_mul_of_nonneg_left hP_le (Nat.cast_nonneg n)
        _ = ((q * n : ℕ) : ℝ) * P := by push_cast; ring
  · rw [CoopBlockCode.errorProb_def, CoopBlockCode.errorProb_def, ← hmap_eq]
    let E : Set ((∀ m, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
      {ω' | ∃ m : CoopMsgIdx K r,
        code.dec m (fun m' ↦ ω'.1 m'.1) (code.rxSignal ω' m.1.1) ω'.2.1 ≠ ω'.1 m}
    have hE_meas : MeasurableSet E := by
      have heq :
          E = ⋃ (msg : ∀ m, Fin (L m)) (m : CoopMsgIdx K r),
            ({msg} : Set _) ×ˢ
              {p : ChannelRealization K n × (Fin n → Fin K → ℂ) |
                code.dec m (fun m' ↦ msg m'.1) (code.rxSignal (msg, p) m.1.1) p.1 ≠ msg m} := by
        ext ⟨msg0, p0⟩
        simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨m, hm⟩; exact ⟨msg0, m, rfl, hm⟩
        · rintro ⟨msg, m, rfl, hm⟩; exact ⟨m, hm⟩
      rw [heq]
      refine MeasurableSet.iUnion fun msg ↦ MeasurableSet.iUnion fun m ↦ ?_
      refine (measurableSet_singleton msg).prod ?_
      have hrx_m : Measurable (fun p : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
          code.rxSignal (msg, p) m.1.1) := by
        have hsum :
            (fun p : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
                code.rxSignal (msg, p) m.1.1) =
              fun p t ↦
                (∑ k' : {k' : Fin K // k' ≠ m.1.1},
                  p.1 t ⟨(m.1.1, k'.1), k'.2.symm⟩ *
                    code.enc k'.1 (fun m' ↦ msg m'.1) p.1 t) + p.2 t m.1.1 := by
          ext p t
          simp [CoopBlockCode.rxSignal_apply, channelOutput_apply, CoopBlockCode.txSignal_apply]
        rw [hsum]
        refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
          Measurable.mul ?_ ?_) (by fun_prop)
        · fun_prop
        · exact ((measurable_pi_apply t).comp (code.measurable_enc k'.1 _)).comp measurable_fst
      exact ((code.measurable_dec m _).comp (hrx_m.prodMk measurable_fst))
        (measurableSet_singleton (msg m)).compl
    rw [Measure.real, Measure.real, Measure.map_apply hmap_m hE_meas]
    congr 2
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
    have hrx : ∀ (k : Fin K) (s : Fin n),
        (padCoopBlockCode code hq).rxSignal ω k (ι s) = code.rxSignal (mapΦ ω) k s := by
      intro k s
      simp only [CoopBlockCode.rxSignal_apply, channelOutput_apply, htx_eq]
      congr 1
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      have hlt : (ι s).1 < n := s.2
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨(ι s).1, hlt⟩ : Fin n) = s := Fin.ext rfl
      rw [hfin]
      rfl
    refine exists_congr fun m ↦ ?_
    have hrx_eq :
        (fun s ↦ (padCoopBlockCode code hq).rxSignal ω m.1.1 (ι s)) =
          code.rxSignal (mapΦ ω) m.1.1 :=
      funext fun s ↦ hrx m.1.1 s
    have hdec_eq :
        (padCoopBlockCode code hq).dec m (fun m' ↦ ω.1 m'.1)
            ((padCoopBlockCode code hq).rxSignal ω m.1.1) ω.2.1 =
          code.dec m (fun m' ↦ (mapΦ ω).1 m'.1) (code.rxSignal (mapΦ ω) m.1.1) (mapΦ ω).2.1 := by
      dsimp only [padCoopBlockCode]
      exact congrArg (fun Y ↦ code.dec m (fun m' ↦ ω.1 m'.1) Y (projH ω.2.1)) hrx_eq
    rw [hdec_eq]
    rfl

end Papers.arxiv_2601_11844
