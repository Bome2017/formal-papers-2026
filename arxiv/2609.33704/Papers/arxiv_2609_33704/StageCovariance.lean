module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, "Non-Adaptive Learning of Sparse
   Erdős--Rényi Graphs via Affine Splitting", arXiv:2609.33704 (v1),
   https://arxiv.org/abs/2609.33704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_33704.OneStage

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Basic

/-!
# Stage Product Bound, Pairwise Covariance, and Moment Bounds (`arXiv:2609.33704v1`)

Formalization of the product bound on the separation event, pairwise retention covariance bound,
and stagewise non-defective mean and variance bounds from Hoang Ta, *Non-Adaptive Learning of
Sparse Erdős--Rényi Graphs via Affine Splitting* (`arXiv:2609.33704v1`), under standard Lean
axioms:

1. **Product bound on the separation event**: `prob_retention_inter_separation_le`, proving
   $\mathbb{P}[\mathcal{E}_e \cap \mathcal{E}_f \cap \Omega_{ef}] \le q_e q_f$ by conditioning on
   special block coefficients and first-test memberships.
2. **Covariance and stagewise moment bounds**: `covariance_retentionInd_le`,
   `stage_nondefective_mean_le`, and `stage_nondefective_variance_le`.

## Main declarations

- `Papers.arxiv_2609_33704.prob_retention_inter_separation_le`
- `Papers.arxiv_2609_33704.covariance_retentionInd_le`
- `Papers.arxiv_2609_33704.stage_nondefective_mean_le`
- `Papers.arxiv_2609_33704.stage_nondefective_variance_le`

## Source correspondence

- `\label{prop:product}`, `\label{app:product}`:
  `prob_retention_inter_separation_le`.
- `\label{lem:covariance}`, `\label{eq:cov}`: `covariance_retentionInd_le`.
- `\label{cor:moments}`, `\label{eq:stage-var}`:
  `stage_nondefective_mean_le`, `stage_nondefective_variance_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2609_33704

/-! ### Product Bound on the Separation Event -/

private lemma prime_pos'' (p : ℕ) [hp : Fact (Nat.Prime p)] : 0 < p := hp.out.pos

private lemma measureReal_inter_cond' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (C B : Set Ω) (hC : MeasurableSet C) (hC0 : P C ≠ 0) :
    P.real (C ∩ B) = P.real C * (P[| C]).real B := by
  rw [Measure.real_def, Measure.real_def, Measure.real_def, ← ENNReal.toReal_mul]
  congr 1
  rw [cond_apply hC, ← mul_assoc, ENNReal.mul_inv_cancel hC0 (measure_ne_top P C), one_mul]

private lemma edgeQueryFinset_mono_finset {V : Type*} (G : SimpleGraph V)
    {S S' : Finset V} (hSS' : S ⊆ S') :
    edgeQueryFinset G S ≤ edgeQueryFinset G S' := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeQueryFinset_le_one G S) with h0 | h1
  · rw [h0]
    exact Nat.zero_le _
  · obtain ⟨x, hx, y, hy, hxy⟩ := (edgeQueryFinset_eq_one_iff G S).mp h1
    rw [h1, (edgeQueryFinset_eq_one_iff G S').mpr ⟨x, hSS' hx, y, hSS' hy, hxy⟩]

private def evalPairEquiv (p : ℕ) [Fact (Nat.Prime p)] (r₁ r₂ : ZMod p) (hr : r₁ ≠ r₂) :
    (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun ab := (ab.1 * r₁ + ab.2, ab.1 * r₂ + ab.2)
  invFun ss :=
    let a := (ss.1 - ss.2) * (r₁ - r₂)⁻¹
    (a, ss.1 - a * r₁)
  left_inv ab := by
    rcases ab with ⟨a, b⟩
    have hsub : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
    have ha : ((a * r₁ + b) - (a * r₂ + b)) * (r₁ - r₂)⁻¹ = a := by
      calc ((a * r₁ + b) - (a * r₂ + b)) * (r₁ - r₂)⁻¹
          = a * ((r₁ - r₂) * (r₁ - r₂)⁻¹) := by ring
        _ = a := by rw [mul_inv_cancel₀ hsub, mul_one]
    ext
    · exact ha
    · dsimp only
      rw [ha]
      ring
  right_inv ss := by
    rcases ss with ⟨s₁, s₂⟩
    have hsub : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
    ext
    · dsimp only
      ring
    · dsimp only
      calc ((s₁ - s₂) * (r₁ - r₂)⁻¹) * r₂ + (s₁ - ((s₁ - s₂) * (r₁ - r₂)⁻¹) * r₁)
          = s₁ - (s₁ - s₂) * ((r₁ - r₂) * (r₁ - r₂)⁻¹) := by ring
        _ = s₂ := by rw [mul_inv_cancel₀ hsub, mul_one]; ring

private lemma measureReal_affineFamily_eq_card (g p : ℕ) [Fact (Nat.Prime p)]
    (S : Set (AffineFamily g p)) [DecidablePred (· ∈ S)] :
    (affineFamilyMeasure g p).real S =
      ((Finset.univ.filter (· ∈ S)).card : ℝ) / ((p : ℝ) ^ (2 * g)) := by
  classical
  rw [affineFamilyMeasure_def, Measure.real_def, Measure.uniformOfFinset_apply, Finset.card_univ,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_mul]
  congr 1
  · congr 1
    exact congrArg Finset.card (by ext x; simp)
  · ring

private lemma prob_retention_inter_separation_le_aux {m : ℕ} {kbar : ℝ} {j p : ℕ}
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m)))
    {u v u' v' : Fin (numBlocks kbar j)} (huv : u ≠ v) (huv' : u' ≠ v') :
    (affineFamilyMeasure (numBlocks kbar j) p).real
        (retentionEvent m kbar j p G s(u, v) ∩ retentionEvent m kbar j p G s(u', v') ∩
          separationEvent (numBlocks kbar j) p s(u, v) s(u', v')) ≤
      retentionProb m kbar j p G s(u, v) * retentionProb m kbar j p G s(u', v') := by
  classical
  let g := numBlocks kbar j
  let P := affineFamilyMeasure g p
  let E_e := retentionEvent m kbar j p G s(u, v)
  let E_f := retentionEvent m kbar j p G s(u', v')
  let Ω_ef := separationEvent g p s(u, v) s(u', v')
  let S_sp : Finset (Fin g) := {u, v} ∪ {u', v'}
  let R₀ : Finset (Fin g) := Finset.univ \ S_sp
  let D : Finset (Fin g) := {u, v} \ {u', v'}
  have huS : u ∈ S_sp := Finset.mem_union_left _ (Finset.mem_insert_self u {v})
  have hvS : v ∈ S_sp :=
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hu'S : u' ∈ S_sp := Finset.mem_union_right _ (Finset.mem_insert_self u' {v'})
  have hv'S : v' ∈ S_sp :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
  let restrictSp : AffineFamily g p → (S_sp → ZMod p × ZMod p) := fun ω k ↦ ω k.1
  let extendZero : (S_sp → ZMod p × ZMod p) → AffineFamily g p :=
    fun c k ↦ if hk : k ∈ S_sp then c ⟨k, hk⟩ else (0, 0)
  have hsep_eq : ∀ ω : AffineFamily g p, ω ∈ Ω_ef ↔ extendZero (restrictSp ω) ∈ Ω_ef := by
    intro ω
    have hagree : ∀ k ∈ S_sp, ω k = extendZero (restrictSp ω) k := fun k hk ↦ by
      simp [extendZero, restrictSp, hk]
    have hcu : collisionPoint ω u v = collisionPoint (extendZero (restrictSp ω)) u v := by
      simp [collisionPoint_def, hagree u huS, hagree v hvS]
    have hcu' : collisionPoint ω u' v' = collisionPoint (extendZero (restrictSp ω)) u' v' := by
      simp [collisionPoint_def, hagree u' hu'S, hagree v' hv'S]
    have hfu : firstCoord ω u v = firstCoord (extendZero (restrictSp ω)) u v := by
      simp [firstCoord_def, hcu]
    have hfu' : firstCoord ω u' v' = firstCoord (extendZero (restrictSp ω)) u' v' := by
      simp [firstCoord_def, hcu']
    have hmem_f : ∀ w : Fin g, w ∈ s(u, v) → w ∉ s(u', v') →
        (memCollision ω u' v' w ↔ memCollision (extendZero (restrictSp ω)) u' v' w) := by
      intro w hw _
      have hwS : w ∈ S_sp := Finset.mem_union_left _ (by simpa using hw)
      simp [memCollision_def, hcu', affineEval_def, hagree w hwS]
    have hmem_e : ∀ w : Fin g, w ∈ s(u', v') → w ∉ s(u, v) →
        (memCollision ω u v w ↔ memCollision (extendZero (restrictSp ω)) u v w) := by
      intro w hw _
      have hwS : w ∈ S_sp := Finset.mem_union_right _ (by simpa using hw)
      simp [memCollision_def, hcu, affineEval_def, hagree w hwS]
    simp only [Ω_ef, mem_separationEvent_iff, collisionPointSym2_mk, firstCoordSym2_mk,
      memCollisionSym2_mk, hcu, hcu', hfu, hfu']
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr (forall₂_congr fun w hw ↦ forall_congr' fun hw' ↦ not_congr (hmem_f w hw hw'))
        (forall₂_congr fun w hw ↦ forall_congr' fun hw' ↦ not_congr (hmem_e w hw hw'))
  let C_sep : Finset (S_sp → ZMod p × ZMod p) :=
    Finset.univ.filter fun c ↦ extendZero c ∈ Ω_ef
  let colPair : ∀ a b : Fin g, a ∈ S_sp → b ∈ S_sp →
      (S_sp → ZMod p × ZMod p) → ZMod p × ZMod p := fun a b ha hb c ↦
    let r := ((c ⟨b, hb⟩).2 - (c ⟨a, ha⟩).2) * ((c ⟨a, ha⟩).1 - (c ⟨b, hb⟩).1)⁻¹
    (r, (c ⟨a, ha⟩).1 * r + (c ⟨a, ha⟩).2)
  let testSet : Finset (Fin g) → Finset R₀ → Finset (Fin (2 ^ m)) := fun base B ↦
    (base ∪ B.image Subtype.val).biUnion (blockFinset m kbar j)
  let N₂ : ℕ := #(Finset.univ.filter fun z₂ : R₀ → ZMod p ↦
    edgeQueryFinset G (testSet {u', v'} (R₀.attach.filter fun w ↦ z₂ w = 0)) = 1)
  let N₁ : (S_sp → ZMod p × ZMod p) → ℕ := fun c ↦
    #(Finset.univ.filter fun y₁ : R₀ → ZMod p ↦
      edgeQueryFinset G (testSet {u, v}
        (R₀.attach.filter fun w ↦ y₁ w = (colPair u v huS hvS c).2)) = 1)
  have hfiber : ∀ c ∈ C_sep,
      #(Finset.univ.filter fun ω : AffineFamily g p ↦
          restrictSp ω = c ∧ ω ∈ E_e ∧ ω ∈ E_f) = N₁ c * N₂ ∧
      #(Finset.univ.filter fun ω : AffineFamily g p ↦
          restrictSp ω = c ∧ ω ∈ E_e) = N₁ c * p ^ (#R₀) := by
    intro c hc
    have hc_sep := (mem_separationEvent_iff _ _ _ _ _).mp (Finset.mem_filter.mp hc).2
    rcases hc_sep with ⟨he_some, hf_some, hrr_ne, hexcl_f, hexcl_e⟩
    simp only [collisionPointSym2_mk, firstCoordSym2_mk, memCollisionSym2_mk]
      at he_some hf_some hrr_ne hexcl_f hexcl_e
    have hslope_e : (c ⟨u, huS⟩).1 ≠ (c ⟨v, hvS⟩).1 := by
      have h1 := (collisionPoint_isSome_iff (extendZero c) u v).mp he_some
      simpa [extendZero, huS, hvS] using h1
    have hslope_f : (c ⟨u', hu'S⟩).1 ≠ (c ⟨v', hv'S⟩).1 := by
      have h1 := (collisionPoint_isSome_iff (extendZero c) u' v').mp hf_some
      simpa [extendZero, hu'S, hv'S] using h1
    set r₁ := (colPair u v huS hvS c).1
    set s₁ := (colPair u v huS hvS c).2
    set r₂ := (colPair u' v' hu'S hv'S c).1
    set s₂ := (colPair u' v' hu'S hv'S c).2
    have hcol_e0 : collisionPoint (extendZero c) u v = some (r₁, s₁) := by
      simp [collisionPoint_def, extendZero, huS, hvS, hslope_e, r₁, s₁, colPair]
    have hcol_f0 : collisionPoint (extendZero c) u' v' = some (r₂, s₂) := by
      simp [collisionPoint_def, extendZero, hu'S, hv'S, hslope_f, r₂, s₂, colPair]
    have hr : r₁ ≠ r₂ := by
      have h1 : firstCoord (extendZero c) u v = r₁ := by simp [firstCoord_def, hcol_e0]
      have h2 : firstCoord (extendZero c) u' v' = r₂ := by simp [firstCoord_def, hcol_f0]
      rwa [← h1, ← h2]
    let Φ : {ω : AffineFamily g p // restrictSp ω = c} ≃ (R₀ → ZMod p) × (R₀ → ZMod p) :=
      { toFun := fun ω ↦
          (fun w : R₀ ↦ (evalPairEquiv p r₁ r₂ hr (ω.1 w.1)).1,
           fun w : R₀ ↦ (evalPairEquiv p r₁ r₂ hr (ω.1 w.1)).2)
        invFun := fun y ↦
          ⟨fun k ↦ if hk : k ∈ S_sp then c ⟨k, hk⟩ else
            (evalPairEquiv p r₁ r₂ hr).symm
              (y.1 ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩,
               y.2 ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩),
           funext fun k ↦ dite_eq_left k.2⟩
        left_inv := fun ω ↦ by
          apply Subtype.ext; funext k; dsimp only
          split_ifs with hk
          · exact (congrFun ω.2 ⟨k, hk⟩).symm
          · simp
        right_inv := fun y ↦ by
          rcases y with ⟨y₁, y₂⟩
          ext w
          · have hw : w.1 ∉ S_sp := (Finset.mem_sdiff.mp w.2).2
            simp [hw]
          · have hw : w.1 ∉ S_sp := (Finset.mem_sdiff.mp w.2).2
            simp [hw] }
    have hω_e : ∀ ω : {ω : AffineFamily g p // restrictSp ω = c},
        ω.1 ∈ E_e ↔
          edgeQueryFinset G (testSet {u, v} (R₀.attach.filter fun w ↦ (Φ ω).1 w = s₁)) = 1 := by
      intro ω
      have hcol : collisionPoint ω.1 u v = some (r₁, s₁) := by
        have hku : ω.1 u = c ⟨u, huS⟩ := congrFun ω.2 ⟨u, huS⟩
        have hkv : ω.1 v = c ⟨v, hvS⟩ := congrFun ω.2 ⟨v, hvS⟩
        simp [collisionPoint_def, hku, hkv, hslope_e, r₁, s₁, colPair]
      have hret : ω.1 ∈ E_e ↔ stageQueryOutcome m kbar j p G ω.1 r₁ s₁ = 1 := by
        change ω.1 ∈ retentionEvent m kbar j p G s(u, v) ↔ _
        rw [mem_retentionEvent_iff, collisionPointSym2_mk, hcol]
        simp
      rw [hret, stageQueryOutcome_eq_filter]
      refine Eq.to_iff (congrArg (· = 1) (congrArg (edgeQueryFinset G) (congrArg
        (Finset.biUnion · (blockFinset m kbar j)) ?_)))
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hwu : w = u
      · have hspec := (collisionPoint_eq_some_iff ω.1 u v r₁ s₁).mp hcol
        simp [hwu, hspec.2.1]
      · by_cases hwv : w = v
        · have hspec := (collisionPoint_eq_some_iff ω.1 u v r₁ s₁).mp hcol
          simp [hwv, hspec.2.2]
        · by_cases hwS : w ∈ S_sp
          · have hwu' : w = u' ∨ w = v' := by
              rcases Finset.mem_union.mp hwS with h | h
              · simp [hwu, hwv] at h
              · simpa using h
            have hnot_mem : ¬ memCollision (extendZero c) u v w :=
              hexcl_e w (by rcases hwu' with rfl | rfl <;> simp) (by simp [hwu, hwv])
            rw [memCollision_of_eq_some hcol_e0] at hnot_mem
            have hkw : ω.1 w = extendZero c w := by
              simpa [extendZero, hwS] using congrFun ω.2 ⟨w, hwS⟩
            have heval_ne : affineEval ω.1 w r₁ ≠ s₁ := by
              simpa [affineEval_def, hkw] using hnot_mem
            have hwR : w ∉ R₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 hwS
            simp [hwu, hwv, heval_ne, hwR]
          · have hwR : w ∈ R₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩
            have heval : affineEval ω.1 w r₁ = (Φ ω).1 ⟨w, hwR⟩ := by
              simp [affineEval_def, Φ, evalPairEquiv]
            simp [hwu, hwv, hwR, heval]
    have hω_f : ∀ ω : {ω : AffineFamily g p // restrictSp ω = c},
        ω.1 ∈ E_f ↔
          edgeQueryFinset G
            (testSet {u', v'} (R₀.attach.filter fun w ↦ (Φ ω).2 w = s₂)) = 1 := by
      intro ω
      have hcol : collisionPoint ω.1 u' v' = some (r₂, s₂) := by
        have hku : ω.1 u' = c ⟨u', hu'S⟩ := congrFun ω.2 ⟨u', hu'S⟩
        have hkv : ω.1 v' = c ⟨v', hv'S⟩ := congrFun ω.2 ⟨v', hv'S⟩
        simp [collisionPoint_def, hku, hkv, hslope_f, r₂, s₂, colPair]
      have hret : ω.1 ∈ E_f ↔ stageQueryOutcome m kbar j p G ω.1 r₂ s₂ = 1 := by
        change ω.1 ∈ retentionEvent m kbar j p G s(u', v') ↔ _
        rw [mem_retentionEvent_iff, collisionPointSym2_mk, hcol]
        simp
      rw [hret, stageQueryOutcome_eq_filter]
      refine Eq.to_iff (congrArg (· = 1) (congrArg (edgeQueryFinset G) (congrArg
        (Finset.biUnion · (blockFinset m kbar j)) ?_)))
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hwu' : w = u'
      · have hspec := (collisionPoint_eq_some_iff ω.1 u' v' r₂ s₂).mp hcol
        simp [hwu', hspec.2.1]
      · by_cases hwv' : w = v'
        · have hspec := (collisionPoint_eq_some_iff ω.1 u' v' r₂ s₂).mp hcol
          simp [hwv', hspec.2.2]
        · by_cases hwS : w ∈ S_sp
          · have hwuv : w = u ∨ w = v := by
              rcases Finset.mem_union.mp hwS with h | h
              · simpa using h
              · simp [hwu', hwv'] at h
            have hnot_mem : ¬ memCollision (extendZero c) u' v' w :=
              hexcl_f w (by rcases hwuv with rfl | rfl <;> simp) (by simp [hwu', hwv'])
            rw [memCollision_of_eq_some hcol_f0] at hnot_mem
            have hkw : ω.1 w = extendZero c w := by
              simpa [extendZero, hwS] using congrFun ω.2 ⟨w, hwS⟩
            have heval_ne : affineEval ω.1 w r₂ ≠ s₂ := by
              simpa [affineEval_def, hkw] using hnot_mem
            have hwR : w ∉ R₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 hwS
            simp [hwu', hwv', heval_ne, hwR]
          · have hwR : w ∈ R₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩
            have heval : affineEval ω.1 w r₂ = (Φ ω).2 ⟨w, hwR⟩ := by
              simp [affineEval_def, Φ, evalPairEquiv]
            simp [hwu', hwv', hwR, heval]
    have hN₂_shift :
        #(Finset.univ.filter fun y₂ : R₀ → ZMod p ↦
          edgeQueryFinset G (testSet {u', v'} (R₀.attach.filter fun w ↦ y₂ w = s₂)) = 1) =
        N₂ := by
      let shift : (R₀ → ZMod p) ≃ (R₀ → ZMod p) :=
        { toFun := fun y₂ w ↦ y₂ w - s₂
          invFun := fun z₂ w ↦ z₂ w + s₂
          left_inv := fun y₂ ↦ funext fun w ↦ sub_add_cancel (y₂ w) s₂
          right_inv := fun z₂ ↦ funext fun w ↦ add_sub_cancel_right (z₂ w) s₂ }
      refine Finset.card_bij (fun y₂ _ ↦ shift y₂) ?_ (fun _ _ _ _ h ↦ shift.injective h) ?_
      · intro y₂ hy₂
        rw [Finset.mem_filter] at hy₂ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfilt : (R₀.attach.filter fun w ↦ shift y₂ w = 0) =
            (R₀.attach.filter fun w ↦ y₂ w = s₂) := by
          ext w; simp [shift, sub_eq_zero]
        rw [hfilt]; exact hy₂.2
      · intro z₂ hz₂
        rw [Finset.mem_filter] at hz₂
        refine ⟨shift.symm z₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          shift.apply_symm_apply z₂⟩
        have hfilt : (R₀.attach.filter fun w ↦ shift.symm z₂ w = s₂) =
            (R₀.attach.filter fun w ↦ z₂ w = 0) := by
          ext w; simp [shift]
        rw [hfilt]; exact hz₂.2
    constructor
    · have hbij1 :
          #(Finset.univ.filter fun ω : AffineFamily g p ↦
              restrictSp ω = c ∧ ω ∈ E_e ∧ ω ∈ E_f) =
          #((Finset.univ.filter fun y₁ : R₀ → ZMod p ↦
              edgeQueryFinset G (testSet {u, v} (R₀.attach.filter fun w ↦ y₁ w = s₁)) = 1) ×ˢ
            (Finset.univ.filter fun y₂ : R₀ → ZMod p ↦
              edgeQueryFinset G (testSet {u', v'} (R₀.attach.filter fun w ↦ y₂ w = s₂)) = 1)) := by
        refine Finset.card_bij
          (fun ω (hω : ω ∈ Finset.univ.filter fun ω ↦ restrictSp ω = c ∧ ω ∈ E_e ∧ ω ∈ E_f) ↦
            Φ ⟨ω, (Finset.mem_filter.mp hω).2.1⟩) ?_ ?_ ?_
        · intro ω hω
          rcases (Finset.mem_filter.mp hω).2 with ⟨hcω, heω, hfω⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hω_e ⟨ω, hcω⟩).mp heω⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hω_f ⟨ω, hcω⟩).mp hfω⟩⟩
        · intro ω₁ hω₁ ω₂ hω₂ h
          exact congrArg Subtype.val (Φ.injective h)
        · intro y hy
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hy
          refine ⟨(Φ.symm y).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Φ.symm y).2,
            (hω_e (Φ.symm y)).mpr (by simpa using hy.1.2),
            (hω_f (Φ.symm y)).mpr (by simpa using hy.2.2)⟩, ?_⟩
          simp
      rw [hbij1, Finset.card_product, hN₂_shift]
    · have hbij2 :
          #(Finset.univ.filter fun ω : AffineFamily g p ↦
              restrictSp ω = c ∧ ω ∈ E_e) =
          #((Finset.univ.filter fun y₁ : R₀ → ZMod p ↦
              edgeQueryFinset G (testSet {u, v} (R₀.attach.filter fun w ↦ y₁ w = s₁)) = 1) ×ˢ
            (Finset.univ : Finset (R₀ → ZMod p))) := by
        refine Finset.card_bij
          (fun ω (hω : ω ∈ Finset.univ.filter fun ω ↦ restrictSp ω = c ∧ ω ∈ E_e) ↦
            Φ ⟨ω, (Finset.mem_filter.mp hω).2.1⟩) ?_ ?_ ?_
        · intro ω hω
          rcases (Finset.mem_filter.mp hω).2 with ⟨hcω, heω⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hω_e ⟨ω, hcω⟩).mp heω⟩, Finset.mem_univ _⟩
        · intro ω₁ hω₁ ω₂ hω₂ h
          exact congrArg Subtype.val (Φ.injective h)
        · intro y hy
          rw [Finset.mem_product, Finset.mem_filter] at hy
          refine ⟨(Φ.symm y).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Φ.symm y).2,
            (hω_e (Φ.symm y)).mpr (by simpa using hy.1.2)⟩, ?_⟩
          simp
      rw [hbij2, Finset.card_product]
      simp [N₁, s₁]
  have hsum_inter :
      #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ E_f ∩ Ω_ef) =
        (∑ c ∈ C_sep, N₁ c) * N₂ := by
    let fib : (S_sp → ZMod p × ZMod p) → Finset (AffineFamily g p) := fun c ↦
      Finset.univ.filter fun ω : AffineFamily g p ↦ restrictSp ω = c ∧ ω ∈ E_e ∧ ω ∈ E_f
    have hset_eq : (Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ E_f ∩ Ω_ef) =
        C_sep.biUnion fib := by
      ext ω
      simp only [Set.mem_inter_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, C_sep, fib]
      constructor
      · rintro ⟨⟨he, hf⟩, hω⟩
        exact ⟨restrictSp ω, (hsep_eq ω).mp hω, rfl, he, hf⟩
      · rintro ⟨c, hc, rfl, he, hf⟩
        exact ⟨⟨he, hf⟩, (hsep_eq ω).mpr hc⟩
    have hdisj : Set.PairwiseDisjoint (↑C_sep : Set (S_sp → ZMod p × ZMod p)) fib := by
      intro c₁ _ c₂ _ hc12
      rw [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2
      exact hc12 ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hset_eq, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl (fun c hc ↦ (hfiber c hc).1), ← Finset.sum_mul]
  have hsum_e :
      #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ Ω_ef) =
        (∑ c ∈ C_sep, N₁ c) * p ^ (#R₀) := by
    let fib : (S_sp → ZMod p × ZMod p) → Finset (AffineFamily g p) := fun c ↦
      Finset.univ.filter fun ω : AffineFamily g p ↦ restrictSp ω = c ∧ ω ∈ E_e
    have hset_eq : (Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ Ω_ef) =
        C_sep.biUnion fib := by
      ext ω
      simp only [Set.mem_inter_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, C_sep, fib]
      constructor
      · rintro ⟨he, hω⟩
        exact ⟨restrictSp ω, (hsep_eq ω).mp hω, rfl, he⟩
      · rintro ⟨c, hc, rfl, he⟩
        exact ⟨he, (hsep_eq ω).mpr hc⟩
    have hdisj : Set.PairwiseDisjoint (↑C_sep : Set (S_sp → ZMod p × ZMod p)) fib := by
      intro c₁ _ c₂ _ hc12
      rw [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2
      exact hc12 ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hset_eq, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl (fun c hc ↦ (hfiber c hc).2), ← Finset.sum_mul]
  have hle_e :
      #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ E_f ∩ Ω_ef) * p ^ (#R₀) ≤
        #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e) * N₂ := by
    have hsub : #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ Ω_ef) ≤
        #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e) := by
      refine Finset.card_le_card fun ω hω ↦ ?_
      rw [Finset.mem_filter] at hω ⊢
      exact ⟨Finset.mem_univ _, hω.2.1⟩
    rw [hsum_inter]
    calc (∑ c ∈ C_sep, N₁ c) * N₂ * p ^ (#R₀)
        = ((∑ c ∈ C_sep, N₁ c) * p ^ (#R₀)) * N₂ := by ring
      _ = #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ Ω_ef) * N₂ := by
          rw [hsum_e]
      _ ≤ #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e) * N₂ :=
          Nat.mul_le_mul_right N₂ hsub
  let UV : Finset (Fin g) := {u', v'}
  have hu'UV : u' ∈ UV := Finset.mem_insert_self u' {v'}
  have hv'UV : v' ∈ UV := Finset.mem_insert_of_mem (Finset.mem_singleton_self v')
  have hUV_D : Disjoint UV D := disjoint_sdiff_self_right
  have hUV_union_D : UV ∪ D = S_sp := by
    rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
  have hS_sp_R₀ : Disjoint S_sp R₀ := disjoint_sdiff_self_right
  let Φ₀ : AffineFamily g p ≃
      (UV → ZMod p × ZMod p) × ((D → ZMod p) × (D → ZMod p)) ×
        ((R₀ → ZMod p) × (R₀ → ZMod p)) :=
    { toFun := fun ω ↦
        (fun k : UV ↦ ω k.1,
         (fun w : D ↦ (ω w.1).1, fun w : D ↦ (ω w.1).2),
         (fun w : R₀ ↦ (ω w.1).1, fun w : R₀ ↦ (ω w.1).2))
      invFun := fun ⟨c₀, zD, zR⟩ k ↦
        if hk : k ∈ UV then c₀ ⟨k, hk⟩
        else if hkD : k ∈ D then (zD.1 ⟨k, hkD⟩, zD.2 ⟨k, hkD⟩)
        else
          have hkS : k ∉ S_sp := fun h ↦ by
            rcases Finset.mem_union.mp (hUV_union_D ▸ h) with h1 | h2
            · exact hk h1
            · exact hkD h2
          let kR : R₀ := ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkS⟩⟩
          (zR.1 kR, zR.2 kR)
      left_inv := fun ω ↦ by
        funext k; dsimp only
        split_ifs with hk hkD <;> rfl
      right_inv := fun ⟨c₀, zD, zR⟩ ↦ by
        refine Prod.ext (funext fun k ↦ ?_) (Prod.ext ?_ ?_)
        · exact dite_eq_left k.2
        · have hkUV : ∀ k : D, k.1 ∉ UV := fun k ↦ Finset.disjoint_right.mp hUV_D k.2
          refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
          · dsimp only; rw [dite_eq_right (hkUV k), dite_eq_left k.2]
          · dsimp only; rw [dite_eq_right (hkUV k), dite_eq_left k.2]
        · have hkS : ∀ k : R₀, k.1 ∉ S_sp := fun k ↦ (Finset.mem_sdiff.mp k.2).2
          have hkUV : ∀ k : R₀, k.1 ∉ UV := fun k h ↦
            hkS k (hUV_union_D ▸ Finset.mem_union_left D h)
          have hkD : ∀ k : R₀, k.1 ∉ D := fun k h ↦
            hkS k (hUV_union_D ▸ Finset.mem_union_right UV h)
          refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
          · dsimp only; rw [dite_eq_right (hkUV k), dite_eq_right (hkD k)]
          · dsimp only; rw [dite_eq_right (hkUV k), dite_eq_right (hkD k)] }
  let C₀_uv : Finset (UV → ZMod p × ZMod p) :=
    Finset.univ.filter fun c₀ ↦
      (c₀ ⟨u', hu'UV⟩).1 ≠ (c₀ ⟨v', hv'UV⟩).1 ∧
      (c₀ ⟨u', hu'UV⟩).2 = 0 ∧ (c₀ ⟨v', hv'UV⟩).2 = 0
  have hC₀_iff : ∀ ω : AffineFamily g p,
      collisionPoint ω u' v' = some (0, 0) ↔ (Φ₀ ω).1 ∈ C₀_uv := by
    intro ω
    rw [collisionPoint_eq_some_iff]
    simp [Φ₀, C₀_uv, affineEval_def]
  have hC₀_card :
      #(Finset.univ.filter fun ω : AffineFamily g p ↦
          collisionPoint ω u' v' = some (0, 0)) =
        #C₀_uv * (p ^ (#D) * p ^ (#D)) * (p ^ (#R₀) * p ^ (#R₀)) := by
    have hbij :
        #(Finset.univ.filter fun ω : AffineFamily g p ↦
            collisionPoint ω u' v' = some (0, 0)) =
        #(C₀_uv ×ˢ ((Finset.univ : Finset ((D → ZMod p) × (D → ZMod p))) ×ˢ
            (Finset.univ : Finset ((R₀ → ZMod p) × (R₀ → ZMod p))))) := by
      refine Finset.card_bij (fun ω _ ↦ Φ₀ ω) ?_ (fun _ _ _ _ h ↦ Φ₀.injective h) ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω
        exact Finset.mem_product.mpr ⟨(hC₀_iff ω).mp hω.2,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      · intro y hy
        rw [Finset.mem_product] at hy
        refine ⟨Φ₀.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hC₀_iff (Φ₀.symm y)).mpr ?_⟩,
          Φ₀.apply_symm_apply y⟩
        simpa using hy.1
    rw [hbij, Finset.card_product, Finset.card_product]
    simp; ring
  have hC₀_pos_card :
      #C₀_uv * (p ^ (#D) * p ^ (#D)) * (p ^ (#R₀) * N₂) ≤
        #(Finset.univ.filter fun ω : AffineFamily g p ↦
          collisionPoint ω u' v' = some (0, 0) ∧
          stageQueryOutcome m kbar j p G ω 0 0 = 1) := by
    let Z₂_good : Finset (R₀ → ZMod p) := Finset.univ.filter fun z₂ : R₀ → ZMod p ↦
      edgeQueryFinset G (testSet {u', v'} (R₀.attach.filter fun w ↦ z₂ w = 0)) = 1
    have hbij :
        #(C₀_uv ×ˢ ((Finset.univ : Finset ((D → ZMod p) × (D → ZMod p))) ×ˢ
            ((Finset.univ : Finset (R₀ → ZMod p)) ×ˢ Z₂_good))) =
        #C₀_uv * (p ^ (#D) * p ^ (#D)) * (p ^ (#R₀) * N₂) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_product]
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe]
      dsimp only [Z₂_good, N₂]
      ring
    rw [← hbij]
    refine Finset.card_le_card_of_injOn (fun y ↦ Φ₀.symm (y.1, y.2.1, (y.2.2.1, y.2.2.2)))
      ?_ (fun y₁ _ y₂ _ h ↦ by simpa using Φ₀.symm.injective h)
    intro y hy
    rcases y with ⟨c₀, zD, zR₁, zR₂⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Z₂_good] at hy
    rcases hy with ⟨hc₀, hzR₂⟩
    set ω := Φ₀.symm (c₀, zD, (zR₁, zR₂))
    have hcol : collisionPoint ω u' v' = some (0, 0) := by
      rw [hC₀_iff]
      simpa [ω] using hc₀
    have hspec := (collisionPoint_eq_some_iff ω u' v' 0 0).mp hcol
    have hsub : {u', v'} ∪ (R₀.attach.filter fun w ↦ zR₂ w = 0).image Subtype.val ⊆
        Finset.univ.filter fun w : Fin g ↦ affineEval ω w 0 = 0 := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ w, ?_⟩
      rcases Finset.mem_union.mp hw with hwuv | hwR
      · rcases Finset.mem_insert.mp hwuv with rfl | hwv
        · exact hspec.2.1
        · rw [Finset.mem_singleton.mp hwv]; exact hspec.2.2
      · rcases Finset.mem_image.mp hwR with ⟨w', hw', rfl⟩
        rw [Finset.mem_filter] at hw'
        have hw_eq : (Φ₀ ω).2.2.2 w' = zR₂ w' :=
          congrArg (fun x ↦ x.2.2.2 w') (Φ₀.apply_symm_apply (c₀, zD, (zR₁, zR₂)))
        have hval : (ω w'.1).2 = zR₂ w' := hw_eq
        simp [affineEval_def, hval, hw'.2]
    have hout : stageQueryOutcome m kbar j p G ω 0 0 = 1 := by
      rw [stageQueryOutcome_eq_filter]
      have hle1 : edgeQueryFinset G
          ((Finset.univ.filter fun w : Fin g ↦ affineEval ω w 0 = 0).biUnion
            (blockFinset m kbar j)) ≤ 1 := edgeQueryFinset_le_one G _
      have hge1 : 1 ≤ edgeQueryFinset G
          ((Finset.univ.filter fun w : Fin g ↦ affineEval ω w 0 = 0).biUnion
            (blockFinset m kbar j)) := by
        rw [← hzR₂]
        exact edgeQueryFinset_mono_finset G (Finset.biUnion_subset_biUnion_of_subset_left _ hsub)
      exact le_antisymm hle1 hge1
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol, hout⟩)
  let C₀ : Set (AffineFamily g p) := {ω | collisionPoint ω u' v' = some (0, 0)}
  have hnat_main :
      #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ E_f ∩ Ω_ef) *
        #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ C₀) ≤
      #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e) *
        #(Finset.univ.filter fun ω : AffineFamily g p ↦
          ω ∈ C₀ ∩ {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}) := by
    have hC₀_eq1 :
        #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ C₀) =
          (#C₀_uv * (p ^ (#D) * p ^ (#D)) * p ^ (#R₀)) * p ^ (#R₀) := by
      convert hC₀_card using 1
      ring
    have hC₀_eq2 :
        #C₀_uv * (p ^ (#D) * p ^ (#D)) * (p ^ (#R₀) * N₂) ≤
          #(Finset.univ.filter fun ω : AffineFamily g p ↦
            ω ∈ C₀ ∩ {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}) := by
      convert hC₀_pos_card using 2
      ext ω; simp [C₀]
    rw [hC₀_eq1]
    calc #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ E_f ∩ Ω_ef) *
          ((#C₀_uv * (p ^ (#D) * p ^ (#D)) * p ^ (#R₀)) * p ^ (#R₀))
        = (#(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ E_f ∩ Ω_ef) *
            p ^ (#R₀)) * (#C₀_uv * (p ^ (#D) * p ^ (#D)) * p ^ (#R₀)) := by ring
      _ ≤ (#(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e) * N₂) *
            (#C₀_uv * (p ^ (#D) * p ^ (#D)) * p ^ (#R₀)) :=
          Nat.mul_le_mul_right _ hle_e
      _ = #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e) *
            (#C₀_uv * (p ^ (#D) * p ^ (#D)) * (p ^ (#R₀) * N₂)) := by ring
      _ ≤ #(Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e) *
            #(Finset.univ.filter fun ω : AffineFamily g p ↦
              ω ∈ C₀ ∩ {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}) :=
          Nat.mul_le_mul_left _ hC₀_eq2
  have hC₀_pos : 0 < P C₀ := prob_collisionPoint_eq_some_pos g p huv' 0 0
  have hP_C₀_pos : 0 < P.real C₀ :=
    ENNReal.toReal_pos hC₀_pos.ne' (measure_ne_top P C₀)
  have hcond_eq : condCollisionPosProb m kbar j p G s(u', v') =
      P.real (C₀ ∩ {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}) / P.real C₀ := by
    rw [condCollisionPosProb_def]
    simp only [collisionPointSym2_mk]
    have hinter := measureReal_inter_cond' P C₀
      {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}
      (Set.toFinite C₀).measurableSet hC₀_pos.ne'
    have hne0 : P.real C₀ ≠ 0 := hP_C₀_pos.ne'
    field_simp
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_pos'' p)
  have hp2g_pos : (0 : ℝ) < (p : ℝ) ^ (2 * g) := pow_pos hp_pos (2 * g)
  have hC₀_card_pos : (0 : ℝ) <
      ((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ C₀).card : ℝ) := by
    rw [measureReal_affineFamily_eq_card] at hP_C₀_pos
    exact (div_pos_iff_of_pos_right hp2g_pos).mp hP_C₀_pos
  have hreal_main :
      P.real (E_e ∩ E_f ∩ Ω_ef) ≤
        P.real E_e * condCollisionPosProb m kbar j p G s(u', v') := by
    rw [measureReal_affineFamily_eq_card g p (E_e ∩ E_f ∩ Ω_ef),
      measureReal_affineFamily_eq_card g p E_e, hcond_eq,
      measureReal_affineFamily_eq_card g p (C₀ ∩ {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}),
      measureReal_affineFamily_eq_card g p C₀]
    have hdiv_simp :
        (((Finset.univ.filter fun ω : AffineFamily g p ↦
            ω ∈ C₀ ∩ {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}).card : ℝ) /
          (p : ℝ) ^ (2 * g)) /
        (((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ C₀).card : ℝ) /
          (p : ℝ) ^ (2 * g)) =
        ((Finset.univ.filter fun ω : AffineFamily g p ↦
            ω ∈ C₀ ∩ {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}).card : ℝ) /
        ((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ C₀).card : ℝ) :=
      div_div_div_cancel_right₀ hp2g_pos.ne' _ _
    rw [hdiv_simp, div_mul_div_comm, div_le_div_iff₀ hp2g_pos (mul_pos hp2g_pos hC₀_card_pos)]
    have hcast :
        ((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ E_f ∩ Ω_ef).card : ℝ) *
          ((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ C₀).card : ℝ) ≤
        ((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e).card : ℝ) *
          ((Finset.univ.filter fun ω : AffineFamily g p ↦
            ω ∈ C₀ ∩ {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}).card : ℝ) := by
      exact_mod_cast hnat_main
    calc ((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ E_f ∩ Ω_ef).card : ℝ) *
          ((p : ℝ) ^ (2 * g) *
            ((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ C₀).card : ℝ))
        = (((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e ∩ E_f ∩ Ω_ef).card : ℝ) *
            ((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ C₀).card : ℝ)) *
          (p : ℝ) ^ (2 * g) := by ring
      _ ≤ (((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e).card : ℝ) *
            ((Finset.univ.filter fun ω : AffineFamily g p ↦
              ω ∈ C₀ ∩ {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}).card : ℝ)) *
          (p : ℝ) ^ (2 * g) :=
          mul_le_mul_of_nonneg_right hcast hp2g_pos.le
      _ = ((Finset.univ.filter fun ω : AffineFamily g p ↦ ω ∈ E_e).card : ℝ) *
          ((Finset.univ.filter fun ω : AffineFamily g p ↦
            ω ∈ C₀ ∩ {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}).card : ℝ) *
          (p : ℝ) ^ (2 * g) := by ring
  have hrho_le : condCollisionPosProb m kbar j p G s(u', v') ≤
      retentionProb m kbar j p G s(u', v') :=
    condCollisionPosProb_le_retentionProb (G := G) (by rw [Sym2.mk_isDiag_iff]; exact huv')
  have hqe_nonneg : 0 ≤ P.real E_e := measureReal_nonneg
  have hstep := hreal_main.trans (mul_le_mul_of_nonneg_left hrho_le hqe_nonneg)
  simpa only [P, E_e, g, ← retentionProb_def] using hstep

/-- Product bound on the separation event: for any two distinct non-diagonal pairs `e ≠ f`,
$\mathbb{P}[\mathcal{E}_e \cap \mathcal{E}_f \cap \Omega_{ef}] \le q_e q_f$. -/
theorem prob_retention_inter_separation_le {m : ℕ} {kbar : ℝ} {j p : ℕ}
    [Fact (Nat.Prime p)] {G : SimpleGraph (Fin (2 ^ m))}
    {e f : Sym2 (Fin (numBlocks kbar j))}
    (hef : e ≠ f) (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) :
    (affineFamilyMeasure (numBlocks kbar j) p).real
        (retentionEvent m kbar j p G e ∩ retentionEvent m kbar j p G f ∩
          separationEvent (numBlocks kbar j) p e f) ≤
      retentionProb m kbar j p G e * retentionProb m kbar j p G f := by
  induction e using Sym2.ind with
  | _ u v =>
    induction f using Sym2.ind with
    | _ u' v' =>
      rw [Sym2.mk_isDiag_iff] at he hf
      exact prob_retention_inter_separation_le_aux G he hf

/-! ### Covariance and Stagewise Moment Bounds -/

/-- Covariance bound for distinct non-diagonal pairs `e ≠ f`:
$\mathrm{Cov}(I_e, I_f) \le \frac{7}{p}$. -/
theorem covariance_retentionInd_le {m : ℕ} {kbar : ℝ} {j p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} {e f : Sym2 (Fin (numBlocks kbar j))}
    (hef : e ≠ f) (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) :
    cov[retentionInd m kbar j p G e, retentionInd m kbar j p G f;
      affineFamilyMeasure (numBlocks kbar j) p] ≤ 7 / (p : ℝ) := by
  let g := numBlocks kbar j
  let P := affineFamilyMeasure g p
  let E_e := retentionEvent m kbar j p G e
  let E_f := retentionEvent m kbar j p G f
  let Ω_ef := separationEvent g p e f
  have hcov_eq : cov[retentionInd m kbar j p G e, retentionInd m kbar j p G f; P] =
      P.real (E_e ∩ E_f) - retentionProb m kbar j p G e * retentionProb m kbar j p G f := by
    rw [covariance_eq_sub (memLp_retentionInd m kbar j p G e) (memLp_retentionInd m kbar j p G f),
      integral_retentionInd, integral_retentionInd]
    congr 1
    have hmul_eq : (retentionInd m kbar j p G e * retentionInd m kbar j p G f) =
        (E_e ∩ E_f).indicator 1 := by
      classical
      ext ω
      simp only [Pi.mul_apply, retentionInd_def, Set.indicator_apply, Set.mem_inter_iff,
        Pi.one_apply, E_e, E_f]
      split_ifs <;> simp_all
    rw [hmul_eq, integral_indicator_one (Set.toFinite _).measurableSet]
  have hsplit : P.real (E_e ∩ E_f) ≤ P.real (E_e ∩ E_f ∩ Ω_ef) + P.real Ω_efᶜ := by
    have hsub : E_e ∩ E_f ⊆ (E_e ∩ E_f ∩ Ω_ef) ∪ Ω_efᶜ := by
      intro ω hω
      by_cases h : ω ∈ Ω_ef
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr h
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hprod : P.real (E_e ∩ E_f ∩ Ω_ef) ≤
      retentionProb m kbar j p G e * retentionProb m kbar j p G f :=
    prob_retention_inter_separation_le hef he hf
  have hsep : P.real Ω_efᶜ ≤ 7 / (p : ℝ) :=
    (prob_compl_separationEvent_le g p hef he hf).1.trans
      (prob_compl_separationEvent_le g p hef he hf).2
  linarith

/-- Stagewise mean bound: for a typical graph `G` with `ε ≤ 1` and `1 ≤ kbar`, the expected number
of retained non-defective pairs in a deterministic collection `N` is at most $|\mathcal{N}| / 24$.
-/
theorem stage_nondefective_mean_le {m : ℕ} {q ε kbar : ℝ} {j p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar)
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar) (hp : p = designPrime kbar)
    (N : Finset (Sym2 (Fin (numBlocks kbar j))))
    (hdiag : ∀ e ∈ N, ¬ e.IsDiag) (hnd : ∀ e ∈ N, ¬ IsDefectiveSym2 m kbar j G e) :
    ∫ ω, (∑ e ∈ N, retentionInd m kbar j p G e ω)
        ∂(affineFamilyMeasure (numBlocks kbar j) p) ≤
      (#N : ℝ) / 24 := by
  let P := affineFamilyMeasure (numBlocks kbar j) p
  have hsum_int : ∫ ω, (∑ e ∈ N, retentionInd m kbar j p G e ω) ∂P =
      ∑ e ∈ N, ∫ ω, retentionInd m kbar j p G e ω ∂P := by
    classical
    clear hdiag hnd
    induction N using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (Integrable.of_finite) (Integrable.of_finite), ih]
  rw [hsum_int]
  calc ∑ e ∈ N, ∫ ω, retentionInd m kbar j p G e ω ∂P
      = ∑ e ∈ N, retentionProb m kbar j p G e :=
        Finset.sum_congr rfl fun e _ ↦ integral_retentionInd m kbar j p G e
    _ ≤ ∑ _e ∈ N, (1 / 24 : ℝ) :=
        Finset.sum_le_sum fun e he ↦
          retentionProb_le_one_div_24 hG hε hkbar hk hm hj hp (hdiag e he) (hnd e he)
    _ = (#N : ℝ) / 24 := by simp [div_eq_mul_inv]

/-- Stagewise variance bound: for any deterministic collection `N` of non-diagonal pairs, the
variance of the number of retained pairs satisfies
$\mathrm{Var}(X) \le |\mathcal{N}| + \frac{7}{p} |\mathcal{N}|^2$. -/
theorem stage_nondefective_variance_le {m : ℕ} {kbar : ℝ} {j p : ℕ} [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (N : Finset (Sym2 (Fin (numBlocks kbar j))))
    (hdiag : ∀ e ∈ N, ¬ e.IsDiag) :
    Var[fun ω ↦ ∑ e ∈ N, retentionInd m kbar j p G e ω;
        affineFamilyMeasure (numBlocks kbar j) p] ≤
      (#N : ℝ) + (7 / (p : ℝ)) * (#N : ℝ) ^ 2 := by
  classical
  let P := affineFamilyMeasure (numBlocks kbar j) p
  rw [variance_fun_sum' (fun e _ ↦ memLp_retentionInd m kbar j p G e)]
  have hdiag_le : ∀ e ∈ N,
      cov[retentionInd m kbar j p G e, retentionInd m kbar j p G e; P] ≤ 1 := fun e _ ↦ by
    rw [covariance_self (measurable_retentionInd m kbar j p G e).aemeasurable]
    have hIcc : ∀ᵐ ω ∂P, retentionInd m kbar j p G e ω ∈ Set.Icc (0 : ℝ) 1 :=
      ae_of_all P fun ω ↦ ⟨retentionInd_nonneg m kbar j p G e ω,
        retentionInd_le_one m kbar j p G e ω⟩
    have hvar := variance_le_sq_of_bounded hIcc
      (measurable_retentionInd m kbar j p G e).aemeasurable
    norm_num at hvar
    linarith
  have hoff_le : ∀ e ∈ N, ∀ f ∈ N,
      cov[retentionInd m kbar j p G e, retentionInd m kbar j p G f; P] ≤
        (if e = f then (1 : ℝ) else 7 / (p : ℝ)) := by
    intro e he f hf
    split_ifs with hef
    · subst hef
      exact hdiag_le e he
    · exact covariance_retentionInd_le hef (hdiag e he) (hdiag f hf)
  have hsum_le :
      ∑ e ∈ N, ∑ f ∈ N, cov[retentionInd m kbar j p G e, retentionInd m kbar j p G f; P] ≤
        ∑ e ∈ N, ∑ f ∈ N, (if e = f then (1 : ℝ) else 7 / (p : ℝ)) :=
    Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ hoff_le e he f hf
  have hdiag_sum :
      ∑ e ∈ N, ∑ f ∈ N, (if e = f then (1 : ℝ) else 0) = (#N : ℝ) := by
    simp
  have hoff_sum :
      ∑ e ∈ N, ∑ f ∈ N, (if e = f then (0 : ℝ) else 7 / (p : ℝ)) ≤
        (7 / (p : ℝ)) * (#N : ℝ) ^ 2 := by
    have hle : ∀ e ∈ N, ∀ f ∈ N,
        (if e = f then (0 : ℝ) else 7 / (p : ℝ)) ≤ 7 / (p : ℝ) := fun e _ f _ ↦ by
      split_ifs
      · positivity
      · exact le_rfl
    calc ∑ e ∈ N, ∑ f ∈ N, (if e = f then (0 : ℝ) else 7 / (p : ℝ))
        ≤ ∑ _e ∈ N, ∑ _f ∈ N, (7 / (p : ℝ)) :=
          Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ hle e he f hf
      _ = (7 / (p : ℝ)) * (#N : ℝ) ^ 2 := by simp [sq]; ring
  have hsplit_sum :
      ∑ e ∈ N, ∑ f ∈ N, (if e = f then (1 : ℝ) else 7 / (p : ℝ)) =
        (∑ e ∈ N, ∑ f ∈ N, (if e = f then (1 : ℝ) else 0)) +
        (∑ e ∈ N, ∑ f ∈ N, (if e = f then (0 : ℝ) else 7 / (p : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> ring
  linarith

end Papers.arxiv_2609_33704

end
