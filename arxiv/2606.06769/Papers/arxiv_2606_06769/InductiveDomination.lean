module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769, https://arxiv.org/abs/2606.06769v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.MasksSemianalytic
public import Papers.arxiv_2606_06769.OneStepDomination

import PaperLib.MeasureTheory.Selection.HyperplaneSelection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Inductive Construction of Dominating Predictable Affine Sequences

This module executes the inductive step of Theorem 1 (`thm:eprocess_maj`) in `arXiv:2606.06769`
under the assumptions `ℋ_{Φ, S} ≠ ∅`, `𝒳_{Φ, S} = X`, and `S` Borel: given a level-`T`
dominating prefix `λ^T`, the normalized continuation envelope on `B_{T-1} = {E^{λ^T}_T > 0}` is
upper semi-analytic, so Borel hyperplane selection
(`MeasureTheory.exists_measurable_dotProduct_hyperplane_selection`) yields a Borel measurable
next-step selector `λ_{T+1} : X^T → Λ_{Φ, S}` extending domination to level `T + 1`. Iterating
yields a global sequence `λ^∞ ∈ Λ_{Φ, S}^∞` whose product process pointwise majorizes `E`.

## Main declarations

- `Papers.arxiv_2606_06769.shiftProcess_shiftProcess_one`: reindexing identity relating
  one-step shifted processes and `Fin.snoc`.
- `Papers.arxiv_2606_06769.exists_step_dominatesAtLevel_succ`: inductive step extending
  level-`T` domination to level `T + 1` via Borel hyperplane selection.
- `Papers.arxiv_2606_06769.exists_seqAffineParam_dominates_of_effDomain_eq_univ`: existence of
  a pointwise dominating `λ^∞ ∈ Λ_{Φ, S}^∞` when `ℋ_{Φ, S} ≠ ∅`, `𝒳_{Φ, S} = X`, and `S` is
  Borel.

## Source correspondence

Read against `main.tex` (`arXiv:2606.06769v2`):
- Section 4 (`thm:eprocess_maj`, inductive construction under `𝒳 = 𝒳_{Φ, S}` and `S` Borel).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory (UpperSemianalytic)
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2606_06769

/-! ### Process Reindexing and Finiteness Helpers -/

section Helpers

private lemma process_congr_index {X : Type*} (E : (k : ℕ) → (Fin k → X) → ℝ≥0∞)
    {a b : ℕ} (hab : a = b) (u : Fin a → X) (v : Fin b → X)
    (huv : ∀ i : Fin a, u i = v (Fin.cast hab i)) :
    E a u = E b v := by
  subst hab
  congr 1
  exact funext huv

/-- Shifting by `prev : Fin T → X` and then by a singleton `xLast` agrees with shifting directly
by `@Fin.snoc T (fun _ ↦ X) prev xLast`. -/
theorem shiftProcess_shiftProcess_one {X : Type*} {T : ℕ}
    (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞) (prev : Fin T → X) (xLast : X) :
    shiftProcess (shiftProcess E prev) (fun _ : Fin 1 ↦ xLast) =
      shiftProcess E (@Fin.snoc T (fun _ ↦ X) prev xLast) := by
  funext s y
  simp only [shiftProcess_apply]
  refine process_congr_index E (Nat.add_assoc T 1 s).symm _ _ fun i ↦ ?_
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
  · rw [Fin.append_left]
    have hcast : Fin.cast (Nat.add_assoc T 1 s).symm (Fin.castAdd (1 + s) j) =
        Fin.castAdd s j.castSucc := Fin.ext rfl
    rw [hcast, Fin.append_left, Fin.snoc_castSucc]
  · rw [Fin.append_right]
    refine Fin.addCases (fun j₀ ↦ ?_) (fun r ↦ ?_) k
    · rw [Fin.append_left]
      have hcast : Fin.cast (Nat.add_assoc T 1 s).symm
          (Fin.natAdd T (Fin.castAdd s j₀)) = Fin.castAdd s (Fin.last T) := by
        ext; simp [Fin.eq_zero j₀]
      rw [hcast, Fin.append_left, Fin.snoc_last]
    · rw [Fin.append_right]
      have hcast : Fin.cast (Nat.add_assoc T 1 s).symm (Fin.natAdd T (Fin.natAdd 1 r)) =
          Fin.natAdd (T + 1) r := by
        ext; simp [Nat.add_assoc]
      rw [hcast, Fin.append_right]

private lemma supportFun_ne_bot_and_ne_top_of_univ {X : Type*} [MeasurableSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (heff : effDomain Phi S = Set.univ)
    {lam : Fin m → ℝ} (hlam : lam ∈ affineParamSet Phi S)
    {P₀ : Measure X} (hP₀ : P₀ ∈ singleHyp Phi S) :
    supportFun Phi S lam ≠ ⊥ ∧ supportFun Phi S lam ≠ ⊤ := by
  obtain ⟨hP₀_prob, hP₀_int, hP₀_S⟩ := mem_singleHyp_iff.mp hP₀
  have hmean_aff :
      (∫ x, Phi x ∂P₀) ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)) := by
    rw [heff, Set.image_univ, ← affineSpan_convexHull (Set.range Phi)]
    exact subset_affineSpan ℝ _ (integral_mem_convexHull_range hPhi hP₀_int)
  have hle_sup : ((dotProduct lam (∫ x, Phi x ∂P₀) : ℝ) : EReal) ≤ supportFun Phi S lam := by
    rw [supportFun_apply]
    exact le_biSup (fun y ↦ ((dotProduct lam y : ℝ) : EReal)) ⟨hP₀_S, hmean_aff⟩
  have hbot : supportFun Phi S lam ≠ ⊥ := fun h ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (h ▸ hle_sup))
  have hX : Nonempty X := by
    by_contra hneX
    rw [not_nonempty_iff] at hneX
    have h1 : P₀ Set.univ = 1 := hP₀_prob.measure_univ
    rw [Set.univ_eq_empty_iff.mpr hneX, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨x₀⟩ := hX
  have hsup_le : supportFun Phi S lam ≤ ((1 + dotProduct lam (Phi x₀) : ℝ) : EReal) :=
    mem_affineParamSet_iff.mp hlam x₀ (by simp [heff])
  have htop : supportFun Phi S lam ≠ ⊤ := fun h ↦
    EReal.coe_ne_top _ (top_le_iff.mp (h ▸ hsup_le))
  exact ⟨hbot, htop⟩

private lemma seqAffineProcess_ne_top_of_effDomain_eq_univ {X : Type*} [MeasurableSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hne : (singleHyp Phi S).Nonempty)
    (heff : effDomain Phi S = Set.univ)
    {lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)} {T : ℕ}
    (hlam : ∀ t < T, ∀ x : Fin t → X, lam t x ∈ affineParamSet Phi S) :
    ∀ t ≤ T, ∀ x : Fin t → X, seqAffineProcess Phi S lam t x ≠ ⊤
  | 0, _, _ => by simp
  | t + 1, ht, x => by
    classical
    obtain ⟨P₀, hP₀⟩ := hne
    have hne' : (singleHyp Phi S).Nonempty := ⟨P₀, hP₀⟩
    let prev : Fin t → X := fun i ↦ x i.castSucc
    have hprev_dom : prev ∈ seqDom (effDomain Phi S) t := by simp [heff]
    have hprev_ne : seqAffineProcess Phi S lam t prev ≠ ⊤ :=
      seqAffineProcess_ne_top_of_effDomain_eq_univ hPhi hne' heff hlam t
        (Nat.le_of_succ_le ht) prev
    have hx_eff : x (Fin.last t) ∈ effDomain Phi S := by simp [heff]
    obtain ⟨hbot, htop⟩ :=
      supportFun_ne_bot_and_ne_top_of_univ hPhi heff (hlam t ht prev) hP₀
    have hsingle_ne : singleAffineEVar Phi S (lam t prev) (x (Fin.last t)) ≠ ⊤ := by
      rw [singleAffineEVar_of_mem_of_ne hx_eff hbot htop]
      exact ENNReal.ofReal_ne_top
    rw [seqAffineProcess_succ]
    simp only [heff, mem_seqDom_iff, Set.mem_univ, implies_true, ↓reduceIte]
    change mulTop (seqAffineProcess Phi S lam t prev)
      (singleAffineEVar Phi S (lam t prev) (x (Fin.last t))) ≠ ⊤
    rw [mulTop_of_ne_top hprev_ne hsingle_ne]
    exact ENNReal.mul_ne_top hprev_ne hsingle_ne

private lemma measurable_dite_subtype {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {B : Set Y} (hB : MeasurableSet B) {g : B → Z} (hg : Measurable g) (z₀ : Z)
    [DecidablePred (· ∈ B)] :
    Measurable fun y : Y ↦ if hy : y ∈ B then g ⟨y, hy⟩ else z₀ := by
  intro s hs
  have hEmb : MeasurableEmbedding (Subtype.val : B → Y) := MeasurableEmbedding.subtype_coe hB
  have hpre : (fun y : Y ↦ if hy : y ∈ B then g ⟨y, hy⟩ else z₀) ⁻¹' s =
      (Subtype.val '' (g ⁻¹' s)) ∪ (Bᶜ ∩ {y : Y | z₀ ∈ s}) := by
    ext y
    by_cases hy : y ∈ B
    · simp only [Set.mem_preimage, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
        Set.mem_inter_iff, Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
      exact ⟨fun h ↦ ⟨⟨y, hy⟩, h, rfl⟩, by rintro ⟨⟨y', hy'⟩, h, rfl⟩; exact h⟩
    · simp only [Set.mem_preimage, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
        Set.mem_inter_iff, Set.mem_compl_iff, not_false_eq_true, true_and]
      refine ⟨fun h ↦ Or.inr h, ?_⟩
      rintro (⟨b, -, rfl⟩ | h)
      · exact absurd b.2 hy
      · exact h
  rw [hpre]
  exact (hEmb.measurableSet_image.mpr (hg hs)).union (hB.compl.inter (MeasurableSet.const _))

end Helpers

/-! ### Inductive Domination Step and Global Sequence (`thm:eprocess_maj`) -/

section InductiveStep

private noncomputable def contEnv {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (E : (s : ℕ) → (Fin s → X) → ℝ≥0∞) {t : ℕ} (x : Fin t → X) : ℝ≥0∞ :=
  ⨆ Q ∈ condHyp Phi S, ⨆ τ : {τ // IsBoundedStoppingTime τ},
    ∫⁻ ω, evalProcessAt (shiftProcess E x) τ.1 ω ∂Q

/-- Inductive step for `thm:eprocess_maj`: when `ℋ_{Φ, S} ≠ ∅`, `𝒳_{Φ, S} = X`, and `S` is
Borel, any level-`T` (`T ≥ 1`) dominating prefix extends by a Borel map `λ_T : X^T → Λ_{Φ, S}` to
a level-`T + 1` dominating prefix. -/
theorem exists_step_dominatesAtLevel_succ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS : MeasurableSet S) (hS_conv : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) (heff : effDomain Phi S = Set.univ)
    {E : (s : ℕ) → (Fin s → X) → ℝ≥0∞} (hE : IsSeqEProcess (condHyp Phi S) E)
    (T : ℕ) (hT : 1 ≤ T) (lamPrev : (t : ℕ) → (Fin t → X) → (Fin m → ℝ))
    (hlamPrev_meas : ∀ t, Measurable (lamPrev t))
    (hdom : DominatesAtLevel Phi S E lamPrev T) :
    ∃ lamT : (Fin T → X) → (Fin m → ℝ),
      Measurable lamT ∧ (∀ x : Fin T → X, lamT x ∈ affineParamSet Phi S) ∧
        DominatesAtLevel Phi S E (fun t ↦ if h : t = T then h ▸ lamT else lamPrev t) (T + 1) := by
  classical
  obtain ⟨P₀, hP₀⟩ := hne
  have hne' : (singleHyp Phi S).Nonempty := ⟨P₀, hP₀⟩
  obtain ⟨hP₀_prob, hP₀_int, hP₀_S⟩ := mem_singleHyp_iff.mp hP₀
  obtain ⟨Q_any, hQ_any⟩ := condHyp_nonempty_of_singleHyp hPhi hne'
  have hE_meas : IsNonnegProcess E := (isSeqEProcess_iff.mp hE).1
  have heff_meas : MeasurableSet (effDomain Phi S) := heff ▸ MeasurableSet.univ
  have hprev_meas : Measurable (seqAffineProcess Phi S lamPrev T) :=
    (isNonnegProcess_iff.mp (isNonnegProcess_seqAffineProcess hPhi heff_meas hlamPrev_meas)) T
  have hprev_ne_top : ∀ t ≤ T, ∀ x : Fin t → X, seqAffineProcess Phi S lamPrev t x ≠ ⊤ :=
    seqAffineProcess_ne_top_of_effDomain_eq_univ hPhi hne' heff
      fun t ht x ↦ ((dominatesAtLevel_iff.mp hdom).1 t ht).2 x (by simp [heff])
  let B : Set (Fin T → X) := {x | 0 < seqAffineProcess Phi S lamPrev T x}
  have hB_meas : MeasurableSet B := measurableSet_Ioi.preimage hprev_meas
  have : StandardBorelSpace B := hB_meas.standardBorel
  let Etilde (a : B) : (s : ℕ) → (Fin s → X) → ℝ≥0∞ :=
    fun s y ↦ shiftProcess E a.1 s y / seqAffineProcess Phi S lamPrev T a.1
  have hEtilde_eproc (a : B) : IsSeqEProcess (condHyp Phi S) (Etilde a) := by
    let d : ℝ≥0∞ := seqAffineProcess Phi S lamPrev T a.1
    have hd_pos : 0 < d := a.2
    have hd_ne_top : d ≠ ⊤ := hprev_ne_top T le_rfl a.1
    refine isSeqEProcess_iff.mpr
      ⟨isNonnegProcess_iff.mpr fun s ↦ (isNonnegProcess_iff.mp (hE_meas.shift a.1) s).div_const d,
        fun y₀ ↦ ?_, fun Q hQ τ hτ ↦ ?_⟩
    · have : IsProbabilityMeasure Q_any := (mem_condHyp_iff.mp hQ_any).1
      have h0 : E T a.1 =
          ∫⁻ ω, evalProcessAt (shiftProcess E a.1) (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω ∂Q_any := by
        have hev : (fun ω : ℕ → X ↦
            evalProcessAt (shiftProcess E a.1) (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω) =
            fun _ ↦ E T a.1 :=
          funext fun ω ↦ by rw [evalProcessAt_const, shiftProcess_zero]
        rw [hev, lintegral_const, measure_univ, mul_one]
      have hle_d : E T a.1 ≤ d :=
        h0 ▸ (dominatesAtLevel_iff.mp hdom).2 T hT le_rfl a.1 Q_any hQ_any
          (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) (isBoundedStoppingTime_const 0)
      dsimp only [Etilde]
      rw [shiftProcess_zero]
      exact ENNReal.div_le_of_le_mul' (by simpa using hle_d)
    · have heval (ω : ℕ → X) :
          evalProcessAt (Etilde a) τ ω = evalProcessAt (shiftProcess E a.1) τ ω / d := by
        cases hτω : τ ω with
        | top => rw [evalProcessAt_top hτω, evalProcessAt_top hτω, ENNReal.zero_div]
        | coe s => rw [evalProcessAt_coe hτω, evalProcessAt_coe hτω]
      simp_rw [heval, ENNReal.div_eq_inv_mul]
      rw [lintegral_const_mul _ (measurable_evalProcessAt (hE_meas.shift a.1)
        (isBoundedStoppingTime_iff.mp hτ).1)]
      have hdom_a := (dominatesAtLevel_iff.mp hdom).2 T hT le_rfl a.1 Q hQ τ hτ
      calc d⁻¹ * (∫⁻ ω, evalProcessAt (shiftProcess E a.1) τ ω ∂Q) ≤ d⁻¹ * d := by gcongr
        _ = d * d⁻¹ := mul_comm _ _
        _ ≤ 1 := ENNReal.mul_inv_le_one d
  choose l_pt hl_pt_mem hl_pt_dom using fun a : B ↦
    exists_affineParam_dominates_one hPhi hS_conv hne' heff (hEtilde_eproc a)
  let join : B × X → Fin (T + 1) → X := fun p ↦ @Fin.snoc T (fun _ ↦ X) p.1.1 p.2
  have hjoin_meas : Measurable join := Measurable.of_eval fun i ↦ Fin.lastCases
    (by simp only [join, Fin.snoc_last]; exact measurable_snd)
    (fun j ↦ by
      simp only [join, Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_fst)) i
  have hdom_pointwise (a : B) (x : X) :
      contEnv Phi S E (join (a, x)) / seqAffineProcess Phi S lamPrev T a.1 ≤
        ENNReal.ofReal (1 + l_pt a ⬝ᵥ Phi x - (supportFun Phi S (l_pt a)).toReal) := by
    let d : ℝ≥0∞ := seqAffineProcess Phi S lamPrev T a.1
    have hd_ne_zero : d ≠ 0 := a.2.ne'
    have hd_ne_top : d ≠ ⊤ := hprev_ne_top T le_rfl a.1
    obtain ⟨hbot, htop⟩ := supportFun_ne_bot_and_ne_top_of_univ hPhi heff (hl_pt_mem a) hP₀
    have hx_eff : x ∈ effDomain Phi S := by simp [heff]
    have hval_eq : seqAffineProcess Phi S (fun _ _ ↦ l_pt a) 1 (fun _ : Fin 1 ↦ x) =
        ENNReal.ofReal (1 + l_pt a ⬝ᵥ Phi x - (supportFun Phi S (l_pt a)).toReal) := by
      rw [seqAffineProcess_succ]
      simp only [show (fun i : Fin 0 ↦ (fun _ : Fin 1 ↦ x) i.castSucc) ∈
        seqDom (effDomain Phi S) 0 by simp, ↓reduceIte, seqAffineProcess_zero, mulTop_one_left]
      exact singleAffineEVar_of_mem_of_ne hx_eff hbot htop
    rw [ENNReal.div_le_iff hd_ne_zero hd_ne_top]
    refine iSup₂_le fun Q hQ ↦ iSup_le fun ⟨τ, hτ⟩ ↦ ?_
    have heval (ω : ℕ → X) :
        evalProcessAt (shiftProcess E (join (a, x))) τ ω / d =
          evalProcessAt (shiftProcess (Etilde a) (fun _ : Fin 1 ↦ x)) τ ω := by
      cases hτω : τ ω with
      | top => rw [evalProcessAt_top hτω, evalProcessAt_top hτω, ENNReal.zero_div]
      | coe s =>
        rw [evalProcessAt_coe hτω, evalProcessAt_coe hτω]
        have hsh := congrFun (congrFun (shiftProcess_shiftProcess_one E a.1 x) s) (seqPrefix s ω)
        change shiftProcess E (Fin.snoc a.1 x) s (seqPrefix s ω) / d =
          shiftProcess (fun s y ↦ shiftProcess E a.1 s y / d) (fun _ ↦ x) s (seqPrefix s ω)
        rw [← hsh]
        simp_rw [shiftProcess_apply]
    have hdiv_le : (∫⁻ ω, evalProcessAt (shiftProcess E (join (a, x))) τ ω ∂Q) / d ≤
        ENNReal.ofReal (1 + l_pt a ⬝ᵥ Phi x - (supportFun Phi S (l_pt a)).toReal) := by
      rw [ENNReal.div_eq_inv_mul, ← lintegral_const_mul _ (measurable_evalProcessAt
        (hE_meas.shift (join (a, x))) (isBoundedStoppingTime_iff.mp hτ).1)]
      simp_rw [← ENNReal.div_eq_inv_mul, heval]
      rw [← hval_eq]
      exact (dominatesAtLevel_iff.mp (hl_pt_dom a)).2 1 le_rfl le_rfl (fun _ ↦ x) Q hQ τ hτ
    exact (ENNReal.div_le_iff hd_ne_zero hd_ne_top).mp hdiv_le
  have hcont_ne_top (a : B) (x : X) : contEnv Phi S E (join (a, x)) ≠ ⊤ := by
    have hd_ne_zero : seqAffineProcess Phi S lamPrev T a.1 ≠ 0 := a.2.ne'
    have hd_ne_top : seqAffineProcess Phi S lamPrev T a.1 ≠ ⊤ := hprev_ne_top T le_rfl a.1
    have hlt := ((ENNReal.div_le_iff hd_ne_zero hd_ne_top).mp (hdom_pointwise a x)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd_ne_top.lt_top)
    exact hlt.ne
  let S_aff : Set (Fin m → ℝ) := S ∩ (affineSpan ℝ (Set.range Phi) : Set (Fin m → ℝ))
  have hS_aff_meas : MeasurableSet S_aff :=
    hS.inter (AffineSubspace.isClosed_of_finiteDimensional _).measurableSet
  have : StandardBorelSpace S_aff := hS_aff_meas.standardBorel
  have hS_aff_ne : S_aff.Nonempty := by
    refine ⟨∫ x, Phi x ∂P₀, hP₀_S, ?_⟩
    rw [← affineSpan_convexHull (Set.range Phi)]
    exact subset_affineSpan ℝ _ (integral_mem_convexHull_range hPhi hP₀_int)
  let u_ereal : B × (X × S_aff) → EReal := fun p ↦ (contEnv Phi S E (join (p.1, p.2.1)) : EReal)
  have hu_ereal_usa : UpperSemianalytic u_ereal := by
    have husa := upperSemianalytic_continuationEnvelope hPhi hS hS_conv hE_meas (T + 1)
    exact husa.comp_measurable
      (hjoin_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  let u_num : B × (X × S_aff) → ℝ := fun p ↦ (u_ereal p).toReal
  have hu_num_usa : UpperSemianalytic u_num :=
    hu_ereal_usa.toReal (fun _ ↦ EReal.coe_ennreal_ne_bot _)
      (fun p ↦ EReal.coe_ennreal_eq_top_iff.not.mpr (hcont_ne_top p.1 p.2.1))
  let denom_real : B × (X × S_aff) → ℝ := fun p ↦ (seqAffineProcess Phi S lamPrev T p.1.1).toReal
  have hdenom_meas : Measurable denom_real :=
    ENNReal.measurable_toReal.comp (hprev_meas.comp (measurable_subtype_coe.comp measurable_fst))
  have hdenom_pos : ∀ p, 0 < denom_real p :=
    fun p ↦ ENNReal.toReal_pos p.1.2.ne' (hprev_ne_top T le_rfl p.1.1)
  let u_real : B × (X × S_aff) → ℝ := fun p ↦ u_num p / denom_real p
  have hu_real_usa : UpperSemianalytic u_real :=
    hu_num_usa.div_pos_of_measurable hdenom_meas hdenom_pos
  have hu_real_eq (a : B) (x : X) (z : S_aff) :
      u_real (a, (x, z)) =
        (contEnv Phi S E (join (a, x)) / seqAffineProcess Phi S lamPrev T a.1).toReal := by
    simp only [u_real, u_num, u_ereal, denom_real, EReal.toReal_coe_ennreal, ENNReal.toReal_div]
  let f : B × (X × S_aff) → ℝ := fun p ↦ u_real p - 1
  have hf_usa : UpperSemianalytic f :=
    hu_real_usa.sub (PaperLib.MeasureTheory.lowerSemianalytic_const (1 : ℝ))
  let phi_feat : X × S_aff → Fin m → ℝ := fun b ↦ Phi b.1 - b.2.1
  have hphi_feat : Measurable phi_feat :=
    (hPhi.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd)
  have hl_dom_feat : ∀ (a : B) (b : X × S_aff), f (a, b) ≤ l_pt a ⬝ᵥ phi_feat b := by
    intro a ⟨x, z⟩
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdom_pointwise a x)
    have hnonneg : 0 ≤ 1 + l_pt a ⬝ᵥ Phi x - (supportFun Phi S (l_pt a)).toReal := by
      have hle := mem_affineParamSet_iff.mp (hl_pt_mem a) x (by simp [heff])
      obtain ⟨hbot, htop⟩ := supportFun_ne_bot_and_ne_top_of_univ hPhi heff (hl_pt_mem a) hP₀
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle
      linarith
    rw [ENNReal.toReal_ofReal hnonneg, ← hu_real_eq a x z] at htoReal
    have hz_le : l_pt a ⬝ᵥ z.1 ≤ (supportFun Phi S (l_pt a)).toReal := by
      obtain ⟨hbot, htop⟩ := supportFun_ne_bot_and_ne_top_of_univ hPhi heff (hl_pt_mem a) hP₀
      have hsup : ((l_pt a ⬝ᵥ z.1 : ℝ) : EReal) ≤ supportFun Phi S (l_pt a) := by
        rw [supportFun_apply, heff, Set.image_univ]
        exact le_biSup (fun y ↦ ((l_pt a ⬝ᵥ y : ℝ) : EReal)) z.2
      rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hsup
    dsimp only [f, phi_feat]
    rw [dotProduct_sub]
    linarith
  obtain ⟨lamB, hlamB_meas, hlamB_dom⟩ :=
    PaperLib.MeasureTheory.exists_measurable_dotProduct_hyperplane_selection hf_usa hphi_feat
      ⟨l_pt, hl_dom_feat⟩
  have hlamB_param (a : B) : lamB a ∈ affineParamSet Phi S := by
    refine mem_affineParamSet_iff.mpr fun x _ ↦ ?_
    obtain ⟨z₀, hz₀⟩ := hS_aff_ne
    have hf_nonneg : (-1 : ℝ) ≤ f (a, (x, ⟨z₀, hz₀⟩)) := by
      dsimp only [f]; linarith [show (0 : ℝ) ≤ u_real (a, (x, ⟨z₀, hz₀⟩)) from by
        rw [hu_real_eq]; exact ENNReal.toReal_nonneg]
    rw [supportFun_apply, heff, Set.image_univ]
    refine iSup₂_le fun z hz ↦ EReal.coe_le_coe_iff.mpr ?_
    have hdom := hlamB_dom a (x, ⟨z, hz⟩)
    dsimp only [f, phi_feat] at hdom
    rw [dotProduct_sub] at hdom
    have hnonneg_u : 0 ≤ u_real (a, (x, ⟨z, hz⟩)) := by
      rw [hu_real_eq]; exact ENNReal.toReal_nonneg
    linarith
  have hlamB_u_le (a : B) (x : X) :
      contEnv Phi S E (join (a, x)) / seqAffineProcess Phi S lamPrev T a.1 ≤
        ENNReal.ofReal (1 + lamB a ⬝ᵥ Phi x - (supportFun Phi S (lamB a)).toReal) := by
    obtain ⟨z₀, hz₀⟩ := hS_aff_ne
    obtain ⟨hbot, htop⟩ :=
      supportFun_ne_bot_and_ne_top_of_univ hPhi heff (hlamB_param a) hP₀
    have hsup_le : (supportFun Phi S (lamB a)).toReal ≤
        1 + lamB a ⬝ᵥ Phi x - u_real (a, (x, ⟨z₀, hz₀⟩)) := by
      have hsup : supportFun Phi S (lamB a) ≤
          ((1 + lamB a ⬝ᵥ Phi x - u_real (a, (x, ⟨z₀, hz₀⟩)) : ℝ) : EReal) := by
        rw [supportFun_apply, heff, Set.image_univ]
        refine iSup₂_le fun z hz ↦ EReal.coe_le_coe_iff.mpr ?_
        have hdom := hlamB_dom a (x, ⟨z, hz⟩)
        have hueq : u_real (a, (x, ⟨z, hz⟩)) = u_real (a, (x, ⟨z₀, hz₀⟩)) := by
          rw [hu_real_eq]
        dsimp only [f, phi_feat] at hdom
        rw [dotProduct_sub, hueq] at hdom
        linarith
      rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hsup
    rw [hu_real_eq] at hsup_le
    have hof : (contEnv Phi S E (join (a, x)) / seqAffineProcess Phi S lamPrev T a.1) =
        ENNReal.ofReal
          (contEnv Phi S E (join (a, x)) / seqAffineProcess Phi S lamPrev T a.1).toReal :=
      (ENNReal.ofReal_toReal (ENNReal.div_ne_top (hcont_ne_top a x) a.2.ne')).symm
    rw [hof]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let lamT : (Fin T → X) → (Fin m → ℝ) := fun prev ↦ if h : prev ∈ B then lamB ⟨prev, h⟩ else 0
  have hlamT_meas : Measurable lamT := measurable_dite_subtype hB_meas hlamB_meas 0
  have hlamT_mem (prev : Fin T → X) : lamT prev ∈ affineParamSet Phi S := by
    dsimp only [lamT]; split_ifs with h
    · exact hlamB_param ⟨prev, h⟩
    · exact zero_mem_affineParamSet Phi S
  let lamNew : (t : ℕ) → (Fin t → X) → (Fin m → ℝ) :=
    fun t ↦ if h : t = T then h ▸ lamT else lamPrev t
  have hlamNew_lt {t : ℕ} (ht : t < T) : lamNew t = lamPrev t := by
    dsimp only [lamNew]; split_ifs with h
    · exact absurd h ht.ne
    · rfl
  have hlamNew_T : lamNew T = lamT := by
    dsimp only [lamNew]; split_ifs with h
    · rfl
    · exact absurd rfl h
  have hlamNew_dom : DominatesAtLevel Phi S E lamNew (T + 1) := by
    refine dominatesAtLevel_iff.mpr ⟨fun t ht ↦ ?_, fun t ht1 ht2 x Q hQ τ hτ ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · rw [hlamNew_lt hlt]; exact (dominatesAtLevel_iff.mp hdom).1 t hlt
      · rw [hlamNew_T]; exact ⟨hlamT_meas, fun prev _ ↦ hlamT_mem prev⟩
    · rcases Nat.le_succ_iff.mp ht2 with hle | rfl
      · have hproc : seqAffineProcess Phi S lamNew t = seqAffineProcess Phi S lamPrev t :=
          seqAffineProcess_congr_lt (fun s hs ↦ hlamNew_lt (lt_of_lt_of_le hs hle)) t le_rfl
        rw [hproc]; exact (dominatesAtLevel_iff.mp hdom).2 t ht1 hle x Q hQ τ hτ
      · let prev : Fin T → X := fun i ↦ x i.castSucc
        let xLast : X := x (Fin.last T)
        have hx_snoc : @Fin.snoc T (fun _ ↦ X) prev xLast = x := Fin.snoc_init_self x
        have hproc_prev : seqAffineProcess Phi S lamNew T prev =
            seqAffineProcess Phi S lamPrev T prev :=
          congrFun (seqAffineProcess_congr_lt (fun s hs ↦ hlamNew_lt hs) T le_rfl) prev
        have hproc_succ : seqAffineProcess Phi S lamNew (T + 1) x =
            mulTop (seqAffineProcess Phi S lamPrev T prev)
              (singleAffineEVar Phi S (lamT prev) xLast) := by
          rw [seqAffineProcess_succ]
          simp only [heff, mem_seqDom_iff, Set.mem_univ, implies_true, ↓reduceIte]
          change mulTop (seqAffineProcess Phi S lamNew T prev)
            (singleAffineEVar Phi S (lamNew T prev) xLast) = _
          rw [hproc_prev, hlamNew_T]
        rw [hproc_succ]
        by_cases hprev_B : prev ∈ B
        · let a : B := ⟨prev, hprev_B⟩
          have hlamT_a : lamT prev = lamB a := by
            dsimp only [lamT]; split_ifs; rfl
          obtain ⟨hbot, htop⟩ :=
            supportFun_ne_bot_and_ne_top_of_univ hPhi heff (hlamB_param a) hP₀
          have hx_eff : xLast ∈ effDomain Phi S := by simp [heff]
          have hsingle_eq : singleAffineEVar Phi S (lamT prev) xLast =
              ENNReal.ofReal (1 + lamB a ⬝ᵥ Phi xLast - (supportFun Phi S (lamB a)).toReal) := by
            rw [hlamT_a, singleAffineEVar_of_mem_of_ne hx_eff hbot htop]
          have hprev_ne : seqAffineProcess Phi S lamPrev T prev ≠ ⊤ := hprev_ne_top T le_rfl prev
          have hmul_eq : mulTop (seqAffineProcess Phi S lamPrev T prev)
              (singleAffineEVar Phi S (lamT prev) xLast) =
              seqAffineProcess Phi S lamPrev T prev * singleAffineEVar Phi S (lamT prev) xLast :=
            mulTop_of_ne_top hprev_ne (hsingle_eq ▸ ENNReal.ofReal_ne_top)
          rw [hmul_eq, hsingle_eq]
          have hbound_a :=
            (ENNReal.div_le_iff hprev_B.ne' hprev_ne).mp (hlamB_u_le a xLast)
          have hle_env : ∫⁻ ω, evalProcessAt (shiftProcess E x) τ ω ∂Q ≤
              contEnv Phi S E (join (a, xLast)) := by
            have hj : join (a, xLast) = x := hx_snoc
            rw [hj]
            exact le_biSup (fun Q' ↦ ⨆ τ' : {τ // IsBoundedStoppingTime τ},
              ∫⁻ ω, evalProcessAt (shiftProcess E x) τ'.1 ω ∂Q') hQ
              |> le_trans (le_iSup (fun τ' : {τ // IsBoundedStoppingTime τ} ↦
                ∫⁻ ω, evalProcessAt (shiftProcess E x) τ'.1 ω ∂Q) ⟨τ, hτ⟩)
          exact hle_env.trans (hbound_a.trans (by rw [mul_comm]))
        · have hprev_zero : seqAffineProcess Phi S lamPrev T prev = 0 := by
            by_contra hnz
            exact hprev_B (pos_iff_ne_zero.mpr hnz)
          have hx_eff : xLast ∈ effDomain Phi S := by simp [heff]
          rw [mem_effDomain_iff] at hx_eff
          obtain ⟨P_x, hP_x, hP_x_pos⟩ := hx_eff
          have hbound_prev : ∀ Q' ∈ condHyp Phi S, ∀ τ' : (ℕ → X) → WithTop ℕ,
              IsBoundedStoppingTime τ' →
              ∫⁻ ω, evalProcessAt (shiftProcess E prev) τ' ω ∂Q' ≤ 0 := fun Q' hQ' τ' hτ' ↦
            hprev_zero ▸ (dominatesAtLevel_iff.mp hdom).2 T hT le_rfl prev Q' hQ' τ' hτ'
          have hmul_zero := mul_lintegral_shift_le_of_le hPhi (hE_meas.shift prev) hbound_prev
            hP_x xLast hQ hτ
          rw [shiftProcess_shiftProcess_one E prev xLast, hx_snoc, nonpos_iff_eq_zero,
            mul_eq_zero] at hmul_zero
          rcases hmul_zero with hP0 | hI0
          · exact absurd hP0 hP_x_pos.ne'
          · rw [hI0]; exact zero_le
  exact ⟨lamT, hlamT_meas, hlamT_mem, hlamNew_dom⟩

/-- Existence of a globally dominating predictable affine parameter sequence `λ^∞ ∈ Λ_{Φ, S}^∞`
under `ℋ_{Φ, S} ≠ ∅`, `𝒳_{Φ, S} = X`, and `S` Borel (`thm:eprocess_maj`, restricted case). -/
theorem exists_seqAffineParam_dominates_of_effDomain_eq_univ {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS : MeasurableSet S) (hS_conv : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) (heff : effDomain Phi S = Set.univ)
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hE : IsSeqEProcess (condHyp Phi S) E) :
    ∃ lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ),
      IsSeqAffineParam Phi S lam ∧
        ∀ (t : ℕ) (x : Fin t → X), E t x ≤ seqAffineProcess Phi S lam t x := by
  classical
  let State (n : ℕ) :=
    { lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ) //
      (∀ t, Measurable (lam t)) ∧ DominatesAtLevel Phi S E lam (n + 1) }
  have hbase_ex := exists_affineParam_dominates_one hPhi hS_conv hne heff hE
  let lam0 : (Fin m → ℝ) := Classical.choose hbase_ex
  have hdom0 : DominatesAtLevel Phi S E (fun _ _ ↦ lam0) 1 := (Classical.choose_spec hbase_ex).2
  let state0 : State 0 := ⟨fun _ _ ↦ lam0, fun _ ↦ measurable_const, hdom0⟩
  let stepFn : ∀ n : ℕ, State n → State (n + 1) := fun n s ↦ by
    have hex := exists_step_dominatesAtLevel_succ hPhi hS hS_conv hne heff hE (n + 1)
      (Nat.succ_pos n) s.1 s.2.1 s.2.2
    let lamT := Classical.choose hex
    have hspec := Classical.choose_spec hex
    refine ⟨fun t ↦ if h : t = n + 1 then h ▸ lamT else s.1 t, fun t ↦ ?_, hspec.2.2⟩
    by_cases h : t = n + 1
    · subst h; simp only [↓reduceDIte]; exact hspec.1
    · simp [h, s.2.1 t]
  let seqState : ∀ n : ℕ, State n := Nat.rec state0 stepFn
  have hcompat : ∀ (n t : ℕ), t ≤ n → (seqState n).1 t = (seqState t).1 t := by
    intro n
    induction n with
    | zero => intro t ht; obtain rfl : t = 0 := Nat.le_zero.mp ht; rfl
    | succ n ih =>
      intro t ht
      rcases Nat.le_succ_iff.mp ht with hle | rfl
      · have hne_t : t ≠ n + 1 := (Nat.lt_succ_of_le hle).ne
        have hstep : (seqState (n + 1)).1 t =
            if h : t = n + 1 then h ▸ Classical.choose (exists_step_dominatesAtLevel_succ hPhi hS
              hS_conv hne heff hE (n + 1) (Nat.succ_pos n) (seqState n).1 (seqState n).2.1
              (seqState n).2.2) else (seqState n).1 t := rfl
        rw [hstep]
        split_ifs with h
        · exact absurd h hne_t
        · exact ih t hle
      · rfl
  let lamInf : (t : ℕ) → (Fin t → X) → (Fin m → ℝ) := fun t ↦ (seqState t).1 t
  have hlamInf_param : IsSeqAffineParam Phi S lamInf := by
    refine isSeqAffineParam_iff.mpr fun t ↦ ?_
    exact (dominatesAtLevel_iff.mp (seqState t).2.2).1 t (Nat.lt_succ_self t)
  refine ⟨lamInf, hlamInf_param, fun t x ↦ ?_⟩
  cases t with
  | zero =>
    rw [seqAffineProcess_zero]
    exact (isSeqEProcess_iff.mp hE).2.1 x
  | succ k =>
    have hcongr : ∀ s < k + 1, lamInf s = (seqState k).1 s :=
      fun s hs ↦ (hcompat k s (Nat.lt_succ_iff.mp hs)).symm
    have hproc := congrFun (seqAffineProcess_congr_lt (Phi := Phi) (S := S) hcongr (k + 1) le_rfl) x
    rw [hproc]
    obtain ⟨Q_any, hQ_any⟩ := condHyp_nonempty_of_singleHyp hPhi hne
    have : IsProbabilityMeasure Q_any := (mem_condHyp_iff.mp hQ_any).1
    have h0 : E (k + 1) x =
        ∫⁻ ω, evalProcessAt (shiftProcess E x) (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω ∂Q_any := by
      have hev : (fun ω : ℕ → X ↦
          evalProcessAt (shiftProcess E x) (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω) =
          fun _ ↦ E (k + 1) x :=
        funext fun ω ↦ by rw [evalProcessAt_const, shiftProcess_zero]
      rw [hev, lintegral_const, measure_univ, mul_one]
    rw [h0]
    exact (dominatesAtLevel_iff.mp (seqState k).2.2).2 (k + 1) (Nat.succ_pos k) le_rfl x Q_any
      hQ_any (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) (isBoundedStoppingTime_const 0)

end InductiveStep

end Papers.arxiv_2606_06769
