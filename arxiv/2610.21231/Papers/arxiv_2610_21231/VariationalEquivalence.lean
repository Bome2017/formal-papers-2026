module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21231.VariationalBasics
public import Papers.arxiv_2610_21231.VariationalSubadditivity

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Equivalence of Divergence- and Information-Subadditivity, and Binary Reduction

Formalization of Theorem 2, Lemma 2, and the bridge
to Lemma 3 for *On the Subadditivity of Mutual $f$-Information*
(`arXiv:2610.21231v1`), proved under standard Lean axioms.

## Main declarations

* `StrictConvexAtOne`, `strictConvexAtOne_of_strictConvexOn`: strict convexity of $f$ at $1$.
* `infoSubadditive_of_divergenceSubadditive`, `divergenceSubadditive_of_infoSubadditive`,
  `divergenceSubadditive_iff_infoSubadditive`: Theorem 2.
* `isDivergenceSubadditive_of_binary`: Lemma 2.
* `isDivergenceSubadditive_integralInvTransform_Ici_of_binary`,
  `isDivergenceSubadditive_integralInvTransform_Ico_of_binary`,
  `lemma3_counterexample_unit_interval`: Lemma 3 bridge and erratum.

## Source correspondence & errata

* `For_ITW2_cleanedup.tex`: Theorem 2,
  Lemma 2, Lemma 3.
* Erratum in Lemma 3: for $\nu < \infty$, $G([0, \nu)) = [0, \infty)$ requires
  $\lim_{x \to \nu^-} G(x) = +\infty$, witnessed by `lemma3_counterexample_unit_interval`.
-/

public section

universe u

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

section StrictConvexAtOne

/-- Strict convexity of `f` at `1`: for `0 < u < 1 < v` and positive weights `a + b = 1` with
`a * u + b * v = 1`, `f 1 < a * f u + b * f v`. -/
def StrictConvexAtOne (f : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → u < 1 → 1 < v → ∀ a b : ℝ, 0 < a → 0 < b →
    a + b = 1 → a * u + b * v = 1 → f 1 < a * f u + b * f v

/-- Definitional unfolding of `StrictConvexAtOne`. -/
theorem strictConvexAtOne_def (f : ℝ → ℝ) : StrictConvexAtOne f = (∀ u v : ℝ, 0 < u →
    u < 1 → 1 < v → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a * u + b * v = 1 →
    f 1 < a * f u + b * f v) := by rfl

/-- Equivalence characterization of `StrictConvexAtOne`. -/
theorem strictConvexAtOne_iff (f : ℝ → ℝ) : StrictConvexAtOne f ↔ ∀ u v : ℝ, 0 < u →
    u < 1 → 1 < v → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a * u + b * v = 1 →
    f 1 < a * f u + b * f v := by rfl

/-- Every function strictly convex on `(0, ∞)` is strictly convex at `1`. -/
theorem strictConvexAtOne_of_strictConvexOn {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f) :
    StrictConvexAtOne f := fun _ _ hu0 hu1 hv1 _ _ ha hb hab h ↦ by
  simpa [smul_eq_mul, h] using hf.2 hu0 (zero_lt_one.trans hv1) (hu1.trans hv1).ne ha hb hab

end StrictConvexAtOne

section EquivalenceTheorem

private lemma pmf_sum_eq_one {α : Type*} [Fintype α] (μ : PMF α) : ∑ x : α, μ x = 1 :=
  (tsum_fintype μ).symm.trans μ.tsum_coe
private lemma pmf_toReal_eq_zero_iff {α : Type*} (μ : PMF α) (x : α) :
    (μ x).toReal = 0 ↔ μ x = 0 :=
  ⟨fun h ↦ ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (μ.apply_ne_top x),
    fun h ↦ by simp [h]⟩
private lemma pmf_prod_ac {γ δ : Type*} {p₁ q₁ : PMF γ} {p₂ q₂ : PMF δ}
    (h₁ : ∀ x, q₁ x = 0 → p₁ x = 0) (h₂ : ∀ y, q₂ y = 0 → p₂ y = 0) :
    ∀ w : γ × δ, (q₁.prod q₂) w = 0 → (p₁.prod p₂) w = 0 := fun ⟨x, y⟩ hw ↦ by
  rw [PMF.prod_apply, mul_eq_zero] at hw
  exact PMF.prod_apply _ _ _ ▸ hw.elim (fun hx ↦ by simp [h₁ x hx]) (fun hy ↦ by simp [h₂ y hy])
private lemma condLawPMF_prod_eq_of_isMarkovChain {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hmk : IsMarkovChain P Y X Z)
    (x : α) (hx : P (X ⁻¹' {x}) ≠ 0) :
    condLawPMF P X (fun ω ↦ (Y ω, Z ω)) hX (hY.prodMk hZ) x hx =
      (condLawPMF P X Y hX hY x hx).prod (condLawPMF P X Z hX hZ x hx) := by
  ext ⟨y, z⟩; simp only [condLawPMF_apply, PMF.prod_apply]
  rw [show X ⁻¹' {x} ∩ (fun ω ↦ (Y ω, Z ω)) ⁻¹' {(y, z)} = X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z} by
      ext ω; simp [Prod.ext_iff, and_assoc], ← mul_one (P (_ ∩ _ ∩ _)),
    ← ENNReal.mul_inv_cancel hx (measure_ne_top P _), ← mul_assoc,
    (isMarkovChain_iff P Y X Z).mp hmk x y z]; ring

/-- Forward implication of Theorem 2: divergence-subadditivity implies
information-subadditivity (without continuity/positivity of `G` or strict convexity of `f`). -/
theorem infoSubadditive_of_divergenceSubadditive {G f : ℝ → ℝ}
    (hdiv : IsDivergenceSubadditive.{u} G f) : IsInfoSubadditive.{u} G f := by
  refine (isInfoSubadditive_iff G f).mpr
    ⟨hdiv.isAdmissiblePair, fun {Ω α β γ} _ _ _ _ _ _ _ _ _ _ P _ X Y Z hX hY hZ hmk ↦
      le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  obtain ⟨qY, hqY, hltY⟩ :=
    exists_lt_of_variationalGFInfo_lt (G := G) (f := f) P X Y hX hY (half_pos hε)
  obtain ⟨qZ, hqZ, hltZ⟩ :=
    exists_lt_of_variationalGFInfo_lt (G := G) (f := f) P X Z hX hZ (half_pos hε)
  have hqYZ : ∀ p : β × γ, P ((fun ω ↦ (Y ω, Z ω)) ⁻¹' {p}) ≠ 0 → (qY.prod qZ) p ≠ 0 :=
    fun ⟨y, z⟩ hp ↦ PMF.prod_apply _ _ _ ▸ mul_ne_zero
      (hqY y fun h0 ↦ hp (measure_mono_null (fun ω h ↦ (Prod.ext_iff.mp h).1) h0))
      (hqZ z fun h0 ↦ hp (measure_mono_null (fun ω h ↦ (Prod.ext_iff.mp h).2) h0))
  refine (variationalGFInfo_le_sum hdiv.isAdmissiblePair hX (hY.prodMk hZ) (qY.prod qZ)
    hqYZ).trans_lt (lt_of_le_of_lt ?_ ((add_lt_add hltY hltZ).trans_eq (by ring)))
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : P (X ⁻¹' {x}) = 0; · simp [hx]
  simp only [dite_eq_right_of_eq_false (eq_false hx)]
  rw [condLawPMF_prod_eq_of_isMarkovChain hX hY hZ hmk x hx, ← mul_add]
  have hac {δ : Type u} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ] (W : Ω → δ)
      (hW : Measurable W) (q : PMF δ) (hq : ∀ w, P (W ⁻¹' {w}) ≠ 0 → q w ≠ 0) (w) (hw : q w = 0) :
      condLawPMF P X W hX hW x hx w = 0 := by
    simp [condLawPMF_apply,
      measure_mono_null Set.inter_subset_right (by_contra fun h ↦ hq w h hw)]
  exact mul_le_mul_of_nonneg_left (hdiv.le _ qY _ qZ (hac Y hY qY hqY) (hac Z hZ qZ hqZ))
    ENNReal.toReal_nonneg

private lemma variationalGFDiv_eq_zero_of_fDivMax_eq_zero {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {G f : ℝ → ℝ} (hGf : IsAdmissiblePair G f)
    (h0 : fDivMax f = 0) {p q : PMF α} (hpq : ∀ x, q x = 0 → p x = 0) :
    variationalGFDiv G f p q = 0 := by
  rw [variationalGFDiv_def, fDiv_eq_zero_of_fDivMax_eq_zero (hGf.convexOn.subset
    (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)) hGf.map_one h0
    (pmf_absolutelyContinuous_of_zero hpq), ENNReal.toReal_zero, hGf.map_zero]
private lemma twoStage_variational_bound {G f : ℝ → ℝ} (hGf : IsAdmissiblePair G f)
    (hinfo : IsInfoSubadditive.{u} G f) {α β : Type u} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (qY rY : PMF α) (qZ rZ : PMF β)
    (hqY : ∀ y, rY y = 0 → qY y = 0) (hqZ : ∀ z, rZ z = 0 → qZ z = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ s : PMF (α × β), (∀ w, s w = 0 → (rY.prod rZ) w = 0) ∧
      (1 - ε) * variationalGFDiv G f (rY.prod rZ) s + ε * variationalGFDiv G f (qY.prod qZ) s ≤
      ε * (variationalGFDiv G f qY rY + variationalGFDiv G f qZ rZ) + ε ^ 2 := by
  classical
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  let _ : MeasurableSpace (ULift.{u} Bool) := ⊤; let Ω := ULift.{u} Bool × (α × β)
  have : MeasurableSingletonClass (ULift.{u} Bool) := ⟨fun _ ↦ trivial⟩
  let pε : ULift.{u} Bool → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (if x.down then ε else 1 - ε)
  let wt : Ω → ℝ≥0∞ := fun ⟨x, (y, z)⟩ ↦ pε x * (if x.down then qY y * qZ z else rY y * rZ z)
  have hwt_x (x) : ∑ y : α, ∑ z : β, wt (x, (y, z)) = pε x := by
    cases h : x.down <;> simp [wt, h, ← Finset.mul_sum, pmf_sum_eq_one]
  have hwt_sum : ∑ ω : Ω, wt ω = 1 := by
    simp [Ω, Fintype.sum_prod_type, hwt_x, Fintype.sum_equiv Equiv.ulift pε (fun b ↦ pε ⟨b⟩)
      (fun _ ↦ rfl), pε, ← ENNReal.ofReal_add hε0.le (sub_nonneg.mpr hε1.le)]
  let P : Measure Ω := (PMF.ofFintype wt hwt_sum).toMeasure
  let X : Ω → ULift.{u} Bool := Prod.fst; have hX : Measurable X := measurable_fst
  let Y : Ω → α := fun ω ↦ ω.2.1; have hY : Measurable Y := measurable_fst.comp measurable_snd
  let Z : Ω → β := fun ω ↦ ω.2.2; have hZ : Measurable Z := measurable_snd.comp measurable_snd
  have hP_eval (S : Set Ω) :
      P S = ∑ x, ∑ y, ∑ z, if (x, (y, z)) ∈ S then wt (x, (y, z)) else 0 := by
    rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Set.indicator_apply, PMF.ofFintype_apply]
  have hP_X (x) : P (X ⁻¹' {x}) = pε x := by
    rw [hP_eval, Finset.sum_eq_single x (fun _ _ h ↦ by simp [X, h]) (by simp)]
    simpa [X] using hwt_x x
  have hP_XY (x y) : P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = pε x * (if x.down then qY y else rY y) := by
    rw [hP_eval, Finset.sum_eq_single x (fun _ _ h ↦ by simp [X, h]) (by simp),
      Finset.sum_eq_single y (fun _ _ h ↦ by simp [X, Y, h]) (by simp)]
    cases h : x.down <;> simp [X, Y, wt, h, ← Finset.mul_sum, pmf_sum_eq_one]
  have hP_XZ (x z) : P (X ⁻¹' {x} ∩ Z ⁻¹' {z}) = pε x * (if x.down then qZ z else rZ z) := by
    rw [hP_eval, Finset.sum_eq_single x (fun _ _ h ↦ by simp [X, h]) (by simp), Finset.sum_comm,
      Finset.sum_eq_single z (fun _ _ h ↦ by simp [X, Z, h]) (by simp)]
    cases h : x.down <;> simp [X, Z, wt, h, ← Finset.mul_sum, ← Finset.sum_mul, pmf_sum_eq_one]
  have hP_XYZ (x y z) : P (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = wt (x, (y, z)) := by
    rw [show X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z} = {(x, (y, z))} by
      ext ⟨a, b, c⟩; simp [Ω, X, Y, Z, and_assoc]]; simp [P]
  have hmk : IsMarkovChain P Y X Z := (isMarkovChain_iff P Y X Z).mpr fun x y z ↦ by
    rw [hP_XYZ, hP_X, hP_XY, hP_XZ]; cases h : x.down <;> simp [wt, h] <;> ring
  have hX_ne (b : Bool) : P (X ⁻¹' {⟨b⟩}) ≠ 0 := by
    cases b <;> [(simp [hP_X, pε]; linarith); simp [hP_X, pε, hε0]]
  have hX_r (b : Bool) : (P (X ⁻¹' {⟨b⟩})).toReal = if b then ε else 1 - ε := by
    cases b <;> simp [hP_X, pε, hε0.le, hε1.le]
  have hsum_ulift (φ : ULift.{u} Bool → ℝ) : (∑ x, φ x) = φ ⟨true⟩ + φ ⟨false⟩ := by
    rw [Fintype.sum_equiv Equiv.ulift φ (fun b ↦ φ ⟨b⟩) (fun _ ↦ rfl), Fintype.sum_bool]
  have hside {γ : Type u} [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ] (W : Ω → γ)
      (hW : Measurable W) (qW rW : PMF γ) (hqW : ∀ w, rW w = 0 → qW w = 0)
      (hPW : ∀ x w, P (X ⁻¹' {x} ∩ W ⁻¹' {w}) = pε x * (if x.down then qW w else rW w)) :
      (∀ b hne, condLawPMF P X W hX hW ⟨b⟩ hne = if b then qW else rW) ∧
      variationalGFInfo G f P X W hX hW ≤ ε * variationalGFDiv G f qW rW := by
    have hcond (b : Bool) (hne) : condLawPMF P X W hX hW ⟨b⟩ hne = if b then qW else rW := by
      ext w; rw [condLawPMF_apply, hPW, hP_X, mul_comm (pε ⟨b⟩), mul_assoc,
        ENNReal.mul_inv_cancel, mul_one] <;> cases b <;> simp [pε] <;> linarith
    refine ⟨hcond, ?_⟩
    simpa [hsum_ulift, hX_ne, hX_r, hcond, variationalGFDiv_def, fDiv_self hGf.map_one,
      hGf.map_zero] using variationalGFInfo_le_sum hGf (P := P) hX hW rW fun w hw h0 ↦ hw <|
      measure_mono_null (fun ω hω ↦ show ω ∈ (X ⁻¹' {⟨true⟩} ∩ W ⁻¹' {w}) ∪
      (X ⁻¹' {⟨false⟩} ∩ W ⁻¹' {w}) by cases h : ω.1.down <;> [right; left] <;>
      exact ⟨by simp [X, ULift.ext_iff, h], hω⟩)
      (measure_union_null (by simp [hPW, hqW w h0]) (by simp [hPW, h0]))
  obtain ⟨hYc, hIY⟩ := hside Y hY qY rY hqY hP_XY; obtain ⟨hZc, hIZ⟩ := hside Z hZ qZ rZ hqZ hP_XZ
  obtain ⟨s, hs_dom, hs_lt⟩ := exists_lt_of_variationalGFInfo_lt (G := G) (f := f) P X
    (fun ω ↦ (Y ω, Z ω)) hX (hY.prodMk hZ) (sq_pos_of_pos hε0)
  simp only [hsum_ulift, dite_eq_right_of_eq_false (eq_false (hX_ne _)), hX_r,
    condLawPMF_prod_eq_of_isMarkovChain hX hY hZ hmk, hYc, hZc, ite_true, Bool.false_eq_true,
    ite_false] at hs_lt
  refine ⟨s, fun w hsw ↦ by_contra fun h0 ↦ hs_dom w (fun hp0 ↦ ?_) hsw,
    by linarith [hinfo.le P X Y Z hX hY hZ hmk]⟩
  rw [PMF.prod_apply, mul_eq_zero, not_or] at h0
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hε1)).ne' (mul_ne_zero h0.1
    h0.2)).ne' ((hP_XYZ ⟨false⟩ w.1 w.2).symm.trans (measure_mono_null (fun ω hω ↦ Prod.ext
    hω.1.2 hω.2) hp0))
private lemma convex_linear_lower_bound {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ioi 0) g)
    (hg1 : g 1 = 0) (hg2 : 0 ≤ g 2) {t : ℝ} (ht2 : 2 ≤ t) : t * (g 2 / 2) ≤ g t := by
  have ht1 : 0 < t - 1 := by linarith
  have hconv := hg.2 (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith)) (div_nonneg
    (sub_nonneg.mpr ht2) ht1.le) (div_nonneg zero_le_one ht1.le) (by field_simp [ht1.ne']; ring)
  rw [show ((t - 2) / (t - 1)) • (1 : ℝ) + (1 / (t - 1)) • t = 2 by
    simp only [smul_eq_mul]; field_simp [ht1.ne']; ring, smul_eq_mul, smul_eq_mul, hg1] at hconv
  nlinarith [(le_div_iff₀' ht1).mp (by simpa [div_eq_inv_mul] using hconv)]
private lemma sum_eq_of_le_of_sum_eq_one {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hle : ∀ w, u w ≤ v w) (hu : ∑ w, u w = 1) (hv : ∑ w, v w = 1) : ∀ w, u w = v w := fun w ↦ by
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun w' _ ↦ sub_nonneg.mpr (hle w')).mp
    (by rw [Finset.sum_sub_distrib, hv, hu, sub_self]) w (Finset.mem_univ w)]
private lemma tendsto_toReal_eq_of_fDiv_tendsto_zero {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf_sc : StrictConvexAtOne f) {r : PMF ι} {s : ℕ → PMF ι}
    (hs_ac : ∀ n w, s n w = 0 → r w = 0) {sStar : ι → ℝ} (hsStar_nn : ∀ w, 0 ≤ sStar w)
    (hsStar_sum : ∑ w, sStar w = 1)
    (hs_tend : ∀ w, Tendsto (fun n ↦ (s n w).toReal) atTop (𝓝 (sStar w)))
    (hfDiv_tend : Tendsto (fun n ↦ (fDiv f r.toMeasure (s n).toMeasure).toReal) atTop (𝓝 0)) :
    ∀ w : ι, sStar w = (r w).toReal := by classical
  set f₀ : ℝ := (fDivAtZero f).toReal; let fExt : ℝ → ℝ := fun t ↦ if t = 0 then f₀ else f t
  have hf_ioi := hf.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hf₀_eq : fDivAtZero f = (f₀ : EReal) :=
    (EReal.coe_toReal (fDivAtZero_ne_top_of_convexOn_Ici hf) (fDivAtZero_ne_bot hf_ioi)).symm
  have ht0_fExt : Tendsto fExt (𝓝[>] 0) (𝓝 (fExt 0)) := by
    simpa [fExt] using Tendsto.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
      simp [ne_of_gt ht]) (EReal.tendsto_coe.mp (hf₀_eq ▸ tendsto_fDivAtZero hf_ioi))
  have hfExt_ioi : ConvexOn ℝ (Set.Ioi 0) fExt := hf_ioi.congr fun t ht ↦ by simp [fExt, ht.ne']
  let a : ℝ := fDivSubgrad fExt; let g : ℝ → ℝ := fun t ↦ fExt t - a * (t - 1)
  have hg1 : g 1 = 0 := by simp [g, fExt, hf1]
  have ht0_g : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := ht0_fExt.sub
    (((continuousAt_id.sub continuousAt_const).const_mul a).tendsto.mono_left nhdsWithin_le_nhds)
  have hg_pos_nn {u} (hu : 0 < u) : 0 ≤ g u :=
    sub_nonneg.mpr (fDivSubgrad_spec hfExt_ioi (by simp [fExt, hf1]) hu)
  have hg_nn (t) (ht : 0 ≤ t) : 0 ≤ g t := ht.eq_or_lt.elim (fun h ↦ h ▸
    ge_of_tendsto ht0_g (eventually_nhdsWithin_of_forall fun _ ↦ hg_pos_nn)) hg_pos_nn
  have hg_ioi : ConvexOn ℝ (Set.Ioi 0) g := ⟨convex_Ioi 0, fun x hx y hy α β hα hβ hαβ ↦ by
    have h := hfExt_ioi.2 hx hy hα hβ hαβ; simp only [g, smul_eq_mul] at h ⊢
    linarith [show a * (α * x + β * y - 1) = α * (a * (x - 1)) + β * (a * (y - 1)) by
      linear_combination a * hαβ]⟩
  have hg_dich : (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < g t) ∨ (∀ t ∈ Set.Ioi (1 : ℝ), 0 < g t) := by
    by_contra hnot; rw [not_or] at hnot; push Not at hnot
    obtain ⟨⟨u₀, hu₀, hgu₀⟩, ⟨v, hv, hgv⟩⟩ := hnot; simp only [Set.mem_Ico, Set.mem_Ioi] at hu₀ hv
    have hgu₀_eq := le_antisymm hgu₀ (hg_nn u₀ hu₀.1)
    have hgv_eq := le_antisymm hgv (hg_nn v (zero_le_one.trans hv.le))
    obtain ⟨u, hu0, hu1, hgu_eq⟩ : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ g u = 0 := by
      rcases eq_or_lt_of_le hu₀.1 with rfl | hu₀_pos
      · suffices g (1 / 2) ≤ 0 from
          ⟨1 / 2, by norm_num, by norm_num, le_antisymm this (hg_nn _ (by norm_num))⟩
        have hc : ContinuousAt (fun t : ℝ ↦ (1 / 2) / (1 - t)) 0 := by
          fun_prop (disch := norm_num)
        refine ge_of_tendsto (by simpa [hgu₀_eq] using (hc.tendsto.mono_left
          nhdsWithin_le_nhds).mul ht0_g) (eventually_nhdsWithin_iff.mpr
          ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).mono fun t ht ht_pos ↦ ?_))
        have h1t : 0 < 1 - t := by linarith
        have hcv := hg_ioi.2 ht_pos zero_lt_one (by positivity : 0 ≤ (1 / 2 : ℝ) / (1 - t))
          (div_nonneg (sub_nonneg.mpr ht.le) h1t.le) (by field_simp [h1t.ne']; ring)
        rw [show ((1 / 2 : ℝ) / (1 - t)) • t + ((1 / 2 - t) / (1 - t)) • (1 : ℝ) = 1 / 2 by
          simp only [smul_eq_mul]; field_simp [h1t.ne']; ring] at hcv
        simpa [smul_eq_mul, hg1] using hcv
      · exact ⟨u₀, hu₀_pos, hu₀.2, hgu₀_eq⟩
    have hvu : 0 < v - u := by linarith
    have hsc := hf_sc u v hu0 hu1 hv ((v - 1) / (v - u)) ((1 - u) / (v - u)) (div_pos
      (sub_pos.mpr hv) hvu) (div_pos (sub_pos.mpr hu1) hvu) (by field_simp [hvu.ne']; ring)
      (by field_simp [hvu.ne']; ring)
    rw [show f u = a * (u - 1) by simpa [g, fExt, hu0.ne', sub_eq_zero] using hgu_eq,
      show f v = a * (v - 1) by
        simpa [g, fExt, (zero_lt_one.trans hv).ne', sub_eq_zero] using hgv_eq, hf1] at hsc
    linarith [show ((v - 1) / (v - u)) * (a * (u - 1)) +
      ((1 - u) / (v - u)) * (a * (v - 1)) = 0 by ring]
  let term : ℕ → ι → ℝ := fun n w ↦
    if s n w = 0 then 0 else (s n w).toReal * g ((r w).toReal / (s n w).toReal)
  have hterm_nn (n w) : 0 ≤ term n w := by
    dsimp only [term]; split_ifs
    exacts [le_rfl, mul_nonneg ENNReal.toReal_nonneg (hg_nn _ (by positivity))]
  have hfDiv_eq (n) : (fDiv f r.toMeasure (s n).toMeasure).toReal = ∑ w : ι, term n w := by
    rw [fDiv_PMF_eq_ofReal_sum_atZero hf hf1 r (s n) (hs_ac n), Finset.sum_congr rfl fun w _ ↦
      show _ = term n w + a * ((r w).toReal - (s n w).toReal) by
        by_cases hsn : s n w = 0; · simp [term, hsn, hs_ac n w hsn]
        by_cases hrw : r w = 0; · simp [term, g, fExt, hsn, hrw]; ring
        have hs_pos := ENNReal.toReal_pos hsn ((s n).apply_ne_top w)
        simp only [term, g, fExt, hsn, hrw, ite_false,
          (div_pos (ENNReal.toReal_pos hrw (r.apply_ne_top w)) hs_pos).ne']
        field_simp [hs_pos.ne']; ring, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, r.sum_toReal_eq_one, (s n).sum_toReal_eq_one, sub_self, mul_zero,
      add_zero]
  have hterm_tend (w) : Tendsto (fun n ↦ term n w) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfDiv_tend (fun n ↦ hterm_nn n w)
      fun n ↦ (hfDiv_eq n).symm ▸
        Finset.single_le_sum (fun w' _ ↦ hterm_nn n w') (Finset.mem_univ w)
  have hg_zero_of_pos (w) (hw : 0 < sStar w) : g ((r w).toReal / sStar w) = 0 := by
    have hev : ∀ᶠ n in atTop, 0 < (s n w).toReal := (hs_tend w).eventually (Ioi_mem_nhds hw)
    have hg_tend : Tendsto (fun n ↦ g ((r w).toReal / (s n w).toReal)) atTop
        (𝓝 (g ((r w).toReal / sStar w))) := by
      by_cases hrw : r w = 0; · simp [hrw]
      exact ((hg_ioi.continuousOn isOpen_Ioi).continuousAt (isOpen_Ioi.mem_nhds (div_pos
        (ENNReal.toReal_pos hrw (r.apply_ne_top w)) hw))).tendsto.comp
        (tendsto_const_nhds.div (hs_tend w) hw.ne')
    exact (mul_eq_zero.mp (tendsto_nhds_unique (Tendsto.congr' (hev.mono fun n hn ↦ by
      simp [term, show s n w ≠ 0 from fun h0 ↦ by simp [h0] at hn]) ((hs_tend w).mul hg_tend))
      (hterm_tend w))).resolve_left hw.ne'
  rcases hg_dich with hleft | hright
  · refine sum_eq_of_le_of_sum_eq_one (fun w ↦ ?_) hsStar_sum r.sum_toReal_eq_one
    rcases eq_or_lt_of_le (hsStar_nn w) with hw0 | hw_pos
    · rw [← hw0]; exact ENNReal.toReal_nonneg
    refine (one_le_div hw_pos).mp ?_; by_contra! hlt1
    exact (hleft _ ⟨div_nonneg ENNReal.toReal_nonneg hw_pos.le, hlt1⟩).ne'
      (hg_zero_of_pos w hw_pos)
  · refine fun w ↦ (sum_eq_of_le_of_sum_eq_one (fun w' ↦ ?_)
        r.sum_toReal_eq_one hsStar_sum w).symm
    rcases eq_or_lt_of_le (hsStar_nn w') with hw0 | hw_pos
    · by_contra! hlt; have hr_pos : 0 < (r w').toReal := by linarith
      have hsn_ne (n) : s n w' ≠ 0 := fun h0 ↦ by have := hs_ac n w' h0; simp_all
      have hge_pos : ∀ᶠ n in atTop, (r w').toReal * (g 2 / 2) ≤ term n w' :=
        ((hw0 ▸ hs_tend w').eventually (Iio_mem_nhds (half_pos hr_pos))).mono fun n hn ↦ by
          have hs_pos := ENNReal.toReal_pos (hsn_ne n) ((s n).apply_ne_top w')
          have hmul := mul_le_mul_of_nonneg_left (convex_linear_lower_bound
            (t := (r w').toReal / (s n w').toReal) hg_ioi hg1 (hg_nn 2 (by norm_num))
            ((le_div_iff₀ hs_pos).mpr (by linarith))) hs_pos.le
          rw [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne'] at hmul
          simpa [term, hsn_ne n] using hmul
      linarith [ge_of_tendsto (hterm_tend w') hge_pos,
        mul_pos hr_pos (half_pos (hright 2 one_lt_two))]
    · refine (div_le_one hw_pos).mp ?_; by_contra! hgt1
      exact (hright _ hgt1).ne' (hg_zero_of_pos w' hw_pos)
private lemma tendsto_fDiv_right_of_tendsto_PMF {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {q r : PMF ι} (hqr : ∀ w, r w = 0 → q w = 0) {s : ℕ → PMF ι}
    (hs_ac : ∀ n w, s n w = 0 → r w = 0)
    (hs_tend : ∀ w, Tendsto (fun n ↦ (s n w).toReal) atTop (𝓝 (r w).toReal)) :
    Tendsto (fun n ↦ (fDiv f q.toMeasure (s n).toMeasure).toReal)
      atTop (𝓝 (fDiv f q.toMeasure r.toMeasure).toReal) := by
  classical
  let _ := Fintype.ofFinite ι
  have hf_cont := (hf.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)).continuousOn isOpen_Ioi
  simp_rw [fun n ↦ fDiv_PMF_eq_ofReal_sum_atZero hf hf1 q (s n) fun w hw ↦ hqr w (hs_ac n w hw),
    fDiv_PMF_eq_ofReal_sum_atZero hf hf1 q r hqr]
  refine tendsto_finsetSum Finset.univ fun w _ ↦ ?_
  by_cases hqw : q w = 0
  · have hrew (p : PMF ι) : (if p w = 0 then 0 else if q w = 0 then (p w).toReal *
        (fDivAtZero f).toReal else (p w).toReal * f ((q w).toReal / (p w).toReal)) =
        (p w).toReal * (fDivAtZero f).toReal := by by_cases hp : p w = 0 <;> simp [hp, hqw]
    simpa [hrew] using (hs_tend w).mul tendsto_const_nhds
  · have hrw : r w ≠ 0 := fun h0 ↦ hqw (hqr w h0)
    have hr_pos := ENNReal.toReal_pos hrw (r.apply_ne_top w)
    have hf_at := hf_cont.continuousAt (isOpen_Ioi.mem_nhds
      (div_pos (ENNReal.toReal_pos hqw (q.apply_ne_top w)) hr_pos))
    simp only [hrw, hqw, ite_false]
    exact Tendsto.congr' (((hs_tend w).eventually (Ioi_mem_nhds hr_pos)).mono fun n hn ↦ by
      simp [show s n w ≠ 0 from fun h0 ↦ by simp [h0] at hn])
      ((hs_tend w).mul (hf_at.tendsto.comp (tendsto_const_nhds.div (hs_tend w) hr_pos.ne')))

/-- Converse implication of Theorem 2: under continuity and strict positivity
of `G` on `(0, fDivMax f)` together with strict convexity of `f` at `1`, information-subadditivity
implies divergence-subadditivity. -/
theorem divergenceSubadditive_of_infoSubadditive {G f : ℝ → ℝ}
    (hGf : IsAdmissiblePair G f) (hG_cont : ContinuousOn G (fDivDomain f))
    (hG_pos : ∀ x ∈ fDivDomain f, 0 < x → 0 < G x) (hf_sc : StrictConvexAtOne f)
    (hinfo : IsInfoSubadditive.{u} G f) : IsDivergenceSubadditive.{u} G f := by classical
  rw [isDivergenceSubadditive_iff]; refine ⟨hGf, fun {α β} _ _ _ _ _ _ qY rY qZ rZ hqY hqZ ↦ ?_⟩
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  let r : PMF (α × β) := rY.prod rZ; let q : PMF (α × β) := qY.prod qZ
  have hqr := pmf_prod_ac hqY hqZ
  by_cases hDm0 : fDivMax f = 0
  · rw [variationalGFDiv_eq_zero_of_fDivMax_eq_zero hGf hDm0 hqr,
      variationalGFDiv_eq_zero_of_fDivMax_eq_zero hGf hDm0 hqY,
      variationalGFDiv_eq_zero_of_fDivMax_eq_zero hGf hDm0 hqZ, add_zero]
  have hDm_pos : 0 < fDivMax f := pos_iff_ne_zero.mpr hDm0
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2); have hε_pos (n) : 0 < ε n := by positivity
  have hε_half (n) : ε n ≤ 1 / 2 := by dsimp [ε]; gcongr; linarith
  choose s hs_ac hs_bound using fun n ↦ twoStage_variational_bound hGf hinfo qY rY qZ rZ
    hqY hqZ (hε_pos n) ((hε_half n).trans_lt (by norm_num))
  have hqs_ac (n w) (hw : s n w = 0) : q w = 0 := hqr w (hs_ac n w hw)
  have hΔ_compact : IsCompact {v : α × β → ℝ | (∀ w, 0 ≤ v w) ∧ ∑ w, v w = 1} :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (by
      rw [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun w ↦ isClosed_le continuous_const (continuous_apply w)).inter
        (isClosed_eq (by fun_prop) continuous_const)) fun v ⟨hnn, hs⟩ w _ ↦
      ⟨hnn w, (Finset.single_le_sum (fun w' _ ↦ hnn w') (Finset.mem_univ w)).trans_eq hs⟩
  obtain ⟨sStar, hsStar_mem, φ, hφ_mono, hφ_tend⟩ := hΔ_compact.tendsto_subseq
    (fun n ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg, (s n).sum_toReal_eq_one⟩)
  have hφ_pw (w) : Tendsto (fun n ↦ (s (φ n) w).toReal) atTop (𝓝 (sStar w)) :=
    (tendsto_pi_nhds.mp hφ_tend) w
  have hεφ_tend : Tendsto (fun n ↦ ε (φ n)) atTop (𝓝 0) := (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
  have hGr_tend : Tendsto (fun n ↦ variationalGFDiv G f r (s (φ n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using ((hεφ_tend.mul_const (variationalGFDiv G f qY rY +
        variationalGFDiv G f qZ rZ)).add (hεφ_tend.pow 2)).const_mul 2)
      (fun n ↦ variationalGFDiv_nonneg hGf (hs_ac (φ n))) fun n ↦ by
        nlinarith [hs_bound (φ n), hε_pos (φ n), hε_half (φ n),
          variationalGFDiv_nonneg hGf (hs_ac (φ n)), variationalGFDiv_nonneg hGf (hqs_ac (φ n))]
  have hdr_tend : Tendsto (fun n ↦ (fDiv f r.toMeasure (s (φ n)).toMeasure).toReal)
      atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ ha ↦ Eventually.of_forall fun _ ↦
      ha.trans_le ENNReal.toReal_nonneg, fun η hη ↦ ?_⟩
    let m := min (fDivMax f) 1
    have hm_top : m ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
    have hm_pos : 0 < m.toReal := ENNReal.toReal_pos (lt_min hDm_pos one_pos).ne' hm_top
    let δ := min (η / 2) (m.toReal / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hη) (half_pos hm_pos)
    have hδ_mem : δ ∈ fDivDomain f := mem_fDivDomain_iff.mpr ⟨hδ_pos.le,
      (((ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr ((min_le_right _ _).trans_lt
        (half_lt_self hm_pos))).trans_eq (ENNReal.ofReal_toReal hm_top)).trans_le
        (min_le_left _ _)⟩
    refine ((tendsto_order.mp hGr_tend).2 (G δ) (hG_pos δ hδ_mem hδ_pos)).mono fun n hn ↦ ?_
    by_contra! hge; exact not_le_of_gt hn ((variationalGFDiv_def G f r (s (φ n))).symm ▸
      hGf.monotoneOn hδ_mem (toReal_fDiv_PMF_mem_fDivDomain hGf.convexOn hGf.map_one hDm_pos
        (hs_ac (φ n))) (((min_le_left _ _).trans_lt (half_lt_self hη)).le.trans hge))
  have hsStar_eq := tendsto_toReal_eq_of_fDiv_tendsto_zero hGf.convexOn hGf.map_one hf_sc
    (fun n ↦ hs_ac (φ n)) hsStar_mem.1 hsStar_mem.2 hφ_pw hdr_tend
  have hdq_tend := tendsto_fDiv_right_of_tendsto_PMF hGf.convexOn hGf.map_one hqr
    (fun n ↦ hs_ac (φ n)) (fun w ↦ (hsStar_eq w) ▸ hφ_pw w)
  have hGq_tend : Tendsto (fun n ↦ variationalGFDiv G f q (s (φ n))) atTop
      (𝓝 (variationalGFDiv G f q r)) := by
    simp_rw [variationalGFDiv_def]
    exact (hG_cont _ (toReal_fDiv_PMF_mem_fDivDomain hGf.convexOn hGf.map_one hDm_pos
      hqr)).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdq_tend
      (Eventually.of_forall fun n ↦ toReal_fDiv_PMF_mem_fDivDomain hGf.convexOn hGf.map_one
        hDm_pos (hqs_ac (φ n))))
  refine le_of_tendsto_of_tendsto hGq_tend (by simpa using hεφ_tend.const_add _)
    (Eventually.of_forall fun n ↦ le_of_mul_le_mul_left (by
      dsimp only [q, r]; nlinarith [hs_bound (φ n), hε_half (φ n),
        variationalGFDiv_nonneg hGf (hs_ac (φ n))]) (hε_pos (φ n)))

/-- Theorem 2: for an admissible pair `(G, f)` with `G` continuous on
`[0, fDivMax f)`, `G x > 0` for `x > 0`, and `f` strictly convex at `1`, divergence-subadditivity
is equivalent to information-subadditivity. -/
theorem divergenceSubadditive_iff_infoSubadditive {G f : ℝ → ℝ}
    (hGf : IsAdmissiblePair G f) (hG_cont : ContinuousOn G (fDivDomain f))
    (hG_pos : ∀ x ∈ fDivDomain f, 0 < x → 0 < G x) (hf_sc : StrictConvexAtOne f) :
    IsDivergenceSubadditive.{u} G f ↔ IsInfoSubadditive.{u} G f :=
  ⟨infoSubadditive_of_divergenceSubadditive,
    divergenceSubadditive_of_infoSubadditive hGf hG_cont hG_pos hf_sc⟩

end EquivalenceTheorem

section BinaryReduction

private noncomputable def fDivPersp (f : ℝ → ℝ) (p q : ℝ) : ℝ :=
  if q = 0 then 0 else if p = 0 then q * (fDivAtZero f).toReal else q * f (p / q)
private lemma fDivPersp_mul (f : ℝ → ℝ) {c p q : ℝ} (hc : 0 ≤ c) :
    fDivPersp f (c * p) (c * q) = c * fDivPersp f p q := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp [fDivPersp]
  by_cases hq : q = 0 <;> by_cases hp : p = 0 <;>
    simp [fDivPersp, hq, hp, hc_pos.ne', mul_div_mul_left] <;> ring
private lemma fDiv_PMF_eq_sum_fDivPersp {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (p q : PMF α) (hpq : ∀ x : α, q x = 0 → p x = 0) :
    (fDiv f p.toMeasure q.toMeasure).toReal = ∑ x : α, fDivPersp f (p x).toReal (q x).toReal := by
  rw [fDiv_PMF_eq_ofReal_sum_atZero hf hf1 p q hpq]; simp only [fDivPersp, pmf_toReal_eq_zero_iff]
private lemma fDiv_PMF_prod_comm {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (p₁ q₁ : PMF α) (p₂ q₂ : PMF β)
    (h₁ : ∀ x, q₁ x = 0 → p₁ x = 0) (h₂ : ∀ y, q₂ y = 0 → p₂ y = 0) :
    (fDiv f (p₁.prod p₂).toMeasure (q₁.prod q₂).toMeasure).toReal =
      (fDiv f (p₂.prod p₁).toMeasure (q₂.prod q₁).toMeasure).toReal := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  rw [fDiv_PMF_eq_sum_fDivPersp hf hf1 _ _ (pmf_prod_ac h₁ h₂), Fintype.sum_prod_type,
    fDiv_PMF_eq_sum_fDivPersp hf hf1 _ _ (pmf_prod_ac h₂ h₁), Fintype.sum_prod_type,
    Finset.sum_comm]; simp only [PMF.prod_apply, ENNReal.toReal_mul, mul_comm]
private lemma sum_ite_two_eq {α : Type*} [Fintype α] [DecidableEq α] {x₁ x₂ : α} (hne : x₁ ≠ x₂)
    (c₁ c₂ : ℝ) : (∑ x : α, if x = x₁ then c₁ else if x = x₂ then c₂ else 0) = c₁ + c₂ := by
  rw [Finset.sum_congr rfl fun x _ ↦ show (if x = x₁ then c₁ else if x = x₂ then c₂ else 0) =
    (if x = x₁ then c₁ else 0) + (if x = x₂ then c₂ else 0) by split_ifs <;> simp_all,
    Finset.sum_add_distrib]; simp
private lemma persp_step_eq (f : ℝ → ℝ) {q₁ q'₁ u₀ r₀ lam a b : ℝ} (hq₁ : 0 ≤ q₁)
    (hq'₁ : 0 ≤ q'₁) (hu₀ : 0 ≤ u₀) (hsplit : q₁ = (1 - lam) * q'₁ + lam * u₀) :
    fDivPersp f (q₁ * r₀ * a) (q₁ * b) = (1 - lam) * fDivPersp f (q'₁ * r₀ * a) (q'₁ * b) +
      lam * fDivPersp f (u₀ * r₀ * a) (u₀ * b) := by
  rw [mul_assoc q₁ r₀ a, fDivPersp_mul f hq₁, mul_assoc q'₁ r₀ a, fDivPersp_mul f hq'₁,
    mul_assoc u₀ r₀ a, fDivPersp_mul f hu₀, hsplit]; ring
private lemma exists_lt_of_sum_eq {α : Type*} [Fintype α] {a b : α → ℝ} (hne : a ≠ b)
    (hsum : ∑ x, a x = ∑ x, b x) : ∃ x, a x < b x := by
  by_contra! hall; exact hne <| funext fun x ↦ sub_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sub_nonneg.mpr (hall x)).mp
      (by rw [Finset.sum_sub_distrib, hsum, sub_self]) x (Finset.mem_univ x)
private noncomputable def binaryPMF (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (if z then t else 1 - t))
    (by rw [Fintype.sum_bool]; simp [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1)])
private lemma exists_binaryMixture_persp_aux {α : Type*} [Fintype α] (f : ℝ → ℝ) :
    ∀ n : ℕ, ∀ p q : α → ℝ, (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) → (∑ x, p x = 1) →
      (∑ x, q x = 1) → (∀ x, q x = 0 → p x = 0) →
      (Finset.univ.filter (fun x : α ↦ q x ≠ 0)).card = n →
      ∃ (m : ℕ) (w : Fin m → ℝ) (pB qB : Fin m → PMF Bool), (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
        (∀ k z, qB k z = 0 → pB k z = 0) ∧ ∀ a b : ℝ,
          (∑ x : α, fDivPersp f (p x * a) (q x * b)) = ∑ k : Fin m, w k *
            ∑ z : Bool, fDivPersp f ((pB k z).toReal * a) ((qB k z).toReal * b) := by classical
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro p q hp_nn hq_nn hp_sum hq_sum hpq hcard
  by_cases hp_eq : p = q
  · subst hp_eq; refine ⟨1, fun _ ↦ 1, fun _ ↦ PMF.pure true, fun _ ↦ PMF.pure true,
      fun _ ↦ zero_le_one, by simp, fun _ _ hz ↦ hz, fun a b ↦ ?_⟩
    simp_rw [fDivPersp_mul f (hq_nn _), ← Finset.sum_mul, hq_sum]; simp [fDivPersp]
  obtain ⟨x₁, hx₁⟩ := exists_lt_of_sum_eq hp_eq (hp_sum.trans hq_sum.symm)
  obtain ⟨x₂, hx₂⟩ := exists_lt_of_sum_eq (Ne.symm hp_eq) (hq_sum.trans hp_sum.symm)
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ by subst h; linarith
  have hqx₁_pos : 0 < q x₁ := (hp_nn x₁).trans_lt hx₁
  have hqx₂_pos : 0 < q x₂ := (hq_nn x₂).lt_of_ne fun h0 ↦ by have := hpq x₂ h0.symm; linarith
  let r₁ := p x₁ / q x₁; let r₂ := p x₂ / q x₂
  have hr₁_nn : 0 ≤ r₁ := div_nonneg (hp_nn x₁) hqx₁_pos.le
  have hr₂_gt : 1 < r₂ := (one_lt_div hqx₂_pos).mpr hx₂
  have hr₂₁_pos : 0 < r₂ - r₁ := sub_pos.mpr (((div_lt_one hqx₁_pos).mpr hx₁).trans hr₂_gt)
  let u := (r₂ - 1) / (r₂ - r₁); have hu_pos : 0 < u := div_pos (sub_pos.mpr hr₂_gt) hr₂₁_pos
  have hu1 : u < 1 := (div_lt_one hr₂₁_pos).mpr (by linarith [(div_lt_one hqx₁_pos).mpr hx₁])
  let q₀ := binaryPMF u hu_pos.le hu1.le; have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
  have hur_sum : u * r₁ + (1 - u) * r₂ = 1 := by dsimp [u]; field_simp [hr₂₁_pos.ne']; ring
  let p₀ := binaryPMF (u * r₁) (mul_nonneg hu_pos.le hr₁_nn) (by nlinarith [hr₂_gt.le])
  have hq₀ (b : Bool) : (q₀ b).toReal = if b then u else 1 - u := by
    cases b <;> simp [q₀, binaryPMF, hu_pos.le, h1u_pos.le]
  have hp₀ (b : Bool) : (p₀ b).toReal = if b then u * r₁ else (1 - u) * r₂ := by
    cases b <;> simp [p₀, binaryPMF, mul_nonneg hu_pos.le hr₁_nn,
      (by nlinarith [hr₂_gt.le] : 0 ≤ 1 - u * r₁)]; linarith
  have hpq₀ (z) (hz : q₀ z = 0) : p₀ z = 0 := by
    cases z <;> simp [q₀, p₀, binaryPMF] at hz ⊢ <;> linarith
  have hp_x₁ : p x₁ = q x₁ * r₁ := (mul_div_cancel₀ _ hqx₁_pos.ne').symm
  have hp_x₂ : p x₂ = q x₂ * r₂ := (mul_div_cancel₀ _ hqx₂_pos.ne').symm
  let lam : ℝ := min (q x₁ / u) (q x₂ / (1 - u))
  have hlam_pos : 0 < lam := lt_min (div_pos hqx₁_pos hu_pos) (div_pos hqx₂_pos h1u_pos)
  have hlam_u : lam * u ≤ q x₁ := (le_div_iff₀ hu_pos).mp (min_le_left _ _)
  have hlam_1u : lam * (1 - u) ≤ q x₂ := (le_div_iff₀ h1u_pos).mp (min_le_right _ _)
  have hq₁₂_le : q x₁ + q x₂ ≤ 1 := by
    simpa [Finset.sum_pair hx₁₂, hq_sum] using Finset.sum_le_sum_of_subset_of_nonneg (f := q)
      (Finset.subset_univ {x₁, x₂}) fun _ _ _ ↦ hq_nn _
  rcases eq_or_lt_of_le (show lam ≤ 1 by linarith) with hlam1 | hlam_lt1
  · rw [hlam1, one_mul] at hlam_u hlam_1u
    refine ⟨1, fun _ ↦ 1, fun _ ↦ p₀, fun _ ↦ q₀, fun _ ↦ zero_le_one, by simp, fun _ ↦ hpq₀,
      fun a b ↦ ?_⟩
    have hsub : (∑ x : α, fDivPersp f (p x * a) (q x * b)) =
        ∑ x ∈ ({x₁, x₂} : Finset α), fDivPersp f (p x * a) (q x * b) :=
      (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := q)
          (Finset.subset_univ (insert x {x₁, x₂})) fun _ _ _ ↦ hq_nn _
        rw [Finset.sum_insert hx, Finset.sum_pair hx₁₂, hq_sum] at hle
        simp [fDivPersp, le_antisymm (by linarith) (hq_nn x)]).symm
    rw [hsub, Finset.sum_pair hx₁₂, hp_x₁, hp_x₂, show q x₁ = u by linarith,
      show q x₂ = 1 - u by linarith, Fin.sum_univ_one, one_mul, Fintype.sum_bool]
    simp [hq₀, hp₀]
  · have h1l_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt1
    let q' (x) := (q x - lam * if x = x₁ then u else if x = x₂ then 1 - u else 0) / (1 - lam)
    let p' (x) :=
      (p x - lam * if x = x₁ then u * r₁ else if x = x₂ then (1 - u) * r₂ else 0) / (1 - lam)
    have hq'_nn (x) : 0 ≤ q' x := div_nonneg (by
      by_cases h1 : x = x₁; · simp [h1, hlam_u]
      by_cases h2 : x = x₂ <;> simp [h1, h2, hx₁₂.symm, sub_nonneg.mpr hlam_1u,
        hq_nn x]) h1l_pos.le
    have hp'_x₁ : p' x₁ = q' x₁ * r₁ := by simp [p', q', hp_x₁]; ring
    have hp'_x₂ : p' x₂ = q' x₂ * r₂ := by simp [p', q', hx₁₂.symm, hp_x₂]; ring
    have hp'_nn (x) : 0 ≤ p' x := by
      by_cases h1 : x = x₁; · subst h1; rw [hp'_x₁]; exact mul_nonneg (hq'_nn _) hr₁_nn
      by_cases h2 : x = x₂; · subst h2; rw [hp'_x₂]; exact mul_nonneg (hq'_nn _) (by linarith)
      exact div_nonneg (by simp [h1, h2, hp_nn x]) h1l_pos.le
    have hq'_sum : ∑ x, q' x = 1 := by rw [← Finset.sum_div, Finset.sum_sub_distrib, hq_sum,
      ← Finset.mul_sum, sum_ite_two_eq hx₁₂]; simp [h1l_pos.ne']
    have hp'_sum : ∑ x, p' x = 1 := by rw [← Finset.sum_div, Finset.sum_sub_distrib, hp_sum,
      ← Finset.mul_sum, sum_ite_two_eq hx₁₂]; simp [hur_sum, h1l_pos.ne']
    have hpq' (x : α) (hx : q' x = 0) : p' x = 0 := by
      by_cases h1 : x = x₁; · subst h1; simp [hp'_x₁, hx]
      by_cases h2 : x = x₂; · subst h2; simp [hp'_x₂, hx]
      simp [p', h1, h2, hpq x (by simpa [q', h1, h2, h1l_pos.ne'] using hx)]
    have hsub : Finset.univ.filter (fun x ↦ q' x ≠ 0) ⊆ Finset.univ.filter (fun x ↦ q x ≠ 0) :=
      fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun hq0 ↦ (Finset.mem_filter.mp hx).2
        (by simp [q', hq0, show x ≠ x₁ from fun h ↦ hqx₁_pos.ne' (h ▸ hq0),
          show x ≠ x₂ from fun h ↦ hqx₂_pos.ne' (h ▸ hq0)])⟩
    have hS'_sub : Finset.univ.filter (fun x : α ↦ q' x ≠ 0) ⊂
        Finset.univ.filter (fun x : α ↦ q x ≠ 0) := (Finset.ssubset_iff_of_subset hsub).mpr <|
      (le_total (q x₁ / u) (q x₂ / (1 - u))).elim
        (fun h ↦ ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqx₁_pos.ne'⟩,
          by simp [q', lam, min_eq_left h, div_mul_cancel₀ _ hu_pos.ne']⟩)
        (fun h ↦ ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqx₂_pos.ne'⟩,
          by simp [q', lam, min_eq_right h, hx₁₂.symm, div_mul_cancel₀ _ h1u_pos.ne']⟩)
    obtain ⟨m', w', pB', qB', hw'_nn, hw'_sum, hpqB', hmix'⟩ :=
      ih _ (hcard ▸ Finset.card_lt_card hS'_sub) p' q' hp'_nn hq'_nn hp'_sum hq'_sum hpq' rfl
    refine ⟨m' + 1, Fin.cases lam (fun k ↦ (1 - lam) * w' k), Fin.cases p₀ pB', Fin.cases q₀ qB',
      fun k ↦ Fin.cases hlam_pos.le (fun j ↦ mul_nonneg h1l_pos.le (hw'_nn j)) k,
      by rw [Fin.sum_univ_succ]; simp [← Finset.mul_sum, hw'_sum],
      Fin.cases hpq₀ hpqB', fun a b ↦ ?_⟩
    have hLHS (x : α) : fDivPersp f (p x * a) (q x * b) =
        (1 - lam) * fDivPersp f (p' x * a) (q' x * b) +
        if x = x₁ then lam * fDivPersp f ((p₀ true).toReal * a) ((q₀ true).toReal * b)
        else if x = x₂ then lam * fDivPersp f ((p₀ false).toReal * a) ((q₀ false).toReal * b)
        else 0 := by
      by_cases h1 : x = x₁
      · subst h1; simpa [hp_x₁, hp'_x₁, hq₀, hp₀] using persp_step_eq f (hq_nn x) (hq'_nn x)
          hu_pos.le (by simp [q']; field_simp [h1l_pos.ne']; ring)
      by_cases h2 : x = x₂
      · subst h2; simpa [h1, hp_x₂, hp'_x₂, hq₀, hp₀] using persp_step_eq f (hq_nn x) (hq'_nn x)
          h1u_pos.le (by simp [q', h1]; field_simp [h1l_pos.ne']; ring)
      simp only [h1, h2, ite_false, add_zero, p', q', mul_zero, sub_zero]
      rw [← fDivPersp_mul f h1l_pos.le, ← mul_assoc, ← mul_assoc,
        mul_div_cancel₀ _ h1l_pos.ne', mul_div_cancel₀ _ h1l_pos.ne']
    simp_rw [hLHS, Finset.sum_add_distrib, ← Finset.mul_sum, hmix' a b]
    rw [sum_ite_two_eq hx₁₂, ← mul_add, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Fintype.sum_bool, mul_assoc, ← Finset.mul_sum]
    ring
private lemma convex_halfOpen {ν : ℝ≥0∞} : Convex ℝ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ν} :=
  convex_iff_add_mem.mpr fun x hx y hy a b ha hb hab ↦ ⟨by simp; nlinarith [hx.1, hy.1],
    (le_total x y).elim
      (fun _ ↦ (ENNReal.ofReal_le_ofReal (by
        simp; nlinarith [show a * y + b * y = y by rw [← add_mul, hab, one_mul]])).trans_lt hy.2)
      (fun _ ↦ (ENNReal.ofReal_le_ofReal (by
        simp; nlinarith [show a * x + b * x = x by rw [← add_mul, hab, one_mul]])).trans_lt hx.2)⟩
private lemma fDiv_mem_halfOpen {ν : ℝ≥0∞} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hDm : fDivMax f ≤ ν) (hDm_pos : 0 < fDivMax f) {γ : Type*} [Finite γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {p q : PMF γ}
    (hpq : ∀ z, q z = 0 → p z = 0) :
    (fDiv f p.toMeasure q.toMeasure).toReal ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ν} :=
  let h := mem_fDivDomain_iff.mp (toReal_fDiv_PMF_mem_fDivDomain hf hf1 hDm_pos hpq)
  ⟨h.1, h.2.trans_le hDm⟩
private lemma variationalGFDiv_prod_lift_left {ν : ℝ≥0∞} {G f : ℝ → ℝ}
    (hG_inc : StrictMonoOn G {x | 0 ≤ x ∧ ENNReal.ofReal x < ν}) (hG0 : G 0 = 0)
    (hG_img : G '' {x | 0 ≤ x ∧ ENNReal.ofReal x < ν} = Set.Ici 0)
    (hG_conc : ∀ c ∈ {x | 0 < x ∧ ENNReal.ofReal x < ν},
      ConcaveOn ℝ {x | 0 ≤ x ∧ ENNReal.ofReal x < ν}
        (fun x ↦ Function.invFunOn G {x | 0 ≤ x ∧ ENNReal.ofReal x < ν} (G x + G c)))
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hDm : fDivMax f ≤ ν)
    (hDm_pos : 0 < fDivMax f) {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] (p₁ q₁ : PMF α)
    (p₂ q₂ : PMF β) (h₁ : ∀ x, q₁ x = 0 → p₁ x = 0) (h₂ : ∀ y, q₂ y = 0 → p₂ y = 0)
    (hbool : ∀ pB qB : PMF Bool, (∀ z, qB z = 0 → pB z = 0) → variationalGFDiv G f (pB.prod p₂)
      (qB.prod q₂) ≤ variationalGFDiv G f pB qB + variationalGFDiv G f p₂ q₂) :
    variationalGFDiv G f (p₁.prod p₂) (q₁.prod q₂) ≤
      variationalGFDiv G f p₁ q₁ + variationalGFDiv G f p₂ q₂ := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  let I := {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ν}; let GInv := Function.invFunOn G I
  obtain ⟨m, w, pBk, qBk, hw_nn, hw_sum, hpqBk, hmix⟩ := exists_binaryMixture_persp_aux f _
    (fun x ↦ (p₁ x).toReal) (fun x ↦ (q₁ x).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) p₁.sum_toReal_eq_one q₁.sum_toReal_eq_one
    (fun x hx ↦ by simp [h₁ x ((pmf_toReal_eq_zero_iff q₁ x).mp hx)]) rfl
  let c := (fDiv f p₂.toMeasure q₂.toMeasure).toReal
  let d := (fDiv f p₁.toMeasure q₁.toMeasure).toReal
  let d_mix := (fDiv f (p₁.prod p₂).toMeasure (q₁.prod q₂).toMeasure).toReal
  let xk (k : Fin m) := (fDiv f (pBk k).toMeasure (qBk k).toMeasure).toReal
  let yk (k) := (fDiv f ((pBk k).prod p₂).toMeasure ((qBk k).prod q₂).toMeasure).toReal
  have hd_eq : d = ∑ k, w k * xk k := by
    dsimp only [d, xk]; simp_rw [fDiv_PMF_eq_sum_fDivPersp hf_cvx hf1 _ _ (hpqBk _)]
    rw [fDiv_PMF_eq_sum_fDivPersp hf_cvx hf1 p₁ q₁ h₁]; simpa using hmix 1 1
  have hdm_eq : d_mix = ∑ k, w k * yk k := by
    dsimp only [d_mix, yk]; rw [fDiv_PMF_eq_sum_fDivPersp hf_cvx hf1 _ _ (pmf_prod_ac h₁ h₂),
      Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [PMF.prod_apply, ENNReal.toReal_mul, hmix]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.mul_sum, fDiv_PMF_eq_sum_fDivPersp hf_cvx hf1 _ _ (pmf_prod_ac (hpqBk k) h₂),
        Fintype.sum_prod_type, Finset.sum_comm]; simp only [PMF.prod_apply, ENNReal.toReal_mul]
  have hcI : c ∈ I := fDiv_mem_halfOpen hf_cvx hf1 hDm hDm_pos h₂
  have h0_mem : (0 : ℝ) ∈ I := ⟨le_rfl, by simpa using zero_le.trans_lt hcI.2⟩
  have hG_nn (z) (hz : z ∈ I) : 0 ≤ G z := by simpa [hG0] using hG_inc.monotoneOn h0_mem hz hz.1
  have hleft (z) (hz : z ∈ I) : GInv (G z) = z := hG_inc.injOn.bijOn_image.invOn_invFunOn.1 hz
  have hright (y) (hy : y ∈ Set.Ici (0 : ℝ)) : GInv y ∈ I ∧ G (GInv y) = y :=
    let h : y ∈ G '' I := hG_img.symm ▸ hy; ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hconc_c : ConcaveOn ℝ I (fun x ↦ GInv (G x + G c)) :=
    (eq_or_lt_of_le hcI.1).elim (fun hc0 ↦ ⟨convex_halfOpen, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
      simp only [smul_eq_mul, ← hc0, hG0, add_zero, hleft x₁ hx₁, hleft x₂ hx₂]
      rw [hleft _ (by simpa [I, smul_eq_mul] using convex_halfOpen hx₁ hx₂ ha hb hab)]⟩)
      fun hc_pos ↦ hG_conc c ⟨hc_pos, hcI.2⟩
  have hy_le (k) : yk k ≤ GInv (G (xk k) + G c) := by
    obtain ⟨hzI, hzG⟩ := hright _
      (add_nonneg (hG_nn _ (fDiv_mem_halfOpen hf_cvx hf1 hDm hDm_pos (hpqBk k))) (hG_nn _ hcI))
    have hbk : G (yk k) ≤ G (xk k) + G c := by
      simpa only [variationalGFDiv_def] using hbool (pBk k) (qBk k) (hpqBk k)
    by_contra! hgt; exact not_le_of_gt (hG_inc hzI (fDiv_mem_halfOpen hf_cvx hf1 hDm hDm_pos
      (pmf_prod_ac (hpqBk k) h₂)) hgt) (hbk.trans_eq hzG.symm)
  have hjensen := hconc_c.le_map_sum (t := Finset.univ) (fun k _ ↦ hw_nn k) hw_sum
    fun k _ ↦ fDiv_mem_halfOpen hf_cvx hf1 hDm hDm_pos (hpqBk k)
  dsimp only [xk] at hd_eq; simp only [smul_eq_mul, ← hd_eq] at hjensen
  obtain ⟨hdI, hdG⟩ := hright _
    (add_nonneg (hG_nn _ (fDiv_mem_halfOpen hf_cvx hf1 hDm hDm_pos h₁)) (hG_nn _ hcI))
  simpa only [variationalGFDiv_def] using (hG_inc.monotoneOn (fDiv_mem_halfOpen hf_cvx hf1 hDm
    hDm_pos (pmf_prod_ac h₁ h₂)) hdI ((hdm_eq ▸ Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (hy_le k) (hw_nn k)).trans hjensen)).trans_eq hdG

/-- Lemma 2: for `G` strictly increasing on `[0, ν)` with `G 0 = 0`,
range `[0, ∞)`, and `x ↦ G⁻¹(G x + G c)` concave for every `c ∈ (0, ν)`, and for convex `f` on
`[0, ∞)` with `f 1 = 0` and `fDivMax f ≤ ν`, binary divergence-subadditivity implies
divergence-subadditivity on arbitrary finite alphabets. -/
theorem isDivergenceSubadditive_of_binary {ν : ℝ≥0∞} {G f : ℝ → ℝ}
    (hG_inc : StrictMonoOn G {x | 0 ≤ x ∧ ENNReal.ofReal x < ν}) (hG0 : G 0 = 0)
    (hG_img : G '' {x | 0 ≤ x ∧ ENNReal.ofReal x < ν} = Set.Ici 0)
    (hG_conc : ∀ c ∈ {x | 0 < x ∧ ENNReal.ofReal x < ν},
      ConcaveOn ℝ {x | 0 ≤ x ∧ ENNReal.ofReal x < ν}
        (fun x ↦ Function.invFunOn G {x | 0 ≤ x ∧ ENNReal.ofReal x < ν} (G x + G c)))
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hDm : fDivMax f ≤ ν)
    (hbin : ∀ (qY rY qZ rZ : PMF Bool), (∀ y, rY y = 0 → qY y = 0) → (∀ z, rZ z = 0 → qZ z = 0) →
      variationalGFDiv G f (qY.prod qZ) (rY.prod rZ) ≤
        variationalGFDiv G f qY rY + variationalGFDiv G f qZ rZ) :
    IsDivergenceSubadditive.{u} G f := by classical
  have hsub : fDivDomain f ⊆ {x | 0 ≤ x ∧ ENNReal.ofReal x < ν} := fun x hx ↦
    ⟨(mem_fDivDomain_iff.mp hx).1, (mem_fDivDomain_iff.mp hx).2.trans_le hDm⟩
  have hGf : IsAdmissiblePair G f := (isAdmissiblePair_iff G f).mpr ⟨hf_cvx, hf1, hG0,
    hG_inc.monotoneOn.mono hsub, fun x hx ↦ by
      simpa [hG0] using hG_inc.monotoneOn
        ⟨le_rfl, by simpa using zero_le.trans_lt (hsub hx).2⟩ (hsub hx)
        (mem_fDivDomain_iff.mp hx).1⟩
  refine (isDivergenceSubadditive_iff G f).mpr
    ⟨hGf, fun {α β} _ _ _ _ _ _ qY rY qZ rZ hqY hqZ ↦ ?_⟩
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  by_cases hDm0 : fDivMax f = 0
  · rw [variationalGFDiv_eq_zero_of_fDivMax_eq_zero hGf hDm0 (pmf_prod_ac hqY hqZ),
      variationalGFDiv_eq_zero_of_fDivMax_eq_zero hGf hDm0 hqY,
      variationalGFDiv_eq_zero_of_fDivMax_eq_zero hGf hDm0 hqZ, add_zero]
  have hDm_pos : 0 < fDivMax f := pos_iff_ne_zero.mpr hDm0
  refine variationalGFDiv_prod_lift_left hG_inc hG0 hG_img hG_conc hf_cvx hf1 hDm hDm_pos
    qY rY qZ rZ hqY hqZ fun pB qB hpqB ↦ ?_
  rw [show variationalGFDiv G f (pB.prod qZ) (qB.prod rZ) = variationalGFDiv G f (qZ.prod pB)
    (rZ.prod qB) by simp only [variationalGFDiv_def, fDiv_PMF_prod_comm hf_cvx hf1 pB qB qZ rZ
      hpqB hqZ], add_comm]
  exact variationalGFDiv_prod_lift_left hG_inc hG0 hG_img hG_conc hf_cvx hf1 hDm hDm_pos
    qZ rZ pB qB hqZ hpqB fun pB₂ qB₂ hpqB₂ ↦ by
      rw [add_comm]; simpa only [variationalGFDiv_def, fDiv_PMF_prod_comm hf_cvx hf1 pB qB pB₂ qB₂
        hpqB hpqB₂] using hbin pB qB pB₂ qB₂ hpqB hpqB₂

end BinaryReduction

section Lemma3Bridge

private lemma ici_domain_eq : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < (⊤ : ℝ≥0∞)} = Set.Ici 0 :=
  by ext x; simp
private lemma ico_domain_eq {r : ℝ} (hr : 0 < r) :
    {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ENNReal.ofReal r} = Set.Ico 0 r := by
  ext x; simp [ENNReal.ofReal_lt_ofReal_iff hr]

/-- Bridge combining Lemma 3 and Lemma 2 on
`[0, ∞)`. -/
theorem isDivergenceSubadditive_integralInvTransform_Ici_of_binary {u f : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioi 0) u) (hu_pos : ∀ t > 0, 0 < u t)
    (hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hbin : ∀ (qY rY qZ rZ : PMF Bool), (∀ y, rY y = 0 → qY y = 0) → (∀ z, rZ z = 0 → qZ z = 0) →
      variationalGFDiv (integralInvTransform u) f (qY.prod qZ) (rY.prod rZ) ≤
        variationalGFDiv (integralInvTransform u) f qY rY +
          variationalGFDiv (integralInvTransform u) f qZ rZ) :
    IsDivergenceSubadditive.{u} (integralInvTransform u) f :=
  isDivergenceSubadditive_of_binary (integralInvTransform_strictMonoOn ((show
    {x : ℝ | 0 < x ∧ ENNReal.ofReal x < (⊤ : ℝ≥0∞)} = Set.Ioi 0 by
      ext x; simp [ENNReal.ofReal_lt_top]).symm ▸ hu_conc) (fun t ht _ ↦ hu_pos t ht)
    (fun x hx ↦ hu_int x hx.1)) (integralInvTransform_zero u) (ici_domain_eq ▸
    image_integralInvTransform_Ici_eq hu_conc hu_pos hu_int) (fun _ hc ↦ ici_domain_eq ▸
    concaveOn_inv_add_integralInvTransform_Ici hu_conc hu_pos hu_int hc.1.le)
    hf_cvx hf1 le_top hbin

/-- Bridge combining Lemma 3 and Lemma 2 on `[0, r)`
(`0 < r`) under `Tendsto (integralInvTransform u) (𝓝[<] r) atTop`. -/
theorem isDivergenceSubadditive_integralInvTransform_Ico_of_binary {r : ℝ} (hr : 0 < r)
    {u f : ℝ → ℝ} (hu_conc : ConcaveOn ℝ (Set.Ioo 0 r) u) (hu_pos : ∀ t ∈ Set.Ioo 0 r, 0 < u t)
    (hu_int : ∀ x ∈ Set.Ico 0 r, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    (htend : Tendsto (integralInvTransform u) (𝓝[<] r) atTop) (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hDm : fDivMax f ≤ ENNReal.ofReal r)
    (hbin : ∀ (qY rY qZ rZ : PMF Bool), (∀ y, rY y = 0 → qY y = 0) → (∀ z, rZ z = 0 → qZ z = 0) →
      variationalGFDiv (integralInvTransform u) f (qY.prod qZ) (rY.prod rZ) ≤
        variationalGFDiv (integralInvTransform u) f qY rY +
          variationalGFDiv (integralInvTransform u) f qZ rZ) :
    IsDivergenceSubadditive.{u} (integralInvTransform u) f :=
  isDivergenceSubadditive_of_binary (integralInvTransform_strictMonoOn ((show
    {x : ℝ | 0 < x ∧ ENNReal.ofReal x < ENNReal.ofReal r} = Set.Ioo 0 r by
      ext x; simp [ENNReal.ofReal_lt_ofReal_iff hr]).symm ▸ hu_conc)
    (fun t ht1 ht2 ↦ hu_pos t ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff hr).mp ht2⟩)
    (fun x hx ↦ hu_int x (ico_domain_eq hr ▸ hx))) (integralInvTransform_zero u)
    (ico_domain_eq hr ▸ (image_integralInvTransform_Ico_eq_Ici_iff hr hu_conc hu_pos hu_int).mpr
      htend) (fun _ hc ↦ ico_domain_eq hr ▸ (concaveOn_inv_add_integralInvTransform_Ico_of_tendsto
      hr hu_conc hu_pos hu_int htend ⟨hc.1.le, (ENNReal.ofReal_lt_ofReal_iff hr).mp hc.2⟩).2)
    hf_cvx hf1 hDm hbin

/-- Erratum witness for Lemma 3: on `[0, 1)`, `u = 1` is positive and concave,
yet `integralInvTransform u '' Set.Ico 0 1 = Set.Ico 0 1 ≠ Set.Ici 0`. -/
theorem lemma3_counterexample_unit_interval :
    let u : ℝ → ℝ := fun _ ↦ 1
    ConcaveOn ℝ (Set.Ico 0 1) u ∧ (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < u t) ∧
      integralInvTransform u '' Set.Ico 0 1 = Set.Ico 0 1 ∧
      integralInvTransform u '' Set.Ico 0 1 ≠ Set.Ici 0 := by
  intro u; have himg : integralInvTransform u '' Set.Ico 0 1 = Set.Ico 0 1 := by
    ext y; simp [integralInvTransform_apply, u]
  refine ⟨concaveOn_const 1 (convex_Ico 0 1), fun _ _ ↦ zero_lt_one, himg, fun heq ↦
    not_lt_of_ge le_rfl
      (himg ▸ heq ▸ (by norm_num : (1 : ℝ) ∈ Set.Ici 0) : (1 : ℝ) ∈ Set.Ico (0 : ℝ) 1).2⟩

end Lemma3Bridge

end Papers.arxiv_2610_21231
