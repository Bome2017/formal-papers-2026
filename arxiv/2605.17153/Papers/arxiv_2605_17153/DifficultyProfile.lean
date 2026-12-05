module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Troxell, Yulia Alexandr, Sofia Hunt,
   Stephanie Lei, Guido Montúfar, "Stress-Testing Neural Network Verifiers with Provably Robust
   Instances", arXiv:2605.17153 (v1), https://arxiv.org/abs/2605.17153v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17153.Basic
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.WassersteinDRO.DualNorm

import TauCeti.Analysis.Normed.Module.CoveringNumber
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Difficulty Profile and Smooth Affine-Cover Bound

Formalizes Section 3 and Appendix B of
`arXiv:2605.17153v1` under standard Lean axioms: difficulty profile components 1–5, the smooth
affine-cover bound, and a joint
non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_17153

open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Component 1: Minimum Sampled Margin -/

/-- Empirical minimum sampled margin $\widehat{M}_{\min} := \min_{x \in S} \mu(x)$. -/
noncomputable def mHatMin {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (S : Finset X) (hS : S.Nonempty) : ℝ :=
  (S.image (margin f y)).min' (hS.image _)
/-- Definitional unfolding of `mHatMin`. -/
lemma mHatMin_def {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (S : Finset X) (hS : S.Nonempty) :
    mHatMin f y S hS = (S.image (margin f y)).min' (hS.image _) := by rfl
/-- Every sampled point has margin at least `mHatMin`. -/
theorem mHatMin_le_margin {X C : Type*} [Fintype C] [DecidableEq C]
    {f : X → C → ℝ} {y : C} {S : Finset X} (hS : S.Nonempty) {x : X} (hx : x ∈ S) :
    mHatMin f y S hS ≤ margin f y x := by
  rw [mHatMin_def]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
/-- `γ ≤ mHatMin f y S hS` holds iff `γ ≤ margin f y x` for every sample `x ∈ S`. -/
@[simp] theorem le_mHatMin_iff {X C : Type*} [Fintype C] [DecidableEq C]
    {f : X → C → ℝ} {y : C} {S : Finset X} (hS : S.Nonempty) {γ : ℝ} :
    γ ≤ mHatMin f y S hS ↔ ∀ x ∈ S, γ ≤ margin f y x := by
  rw [mHatMin_def, Finset.le_min'_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
/-- There exists a sample `x ∈ S` attaining `mHatMin f y S hS`. -/
theorem exists_mem_mHatMin_eq {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (S : Finset X) (hS : S.Nonempty) :
    ∃ x ∈ S, margin f y x = mHatMin f y S hS := by
  rcases Finset.mem_image.mp (Finset.min'_mem (S.image (margin f y)) (hS.image _)) with
    ⟨x, hx, hxeq⟩
  exact ⟨x, hx, hxeq.trans (mHatMin_def f y S hS).symm⟩
/-- When `S ⊆ B` and `margin f y '' B` is bounded below, `sInf (margin f y '' B) ≤ mHatMin`. -/
theorem csInf_margin_le_mHatMin {X C : Type*} [Fintype C] [DecidableEq C]
    {f : X → C → ℝ} {y : C} {S : Finset X} (hS : S.Nonempty) {B : Set X}
    (hSB : (S : Set X) ⊆ B) (hbdd : BddBelow (margin f y '' B)) :
    sInf (margin f y '' B) ≤ mHatMin f y S hS := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_mHatMin_eq f y S hS
  rw [← hxeq]; exact csInf_le hbdd ⟨x, hSB hx, rfl⟩
/-- Certified margin robustness on `B ⊇ S` gives a lower bound on `mHatMin`. -/
theorem le_mHatMin_of_isRobustWithMarginOn {X C : Type*} [Fintype C] [DecidableEq C]
    {f : X → C → ℝ} {y : C} {S : Finset X} (hS : S.Nonempty) {B : Set X}
    (hSB : (S : Set X) ⊆ B) (hne : (Finset.univ.erase y).Nonempty) {γ : ℝ}
    (hrob : IsRobustWithMarginOn f y B γ) : γ ≤ mHatMin f y S hS := by
  rw [isRobustWithMarginOn_iff_margin f y B γ hne] at hrob
  exact (le_mHatMin_iff hS).mpr fun x hx ↦ hrob.2 x (hSB hx)
/-- If `mHatMin < 0` for samples inside `B`, then the classifier is not robust on `B`. -/
theorem not_isRobustOn_of_mHatMin_lt_zero {X C : Type*} [Fintype C] [DecidableEq C]
    {f : X → C → ℝ} {y : C} {S : Finset X} (hS : S.Nonempty) {B : Set X}
    (hSB : (S : Set X) ⊆ B) (hne : (Finset.univ.erase y).Nonempty)
    (hlt : mHatMin f y S hS < 0) : ¬ IsRobustOn f y B := by
  rw [isRobustOn_iff_margin_pos f y B hne]; intro hpos
  obtain ⟨x, hx, _⟩ := exists_mem_mHatMin_eq f y S hS; linarith [hpos x (hSB hx)]

/-! ### Component 2: IBP Relative Gap -/

/-- IBP relative gap $(\widehat{M}_{\min} - L_{\mathrm{IBP}}) / (|\widehat{M}_{\min}| + \eta)$. -/
noncomputable def ibpRelativeGap (mHat lIBP eta : ℝ) : ℝ := (mHat - lIBP) / (|mHat| + eta)
/-- Definitional unfolding of `ibpRelativeGap`. -/
lemma ibpRelativeGap_def (mHat lIBP eta : ℝ) :
    ibpRelativeGap mHat lIBP eta = (mHat - lIBP) / (|mHat| + eta) := by rfl
/-- When `0 < eta` and `lIBP ≤ mHat`, the IBP relative gap is nonnegative. -/
theorem ibpRelativeGap_nonneg {mHat lIBP eta : ℝ} (hη : 0 < eta) (hle : lIBP ≤ mHat) :
    0 ≤ ibpRelativeGap mHat lIBP eta := by
  rw [ibpRelativeGap_def]; exact div_nonneg (sub_nonneg.mpr hle) (by positivity)
/-- For `0 < eta`, the IBP relative gap vanishes iff `lIBP = mHat`. -/
theorem ibpRelativeGap_eq_zero_iff {mHat lIBP eta : ℝ} (hη : 0 < eta) :
    ibpRelativeGap mHat lIBP eta = 0 ↔ lIBP = mHat := by
  rw [ibpRelativeGap_def, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero, eq_comm]
/-- A tighter IBP lower bound produces a smaller relative gap. -/
theorem ibpRelativeGap_antitone_lIBP {mHat l₁ l₂ eta : ℝ} (hη : 0 < eta) (hle : l₁ ≤ l₂) :
    ibpRelativeGap mHat l₂ eta ≤ ibpRelativeGap mHat l₁ eta := by
  rw [ibpRelativeGap_def, ibpRelativeGap_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hle mHat) (by positivity)

/-! ### Component 3: Slope Oscillation and Unstable Fraction -/

/-- Activation slope oscillation $\sup_{s, t \in [\ell, u]} |\phi'(s) - \phi'(t)|$. -/
noncomputable def slopeOscillation (φ' : ℝ → ℝ) (l u : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ s ∈ Set.Icc l u, ∃ t ∈ Set.Icc l u, d = |φ' s - φ' t|}
/-- Definitional unfolding of `slopeOscillation`. -/
lemma slopeOscillation_def (φ' : ℝ → ℝ) (l u : ℝ) :
    slopeOscillation φ' l u =
      sSup {d : ℝ | ∃ s ∈ Set.Icc l u, ∃ t ∈ Set.Icc l u, d = |φ' s - φ' t|} := by rfl
/-- `slopeOscillation` is always nonnegative. -/
theorem slopeOscillation_nonneg (φ' : ℝ → ℝ) (l u : ℝ) : 0 ≤ slopeOscillation φ' l u := by
  rw [slopeOscillation_def]; exact Real.sSup_nonneg fun d ⟨_, _, _, _, hd⟩ ↦ hd ▸ abs_nonneg _
/-- Any pair in `[l, u]` has slope difference bounded by `slopeOscillation` under `BddAbove`. -/
theorem abs_sub_le_slopeOscillation {φ' : ℝ → ℝ} {l u s t : ℝ}
    (hbdd : BddAbove {d : ℝ | ∃ a ∈ Set.Icc l u, ∃ b ∈ Set.Icc l u, d = |φ' a - φ' b|})
    (hs : s ∈ Set.Icc l u) (ht : t ∈ Set.Icc l u) :
    |φ' s - φ' t| ≤ slopeOscillation φ' l u := by
  rw [slopeOscillation_def]; exact le_csSup hbdd ⟨s, hs, t, ht, rfl⟩
/-- ReLU interval instability indicator: `1` if `l < 0 < u` and `0` otherwise. -/
noncomputable def reluSlopeOscillation (l u : ℝ) : ℝ := if l < 0 ∧ 0 < u then 1 else 0
/-- Definitional unfolding of `reluSlopeOscillation`. -/
lemma reluSlopeOscillation_def (l u : ℝ) :
    reluSlopeOscillation l u = if l < 0 ∧ 0 < u then 1 else 0 := by rfl
/-- For `0 ≤ τ < 1`, `τ < reluSlopeOscillation l u` holds iff `l < 0 ∧ 0 < u`. -/
theorem lt_reluSlopeOscillation_iff {l u τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    τ < reluSlopeOscillation l u ↔ l < 0 ∧ 0 < u := by
  rw [reluSlopeOscillation_def]; split_ifs with h <;> simp [h, hτ₀, hτ₁]
/-- For a ReLU slope `φ'` equal to `0` on `(-∞, 0)`, `1` on `(0, ∞)`, and in `[0, 1]` at `0`,
`slopeOscillation φ' l u = 1` whenever `l < 0 < u`. -/
theorem slopeOscillation_relu_eq_one {φ' : ℝ → ℝ} {l u : ℝ} (hl : l < 0) (hu : 0 < u)
    (hneg : ∀ s < 0, φ' s = 0) (hpos : ∀ t > 0, φ' t = 1) (h0 : φ' 0 ∈ Set.Icc 0 1) :
    slopeOscillation φ' l u = 1 := by
  have hmem01 : ∀ x, φ' x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hneg x hx]
    · exact h0
    · simp [hpos x hx]
  have hle1 : ∀ d ∈ {d : ℝ | ∃ s ∈ Set.Icc l u, ∃ t ∈ Set.Icc l u, d = |φ' s - φ' t|},
      d ≤ 1 := fun d ⟨s, _, t, _, h⟩ ↦
    h ▸ abs_le.mpr ⟨by linarith [(hmem01 s).1, (hmem01 t).2],
      by linarith [(hmem01 s).2, (hmem01 t).1]⟩
  have h1mem : (1 : ℝ) ∈ {d : ℝ | ∃ s ∈ Set.Icc l u, ∃ t ∈ Set.Icc l u, d = |φ' s - φ' t|} :=
    ⟨l, ⟨le_rfl, (hl.trans hu).le⟩, u, ⟨(hl.trans hu).le, le_rfl⟩, by
      rw [hneg l hl, hpos u hu]; norm_num⟩
  rw [slopeOscillation_def]
  exact le_antisymm (csSup_le ⟨1, h1mem⟩ hle1) (le_csSup ⟨1, hle1⟩ h1mem)
/-- On strictly positive or strictly negative intervals, the ReLU slope oscillation is `0`. -/
theorem slopeOscillation_relu_eq_zero {φ' : ℝ → ℝ} {l u : ℝ}
    (hneg : ∀ s < 0, φ' s = 0) (hpos : ∀ t > 0, φ' t = 1) (hstrict : 0 < l ∨ u < 0) :
    slopeOscillation φ' l u = 0 := by
  have hzero : ∀ d ∈ {d : ℝ | ∃ s ∈ Set.Icc l u, ∃ t ∈ Set.Icc l u, d = |φ' s - φ' t|},
      d ≤ 0 := by
    rintro d ⟨s, hs, t, ht, rfl⟩
    rcases hstrict with hl | hu
    · rw [hpos s (hl.trans_le hs.1), hpos t (hl.trans_le ht.1)]; norm_num
    · rw [hneg s (hs.2.trans_lt hu), hneg t (ht.2.trans_lt hu)]; norm_num
  rw [slopeOscillation_def]
  by_cases hne :
      ({d : ℝ | ∃ s ∈ Set.Icc l u, ∃ t ∈ Set.Icc l u, d = |φ' s - φ' t|} : Set ℝ).Nonempty
  · exact le_antisymm (csSup_le hne hzero) (slopeOscillation_nonneg φ' l u)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
/-- Unstable nonlinear unit fraction $U := \frac{1}{|J|} \sum_{j \in J} \mathbf{1}_{\omega_j >
\tau}$. -/
noncomputable def unstableFraction {J : Type*} (sJ : Finset J) (ω : J → ℝ) (τ : ℝ) : ℝ :=
  ((sJ.filter fun j ↦ τ < ω j).card : ℝ) / sJ.card
/-- Definitional unfolding of `unstableFraction`. -/
lemma unstableFraction_def {J : Type*} (sJ : Finset J) (ω : J → ℝ) (τ : ℝ) :
    unstableFraction sJ ω τ = ((sJ.filter fun j ↦ τ < ω j).card : ℝ) / sJ.card := by rfl
/-- Indicator-sum representation of `unstableFraction`. -/
theorem unstableFraction_eq_sum {J : Type*} (sJ : Finset J) (ω : J → ℝ) (τ : ℝ) :
    unstableFraction sJ ω τ =
      (1 / (sJ.card : ℝ)) * ∑ j ∈ sJ, if τ < ω j then (1 : ℝ) else 0 := by
  rw [unstableFraction_def, one_div, inv_mul_eq_div, Finset.sum_boole]
/-- `0 ≤ unstableFraction sJ ω τ`. -/
theorem unstableFraction_nonneg {J : Type*} (sJ : Finset J) (ω : J → ℝ) (τ : ℝ) :
    0 ≤ unstableFraction sJ ω τ := by rw [unstableFraction_def]; positivity
/-- `unstableFraction sJ ω τ ≤ 1`. -/
theorem unstableFraction_le_one {J : Type*} (sJ : Finset J) (ω : J → ℝ) (τ : ℝ) :
    unstableFraction sJ ω τ ≤ 1 := by
  rw [unstableFraction_def]
  rcases eq_or_ne (sJ.card : ℝ) 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) hpos.symm)]
    exact_mod_cast Finset.card_filter_le sJ fun j ↦ τ < ω j
/-- Exact reduction of `unstableFraction` to `l_j < 0 < u_j` for ReLU slope indicators when
`0 ≤ τ < 1`. -/
theorem unstableFraction_relu_eq {J : Type*} (sJ : Finset J) (l u : J → ℝ) {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    unstableFraction sJ (fun j ↦ reluSlopeOscillation (l j) (u j)) τ =
      ((sJ.filter fun j ↦ l j < 0 ∧ 0 < u j).card : ℝ) / sJ.card := by
  rw [unstableFraction_def, show sJ.filter (fun j ↦ τ < reluSlopeOscillation (l j) (u j)) =
    sJ.filter (fun j ↦ l j < 0 ∧ 0 < u j) by ext j; simp [lt_reluSlopeOscillation_iff hτ₀ hτ₁]]

/-! ### Component 4: Affine Covering, Local Clarke Lipschitz, and Quantization -/

/-- `B` admits a cover by `m` convex subsets `U_i ⊆ B` on each of which `μ` is approximated
within `δ` by a continuous affine function `x ↦ a_i x + b_i`. -/
def AdmitsAffineCover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (B : Set E) (δ : ℝ) (m : ℕ) : Prop :=
  ∃ (U : Fin m → Set E) (a : Fin m → StrongDual ℝ E) (b : Fin m → ℝ),
    (∀ i, Convex ℝ (U i)) ∧ (∀ i, U i ⊆ B) ∧ B ⊆ ⋃ i, U i ∧
      ∀ i, ∀ x ∈ U i, |μ x - a i x - b i| ≤ δ
/-- Definitional unfolding of `AdmitsAffineCover`. -/
lemma admitsAffineCover_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (B : Set E) (δ : ℝ) (m : ℕ) :
    AdmitsAffineCover μ B δ m =
      (∃ (U : Fin m → Set E) (a : Fin m → StrongDual ℝ E) (b : Fin m → ℝ),
        (∀ i, Convex ℝ (U i)) ∧ (∀ i, U i ⊆ B) ∧ B ⊆ ⋃ i, U i ∧
          ∀ i, ∀ x ∈ U i, |μ x - a i x - b i| ≤ δ) := by rfl
/-- Any affine cover of a nonempty set `B` requires at least one piece. -/
theorem admitsAffineCover_pos_of_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E → ℝ} {B : Set E} (hB : B.Nonempty) {δ : ℝ} {m : ℕ}
    (hcov : AdmitsAffineCover μ B δ m) : 1 ≤ m := by
  rcases hB with ⟨x, hx⟩; rcases hcov with ⟨U, _, _, _, _, hBU, _⟩
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hBU hx); exact Nat.succ_le_of_lt i.pos
/-- Affine-cover number $N_{\mathrm{aff}}(\delta)$ (`eq:Naff`). -/
noncomputable def affCoverNumber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (B : Set E) (δ : ℝ) : ℕ := sInf {m : ℕ | AdmitsAffineCover μ B δ m}
/-- Definitional unfolding of `affCoverNumber`. -/
lemma affCoverNumber_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (B : Set E) (δ : ℝ) :
    affCoverNumber μ B δ = sInf {m : ℕ | AdmitsAffineCover μ B δ m} := by rfl
/-- An explicit affine cover of size `m` gives `affCoverNumber μ B δ ≤ m`. -/
theorem affCoverNumber_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E → ℝ} {B : Set E} {δ : ℝ} {m : ℕ} (hcov : AdmitsAffineCover μ B δ m) :
    affCoverNumber μ B δ ≤ m := by rw [affCoverNumber_def]; exact Nat.sInf_le hcov
/-- When `B` is nonempty and admits some finite affine cover, `1 ≤ affCoverNumber μ B δ`. -/
theorem one_le_affCoverNumber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E → ℝ} {B : Set E} (hB : B.Nonempty) {δ : ℝ}
    (hex : ∃ m : ℕ, AdmitsAffineCover μ B δ m) : 1 ≤ affCoverNumber μ B δ := by
  rw [affCoverNumber_def]
  exact admitsAffineCover_pos_of_nonempty hB
    (Nat.sInf_mem (show {m : ℕ | AdmitsAffineCover μ B δ m}.Nonempty from hex))
/-- Local Clarke Lipschitz constant
$L_c := \sup_{x \in B} \sup_{\xi \in \partial_c \mu(x)} \|\xi\|_*$. -/
noncomputable def localClarkeLipschitz {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (B : Set E) : ℝ :=
  sSup {c : ℝ | ∃ x ∈ B, ∃ ξ ∈ VariationalAnalysis.clarkeSubdiff μ x, c = ‖ξ‖}
/-- Definitional unfolding of `localClarkeLipschitz`. -/
lemma localClarkeLipschitz_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (B : Set E) :
    localClarkeLipschitz μ B =
      sSup {c : ℝ | ∃ x ∈ B, ∃ ξ ∈ VariationalAnalysis.clarkeSubdiff μ x, c = ‖ξ‖} := by rfl
/-- `0 ≤ localClarkeLipschitz μ B`. -/
theorem localClarkeLipschitz_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (B : Set E) : 0 ≤ localClarkeLipschitz μ B := by
  rw [localClarkeLipschitz_def]
  exact Real.sSup_nonneg fun c ⟨_, _, _, _, hc⟩ ↦ hc ▸ norm_nonneg _
/-- For continuously differentiable `μ` on an open set `s ⊇ B`, `localClarkeLipschitz μ B` equals
the supremum of `‖f' x‖` over `x ∈ B`. -/
theorem localClarkeLipschitz_eq_sSup_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (f' : E → StrongDual ℝ E) (B s : Set E) (hs : IsOpen s) (hBs : B ⊆ s)
    (hderiv : ∀ x ∈ s, HasFDerivAt μ (f' x) x) (hcont : ContinuousOn f' s) :
    localClarkeLipschitz μ B = sSup {c : ℝ | ∃ x ∈ B, c = ‖f' x‖} := by
  rw [localClarkeLipschitz_def]; congr 1; ext c; simp only [Set.mem_ofPred_eq]
  have hs_strict : ∀ x ∈ B, HasStrictFDerivAt μ (f' x) x := fun x hx ↦
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.eventually_of_mem (hs.mem_nhds (hBs hx)) hderiv)
      (hcont.continuousAt (hs.mem_nhds (hBs hx)))
  constructor
  · rintro ⟨x, hx, ξ, hξ, rfl⟩
    rw [(hs_strict x hx).clarkeSubdiff_eq_singleton, Set.mem_singleton_iff] at hξ
    exact ⟨x, hx, congrArg norm hξ⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, f' x, by simp [(hs_strict x hx).clarkeSubdiff_eq_singleton], rfl⟩
/-- Dual $\ell_q$ representation of `localClarkeLipschitz` on `PiLp p (fun _ : ι ↦ ℝ)`. -/
theorem localClarkeLipschitz_piLp_eq {ι : Type*} [Fintype ι] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate q]
    (μ : PiLp p (fun _ : ι ↦ ℝ) → ℝ) (B : Set (PiLp p (fun _ : ι ↦ ℝ))) :
    localClarkeLipschitz μ B =
      sSup {c : ℝ | ∃ x ∈ B, ∃ a : ι → ℝ,
        Optimization.piLpDotFunctional p a ∈ VariationalAnalysis.clarkeSubdiff μ x ∧
        c = ‖WithLp.toLp q a‖} := by
  rw [localClarkeLipschitz_def]; congr 1; ext c; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, hx, ξ, hξ, rfl⟩
    obtain ⟨a, rfl, hnorm⟩ := Optimization.exists_vec_eq_and_norm_strongDual_eq (q := q) ξ
    exact ⟨x, hx, a, hξ, hnorm⟩
  · rintro ⟨x, hx, a, ha, rfl⟩
    exact ⟨x, hx, Optimization.piLpDotFunctional p a, ha,
      (Optimization.norm_piLpDotFunctional_eq (p := p) (q := q) a).symm⟩
/-- On `PiLp p (fun _ : ι ↦ ℝ)` for `C^1` functions with gradient `grad`, `localClarkeLipschitz`
equals the supremum of the dual $\ell_q$ norms `‖WithLp.toLp q (grad x)‖`. -/
theorem localClarkeLipschitz_piLp_eq_sSup_grad {ι : Type*} [Fintype ι] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate q]
    (μ : PiLp p (fun _ : ι ↦ ℝ) → ℝ) (grad : PiLp p (fun _ : ι ↦ ℝ) → ι → ℝ)
    (B s : Set (PiLp p (fun _ : ι ↦ ℝ))) (hs : IsOpen s) (hBs : B ⊆ s)
    (hderiv : ∀ x ∈ s, HasFDerivAt μ (Optimization.piLpDotFunctional p (grad x)) x)
    (hcont : ContinuousOn (fun x ↦ Optimization.piLpDotFunctional p (grad x)) s) :
    localClarkeLipschitz μ B = sSup {c : ℝ | ∃ x ∈ B, c = ‖WithLp.toLp q (grad x)‖} := by
  rw [localClarkeLipschitz_eq_sSup_fderiv μ _ B s hs hBs hderiv hcont]; congr 1; ext c
  simp only [Set.mem_ofPred_eq]; refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [Optimization.norm_piLpDotFunctional_eq (p := p) (q := q)]
/-- Theoretical local-region complexity $A_\tau^\star := \log N_{\mathrm{aff}}(\tau \epsilon
L_c)$. -/
noncomputable def aTauStar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (B : Set E) (τ ε : ℝ) : ℝ :=
  Real.log (affCoverNumber μ B (τ * ε * localClarkeLipschitz μ B) : ℝ)
/-- Definitional unfolding of `aTauStar`. -/
lemma aTauStar_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (B : Set E) (τ ε : ℝ) :
    aTauStar μ B τ ε =
      Real.log (affCoverNumber μ B (τ * ε * localClarkeLipschitz μ B) : ℝ) := by rfl
/-- Coordinatewise grid quantization `v i ↦ ⌊v i / τ⌋` at resolution `τ`. -/
noncomputable def quantizeGrid {ι : Type*} (τ : ℝ) (v : ι → ℝ) (i : ι) : ℤ :=
  Int.floor (v i / τ)
/-- Definitional unfolding of `quantizeGrid`. -/
lemma quantizeGrid_def {ι : Type*} (τ : ℝ) (v : ι → ℝ) (i : ι) :
    quantizeGrid τ v i = Int.floor (v i / τ) := by rfl
/-- Two vectors with the same `quantizeGrid τ` image differ by `< τ` in every coordinate. -/
theorem abs_sub_lt_of_quantizeGrid_eq {ι : Type*} {τ : ℝ} (hτ : 0 < τ) {u v : ι → ℝ}
    (heq : quantizeGrid τ u = quantizeGrid τ v) (i : ι) : |u i - v i| < τ := by
  have hi : Int.floor (u i / τ) = Int.floor (v i / τ) := congrFun heq i
  have hu₁ := Int.floor_le (u i / τ); have hu₂ := Int.lt_floor_add_one (u i / τ)
  have hv₁ := Int.floor_le (v i / τ); have hv₂ := Int.lt_floor_add_one (v i / τ)
  rw [← hi] at hv₁ hv₂
  have hdiv : |u i / τ - v i / τ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rwa [← sub_div, abs_div, abs_of_pos hτ, div_lt_one hτ] at hdiv
/-- Empirical local-region complexity $A_\tau := \log |\{\mathrm{Quantize}_\tau(\nabla
\mu(x_i) / L_c) : x_i \in S\}|$ (`eq:Atau_empirical`). -/
noncomputable def aTauEmpirical {X ι : Type*} (g : X → ι → ℝ) (Lc τ : ℝ) (S : Finset X) : ℝ := by
  classical
  exact Real.log (((S.image fun x ↦ quantizeGrid τ (fun i ↦ g x i / Lc)).card : ℕ) : ℝ)
/-- Definitional unfolding of `aTauEmpirical`. -/
lemma aTauEmpirical_def {X ι : Type*} (g : X → ι → ℝ) (Lc τ : ℝ) (S : Finset X) :
    aTauEmpirical g Lc τ S = (by
      classical
      exact Real.log
        (((S.image fun x ↦ quantizeGrid τ (fun i ↦ g x i / Lc)).card : ℕ) : ℝ)) := by rfl
/-- When `S` is nonempty, `0 ≤ aTauEmpirical g Lc τ S`. -/
theorem aTauEmpirical_nonneg {X ι : Type*} (g : X → ι → ℝ) (Lc τ : ℝ) {S : Finset X}
    (hS : S.Nonempty) : 0 ≤ aTauEmpirical g Lc τ S := by
  classical
  rw [aTauEmpirical_def]
  exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (hS.image _).card_pos)
/-- When `S` is nonempty, `aTauEmpirical g Lc τ S ≤ Real.log S.card`. -/
theorem aTauEmpirical_le_log_card {X ι : Type*} (g : X → ι → ℝ) (Lc τ : ℝ) {S : Finset X}
    (hS : S.Nonempty) : aTauEmpirical g Lc τ S ≤ Real.log (S.card : ℝ) := by
  classical
  rw [aTauEmpirical_def]
  exact Real.log_le_log (by exact_mod_cast (hS.image _).card_pos)
    (by exact_mod_cast Finset.card_image_le)

/-! ### Component 5: Effective Gradient Dimension and Profile Bundle -/

/-- Average effective gradient dimensionality $d_{\mathrm{eff}} := \frac{1}{|S|} \sum_{x \in S}
\frac{\|\nabla \mu(x)\|_1^2}{\|\nabla \mu(x)\|_2^2 + \eta}$ (`eq:deff`). -/
noncomputable def effectiveGradDim {X ι : Type*} [Fintype ι]
    (g : X → ι → ℝ) (S : Finset X) (eta : ℝ) : ℝ :=
  ((1 : ℝ) / S.card) * ∑ x ∈ S, (l1Norm (g x)) ^ 2 / (l2Norm (g x) ^ 2 + eta)
/-- Definitional unfolding of `effectiveGradDim`. -/
lemma effectiveGradDim_def {X ι : Type*} [Fintype ι]
    (g : X → ι → ℝ) (S : Finset X) (eta : ℝ) :
    effectiveGradDim g S eta =
      ((1 : ℝ) / S.card) * ∑ x ∈ S, (l1Norm (g x)) ^ 2 / (l2Norm (g x) ^ 2 + eta) := by rfl
/-- Cauchy–Schwarz inequality: $\|v\|_1^2 \le |\iota| \|v\|_2^2$. -/
theorem l1Norm_sq_le_card_mul_l2Norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l1Norm v ^ 2 ≤ (Fintype.card ι : ℝ) * l2Norm v ^ 2 := by
  rw [l1Norm_def, l2Norm_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simpa [Finset.card_univ, sq_abs] using
    sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i ↦ |v i|)
/-- For `0 ≤ eta`, `0 ≤ effectiveGradDim g S eta`. -/
theorem effectiveGradDim_nonneg {X ι : Type*} [Fintype ι]
    (g : X → ι → ℝ) (S : Finset X) {eta : ℝ} (hη : 0 ≤ eta) :
    0 ≤ effectiveGradDim g S eta := by
  rw [effectiveGradDim_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ ↦ div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) hη))
/-- For `0 < eta`, `effectiveGradDim g S eta ≤ Fintype.card ι`. -/
theorem effectiveGradDim_le_card {X ι : Type*} [Fintype ι]
    (g : X → ι → ℝ) (S : Finset X) {eta : ℝ} (hη : 0 < eta) :
    effectiveGradDim g S eta ≤ (Fintype.card ι : ℝ) := by
  rw [effectiveGradDim_def]; rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [one_div, inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
    have hterm : ∀ x ∈ S,
        (l1Norm (g x)) ^ 2 / (l2Norm (g x) ^ 2 + eta) ≤ (Fintype.card ι : ℝ) := fun x _ ↦ by
      rw [div_le_iff₀ (by positivity)]
      calc (l1Norm (g x)) ^ 2 ≤ (Fintype.card ι : ℝ) * l2Norm (g x) ^ 2 :=
            l1Norm_sq_le_card_mul_l2Norm_sq (g x)
        _ ≤ (Fintype.card ι : ℝ) * (l2Norm (g x) ^ 2 + eta) := by gcongr; linarith
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using Finset.sum_le_sum hterm
/-- Five-component difficulty profile tuple
$(\widehat{M}_{\min}, G_{\mathrm{IBP}}, U, A_\tau, d_{\mathrm{eff}})$. -/
noncomputable def difficultyProfile {X C J ι : Type*} [Fintype C] [DecidableEq C] [Fintype ι]
    (f : X → C → ℝ) (y : C) (S : Finset X) (hS : S.Nonempty) (lIBP etaGap : ℝ)
    (sJ : Finset J) (ω : J → ℝ) (τU : ℝ)
    (g : X → ι → ℝ) (Lc τA etaDim : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (mHatMin f y S hS, ibpRelativeGap (mHatMin f y S hS) lIBP etaGap,
    unstableFraction sJ ω τU, aTauEmpirical g Lc τA S, effectiveGradDim g S etaDim)
/-- Definitional unfolding of `difficultyProfile`. -/
lemma difficultyProfile_def {X C J ι : Type*} [Fintype C] [DecidableEq C] [Fintype ι]
    (f : X → C → ℝ) (y : C) (S : Finset X) (hS : S.Nonempty) (lIBP etaGap : ℝ)
    (sJ : Finset J) (ω : J → ℝ) (τU : ℝ) (g : X → ι → ℝ) (Lc τA etaDim : ℝ) :
    difficultyProfile f y S hS lIBP etaGap sJ ω τU g Lc τA etaDim =
      (mHatMin f y S hS, ibpRelativeGap (mHatMin f y S hS) lIBP etaGap,
        unstableFraction sJ ω τU, aTauEmpirical g Lc τA S,
        effectiveGradDim g S etaDim) := by rfl

/-! ### Smooth Affine-Cover Bound (`prop:beta_bound`) -/

private lemma mem_closedBall_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ x z : E} {ε t : ℝ} (hx : x ∈ Metric.closedBall x₀ ε) (hz : z ∈ Metric.closedBall x₀ ε)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : z + t • (x - z) ∈ Metric.closedBall x₀ ε := by
  refine (convex_closedBall x₀ ε).segment_subset hz hx
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩; module

private lemma sub_eq_integral_fderiv_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E → ℝ} {f' : E → StrongDual ℝ E} {s : Set E} {x₀ x z : E} {ε : ℝ}
    (hBs : Metric.closedBall x₀ ε ⊆ s) (hderiv : ∀ y ∈ s, HasFDerivAt μ (f' y) y)
    (hcont : ContinuousOn f' s)
    (hx : x ∈ Metric.closedBall x₀ ε) (hz : z ∈ Metric.closedBall x₀ ε) :
    μ x - μ z = ∫ t in (0 : ℝ)..1, f' (z + t • (x - z)) (x - z) := by
  let γ : ℝ → E := fun t ↦ z + t • (x - z)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - z) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (x - z)).const_add z
  have hcomp_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ μ (γ r)) (f' (γ t) (x - z)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (hderiv (γ t) (hBs (mem_closedBall_segment hx hz ht))).comp_hasDerivAt t (hγ_deriv t)
  have hf'_cont : ContinuousOn (fun t ↦ f' (γ t) (x - z)) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (ContinuousLinearMap.apply ℝ ℝ (x - z)).continuous.comp_continuousOn
      (hcont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun t ht ↦ hBs (mem_closedBall_segment hx hz ht))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    hcomp_deriv hf'_cont.intervalIntegrable
  simp only [γ, one_smul, add_sub_cancel, zero_smul, add_zero] at hftc; exact hftc.symm

/-- On a closed ball in a finite-dimensional space, every Fréchet derivative norm is bounded by
`localClarkeLipschitz`. -/
theorem norm_fderiv_le_localClarkeLipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (μ : E → ℝ) (f' : E → StrongDual ℝ E) (x₀ : E) {ε : ℝ}
    {s : Set E} (hs : IsOpen s) (hBs : Metric.closedBall x₀ ε ⊆ s)
    (hderiv : ∀ x ∈ s, HasFDerivAt μ (f' x) x) (hcont : ContinuousOn f' s)
    {x : E} (hx : x ∈ Metric.closedBall x₀ ε) :
    ‖f' x‖ ≤ localClarkeLipschitz μ (Metric.closedBall x₀ ε) := by
  rw [localClarkeLipschitz_eq_sSup_fderiv μ f' (Metric.closedBall x₀ ε) s hs hBs hderiv hcont,
    show {c : ℝ | ∃ y ∈ Metric.closedBall x₀ ε, c = ‖f' y‖} =
      (fun y ↦ ‖f' y‖) '' Metric.closedBall x₀ ε by ext c; simp [eq_comm]]
  exact le_csSup ((isCompact_closedBall x₀ ε).image_of_continuousOn
    (continuous_norm.comp_continuousOn (hcont.mono hBs))).bddAbove ⟨x, hx, rfl⟩

private lemma admitsAffineCover_one_of_fderiv_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : E → ℝ} {f' : E → StrongDual ℝ E} {s : Set E} {x₀ : E} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hBs : Metric.closedBall x₀ ε ⊆ s)
    (hderiv : ∀ x ∈ s, HasFDerivAt μ (f' x) x) (hcont : ContinuousOn f' s)
    (hconst : ∀ y ∈ Metric.closedBall x₀ ε, f' y = f' x₀) :
    AdmitsAffineCover μ (Metric.closedBall x₀ ε) δ 1 := by
  have hx₀ : x₀ ∈ Metric.closedBall x₀ ε := Metric.mem_closedBall_self hε
  refine ⟨fun _ ↦ Metric.closedBall x₀ ε, fun _ ↦ f' x₀, fun _ ↦ μ x₀ - f' x₀ x₀,
    fun _ ↦ convex_closedBall x₀ ε, fun _ ↦ Set.Subset.rfl, fun x hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩,
    fun _ x hx ↦ ?_⟩
  have hsub := sub_eq_integral_fderiv_segment hBs hderiv hcont hx hx₀
  have hEq : Set.EqOn (fun t : ℝ ↦ f' (x₀ + t • (x - x₀)) (x - x₀))
      (fun _ ↦ f' x₀ (x - x₀)) (Set.uIcc 0 1) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; simp [hconst _ (mem_closedBall_segment hx hx₀ ht)]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, sub_zero,
    one_smul] at hsub
  rw [show μ x - f' x₀ x - (μ x₀ - f' x₀ x₀) = 0 by rw [map_sub] at hsub; linarith, abs_zero]
  exact hδ

/-- When `localClarkeLipschitz = 0`, `μ` is constant on `closedBall x₀ ε` and admits a 1-piece
affine cover for any `0 ≤ δ`. -/
theorem admitsAffineCover_one_of_localClarkeLipschitz_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (μ : E → ℝ) (f' : E → StrongDual ℝ E) (x₀ : E)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {s : Set E} (hs : IsOpen s)
    (hBs : Metric.closedBall x₀ ε ⊆ s) (hderiv : ∀ x ∈ s, HasFDerivAt μ (f' x) x)
    (hcont : ContinuousOn f' s) (hLc : localClarkeLipschitz μ (Metric.closedBall x₀ ε) = 0) :
    AdmitsAffineCover μ (Metric.closedBall x₀ ε) δ 1 := by
  have hf'0 : ∀ y ∈ Metric.closedBall x₀ ε, f' y = 0 := fun y hy ↦ by
    have hle := norm_fderiv_le_localClarkeLipschitz μ f' x₀ hs hBs hderiv hcont hy
    rw [hLc] at hle; exact norm_le_zero_iff.mp hle
  exact admitsAffineCover_one_of_fderiv_const hε hδ hBs hderiv hcont fun y hy ↦ by
    rw [hf'0 y hy, hf'0 x₀ (Metric.mem_closedBall_self hε)]

/-- When `f'` is `0`-Lipschitz on the ball, `μ` is affine on the ball and admits a 1-piece
affine cover for any `0 ≤ δ`. -/
theorem admitsAffineCover_one_of_fderiv_lipschitz_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : E → ℝ) (f' : E → StrongDual ℝ E) (x₀ : E)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {s : Set E}
    (hBs : Metric.closedBall x₀ ε ⊆ s) (hderiv : ∀ x ∈ s, HasFDerivAt μ (f' x) x)
    (hcont : ContinuousOn f' s)
    (hlip : ∀ x ∈ Metric.closedBall x₀ ε, ∀ y ∈ Metric.closedBall x₀ ε,
      ‖f' x - f' y‖ ≤ 0 * ‖x - y‖) :
    AdmitsAffineCover μ (Metric.closedBall x₀ ε) δ 1 :=
  admitsAffineCover_one_of_fderiv_const hε hδ hBs hderiv hcont fun y hy ↦ by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    simpa using hlip y hy x₀ (Metric.mem_closedBall_self hε)

private lemma affine_error_le_of_fderiv_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : E → ℝ} {f' : E → StrongDual ℝ E} {s : Set E} {x₀ x z : E}
    {ε β : ℝ} (hBs : Metric.closedBall x₀ ε ⊆ s) (hderiv : ∀ y ∈ s, HasFDerivAt μ (f' y) y)
    (hcont : ContinuousOn f' s)
    (hlip : ∀ u ∈ Metric.closedBall x₀ ε, ∀ v ∈ Metric.closedBall x₀ ε,
      ‖f' u - f' v‖ ≤ β * ‖u - v‖)
    (hx : x ∈ Metric.closedBall x₀ ε) (hz : z ∈ Metric.closedBall x₀ ε) :
    |μ x - f' z x - (μ z - f' z z)| ≤ β * ‖x - z‖ ^ 2 / 2 := by
  let γ : ℝ → E := fun t ↦ z + t • (x - z)
  have hsub := sub_eq_integral_fderiv_segment hBs hderiv hcont hx hz
  have hint₁ : IntervalIntegrable (fun t ↦ f' (γ t) (x - z)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
    exact (ContinuousLinearMap.apply ℝ ℝ (x - z)).continuous.comp_continuousOn
      (hcont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun t ht ↦ hBs (mem_closedBall_segment hx hz ht))
  have herr_eq : μ x - f' z x - (μ z - f' z z) =
      ∫ t in (0 : ℝ)..1, (f' (γ t) - f' z) (x - z) := by
    rw [show μ x - f' z x - (μ z - f' z z) = (μ x - μ z) - f' z (x - z) by rw [map_sub]; ring,
      hsub, ← show ∫ _ in (0 : ℝ)..1, f' z (x - z) = f' z (x - z) by simp,
      ← intervalIntegral.integral_sub hint₁ intervalIntegrable_const]
    congr 1
  rw [herr_eq, ← Real.norm_eq_abs]
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t ↦ (f' (γ t) - f' z) (x - z)) (μ := MeasureTheory.volume) zero_le_one
  have hmono : ∫ t in (0 : ℝ)..1, ‖(f' (γ t) - f' z) (x - z)‖ ≤
      ∫ t in (0 : ℝ)..1, (β * ‖x - z‖ ^ 2) * t := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hint₁.sub intervalIntegrable_const).norm
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht ↦ ?_
    calc ‖(f' (γ t) - f' z) (x - z)‖
        ≤ ‖f' (γ t) - f' z‖ * ‖x - z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (β * ‖γ t - z‖) * ‖x - z‖ := by
          gcongr; exact hlip (γ t) (mem_closedBall_segment hx hz ht) z hz
      _ = (β * ‖x - z‖ ^ 2) * t := by
          simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring
  have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2 / 2)
      (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).div_const 2)
      (continuous_id.intervalIntegrable 0 1)).trans (by norm_num)
  exact hnorm_le.trans (hmono.trans_eq (by rw [intervalIntegral.integral_const_mul, hid]; ring))

/-- **Smooth affine-cover bound**:
If `μ` is differentiable on an open set `s ⊇ closedBall x₀ ε` with continuous `β`-Lipschitz
derivative `f'`, then `N_aff(τ ε L_c) ≤ (1 + √(2 (β ε / L_c) / τ))^d` and
`A_τ^⋆ ≤ d log(1 + √(2 (β ε / L_c) / τ))`. -/
theorem smoothAffineCoverBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (μ : E → ℝ) (f' : E → StrongDual ℝ E) (x₀ : E)
    {ε τ β : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ) (hβ : 0 ≤ β) {s : Set E} (hs : IsOpen s)
    (hBs : Metric.closedBall x₀ ε ⊆ s) (hderiv : ∀ x ∈ s, HasFDerivAt μ (f' x) x)
    (hcont : ContinuousOn f' s)
    (hlip : ∀ x ∈ Metric.closedBall x₀ ε, ∀ y ∈ Metric.closedBall x₀ ε,
      ‖f' x - f' y‖ ≤ β * ‖x - y‖) :
    let Lc := localClarkeLipschitz μ (Metric.closedBall x₀ ε)
    let B := Metric.closedBall x₀ ε
    1 ≤ affCoverNumber μ B (τ * ε * Lc) ∧
    (affCoverNumber μ B (τ * ε * Lc) : ℝ) ≤
      (1 + √(2 * (β * ε / Lc) / τ)) ^ Module.finrank ℝ E ∧
    aTauStar μ B τ ε ≤
      (Module.finrank ℝ E : ℝ) * Real.log (1 + √(2 * (β * ε / Lc) / τ)) := by
  intro Lc B
  have hLc_nonneg : 0 ≤ Lc := localClarkeLipschitz_nonneg μ B
  have hB_ne : B.Nonempty := ⟨x₀, Metric.mem_closedBall_self hε⟩
  have hδ_nonneg : 0 ≤ τ * ε * Lc := mul_nonneg (mul_nonneg hτ.le hε) hLc_nonneg
  have hone_le_pow : ((1 : ℕ) : ℝ) ≤ (1 + √(2 * (β * ε / Lc) / τ)) ^ Module.finrank ℝ E := by
    simpa using one_le_pow₀ (n := Module.finrank ℝ E)
      (by linarith [Real.sqrt_nonneg (2 * (β * ε / Lc) / τ)])
  have hfrom_cover : ∀ m : ℕ, AdmitsAffineCover μ B (τ * ε * Lc) m →
      (m : ℝ) ≤ (1 + √(2 * (β * ε / Lc) / τ)) ^ Module.finrank ℝ E →
      1 ≤ affCoverNumber μ B (τ * ε * Lc) ∧
      (affCoverNumber μ B (τ * ε * Lc) : ℝ) ≤
        (1 + √(2 * (β * ε / Lc) / τ)) ^ Module.finrank ℝ E ∧
      aTauStar μ B τ ε ≤
        (Module.finrank ℝ E : ℝ) * Real.log (1 + √(2 * (β * ε / Lc) / τ)) := by
    intro m hm hm_le
    have h1 : 1 ≤ affCoverNumber μ B (τ * ε * Lc) := one_le_affCoverNumber hB_ne ⟨m, hm⟩
    have hleR : (affCoverNumber μ B (τ * ε * Lc) : ℝ) ≤
        (1 + √(2 * (β * ε / Lc) / τ)) ^ Module.finrank ℝ E :=
      le_trans (by exact_mod_cast affCoverNumber_le hm) hm_le
    refine ⟨h1, hleR, ?_⟩; rw [aTauStar_def]
    exact (Real.log_le_log (by exact_mod_cast h1) hleR).trans_eq (Real.log_pow _ _)
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · refine hfrom_cover 1 ⟨fun _ ↦ {x₀}, fun _ ↦ 0, fun _ ↦ μ x₀, fun _ ↦ convex_singleton x₀,
      fun _ ↦ by simp [B], fun x hx ↦ ?_, fun _ x hx ↦ ?_⟩ hone_le_pow
    · simp only [B, Metric.closedBall_zero, Set.mem_singleton_iff] at hx
      subst hx; exact Set.mem_iUnion.mpr ⟨0, rfl⟩
    · simp only [Set.mem_singleton_iff] at hx; subst hx; simp
  rcases eq_or_lt_of_le hLc_nonneg with hLc0 | hLc_pos
  · exact hfrom_cover 1 (admitsAffineCover_one_of_localClarkeLipschitz_eq_zero μ f' x₀
      hε hδ_nonneg hs hBs hderiv hcont hLc0.symm) hone_le_pow
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · exact hfrom_cover 1 (admitsAffineCover_one_of_fderiv_lipschitz_zero μ f' x₀
      hε hδ_nonneg hBs hderiv hcont hlip) hone_le_pow
  let r : ℝ := √(2 * τ * ε * Lc / β)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let rNN : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hrNN_ne : rNN ≠ 0 := fun h0 ↦ hr_pos.ne' (congrArg NNReal.toReal h0)
  obtain ⟨N, hNB, hNcov, hNcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (x := x₀) (r := ⟨ε, hε⟩) hrNN_ne (fun _ h ↦ h)
  let e := N.equivFin.symm; let z : Fin N.card → E := fun i ↦ (e i).1
  have hcovN : AdmitsAffineCover μ B (τ * ε * Lc) N.card := by
    refine ⟨fun i ↦ Metric.closedBall (z i) r ∩ B, fun i ↦ f' (z i),
      fun i ↦ μ (z i) - f' (z i) (z i),
      fun i ↦ (convex_closedBall (z i) r).inter (convex_closedBall x₀ ε),
      fun _ ↦ Set.inter_subset_right, fun x hx ↦ ?_, fun i x hx ↦ ?_⟩
    · obtain ⟨y, hyN, hydist⟩ := hNcov hx
      change edist x y ≤ (rNN : ℝ≥0∞) at hydist; rw [edist_le_coe] at hydist
      have hy_dist : dist x y ≤ r := by rw [← coe_nndist]; exact NNReal.coe_le_coe.mpr hydist
      refine Set.mem_iUnion.mpr ⟨N.equivFin ⟨y, by simpa using hyN⟩, ?_, hx⟩
      simpa [z, e, Metric.mem_closedBall] using hy_dist
    · have hxz : ‖x - z i‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
      calc |μ x - f' (z i) x - (μ (z i) - f' (z i) (z i))|
          ≤ β * ‖x - z i‖ ^ 2 / 2 :=
            affine_error_le_of_fderiv_lipschitz hBs hderiv hcont hlip hx.2 (hNB (e i).2)
        _ ≤ β * r ^ 2 / 2 := by gcongr
        _ = τ * ε * Lc := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have hratio : 2 * ε / r = √(2 * (β * ε / Lc) / τ) :=
    (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp)
  change (N.card : ℝ) ≤ (1 + 2 * ε / r) ^ Module.finrank ℝ E at hNcard
  rw [hratio] at hNcard; exact hfrom_cover N.card hcovN hNcard

/-- Specialization of `smoothAffineCoverBound` to `PiLp p (fun _ : Fin d ↦ ℝ)` with dual
`q`-norm on gradients. -/
theorem smoothAffineCoverBound_piLp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [p.HolderConjugate q]
    (d : ℕ) (μ : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ)
    (grad : PiLp p (fun _ : Fin d ↦ ℝ) → Fin d → ℝ)
    (x₀ : PiLp p (fun _ : Fin d ↦ ℝ)) {ε τ β : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ) (hβ : 0 ≤ β)
    {s : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (hs : IsOpen s) (hBs : Metric.closedBall x₀ ε ⊆ s)
    (hderiv : ∀ x ∈ s, HasFDerivAt μ (Optimization.piLpDotFunctional p (grad x)) x)
    (hcont : ContinuousOn grad s)
    (hlip : ∀ x ∈ Metric.closedBall x₀ ε, ∀ y ∈ Metric.closedBall x₀ ε,
      ‖WithLp.toLp q (grad x - grad y)‖ ≤ β * ‖x - y‖) :
    let Lc := localClarkeLipschitz μ (Metric.closedBall x₀ ε)
    let B := Metric.closedBall x₀ ε
    Lc = sSup {c : ℝ | ∃ x ∈ B, c = ‖WithLp.toLp q (grad x)‖} ∧
    1 ≤ affCoverNumber μ B (τ * ε * Lc) ∧
    (affCoverNumber μ B (τ * ε * Lc) : ℝ) ≤ (1 + √(2 * (β * ε / Lc) / τ)) ^ d ∧
    aTauStar μ B τ ε ≤ (d : ℝ) * Real.log (1 + √(2 * (β * ε / Lc) / τ)) := by
  let f' : PiLp p (fun _ : Fin d ↦ ℝ) → StrongDual ℝ (PiLp p (fun _ : Fin d ↦ ℝ)) :=
    fun x ↦ Optimization.piLpDotFunctional p (grad x)
  let L : (Fin d → ℝ) →ₗ[ℝ] StrongDual ℝ (PiLp p (fun _ : Fin d ↦ ℝ)) :=
    { toFun := Optimization.piLpDotFunctional p
      map_add' := fun a b ↦ by ext v; simp [add_dotProduct]
      map_smul' := fun c a ↦ by ext v; simp [smul_dotProduct] }
  have hf'_cont : ContinuousOn f' s := L.continuous_of_finiteDimensional.comp_continuousOn hcont
  have hlip' : ∀ x ∈ Metric.closedBall x₀ ε, ∀ y ∈ Metric.closedBall x₀ ε,
      ‖f' x - f' y‖ ≤ β * ‖x - y‖ := fun x hx y hy ↦ by
    simpa [f', Optimization.piLpDotFunctional_sub_eq,
      Optimization.norm_piLpDotFunctional_eq (p := p) (q := q)] using hlip x hx y hy
  have hfin : Module.finrank ℝ (PiLp p (fun _ : Fin d ↦ ℝ)) = d :=
    (WithLp.linearEquiv p ℝ (Fin d → ℝ)).finrank_eq.trans (Module.finrank_fin_fun ℝ)
  have hbd := smoothAffineCoverBound μ f' x₀ hε hτ hβ hs hBs hderiv hf'_cont hlip'
  rw [hfin] at hbd
  exact ⟨localClarkeLipschitz_piLp_eq_sSup_grad (q := q) μ grad _ s hs hBs hderiv hf'_cont,
    hbd.1, hbd.2.1, hbd.2.2⟩

/-! ### Non-Vacuity Joint Witness -/

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `μ x = ‖x‖^2` around
`x₀ = ![1, 0]` (`ε = 1/2`, `τ = 1/2`, `β = 2`, `Lc = 3`), simultaneously witnessing all
hypotheses of `smoothAffineCoverBound` together with positive and negative checks on `mHatMin`,
`ibpRelativeGap`, `unstableFraction`, `aTauEmpirical`, `effectiveGradDim`, and
`difficultyProfile`. -/
theorem difficultyProfile_joint_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let μ : E → ℝ := fun x ↦ ‖x‖ ^ 2
    let x₀ : E := WithLp.toLp 2 ![1, 0]
    let B : Set E := Metric.closedBall x₀ (1 / 2)
    let fPos : Fin 2 → Fin 2 → ℝ := fun _ k ↦ if k = (0 : Fin 2) then 2 else 0
    let prof := difficultyProfile fPos 0 {0} (Finset.singleton_nonempty 0) 0 1
      ({0, 1} : Finset (Fin 2)) (fun j ↦ reluSlopeOscillation (if j = 0 then -1 else 1) 2)
      (1 / 2) (fun (_ : Fin 2) ↦ ![1, 1]) 3 (1 / 2) (1 / 2)
    localClarkeLipschitz μ B = 3 ∧
    1 ≤ affCoverNumber μ B ((1 / 2) * (1 / 2) * 3) ∧
    aTauStar μ B (1 / 2) (1 / 2) ≤ 2 * Real.log (1 + √(4 / 3)) ∧
    0 < prof.1 ∧
    (mHatMin (fun (_ : Fin 2) k ↦ if k = (0 : Fin 2) then 0 else 1) 0 {0}
      (Finset.singleton_nonempty 0) < 0) ∧
    (0 < prof.2.1 ∧ ibpRelativeGap 1 2 1 < 0) ∧
    (0 < prof.2.2.1 ∧ prof.2.2.1 < 1) ∧
    0 ≤ prof.2.2.2.1 ∧
    (0 < prof.2.2.2.2 ∧ prof.2.2.2.2 ≤ 2) := by
  intro E μ x₀ B fPos prof
  let f' : E → StrongDual ℝ E := fun x ↦ (2 : ℝ) • innerSL ℝ x
  have hx₀_norm : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x₀, Fin.sum_univ_two]
  have hderiv : ∀ x ∈ (Set.univ : Set E), HasFDerivAt μ (f' x) x := fun x _ ↦ by
    have hcongr : (fun y : E ↦ ⟪y, y⟫) = μ := funext real_inner_self_eq_norm_sq
    rw [← hcongr]; refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
    ext v; simp [f', real_inner_comm]; ring
  have hcont : ContinuousOn f' Set.univ :=
    ((innerSL ℝ).continuous.const_smul (2 : ℝ)).continuousOn
  have hlip : ∀ x ∈ B, ∀ y ∈ B, ‖f' x - f' y‖ ≤ (2 : ℝ) * ‖x - y‖ := fun x _ y _ ↦ by
    have hsub : f' x - f' y = (2 : ℝ) • innerSL ℝ (x - y) := by ext v; simp [f']; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), innerSL_apply_norm]
  have hLc : localClarkeLipschitz μ B = 3 := by
    rw [localClarkeLipschitz_eq_sSup_fderiv μ f' B Set.univ isOpen_univ (Set.subset_univ _)
      hderiv hcont]
    have hnorm_f' : ∀ x : E, ‖f' x‖ = 2 * ‖x‖ := fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), innerSL_apply_norm]
    have hle3 : ∀ c ∈ {c : ℝ | ∃ x ∈ B, c = ‖f' x‖}, c ≤ 3 := by
      rintro c ⟨x, hx, rfl⟩; rw [hnorm_f']
      have hdist : ‖x - x₀‖ ≤ 1 / 2 := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hx
      have hxnorm : ‖x‖ ≤ 3 / 2 := by
        simpa [sub_add_cancel] using (norm_add_le (x - x₀) x₀).trans (by linarith)
      linarith
    have h3mem : (3 : ℝ) ∈ {c : ℝ | ∃ x ∈ B, c = ‖f' x‖} := ⟨(3 / 2 : ℝ) • x₀,
      by rw [Metric.mem_closedBall, dist_eq_norm, show (3 / 2 : ℝ) • x₀ - x₀ = (1 / 2 : ℝ) • x₀
        by module, norm_smul, Real.norm_of_nonneg (by norm_num), hx₀_norm, mul_one],
      by rw [hnorm_f', norm_smul, Real.norm_of_nonneg (by norm_num), hx₀_norm]; norm_num⟩
    exact le_antisymm (csSup_le ⟨3, h3mem⟩ hle3) (le_csSup ⟨3, hle3⟩ h3mem)
  have hbd := smoothAffineCoverBound μ f' x₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 2) isOpen_univ (Set.subset_univ _)
    hderiv hcont hlip
  dsimp only at hbd; rw [hLc, finrank_euclideanSpace_fin] at hbd
  rw [show 2 * (2 * (1 / 2 : ℝ) / 3) / (1 / 2) = 4 / 3 by norm_num] at hbd
  have hne0 : (Finset.univ.erase (0 : Fin 2)).Nonempty := ⟨1, by decide⟩
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hmHat : mHatMin fPos 0 {0} (Finset.singleton_nonempty 0) = 2 := by
    simp [fPos, mHatMin_def, margin_eq_inf' _ _ _ hne0, her0]
  refine ⟨hLc, hbd.1, hbd.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [prof, difficultyProfile_def, hmHat]
  · simp [mHatMin_def, margin_eq_inf' _ _ _ hne0, her0]
  · constructor
    · rw [show prof.2.1 = ibpRelativeGap 2 0 1 by simp [prof, difficultyProfile_def, hmHat],
        ibpRelativeGap_def]
      norm_num
    · rw [ibpRelativeGap_def]; norm_num
  · have hfilt : ({0, 1} : Finset (Fin 2)).filter
        (fun j ↦ (1 / 2 : ℝ) < reluSlopeOscillation (if j = 0 then -1 else 1) 2) = {0} := by
      ext j; fin_cases j <;> simp [reluSlopeOscillation_def] <;> norm_num
    rw [show prof.2.2.1 = unstableFraction ({0, 1} : Finset (Fin 2))
      (fun j ↦ reluSlopeOscillation (if j = 0 then -1 else 1) 2) (1 / 2) by
      simp [prof, difficultyProfile_def], unstableFraction_def, hfilt]
    norm_num
  · rw [show prof.2.2.2.1 = aTauEmpirical (fun (_ : Fin 2) ↦ ![1, 1]) 3 (1 / 2) {0} by
      simp [prof, difficultyProfile_def]]
    exact aTauEmpirical_nonneg _ 3 (1 / 2) (Finset.singleton_nonempty 0)
  · have hl1 : l1Norm (![(1 : ℝ), 1]) = 2 := by simp [l1Norm_def, Fin.sum_univ_two]; norm_num
    have hl2 : l2Norm (![(1 : ℝ), 1]) ^ 2 = 2 := by
      rw [l2Norm_eq_sqrt, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; norm_num
    rw [show prof.2.2.2.2 = effectiveGradDim (fun (_ : Fin 2) ↦ ![1, 1]) {0} (1 / 2) by
      simp [prof, difficultyProfile_def], effectiveGradDim_def]
    simp [hl1, hl2]; norm_num

end Papers.arxiv_2605_17153
