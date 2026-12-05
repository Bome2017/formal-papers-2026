module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Martin Kružík, Stephan Weis,
   "Extreme points and faces in the moment problem", arXiv:2606.21391 (v1),
   https://arxiv.org/abs/2606.21391v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Linarith

/-!
# Extended-Real Convexity, Generalized Convex Envelopes, and Matrix Minors

This module formalizes under standard Lean axioms the extended-real convex-analytic foundations and
the matrix-minor polyconvexity framework for generalized convex envelopes in moment problems:

1. **Extended-real convex functions (`IsExtendedConvex`)**: following Rockafellar, a function
   `h : E → EReal` on a real vector space `E` is convex when its finite-height epigraph
   `{p : E × ℝ | h p.1 ≤ (p.2 : EReal)}` is convex in `E × ℝ`. This formulation handles arbitrary
   functions into `[-∞, +∞]` without indeterminate `-∞ + +∞` conventions, coincides with the
   binary convex-combination inequality whenever `h` avoids `⊥`, agrees with `ConvexOn ℝ Set.univ`
   for real-valued functions, is closed under arbitrary pointwise suprema, satisfies Rockafellar's
   parametric infimum convexity theorem for fibers of convex sets in `E × ℝ`, and obeys the finite
   extended-real Jensen inequality.
2. **Generalized `p`-convexity and `p`-convex envelopes (`IsPConvex`, `pConvexEnvelope`)**: for an
   arbitrary feature map `p : X → Fin d → ℝ`, a map `f : X → EReal` is `p`-convex if `f = h ∘ p`
   for an extended-real convex function `h` avoiding `⊥`, and `pConvexEnvelope p f` is the pointwise
   supremum of all `p`-convex minorants of `f`. When `p = id` on `Fin d → ℝ`, `p`-convexity
   characterizes convex functions into `(-∞, +∞]`, and `pConvexEnvelope id f` is bounded above by
   the convex hull `convexHullFun f` with equality whenever `f` admits an `id`-convex lower bound.
   More generally, whenever a feature map `q` factors linearly through `p`, every `q`-convex
   function is `p`-convex and `pConvexEnvelope q f ≤ pConvexEnvelope p f`.
3. **Matrix minors and polyconvexity (`matrixMinors`, `IsPolyconvex`, `polyconvexEnvelope`)**: for
   `m × n` real matrices, `MinorIndex m n` indexes all nonempty equicardinal row/column submatrix
   pairs `(I, J)` with `|I| = |J| ≥ 1`, of exact Vandermonde cardinality
   `minorDim m n = (m + n).choose m - 1`. The map `matrixMinors` evaluates all subdeterminants,
   contains every matrix entry (`r = 1`) and the top determinant (`r = n` when `m = n ≥ 1`), is
   continuous and Borel measurable, satisfies `Cf ≤ Pf` relative to the entrywise linear coordinate
   chart `matrixEntryLinearEquiv`, and strictly separates polyconvexity from ordinary convexity on
   `2 × 2` determinants.

## Main declarations

* `Papers.arxiv_2606_21391.IsExtendedConvex`: epigraphical convexity for `h : E → EReal`, with
  `isExtendedConvex_iff_convex_comb_of_ne_bot`, `isExtendedConvex_coe_iff_convexOn`,
  `isExtendedConvex_const`, `isExtendedConvex_sSup`, `isExtendedConvex_sInf_fiber`, and
  `IsExtendedConvex.map_sum_le`.
* `Papers.arxiv_2606_21391.IsPConvex`, `Papers.arxiv_2606_21391.pConvexEnvelope`,
  `Papers.arxiv_2606_21391.convexHullFun`: `p`-convex functions, `p`-convex envelopes, convex
  hulls of extended-real functions, `isPConvex_id_iff`, `pConvexEnvelope_id_le_convexHullFun`,
  `pConvexEnvelope_id_eq_convexHullFun_of_bddBelow`, and
  `pConvexEnvelope_id_le_pConvexEnvelope_linear`.
* `Papers.arxiv_2606_21391.minorDim`, `Papers.arxiv_2606_21391.MinorIndex`,
  `Papers.arxiv_2606_21391.card_minorIndex`, `Papers.arxiv_2606_21391.minorAt`,
  `Papers.arxiv_2606_21391.matrixMinors`: the genuine `m × n` matrix minors map into
  `Fin (minorDim m n) → ℝ`, with `exists_coord_matrixMinors_eq_entry`,
  `exists_coord_matrixMinors_eq_det`, `continuous_matrixMinors`, and `measurable_matrixMinors`.
* `Papers.arxiv_2606_21391.IsPolyconvex`, `Papers.arxiv_2606_21391.polyconvexEnvelope`:
  Ball's polyconvexity and Dacorogna's polyconvex envelope, the envelope comparison
  `pConvexEnvelope_matrixEntryLinearEquiv_le_polyconvexEnvelope`, and the `2 × 2` determinant
  separation (`isPolyconvex_det_fin_two`, `polyconvexEnvelope_det_fin_two`,
  `not_isExtendedConvex_det_fin_two`, `pConvexEnvelope_matrixEntryLinearEquiv_det_fin_two`).

## Source correspondence

Read against `\label{sec:Dacorogna-MP}` (lines 1498–1538, 1568–1590, 1592–1609, 1620–1636) of
`2026-06-19T15-Extreme-points-and-faces-in-the-moment-problem.tex`:
* Unnumbered definition of `p`-convexity and `env_p f` (lines 1498–1514): `IsPConvex`,
  `pConvexEnvelope`, `pConvexEnvelope_le`, `le_pConvexEnvelope_of_isPConvex`,
  `pConvexEnvelope_eq_self_of_isPConvex`, `pConvexEnvelope_mono`.
* `\label{exa:polyconvexity}` (lines 1516–1538): `minorDim`, `MinorIndex`, `card_minorIndex`,
  `minorAt`, `minorIndexEquivFin`, `matrixMinors`, `IsPolyconvex`, `polyconvexEnvelope`.
* Convexity and Jensen steps in `\label{pro:Dacorogna}` (lines 1553–1590): `IsExtendedConvex`,
  `isExtendedConvex_sInf_fiber`, `IsExtendedConvex.map_sum_le`.
* `\label{exa:convex-env}` (lines 1592–1609): `isPConvex_id_iff`, `convexHullFun`,
  `isExtendedConvex_convexHullFun`, `pConvexEnvelope_id_le_convexHullFun`,
  `pConvexEnvelope_id_eq_convexHullFun_of_bddBelow`.
* Envelope comparison `Cf ≤ Pf` in `\label{exa:polyconvex-envelope}` (lines 1633–1635):
  `pConvexEnvelope_id_le_pConvexEnvelope_linear`, `matrixEntryLinearEquiv`,
  `pConvexEnvelope_matrixEntryLinearEquiv_le_polyconvexEnvelope`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_21391

/-! ### 1. Extended-real convex functions and finite Jensen inequality -/

/-- An extended-real-valued function `h : E → EReal` on a real vector space `E` is convex in the
sense of Rockafellar when its finite-height epigraph `{p : E × ℝ | h p.1 ≤ (p.2 : EReal)}` is a
convex subset of `E × ℝ`. -/
def IsExtendedConvex {E : Type*} [AddCommGroup E] [Module ℝ E] (h : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `IsExtendedConvex`. -/
theorem isExtendedConvex_def {E : Type*} [AddCommGroup E] [Module ℝ E] (h : E → EReal) :
    IsExtendedConvex h = Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
  rfl

/-- Epigraphical characterization of `IsExtendedConvex`. -/
@[simp, grind =]
theorem isExtendedConvex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {h : E → EReal} :
    IsExtendedConvex h ↔ Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
  rfl

/-- Multiplication on the left by a nonnegative real scalar is monotone on `EReal`. -/
private theorem ereal_coe_mul_mono {a : ℝ} (ha : 0 ≤ a) {u v : EReal} (huv : u ≤ v) :
    (a : EReal) * u ≤ (a : EReal) * v := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · cases u <;> cases v
    · exact le_rfl
    · simp [EReal.coe_mul_bot_of_pos ha_pos]
    · simp [EReal.coe_mul_bot_of_pos ha_pos]
    · exact absurd huv (by simp)
    · simp only [← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp huv) ha
    · simp [EReal.coe_mul_top_of_pos ha_pos]
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
    · exact le_rfl

/-- A nonnegative real scalar times an extended real avoiding `⊥` still avoids `⊥`. -/
private theorem ereal_coe_mul_ne_bot {a : ℝ} (ha : 0 ≤ a) {u : EReal} (hu : u ≠ ⊥) :
    (a : EReal) * u ≠ ⊥ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · cases u with
    | bot => exact absurd rfl hu
    | coe r =>
      rw [← EReal.coe_mul]
      exact EReal.coe_ne_bot _
    | top =>
      rw [EReal.coe_mul_top_of_pos ha_pos]
      exact top_ne_bot

/-- When `h : E → EReal` never takes the value `⊥` (`-∞`), epigraphical convexity is equivalent to
the standard binary convex-combination inequality on `EReal`. -/
theorem isExtendedConvex_iff_convex_comb_of_ne_bot {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → EReal} (hne : ∀ x : E, h x ≠ ⊥) :
    IsExtendedConvex h ↔ ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      h (a • x + b • y) ≤ (a : EReal) * h x + (b : EReal) * h y := by
  constructor
  · intro hc x y a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    · rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp
      · by_cases hx : h x = ⊤
        · rw [hx, EReal.coe_mul_top_of_pos ha_pos,
            EReal.top_add_of_ne_bot (ereal_coe_mul_ne_bot hb (hne y))]
          exact le_top
        · by_cases hy : h y = ⊤
          · rw [hy, EReal.coe_mul_top_of_pos hb_pos,
              EReal.add_top_of_ne_bot (ereal_coe_mul_ne_bot ha (hne x))]
            exact le_top
          · lift h x to ℝ using ⟨hx, hne x⟩ with rx hrx
            lift h y to ℝ using ⟨hy, hne y⟩ with ry hry
            have hmem := hc (x := (x, rx)) (y := (y, ry))
              (by simp [← hrx]) (by simp [← hry]) ha hb hab
            simpa only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Set.mem_ofPred_eq,
              EReal.coe_add, EReal.coe_mul] using hmem
  · intro hcomb p₁ hp₁ p₂ hp₂ a b ha hb hab
    change h (a • p₁.1 + b • p₂.1) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
    calc
      h (a • p₁.1 + b • p₂.1) ≤ (a : EReal) * h p₁.1 + (b : EReal) * h p₂.1 :=
        hcomb p₁.1 p₂.1 a b ha hb hab
      _ ≤ (a : EReal) * (p₁.2 : EReal) + (b : EReal) * (p₂.2 : EReal) :=
        add_le_add (ereal_coe_mul_mono ha hp₁) (ereal_coe_mul_mono hb hp₂)
      _ = ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) := by
        simp [EReal.coe_add, EReal.coe_mul]

/-- For a real-valued function `g : E → ℝ`, extended-real convexity of `x ↦ (g x : EReal)` is
equivalent to `ConvexOn ℝ Set.univ g`. -/
theorem isExtendedConvex_coe_iff_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → ℝ) :
    IsExtendedConvex (fun x ↦ (g x : EReal)) ↔ ConvexOn ℝ Set.univ g := by
  rw [isExtendedConvex_iff_convex_comb_of_ne_bot (fun x ↦ EReal.coe_ne_bot (g x))]
  constructor
  · intro hg
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := hg x y a b ha hb hab
    rwa [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  · intro hg x y a b ha hb hab
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hg.2 trivial trivial ha hb hab

/-- Every constant extended-real function (including identically `⊥` or `⊤`) is extended-real
convex. -/
theorem isExtendedConvex_const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : EReal) :
    IsExtendedConvex (fun _ : E ↦ c) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change c ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rcases le_total p₁.2 p₂.2 with hle | hle
  · refine le_trans hp₁ (EReal.coe_le_coe_iff.mpr ?_)
    calc
      p₁.2 = (a + b) * p₁.2 := by rw [hab, one_mul]
      _ = a * p₁.2 + b * p₁.2 := add_mul a b p₁.2
      _ ≤ a * p₁.2 + b * p₂.2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hb)
  · refine le_trans hp₂ (EReal.coe_le_coe_iff.mpr ?_)
    calc
      p₂.2 = (a + b) * p₂.2 := by rw [hab, one_mul]
      _ = a * p₂.2 + b * p₂.2 := add_mul a b p₂.2
      _ ≤ a * p₁.2 + b * p₂.2 := add_le_add (mul_le_mul_of_nonneg_left hle ha) le_rfl

/-- Precomposing an extended-real convex function with a real linear map preserves extended-real
convexity. -/
theorem IsExtendedConvex.comp_linearMap {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {h : E₂ → EReal} (hh : IsExtendedConvex h) (L : E₁ →ₗ[ℝ] E₂) :
    IsExtendedConvex (h ∘ L) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change h (L (a • p₁.1 + b • p₂.1)) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [map_add, map_smul, map_smul]
  exact hh (x := (L p₁.1, p₁.2)) hp₁ (y := (L p₂.1, p₂.2)) hp₂ ha hb hab

/-- Pointwise `sSup` of any set of extended-real convex functions is extended-real convex, since
the epigraph of the supremum is the intersection of the constituent epigraphs. -/
theorem isExtendedConvex_sSup {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Set (E → EReal)} (hF : ∀ h ∈ F, IsExtendedConvex h) :
    IsExtendedConvex (sSup F) := by
  have heq : {p : E × ℝ | sSup F p.1 ≤ (p.2 : EReal)} =
      ⋂ h ∈ F, {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
    ext p
    simp [sSup_apply]
  rw [isExtendedConvex_def, heq]
  exact convex_iInter fun h ↦ convex_iInter fun hh ↦ hF h hh

/-- Pointwise indexed supremum of extended-real convex functions is extended-real convex. -/
theorem isExtendedConvex_iSup {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Sort*} {f : ι → E → EReal} (hf : ∀ i, IsExtendedConvex (f i)) :
    IsExtendedConvex (⨆ i, f i) := by
  refine isExtendedConvex_sSup ?_
  rintro _ ⟨i, rfl⟩
  exact hf i

/-- Pointwise binary maximum of extended-real convex functions is extended-real convex. -/
theorem IsExtendedConvex.sup {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h₁ h₂ : E → EReal} (hh₁ : IsExtendedConvex h₁) (hh₂ : IsExtendedConvex h₂) :
    IsExtendedConvex (h₁ ⊔ h₂) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hp₁' : max (h₁ p₁.1) (h₂ p₁.1) ≤ (p₁.2 : EReal) := hp₁
  have hp₂' : max (h₁ p₂.1) (h₂ p₂.1) ≤ (p₂.2 : EReal) := hp₂
  change max (h₁ _) (h₂ _) ≤ _
  exact max_le (hh₁ (le_of_max_le_left hp₁') (le_of_max_le_left hp₂') ha hb hab)
    (hh₂ (le_of_max_le_right hp₁') (le_of_max_le_right hp₂') ha hb hab)

/-- Rockafellar's parametric infimum convexity theorem: if `S ⊆ E × ℝ` is convex, then the
fiberwise infimum functional `q ↦ sInf ((fun c : ℝ ↦ (c : EReal)) '' {c : ℝ | (q, c) ∈ S})` is
extended-real convex on `E`. -/
theorem isExtendedConvex_sInf_fiber {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set (E × ℝ)} (hS : Convex ℝ S) :
    IsExtendedConvex (fun q ↦ sInf ((fun c : ℝ ↦ (c : EReal)) '' {c : ℝ | (q, c) ∈ S})) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change sInf ((fun c : ℝ ↦ (c : EReal)) '' {c : ℝ | (a • p₁.1 + b • p₂.1, c) ∈ S}) ≤
    ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hp₂
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hp₁
    · refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
      have hz' : a * p₁.2 + b * p₂.2 < z := EReal.coe_lt_coe_iff.mp hz
      let ε : ℝ := z - (a * p₁.2 + b * p₂.2)
      have hε : 0 < ε := sub_pos.mpr hz'
      have hlt₁ : sInf ((fun c : ℝ ↦ (c : EReal)) '' {c : ℝ | (p₁.1, c) ∈ S}) <
          ((p₁.2 + ε : ℝ) : EReal) :=
        lt_of_le_of_lt hp₁ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right p₁.2 hε))
      have hlt₂ : sInf ((fun c : ℝ ↦ (c : EReal)) '' {c : ℝ | (p₂.1, c) ∈ S}) <
          ((p₂.2 + ε : ℝ) : EReal) :=
        lt_of_le_of_lt hp₂ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right p₂.2 hε))
      obtain ⟨_, ⟨c₁, hc₁S, rfl⟩, hc₁lt⟩ := sInf_lt_iff.mp hlt₁
      obtain ⟨_, ⟨c₂, hc₂S, rfl⟩, hc₂lt⟩ := sInf_lt_iff.mp hlt₂
      have hc₁ : c₁ < p₁.2 + ε := EReal.coe_lt_coe_iff.mp hc₁lt
      have hc₂ : c₂ < p₂.2 + ε := EReal.coe_lt_coe_iff.mp hc₂lt
      have hcombS : (a • p₁.1 + b • p₂.1, a * c₁ + b * c₂) ∈ S := by
        simpa [Prod.smul_mk, Prod.mk_add_mk] using hS hc₁S hc₂S ha hb hab
      refine le_trans (sInf_le ⟨a * c₁ + b * c₂, hcombS, rfl⟩) (EReal.coe_le_coe_iff.mpr ?_)
      have hsum : a * (p₁.2 + ε) + b * (p₂.2 + ε) = z := by
        calc
          a * (p₁.2 + ε) + b * (p₂.2 + ε) = a * p₁.2 + b * p₂.2 + (a + b) * ε := by ring
          _ = a * p₁.2 + b * p₂.2 + ε := by rw [hab, one_mul]
          _ = z := add_sub_cancel (a * p₁.2 + b * p₂.2) z
      nlinarith

/-- Existential set-builder form of `isExtendedConvex_sInf_fiber`. -/
theorem isExtendedConvex_sInf_setOf {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set (E × ℝ)} (hS : Convex ℝ S) :
    IsExtendedConvex (fun q ↦ sInf {v : EReal | ∃ c : ℝ, (q, c) ∈ S ∧ v = (c : EReal)}) := by
  have heq : (fun q ↦ sInf {v : EReal | ∃ c : ℝ, (q, c) ∈ S ∧ v = (c : EReal)}) =
      fun q ↦ sInf ((fun c : ℝ ↦ (c : EReal)) '' {c : ℝ | (q, c) ∈ S}) := by
    ext q
    congr 1
    ext v
    simp [eq_comm]
  rw [heq]
  exact isExtendedConvex_sInf_fiber hS

/-- Normalized finite convex-combination inequality on `EReal` for positive total weight. -/
private theorem IsExtendedConvex.map_centerMass_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → EReal} (hh : IsExtendedConvex h) (hne : ∀ x : E, h x ≠ ⊥)
    {ι : Type*} (s : Finset ι) (y : ι → E) {w : ι → ℝ}
    (hw₀ : ∀ j ∈ s, 0 ≤ w j) (hw_pos : 0 < ∑ j ∈ s, w j) :
    h ((∑ j ∈ s, w j)⁻¹ • ∑ j ∈ s, w j • y j) ≤
      (((∑ j ∈ s, w j)⁻¹ : ℝ) : EReal) * ∑ j ∈ s, (w j : EReal) * h (y j) := by
  classical
  have hcomb := (isExtendedConvex_iff_convex_comb_of_ne_bot hne).mp hh
  induction s using Finset.induction_on with
  | empty => simp at hw_pos
  | insert i t hi ih =>
    rw [Finset.sum_insert hi] at hw_pos ⊢
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hwi : 0 ≤ w i := hw₀ i (Finset.mem_insert_self i t)
    have ht₀ : ∀ j ∈ t, 0 ≤ w j := fun j hj ↦ hw₀ j (Finset.mem_insert_of_mem hj)
    have hS_nonneg : 0 ≤ ∑ j ∈ t, w j := Finset.sum_nonneg ht₀
    rcases hS_nonneg.eq_or_lt with hS_zero | hS_pos
    · have ht_eq : ∀ j ∈ t, w j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg ht₀).mp hS_zero.symm
      have hwi_pos : 0 < w i := by linarith
      have hsum_y : ∑ j ∈ t, w j • y j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [ht_eq j hj]
      have hsum_h : ∑ j ∈ t, (w j : EReal) * h (y j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [ht_eq j hj]
      rw [← hS_zero, add_zero, hsum_y, add_zero, hsum_h, add_zero,
        inv_smul_smul₀ hwi_pos.ne', ← mul_assoc, ← EReal.coe_mul,
        inv_mul_cancel₀ hwi_pos.ne', EReal.coe_one, one_mul]
    · let W : ℝ := w i + ∑ j ∈ t, w j
      let S : ℝ := ∑ j ∈ t, w j
      have hW_pos : 0 < W := hw_pos
      have ha : 0 ≤ W⁻¹ * w i := mul_nonneg (inv_nonneg.mpr hW_pos.le) hwi
      have hb : 0 ≤ W⁻¹ * S := mul_nonneg (inv_nonneg.mpr hW_pos.le) hS_pos.le
      have hab : W⁻¹ * w i + W⁻¹ * S = 1 := by
        rw [← mul_add, inv_mul_cancel₀ hW_pos.ne']
      have hvec : W⁻¹ • (w i • y i + ∑ j ∈ t, w j • y j) =
          (W⁻¹ * w i) • y i + (W⁻¹ * S) • (S⁻¹ • ∑ j ∈ t, w j • y j) := by
        rw [smul_add, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
      change h (W⁻¹ • (w i • y i + ∑ j ∈ t, w j • y j)) ≤
        ((W⁻¹ : ℝ) : EReal) * ((w i : EReal) * h (y i) + ∑ j ∈ t, (w j : EReal) * h (y j))
      rw [hvec]
      calc
        h ((W⁻¹ * w i) • y i + (W⁻¹ * S) • (S⁻¹ • ∑ j ∈ t, w j • y j))
          ≤ ((W⁻¹ * w i : ℝ) : EReal) * h (y i) +
              ((W⁻¹ * S : ℝ) : EReal) * h (S⁻¹ • ∑ j ∈ t, w j • y j) :=
          hcomb _ _ _ _ ha hb hab
        _ ≤ ((W⁻¹ * w i : ℝ) : EReal) * h (y i) +
              ((W⁻¹ * S : ℝ) : EReal) *
                (((S⁻¹ : ℝ) : EReal) * ∑ j ∈ t, (w j : EReal) * h (y j)) :=
          add_le_add le_rfl (ereal_coe_mul_mono hb (ih ht₀ hS_pos))
        _ = ((W⁻¹ : ℝ) : EReal) * ((w i : EReal) * h (y i)) +
              ((W⁻¹ : ℝ) : EReal) * ∑ j ∈ t, (w j : EReal) * h (y j) := by
          rw [EReal.coe_mul W⁻¹ (w i), mul_assoc, ← mul_assoc ((W⁻¹ * S : ℝ) : EReal),
            ← EReal.coe_mul (W⁻¹ * S) S⁻¹, mul_assoc W⁻¹ S S⁻¹,
            mul_inv_cancel₀ hS_pos.ne', mul_one]
        _ = ((W⁻¹ : ℝ) : EReal) *
              ((w i : EReal) * h (y i) + ∑ j ∈ t, (w j : EReal) * h (y j)) := by
          rw [← EReal.left_distrib_of_nonneg_of_ne_top
            (EReal.coe_nonneg.mpr (inv_nonneg.mpr hW_pos.le)) (EReal.coe_ne_top W⁻¹)]

/-- Finite extended-real Jensen's inequality over a `Finset`: for an extended-real convex function
`h : E → EReal` avoiding `⊥` and nonnegative weights summing to `1` on `s`,
`h (∑ j ∈ s, w j • y j) ≤ ∑ j ∈ s, (w j : EReal) * h (y j)`. -/
theorem IsExtendedConvex.map_finset_sum_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → EReal} (hh : IsExtendedConvex h) (hne : ∀ x : E, h x ≠ ⊥)
    {ι : Type*} (s : Finset ι) (y : ι → E) {w : ι → ℝ}
    (hw₀ : ∀ j ∈ s, 0 ≤ w j) (hw₁ : ∑ j ∈ s, w j = 1) :
    h (∑ j ∈ s, w j • y j) ≤ ∑ j ∈ s, (w j : EReal) * h (y j) := by
  have h := hh.map_centerMass_le hne s y hw₀ (hw₁.symm ▸ zero_lt_one)
  simpa [hw₁] using h

/-- Finite extended-real Jensen's inequality over a finite index type (in particular `Fin k`):
if `IsExtendedConvex h`, `∀ x, h x ≠ ⊥`, `∀ j, 0 ≤ w j`, and `∑ j, w j = 1`, then
`h (∑ j, w j • y j) ≤ ∑ j, (w j : EReal) * h (y j)`. -/
theorem IsExtendedConvex.map_sum_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → EReal} (hh : IsExtendedConvex h) (hne : ∀ x : E, h x ≠ ⊥)
    {ι : Type*} [Fintype ι] (y : ι → E) {w : ι → ℝ}
    (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1) :
    h (∑ j, w j • y j) ≤ ∑ j, (w j : EReal) * h (y j) :=
  hh.map_finset_sum_le hne Finset.univ y (fun j _ ↦ hw₀ j) hw₁

/-! ### 2. Generalized `p`-convexity, `p`-convex envelopes, and convex hulls -/

/-- For an arbitrary map `p : X → Fin d → ℝ`, a function `f : X → EReal` is `p`-convex if
`f = h ∘ p` for some extended-real convex function `h : (Fin d → ℝ) → EReal` avoiding `⊥`. -/
def IsPConvex {X : Type*} {d : ℕ} (p : X → Fin d → ℝ) (f : X → EReal) : Prop :=
  ∃ h : (Fin d → ℝ) → EReal, (∀ y, h y ≠ ⊥) ∧ IsExtendedConvex h ∧ f = h ∘ p

/-- Definitional unfolding of `IsPConvex`. -/
theorem isPConvex_def {X : Type*} {d : ℕ} (p : X → Fin d → ℝ) (f : X → EReal) :
    IsPConvex p f =
      (∃ h : (Fin d → ℝ) → EReal, (∀ y, h y ≠ ⊥) ∧ IsExtendedConvex h ∧ f = h ∘ p) := by
  rfl

/-- Logical characterization of `IsPConvex`. -/
@[simp, grind =]
theorem isPConvex_iff {X : Type*} {d : ℕ} {p : X → Fin d → ℝ} {f : X → EReal} :
    IsPConvex p f ↔
      ∃ h : (Fin d → ℝ) → EReal, (∀ y, h y ≠ ⊥) ∧ IsExtendedConvex h ∧ f = h ∘ p := by
  rfl

/-- Every `p`-convex function takes values strictly above `⊥` (`-∞`). -/
theorem IsPConvex.ne_bot {X : Type*} {d : ℕ} {p : X → Fin d → ℝ} {f : X → EReal}
    (hf : IsPConvex p f) (x : X) : f x ≠ ⊥ := by
  rcases hf with ⟨h, hne, -, rfl⟩
  exact hne (p x)

/-- Every constant function with value `c ≠ ⊥` is `p`-convex for any feature map `p`. -/
theorem isPConvex_const {X : Type*} {d : ℕ} (p : X → Fin d → ℝ) {c : EReal} (hc : c ≠ ⊥) :
    IsPConvex p (fun _ ↦ c) :=
  ⟨fun _ ↦ c, fun _ ↦ hc, isExtendedConvex_const c, rfl⟩

/-- The `p`-convex envelope `env_p f` of `f : X → EReal`, defined pointwise as the supremum of all
`p`-convex functions minorizing `f`. -/
noncomputable def pConvexEnvelope {X : Type*} {d : ℕ}
    (p : X → Fin d → ℝ) (f : X → EReal) (x : X) : EReal :=
  sSup {v : EReal | ∃ g : X → EReal, g ≤ f ∧ IsPConvex p g ∧ v = g x}

/-- Definitional unfolding of `pConvexEnvelope`. -/
theorem pConvexEnvelope_def {X : Type*} {d : ℕ}
    (p : X → Fin d → ℝ) (f : X → EReal) (x : X) :
    pConvexEnvelope p f x =
      sSup {v : EReal | ∃ g : X → EReal, g ≤ f ∧ IsPConvex p g ∧ v = g x} := by
  rfl

/-- The `p`-convex envelope of `f` is a pointwise lower bound for `f`. -/
theorem pConvexEnvelope_le {X : Type*} {d : ℕ} (p : X → Fin d → ℝ) (f : X → EReal) :
    pConvexEnvelope p f ≤ f := by
  intro x
  refine sSup_le ?_
  rintro _ ⟨g, hgf, -, rfl⟩
  exact hgf x

/-- Every `p`-convex minorant `g ≤ f` is bounded above by `pConvexEnvelope p f`. -/
theorem le_pConvexEnvelope_of_isPConvex {X : Type*} {d : ℕ} {p : X → Fin d → ℝ}
    {f g : X → EReal} (hg : IsPConvex p g) (hgf : g ≤ f) :
    g ≤ pConvexEnvelope p f :=
  fun _ ↦ le_sSup ⟨g, hgf, hg, rfl⟩

/-- A `p`-convex function coincides with its own `p`-convex envelope. -/
theorem pConvexEnvelope_eq_self_of_isPConvex {X : Type*} {d : ℕ} {p : X → Fin d → ℝ}
    {f : X → EReal} (hf : IsPConvex p f) :
    pConvexEnvelope p f = f :=
  le_antisymm (pConvexEnvelope_le p f) (le_pConvexEnvelope_of_isPConvex hf le_rfl)

/-- The `p`-convex envelope operator is monotone with respect to pointwise order. -/
theorem pConvexEnvelope_mono {X : Type*} {d : ℕ} (p : X → Fin d → ℝ)
    {f₁ f₂ : X → EReal} (hf : f₁ ≤ f₂) :
    pConvexEnvelope p f₁ ≤ pConvexEnvelope p f₂ :=
  fun _ ↦ sSup_le_sSup fun _ ⟨g, hgf₁, hg, hv⟩ ↦ ⟨g, hgf₁.trans hf, hg, hv⟩

/-- When `p = id` on `Fin d → ℝ`, `p`-convexity is equivalent to extended-real convexity without
`⊥` values. -/
theorem isPConvex_id_iff {d : ℕ} {f : (Fin d → ℝ) → EReal} :
    IsPConvex id f ↔ (∀ x, f x ≠ ⊥) ∧ IsExtendedConvex f := by
  constructor
  · rintro ⟨h, hne, hc, rfl⟩
    exact ⟨hne, hc⟩
  · rintro ⟨hne, hc⟩
    exact ⟨f, hne, hc, rfl⟩

/-- The convex hull `conv f` of an extended-real function `f : E → EReal`, defined pointwise as the
greatest extended-real convex function minorizing `f`. -/
noncomputable def convexHullFun {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (x : E) : EReal :=
  sSup {v : EReal | ∃ h : E → EReal, h ≤ f ∧ IsExtendedConvex h ∧ v = h x}

/-- Definitional unfolding of `convexHullFun`. -/
theorem convexHullFun_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (x : E) :
    convexHullFun f x =
      sSup {v : EReal | ∃ h : E → EReal, h ≤ f ∧ IsExtendedConvex h ∧ v = h x} := by
  rfl

/-- The convex hull `convexHullFun f` minorizes `f`. -/
theorem convexHullFun_le {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → EReal) :
    convexHullFun f ≤ f := by
  intro x
  refine sSup_le ?_
  rintro _ ⟨h, hhf, -, rfl⟩
  exact hhf x

/-- Every extended-real convex minorant `h ≤ f` lies below `convexHullFun f`. -/
theorem le_convexHullFun_of_isExtendedConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f h : E → EReal} (hh : IsExtendedConvex h) (hhf : h ≤ f) :
    h ≤ convexHullFun f :=
  fun _ ↦ le_sSup ⟨h, hhf, hh, rfl⟩

/-- The convex hull `convexHullFun f` is itself an extended-real convex function. -/
theorem isExtendedConvex_convexHullFun {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) :
    IsExtendedConvex (convexHullFun f) := by
  let S : Set (E → EReal) := {h : E → EReal | h ≤ f ∧ IsExtendedConvex h}
  have heq : convexHullFun f = sSup S := by
    refine le_antisymm ?_ (sSup_le fun h hh ↦ le_convexHullFun_of_isExtendedConvex hh.2 hh.1)
    intro x
    refine sSup_le ?_
    rintro _ ⟨h, hle, hc, rfl⟩
    exact le_sSup (s := S) ⟨hle, hc⟩ x
  rw [heq]
  exact isExtendedConvex_sSup fun _ hh ↦ hh.2

/-- On `Fin d → ℝ`, the `id`-convex envelope `Cf = pConvexEnvelope id f` is bounded above by the
convex hull `conv f = convexHullFun f`. -/
theorem pConvexEnvelope_id_le_convexHullFun {d : ℕ} (f : (Fin d → ℝ) → EReal) :
    pConvexEnvelope id f ≤ convexHullFun f :=
  fun _ ↦ sSup_le_sSup fun _ ⟨g, hgf, hg, hv⟩ ↦ ⟨g, hgf, (isPConvex_id_iff.mp hg).2, hv⟩

/-- If `f : (Fin d → ℝ) → EReal` is bounded below by an extended-real convex function avoiding `⊥`,
then its `id`-convex envelope coincides with its convex hull:
`pConvexEnvelope id f = convexHullFun f`. -/
theorem pConvexEnvelope_id_eq_convexHullFun_of_bddBelow {d : ℕ} {f : (Fin d → ℝ) → EReal}
    (hbdd : ∃ h₀ : (Fin d → ℝ) → EReal, (∀ x, h₀ x ≠ ⊥) ∧ IsExtendedConvex h₀ ∧ h₀ ≤ f) :
    pConvexEnvelope id f = convexHullFun f := by
  rcases hbdd with ⟨h₀, hh₀_ne, hh₀_conv, hh₀_le⟩
  refine le_antisymm (pConvexEnvelope_id_le_convexHullFun f) fun x ↦ ?_
  refine sSup_le ?_
  rintro _ ⟨h, hhf, hh_conv, rfl⟩
  have hsup_conv : IsExtendedConvex (h ⊔ h₀) := hh_conv.sup hh₀_conv
  have hsup_ne : ∀ y, (h ⊔ h₀) y ≠ ⊥ :=
    fun y ↦ ne_bot_of_le_ne_bot (hh₀_ne y) (le_max_right (h y) (h₀ y))
  have hsup_p : IsPConvex id (h ⊔ h₀) := isPConvex_id_iff.mpr ⟨hsup_ne, hsup_conv⟩
  have hsup_le : h ⊔ h₀ ≤ f := sup_le hhf hh₀_le
  exact le_trans (le_max_left (h x) (h₀ x)) (le_pConvexEnvelope_of_isPConvex hsup_p hsup_le x)

/-- If a feature map `q : X → Fin d₁ → ℝ` factors through `p : X → Fin d₂ → ℝ` via a real linear
map `L`, then every `q`-convex function on `X` is `p`-convex. -/
theorem IsPConvex.of_linear_comp {X : Type*} {d₁ d₂ : ℕ}
    {q : X → Fin d₁ → ℝ} {p : X → Fin d₂ → ℝ}
    (L : (Fin d₂ → ℝ) →ₗ[ℝ] (Fin d₁ → ℝ)) (hLp : L ∘ p = q)
    {g : X → EReal} (hg : IsPConvex q g) :
    IsPConvex p g := by
  rcases hg with ⟨h, hne, hc, rfl⟩
  exact ⟨h ∘ L, fun y ↦ hne (L y), hc.comp_linearMap L, by rw [Function.comp_assoc, hLp]⟩

/-- Linear factoring between feature maps induces the corresponding inequality between generalized
convex envelopes. -/
theorem pConvexEnvelope_le_of_linear_comp {X : Type*} {d₁ d₂ : ℕ}
    {q : X → Fin d₁ → ℝ} {p : X → Fin d₂ → ℝ}
    (L : (Fin d₂ → ℝ) →ₗ[ℝ] (Fin d₁ → ℝ)) (hLp : L ∘ p = q)
    (f : X → EReal) :
    pConvexEnvelope q f ≤ pConvexEnvelope p f :=
  fun _ ↦ sSup_le_sSup fun _ ⟨g, hgf, hg, hv⟩ ↦ ⟨g, hgf, hg.of_linear_comp L hLp, hv⟩

/-- When the identity on `Fin d₁ → ℝ` is a linear image of `p : (Fin d₁ → ℝ) → Fin d₂ → ℝ`, the
classical convex envelope `pConvexEnvelope id f` is bounded above by `pConvexEnvelope p f`. -/
theorem pConvexEnvelope_id_le_pConvexEnvelope_linear {d₁ d₂ : ℕ}
    {p : (Fin d₁ → ℝ) → Fin d₂ → ℝ}
    (L : (Fin d₂ → ℝ) →ₗ[ℝ] (Fin d₁ → ℝ)) (hLp : L ∘ p = id)
    (f : (Fin d₁ → ℝ) → EReal) :
    pConvexEnvelope id f ≤ pConvexEnvelope p f :=
  pConvexEnvelope_le_of_linear_comp L hLp f

/-! ### 3. Matrix minors map and polyconvexity -/

/-- Ambient dimension `binom(m + n, m) - 1` of the vector of all nontrivial minors of an `m × n`
matrix. -/
abbrev minorDim (m n : ℕ) : ℕ :=
  Nat.choose (m + n) m - 1

/-- Index type of all nonempty equicardinal row/column submatrix pairs `(I, J)` of an `m × n`
matrix (`|I| = |J| ≥ 1`). -/
@[expose]
def MinorIndex (m n : ℕ) : Type :=
  {IJ : Finset (Fin m) × Finset (Fin n) // IJ.1.card = IJ.2.card ∧ 1 ≤ IJ.1.card}

instance instDecidableEqMinorIndex (m n : ℕ) : DecidableEq (MinorIndex m n) :=
  inferInstanceAs
    (DecidableEq {IJ : Finset (Fin m) × Finset (Fin n) // IJ.1.card = IJ.2.card ∧ 1 ≤ IJ.1.card})

instance instFintypeMinorIndex (m n : ℕ) : Fintype (MinorIndex m n) :=
  inferInstanceAs
    (Fintype {IJ : Finset (Fin m) × Finset (Fin n) // IJ.1.card = IJ.2.card ∧ 1 ≤ IJ.1.card})

/-- Explicit Vandermonde bijection between nonempty equicardinal index pairs `(I, J)` and
`n`-element subsets of `Fin m ⊕ Fin n` distinct from `Finset.univ.map Function.Embedding.inr`,
sending `(I, J)` to `I.map inl ∪ (Finset.univ \ J).map inr`. -/
def minorIndexVandermondeEquiv (m n : ℕ) :
    MinorIndex m n ≃
      {S : Finset (Fin m ⊕ Fin n) //
        S.card = n ∧ S ≠ Finset.univ.map Function.Embedding.inr} where
  toFun idx :=
    ⟨idx.1.1.map Function.Embedding.inl ∪ (Finset.univ \ idx.1.2).map Function.Embedding.inr,
      by
        have hdisj :
            Disjoint (idx.1.1.map Function.Embedding.inl)
              ((Finset.univ \ idx.1.2).map Function.Embedding.inr) := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_map.mp hx₁ with ⟨i, -, rfl⟩
          rcases Finset.mem_map.mp hx₂ with ⟨j, -, hEq⟩
          exact Sum.inl_ne_inr hEq.symm
        have hJle : idx.1.2.card ≤ n := by
          simpa using Finset.card_le_univ idx.1.2
        have hsdiff : (Finset.univ \ idx.1.2).card = n - idx.1.2.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hIJ : idx.1.1.card = idx.1.2.card := idx.2.1
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hsdiff, hIJ]
        omega,
      by
        intro hEq
        obtain ⟨i, hi⟩ := Finset.card_pos.mp idx.2.2
        have hinS :
            (Sum.inl i : Fin m ⊕ Fin n) ∈
              idx.1.1.map Function.Embedding.inl ∪
                (Finset.univ \ idx.1.2).map Function.Embedding.inr :=
          Finset.mem_union_left _ (Finset.mem_map_of_mem Function.Embedding.inl hi)
        rw [hEq] at hinS
        rcases Finset.mem_map.mp hinS with ⟨j, -, hjEq⟩
        exact Sum.inl_ne_inr hjEq.symm⟩
  invFun T :=
    ⟨(Finset.univ.filter fun i ↦ Sum.inl i ∈ T.1,
      Finset.univ.filter fun j ↦ Sum.inr j ∉ T.1),
      by
        let I : Finset (Fin m) := Finset.univ.filter fun i ↦ Sum.inl i ∈ T.1
        let J : Finset (Fin n) := Finset.univ.filter fun j ↦ Sum.inr j ∉ T.1
        let Jc : Finset (Fin n) := Finset.univ.filter fun j ↦ Sum.inr j ∈ T.1
        have hSdecomp : T.1 = I.map Function.Embedding.inl ∪ Jc.map Function.Embedding.inr := by
          ext x
          cases x with
          | inl i => simp [I, Jc]
          | inr j => simp [I, Jc]
        have hdisj :
            Disjoint (I.map Function.Embedding.inl) (Jc.map Function.Embedding.inr) := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_map.mp hx₁ with ⟨i, -, rfl⟩
          rcases Finset.mem_map.mp hx₂ with ⟨j, -, hEq⟩
          exact Sum.inl_ne_inr hEq.symm
        have hScard : I.card + Jc.card = n := by
          have h := T.2.1
          rw [hSdecomp, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at h
          exact h
        have hJc_eq : Jc = Finset.univ \ J := by
          ext j
          simp [J, Jc]
        have hJle : J.card ≤ n := by
          simpa using Finset.card_le_univ J
        have hJccard : Jc.card = n - J.card := by
          rw [hJc_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        refine ⟨?_, ?_⟩
        · change I.card = J.card
          omega
        · change 1 ≤ I.card
          by_contra hI0
          have hIcard : I.card = 0 := by omega
          have hIempty : I = ∅ := Finset.card_eq_zero.mp hIcard
          have hJcn : Jc.card = n := by omega
          have hJcuniv : Jc = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ Jc) (by simp [hJcn])
          apply T.2.2
          rw [hSdecomp, hIempty, hJcuniv, Finset.map_empty, Finset.empty_union]⟩
  left_inv idx := by
    apply Subtype.ext
    apply Prod.ext
    · ext i
      simp
    · ext j
      simp
  right_inv T := by
    apply Subtype.ext
    ext x
    cases x with
    | inl i => simp
    | inr j => simp

/-- Exact Vandermonde count of nontrivial minors of an `m × n` matrix:
`Fintype.card (MinorIndex m n) = (m + n).choose m - 1`. -/
theorem card_minorIndex (m n : ℕ) :
    Fintype.card (MinorIndex m n) = minorDim m n := by
  rw [Fintype.card_congr (minorIndexVandermondeEquiv m n)]
  let S₀ : Finset (Fin m ⊕ Fin n) := Finset.univ.map Function.Embedding.inr
  let P : Finset (Finset (Fin m ⊕ Fin n)) :=
    (Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard n
  have hS₀_mem : S₀ ∈ P := by
    simp [P, S₀]
  have e :
      {S : Finset (Fin m ⊕ Fin n) // S.card = n ∧ S ≠ S₀} ≃ ↥(P.erase S₀) :=
    { toFun := fun x ↦
        ⟨x.1, Finset.mem_erase.mpr
          ⟨x.2.2, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2.1⟩⟩⟩
      invFun := fun y ↦
        ⟨y.1, (Finset.mem_powersetCard.mp (Finset.mem_erase.mp y.2).2).2,
          (Finset.mem_erase.mp y.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem hS₀_mem]
  have hP : P.card = (m + n).choose m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    have h := Nat.choose_symm (Nat.le_add_left n m)
    rw [Nat.add_sub_cancel_right] at h
    exact h.symm
  rw [hP]

/-- The minor of `M : Matrix (Fin m) (Fin n) ℝ` corresponding to `idx = (I, J) : MinorIndex m n`,
computed as the determinant of the order-preserving submatrix on rows `I` and columns `J`. -/
def minorAt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (idx : MinorIndex m n) : ℝ :=
  (M.submatrix (idx.1.1.orderEmbOfFin rfl) (idx.1.2.orderEmbOfFin idx.2.1.symm)).det

/-- Definitional unfolding of `minorAt`. -/
theorem minorAt_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (idx : MinorIndex m n) :
    minorAt M idx =
      (M.submatrix (idx.1.1.orderEmbOfFin rfl) (idx.1.2.orderEmbOfFin idx.2.1.symm)).det := by
  rfl

/-- Canonical enumeration of `MinorIndex m n` by `Fin (minorDim m n)`. -/
noncomputable def minorIndexEquivFin (m n : ℕ) : Fin (minorDim m n) ≃ MinorIndex m n :=
  (Fintype.equivFinOfCardEq (card_minorIndex m n)).symm

/-- The vector of all nontrivial minors of an `m × n` real matrix `M`, taking values in
`Fin (minorDim m n) → ℝ` with `minorDim m n = (m + n).choose m - 1`. -/
noncomputable def matrixMinors {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Fin (minorDim m n) → ℝ :=
  fun k ↦ minorAt M (minorIndexEquivFin m n k)

/-- Definitional unfolding of `matrixMinors`. -/
theorem matrixMinors_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixMinors M = fun k ↦ minorAt M (minorIndexEquivFin m n k) := by
  rfl

/-- Coordinate evaluation of `matrixMinors`. -/
@[simp, grind =]
theorem matrixMinors_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin (minorDim m n)) :
    matrixMinors M k = minorAt M (minorIndexEquivFin m n k) := by
  rfl

/-- Every matrix entry `M i j` occurs as a coordinate of `matrixMinors M` (the `1 × 1` minor on
row `{i}` and column `{j}`). -/
theorem exists_coord_matrixMinors_eq_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    ∃ k : Fin (minorDim m n), ∀ M : Matrix (Fin m) (Fin n) ℝ, matrixMinors M k = M i j := by
  let idx : MinorIndex m n := ⟨({i}, {j}), by simp, by simp⟩
  refine ⟨(minorIndexEquivFin m n).symm idx, fun M ↦ ?_⟩
  simp only [matrixMinors_apply, Equiv.apply_symm_apply, minorAt_def]
  let e : Fin idx.1.1.card ≃ Fin 1 := finCongr (Finset.card_singleton i)
  let A := M.submatrix (idx.1.1.orderEmbOfFin rfl) (idx.1.2.orderEmbOfFin idx.2.1.symm)
  change A.det = M i j
  rw [← Matrix.det_reindex_self e A, Matrix.det_fin_one]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, A]
  have hi : idx.1.1.orderEmbOfFin rfl (e.symm 0) = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem idx.1.1 rfl (e.symm 0))
  have hj : idx.1.2.orderEmbOfFin idx.2.1.symm (e.symm 0) = j :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem idx.1.2 idx.2.1.symm (e.symm 0))
  rw [hi, hj]

/-- For `1 ≤ n`, the full `n × n` determinant `M.det` occurs as a coordinate of `matrixMinors M`
(the top-order minor on `I = J = Finset.univ`). -/
theorem exists_coord_matrixMinors_eq_det {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : Fin (minorDim n n), ∀ M : Matrix (Fin n) (Fin n) ℝ, matrixMinors M k = M.det := by
  let idx : MinorIndex n n := ⟨(Finset.univ, Finset.univ), rfl, by simpa using hn⟩
  refine ⟨(minorIndexEquivFin n n).symm idx, fun M ↦ ?_⟩
  simp only [matrixMinors_apply, Equiv.apply_symm_apply, minorAt_def]
  have hcard : idx.1.1.card = n := by simp [idx]
  let iso : Fin idx.1.1.card ≃o Fin n := Fin.castOrderIso hcard
  have hemb : (⇑(idx.1.1.orderEmbOfFin rfl) : Fin idx.1.1.card → Fin n) = ⇑iso :=
    (Finset.orderEmbOfFin_unique rfl (fun _ ↦ Finset.mem_univ _) iso.strictMono).symm
  have hsub : M.submatrix (idx.1.1.orderEmbOfFin rfl) (idx.1.2.orderEmbOfFin idx.2.1.symm) =
      M.submatrix iso.toEquiv iso.toEquiv := by
    change M.submatrix (idx.1.1.orderEmbOfFin rfl) (idx.1.1.orderEmbOfFin rfl) = _
    rw [hemb]
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- Continuity of the `m × n` matrix minors map `matrixMinors`. -/
theorem continuous_matrixMinors {m n : ℕ} :
    Continuous (matrixMinors (m := m) (n := n)) := by
  refine continuous_pi fun k ↦ ?_
  let idx := minorIndexEquivFin m n k
  change Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦
    (M.submatrix (idx.1.1.orderEmbOfFin rfl) (idx.1.2.orderEmbOfFin idx.2.1.symm)).det
  exact Continuous.matrix_det (continuous_matrix fun _ _ ↦ continuous_id.matrix_elem _ _)

/-- Borel measurability of the `m × n` matrix minors map `matrixMinors`. -/
theorem measurable_matrixMinors {m n : ℕ} :
    Measurable (matrixMinors (m := m) (n := n)) :=
  continuous_matrixMinors.measurable

/-! ### 4. Polyconvexity, envelope comparison `Cf ≤ Pf`, and `2 × 2` determinant benchmark -/

/-- Ball's polyconvexity: a function `f : Matrix (Fin m) (Fin n) ℝ → EReal` is polyconvex when it is
`matrixMinors`-convex, i.e., `f = h ∘ matrixMinors` for an extended-real convex function `h`
avoiding `⊥`. -/
def IsPolyconvex {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → EReal) : Prop :=
  IsPConvex matrixMinors f

/-- Definitional unfolding of `IsPolyconvex`. -/
theorem isPolyconvex_def {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → EReal) :
    IsPolyconvex f = IsPConvex matrixMinors f := by
  rfl

/-- Logical characterization of `IsPolyconvex`. -/
@[simp, grind =]
theorem isPolyconvex_iff {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → EReal} :
    IsPolyconvex f ↔ IsPConvex matrixMinors f := by
  rfl

/-- Dacorogna's polyconvex envelope `Pf = pConvexEnvelope matrixMinors f` of an extended-real
matrix energy density `f`. -/
noncomputable def polyconvexEnvelope {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) ℝ → EReal) : Matrix (Fin m) (Fin n) ℝ → EReal :=
  pConvexEnvelope matrixMinors f

/-- Definitional unfolding of `polyconvexEnvelope`. -/
theorem polyconvexEnvelope_def {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → EReal) :
    polyconvexEnvelope f = pConvexEnvelope matrixMinors f := by
  rfl

/-- Pointwise evaluation of `polyconvexEnvelope`. -/
@[simp, grind =]
theorem polyconvexEnvelope_apply {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → EReal)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    polyconvexEnvelope f M = pConvexEnvelope matrixMinors f M := by
  rfl

/-- The polyconvex envelope minorizes `f`. -/
theorem polyconvexEnvelope_le {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → EReal) :
    polyconvexEnvelope f ≤ f :=
  pConvexEnvelope_le matrixMinors f

/-- Every polyconvex function equals its own polyconvex envelope. -/
theorem polyconvexEnvelope_eq_self_of_isPolyconvex {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → EReal} (hf : IsPolyconvex f) :
    polyconvexEnvelope f = f :=
  pConvexEnvelope_eq_self_of_isPConvex hf

/-- Canonical real linear equivalence flattening an `m × n` matrix into `Fin (m * n) → ℝ`, used to
represent the classical convex envelope `Cf` on `Matrix (Fin m) (Fin n) ℝ` as a `p`-convex
envelope. -/
def matrixEntryLinearEquiv (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] (Fin (m * n) → ℝ) where
  toFun M k := M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  map_add' M₁ M₂ := by ext k; rfl
  map_smul' c M := by ext k; rfl
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  left_inv M := by
    ext i j
    change M (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = M i j
    rw [finProdFinEquiv.symm_apply_apply]
  right_inv v := by
    ext k
    exact congrArg v (finProdFinEquiv.apply_symm_apply k)

/-- `p`-convexity with respect to `matrixEntryLinearEquiv` is equivalent to ordinary extended-real
convexity on `Matrix (Fin m) (Fin n) ℝ` without `⊥` values. -/
theorem isPConvex_matrixEntryLinearEquiv_iff {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → EReal} :
    IsPConvex (matrixEntryLinearEquiv m n) f ↔ (∀ M, f M ≠ ⊥) ∧ IsExtendedConvex f := by
  constructor
  · rintro ⟨h, hne, hc, rfl⟩
    exact ⟨fun M ↦ hne _, hc.comp_linearMap (matrixEntryLinearEquiv m n).toLinearMap⟩
  · rintro ⟨hne, hc⟩
    refine ⟨f ∘ (matrixEntryLinearEquiv m n).symm, fun y ↦ hne _,
      hc.comp_linearMap (matrixEntryLinearEquiv m n).symm.toLinearMap, ?_⟩
    ext M
    simp

/-- Linear projection extracting the flattened `m × n` matrix entries from the `1 × 1` minor
coordinates of `matrixMinors`. -/
private noncomputable def entryFromMinorsLinearMap (m n : ℕ) :
    (Fin (minorDim m n) → ℝ) →ₗ[ℝ] (Fin (m * n) → ℝ) where
  toFun y k :=
    let ij := finProdFinEquiv.symm k
    y (Exists.choose (exists_coord_matrixMinors_eq_entry ij.1 ij.2))
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

private theorem entryFromMinorsLinearMap_comp_matrixMinors (m n : ℕ) :
    (entryFromMinorsLinearMap m n) ∘ matrixMinors = matrixEntryLinearEquiv m n := by
  ext M k
  let ij := finProdFinEquiv.symm k
  exact Exists.choose_spec (exists_coord_matrixMinors_eq_entry ij.1 ij.2) M

/-- Every extended-real convex function on `Matrix (Fin m) (Fin n) ℝ` avoiding `⊥` is polyconvex,
because the matrix entries themselves appear among the `1 × 1` minors. -/
theorem IsExtendedConvex.isPolyconvex {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → EReal}
    (hne : ∀ M, f M ≠ ⊥) (hf : IsExtendedConvex f) :
    IsPolyconvex f :=
  (isPConvex_matrixEntryLinearEquiv_iff.mpr ⟨hne, hf⟩).of_linear_comp
    (entryFromMinorsLinearMap m n) (entryFromMinorsLinearMap_comp_matrixMinors m n)

/-- Envelope comparison `Cf ≤ Pf`: on `m × n` matrices, the classical convex envelope
`pConvexEnvelope (matrixEntryLinearEquiv m n) f` is bounded above by `polyconvexEnvelope f`. -/
theorem pConvexEnvelope_matrixEntryLinearEquiv_le_polyconvexEnvelope {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) ℝ → EReal) :
    pConvexEnvelope (matrixEntryLinearEquiv m n) f ≤ polyconvexEnvelope f :=
  pConvexEnvelope_le_of_linear_comp (entryFromMinorsLinearMap m n)
    (entryFromMinorsLinearMap_comp_matrixMinors m n) f

/-- For `1 ≤ n`, the `n × n` determinant `M ↦ (M.det : EReal)` is polyconvex. -/
theorem isPolyconvex_det {n : ℕ} (hn : 1 ≤ n) :
    IsPolyconvex (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (M.det : EReal)) := by
  obtain ⟨k, hk⟩ := exists_coord_matrixMinors_eq_det hn
  refine ⟨fun y ↦ (y k : EReal), fun y ↦ EReal.coe_ne_bot (y k), ?_, ?_⟩
  · rw [isExtendedConvex_coe_iff_convexOn]
    exact (LinearMap.proj k : (Fin (minorDim n n) → ℝ) →ₗ[ℝ] ℝ).convexOn convex_univ
  · ext M
    simp only [Function.comp_apply, hk M]

/-- On `2 × 2` real matrices, the determinant `M ↦ (M.det : EReal)` is polyconvex. -/
theorem isPolyconvex_det_fin_two :
    IsPolyconvex (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M.det : EReal)) :=
  isPolyconvex_det (by decide)

/-- On `2 × 2` real matrices, the polyconvex envelope of the determinant is the determinant
itself. -/
theorem polyconvexEnvelope_det_fin_two :
    polyconvexEnvelope (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M.det : EReal)) =
      fun M ↦ (M.det : EReal) :=
  polyconvexEnvelope_eq_self_of_isPolyconvex isPolyconvex_det_fin_two

/-- On `2 × 2` real matrices, `M ↦ (M.det : EReal)` is NOT extended-real convex: the midpoint of
`diag(1, 0)` and `diag(0, 1)` has determinant `1 / 4 > 0`. -/
theorem not_isExtendedConvex_det_fin_two :
    ¬ IsExtendedConvex (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M.det : EReal)) := by
  rw [isExtendedConvex_coe_iff_convexOn]
  intro hconv
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
  have hmid : ((1 / 2 : ℝ) • M₁ + (1 / 2 : ℝ) • M₂).det ≤
      (1 / 2 : ℝ) * M₁.det + (1 / 2 : ℝ) * M₂.det :=
    hconv.2 (Set.mem_univ M₁) (Set.mem_univ M₂) (by positivity) (by positivity) (by ring)
  have hdet₁ : M₁.det = 0 := by simp [M₁, Matrix.det_fin_two]
  have hdet₂ : M₂.det = 0 := by simp [M₂, Matrix.det_fin_two]
  have hdet_mid : ((1 / 2 : ℝ) • M₁ + (1 / 2 : ℝ) • M₂).det = 1 / 4 := by
    simp [M₁, M₂, Matrix.det_fin_two]
    ring
  linarith

/-- Strict separation `Cf < Pf` on `2 × 2` matrices: the classical convex envelope of
`M ↦ (M.det : EReal)` is identically `⊥`, whereas its polyconvex envelope is `M.det`. -/
theorem pConvexEnvelope_matrixEntryLinearEquiv_det_fin_two :
    pConvexEnvelope (matrixEntryLinearEquiv 2 2)
      (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M.det : EReal)) = fun _ ↦ ⊥ := by
  ext M
  rw [pConvexEnvelope_def, sSup_eq_bot]
  rintro _ ⟨g, hg_le, hg_pconv, rfl⟩
  exfalso
  obtain ⟨hg_ne, hg_conv⟩ := isPConvex_matrixEntryLinearEquiv_iff.mp hg_pconv
  have hcomb := (isExtendedConvex_iff_convex_comb_of_ne_bot hg_ne).mp hg_conv
  have hg0_le : g 0 ≤ (0 : EReal) := by
    simpa [Matrix.det_zero] using hg_le 0
  have hg0_ne_top : g 0 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hg0_le
  lift g 0 to ℝ using ⟨hg0_ne_top, hg_ne 0⟩ with r hr
  let t : ℝ := |r| + 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![t, 0; 0, -t]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![-t, 0; 0, t]
  have hAB : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B]
  have hdetA : A.det = -(t ^ 2) := by
    simp [A, Matrix.det_fin_two]
    ring
  have hdetB : B.det = -(t ^ 2) := by
    simp [B, Matrix.det_fin_two]
    ring
  have hstep : (r : EReal) ≤ ((-(t ^ 2) : ℝ) : EReal) := by
    calc
      (r : EReal) = g ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) := by rw [hAB, hr]
      _ ≤ ((1 / 2 : ℝ) : EReal) * g A + ((1 / 2 : ℝ) : EReal) * g B :=
        hcomb A B (1 / 2) (1 / 2) (by positivity) (by positivity) (by ring)
      _ ≤ ((1 / 2 : ℝ) : EReal) * (A.det : EReal) +
            ((1 / 2 : ℝ) : EReal) * (B.det : EReal) :=
        add_le_add (ereal_coe_mul_mono (by positivity) (hg_le A))
          (ereal_coe_mul_mono (by positivity) (hg_le B))
      _ = ((-(t ^ 2) : ℝ) : EReal) := by
        rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, hdetA, hdetB]
        congr 1
        ring
  have hr_le : r ≤ -(t ^ 2) := EReal.coe_le_coe_iff.mp hstep
  have habs : -|r| ≤ r := neg_abs_le r
  have ht_pos : 0 ≤ |r| := abs_nonneg r
  nlinarith [sq_nonneg |r|]

end Papers.arxiv_2606_21391
