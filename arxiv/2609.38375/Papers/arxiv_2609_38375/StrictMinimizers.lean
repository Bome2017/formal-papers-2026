module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Sinha, "Lower Bounds for
   Linear-Oracle Online Learning", arXiv:2609.38375 (v1), https://arxiv.org/abs/2609.38375.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import Papers.arxiv_2609_38375.Model
public import Papers.arxiv_2609_38375.PathConstruction

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Pointwise

/-!
# Unique Minimizers for Fixed Schedules and Tuned Online Frank--Wolfe

This module formalizes Section `\ref{sec-strict}` (Corollary `\ref{cor-strict}` and the tuned
online Frank--Wolfe schedule) together with Appendix `\ref{app-strict}` from `arXiv:2609.38375v1`
(`main.tex` and `appendix_strict.tex`).

## Main declarations

- `Papers.«arxiv-2609.38375».strict_minimizer_lower_bound`
- `Papers.«arxiv-2609.38375».tunedSchedule_recurrence`
- `Papers.«arxiv-2609.38375».tunedSchedule_strict_lower_bound`

## Source correspondence

- `main.tex`, Corollary `\ref{cor-strict}` and `appendix_strict.tex`, Appendix `\ref{app-strict}`:
  `strict_minimizer_lower_bound`.
- `main.tex`, Section `\ref{sec-strict}` ("The tuned online Frank--Wolfe schedule"):
  `tunedSchedule_recurrence`, `tunedSchedule_strict_lower_bound`.

-/

public section

noncomputable section

open scoped RealInnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2609_38375

private local instance instStarOrderedRingRealStrict : StarOrderedRing ℝ :=
  RCLike.toStarOrderedRing

section IndexingAndGramProps

private def gIdx (T : ℕ) (t : Fin T) : Fin (2 * T) := ⟨t.1, by omega⟩
private def oIdx (T : ℕ) (r : Fin (T - 1)) : Fin (2 * T) := ⟨T + r.1, by omega⟩
private def cIdx (T : ℕ) (hT : 1 ≤ T) : Fin (2 * T) := ⟨2 * T - 1, by omega⟩
private lemma gIdx_eq {T : ℕ} {t₁ t₂ : Fin T} : gIdx T t₁ = gIdx T t₂ ↔ t₁ = t₂ := by
  simp [gIdx, Fin.ext_iff]
private lemma oIdx_eq {T : ℕ} {r₁ r₂ : Fin (T - 1)} : oIdx T r₁ = oIdx T r₂ ↔ r₁ = r₂ := by
  simp [oIdx, Fin.ext_iff]
private lemma gIdx_ne_oIdx (T : ℕ) (t : Fin T) (r : Fin (T - 1)) : gIdx T t ≠ oIdx T r :=
  fun h ↦ by have := congrArg Fin.val h; dsimp [gIdx, oIdx] at this; omega
private lemma gIdx_ne_cIdx {T : ℕ} (hT : 1 ≤ T) (t : Fin T) : gIdx T t ≠ cIdx T hT :=
  fun h ↦ by have := congrArg Fin.val h; dsimp [gIdx, cIdx] at this; omega
private lemma oIdx_ne_cIdx {T : ℕ} (hT : 1 ≤ T) (r : Fin (T - 1)) : oIdx T r ≠ cIdx T hT :=
  fun h ↦ by have := congrArg Fin.val h; dsimp [oIdx, cIdx] at this; omega

private lemma sum_two_mul {M : Type*} [AddCommMonoid M] {T : ℕ} (hT : 1 ≤ T)
    (f : Fin (2 * T) → M) : ∑ i : Fin (2 * T), f i =
      (∑ t : Fin T, f (gIdx T t)) + (∑ r : Fin (T - 1), f (oIdx T r)) + f (cIdx T hT) := by
  let e : Fin (2 * T) ≃ Fin (T + (T - 1) + 1) := finCongr (by omega)
  rw [Fintype.sum_equiv e f (fun j ↦ f (e.symm j)) (fun _ ↦ rfl), Fin.sum_univ_castSucc,
    Fin.sum_univ_add]
  simp_rw [show ∀ t, e.symm (Fin.castAdd (T - 1) t).castSucc = gIdx T t from fun _ ↦ Fin.ext
    (by simp [e, gIdx]), show ∀ r, e.symm (Fin.natAdd T r).castSucc = oIdx T r from fun _ ↦
    Fin.ext (by simp [e, oIdx]), show e.symm (Fin.last (T + (T - 1))) = cIdx T hT from Fin.ext
    (by simp [e, cIdx]; omega)]

private def vertOf {F : Type*} [Zero F] {T : ℕ} (v : Fin (2 * T) → F) (hT : 1 ≤ T)
    (j : Fin (T + 1)) : F :=
  if _ : j.1 = 0 then 0 else if _ : j.1 < T then v (oIdx T ⟨j.1 - 1, by omega⟩) else v (cIdx T hT)
private lemma vertOf_out {F : Type*} [Zero F] {T : ℕ} (v : Fin (2 * T) → F) (hT : 1 ≤ T)
    (r : Fin (T - 1)) : vertOf v hT ⟨r.1 + 1, by omega⟩ = v (oIdx T r) := by
  dsimp [vertOf]; split_ifs <;> first | rfl | omega

private def vecTriple {F : Type*} (T : ℕ) (a : Fin T → F) (b : Fin (T - 1) → F) (u : F) :
    Fin (2 * T) → F := fun i ↦
  if hi : i.1 < T then a ⟨i.1, hi⟩ else if _ : i.1 < 2 * T - 1 then b ⟨i.1 - T, by omega⟩ else u
private lemma gIdx_vecTriple {F : Type*} {T : ℕ} (a : Fin T → F) (b : Fin (T - 1) → F) (u : F)
    (t : Fin T) : vecTriple T a b u (gIdx T t) = a t := by simp [vecTriple, gIdx, t.2]
private lemma oIdx_vecTriple {F : Type*} {T : ℕ} (a : Fin T → F) (b : Fin (T - 1) → F) (u : F)
    (r : Fin (T - 1)) : vecTriple T a b u (oIdx T r) = b r := by
  dsimp [vecTriple, oIdx]; split_ifs <;> first | omega | exact congrArg b (Fin.ext (by simp))
private lemma cIdx_vecTriple {F : Type*} {T : ℕ} (hT : 1 ≤ T) (a : Fin T → F)
    (b : Fin (T - 1) → F) (u : F) : vecTriple T a b u (cIdx T hT) = u := by
  dsimp [vecTriple, cIdx]; split_ifs <;> first | rfl | omega

private def qOf {T d : ℕ} (S : FixedSchedule T) (v : Fin (2 * T) → EuclideanSpace ℝ (Fin d))
    (s : Fin (T - 1)) : EuclideanSpace ℝ (Fin d) :=
  (∑ t : Fin T, S.eta s t • v (gIdx T t)) + ∑ r : Fin (T - 1), S.beta s r • v (oIdx T r)
private def dOf {T d : ℕ} (S : FixedSchedule T) (v : Fin (2 * T) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : EuclideanSpace ℝ (Fin d) := ∑ r : Fin (T - 1), S.gamma t r • v (oIdx T r)

private def GramProps {T d : ℕ} (hT : 1 ≤ T) (S : FixedSchedule T)
    (v : Fin (2 * T) → EuclideanSpace ℝ (Fin d)) (distSq gapBound : ℝ) (isStrict : Prop) :
    Prop :=
  (∀ t : Fin T, ‖v (gIdx T t)‖ ≤ 1) ∧
  (∀ i j : Fin (T + 1), ‖vertOf v hT i - vertOf v hT j‖ ^ 2 ≤ distSq) ∧
  (∀ (s : Fin (T - 1)) (j : Fin (T + 1)), inner ℝ (qOf S v s) (vertOf v hT ⟨s.1 + 1, by omega⟩) ≤
    inner ℝ (qOf S v s) (vertOf v hT j)) ∧
  (isStrict → ∀ (s : Fin (T - 1)) (j : Fin (T + 1)), j.1 ≠ s.1 + 1 →
    inner ℝ (qOf S v s) (vertOf v hT ⟨s.1 + 1, by omega⟩) < inner ℝ (qOf S v s) (vertOf v hT j)) ∧
  gapBound ≤ ∑ t : Fin T, inner ℝ (v (gIdx T t)) (dOf S v t - v (cIdx T hT))

private lemma gramProps_mix {T d₁ d₂ : ℕ} (hT : 1 ≤ T) (S : FixedSchedule T)
    {ω d₁Bd d₂Bd g₁ g₂ : ℝ} (hω0 : 0 < ω) (hω1 : 0 < 1 - ω)
    {v₁ : Fin (2 * T) → EuclideanSpace ℝ (Fin d₁)} {v₂ : Fin (2 * T) → EuclideanSpace ℝ (Fin d₂)}
    {vM : Fin (2 * T) → EuclideanSpace ℝ (Fin (2 * T))}
    (hgram : Matrix.gram ℝ vM = (1 - ω) • Matrix.gram ℝ v₁ + ω • Matrix.gram ℝ v₂)
    (h₁ : GramProps hT S v₁ d₁Bd g₁ False) (h₂ : GramProps hT S v₂ d₂Bd g₂ True) :
    GramProps hT S vM ((1 - ω) * d₁Bd + ω * d₂Bd) ((1 - ω) * g₁ + ω * g₂) True := by
  have hpt i j : inner ℝ (vM i) (vM j) =
      (1 - ω) * inner ℝ (v₁ i) (v₁ j) + ω * inner ℝ (v₂ i) (v₂ j) := by
    simpa [Matrix.gram_apply] using congr_fun (congr_fun hgram i) j
  have hvv i j : inner ℝ (vertOf vM hT i) (vertOf vM hT j) = (1 - ω) * inner ℝ (vertOf v₁ hT i)
      (vertOf v₁ hT j) + ω * inner ℝ (vertOf v₂ hT i) (vertOf v₂ hT j) := by
    dsimp [vertOf]; split_ifs <;> simp only [inner_zero_left, inner_zero_right, mul_zero,
      add_zero, hpt]
  have hptv i j : inner ℝ (vM i) (vertOf vM hT j) = (1 - ω) * inner ℝ (v₁ i) (vertOf v₁ hT j) +
      ω * inner ℝ (v₂ i) (vertOf v₂ hT j) := by
    dsimp [vertOf]; split_ifs <;> simp only [inner_zero_right, mul_zero, add_zero, hpt]
  have hqv s j : inner ℝ (qOf S vM s) (vertOf vM hT j) = (1 - ω) * inner ℝ (qOf S v₁ s)
      (vertOf v₁ hT j) + ω * inner ℝ (qOf S v₂ s) (vertOf v₂ hT j) := by
    simp only [qOf, inner_add_left, sum_inner, real_inner_smul_left, hptv, mul_add,
      Finset.sum_add_distrib, mul_left_comm _ (1 - ω), mul_left_comm _ ω, ← Finset.mul_sum]; ring
  refine ⟨fun t ↦ (sq_le_one_iff₀ (norm_nonneg _)).mp (by
      rw [← real_inner_self_eq_norm_sq, hpt, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      nlinarith [pow_le_one₀ (n := 2) (norm_nonneg _) (h₁.1 t),
        pow_le_one₀ (n := 2) (norm_nonneg _) (h₂.1 t)]),
    fun i j ↦ by
      have hd : ‖vertOf vM hT i - vertOf vM hT j‖ ^ 2 = (1 - ω) *
          ‖vertOf v₁ hT i - vertOf v₁ hT j‖ ^ 2 + ω * ‖vertOf v₂ hT i - vertOf v₂ hT j‖ ^ 2 := by
        simp_rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, hvv]; ring
      nlinarith [h₁.2.1 i j, h₂.2.1 i j],
    fun s j ↦ by rw [hqv, hqv]; nlinarith [h₁.2.2.1 s j, h₂.2.2.1 s j],
    fun _ s j hne ↦ by rw [hqv, hqv]; nlinarith [h₁.2.2.1 s j, h₂.2.2.2.1 trivial s j hne],
    ?_⟩
  have h1 := h₁.2.2.2.2; have h2 := h₂.2.2.2.2
  simp only [dOf, inner_sub_right, inner_sum, real_inner_smul_right, hpt, mul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_left_comm _ (1 - ω),
    mul_left_comm _ ω, ← Finset.mul_sum] at h1 h2 ⊢; nlinarith

end IndexingAndGramProps

section StrictZeroObjectiveWitness

private def gTilde (T : ℕ) (t : Fin T) : EuclideanSpace ℝ (Fin (2 * T)) :=
  EuclideanSpace.single (gIdx T t) 1
private def xiVec (T : ℕ) (r : Fin (T - 1)) : EuclideanSpace ℝ (Fin (2 * T)) :=
  EuclideanSpace.single (oIdx T r) 1
private def uTilde (T : ℕ) (hT : 1 ≤ T) : EuclideanSpace ℝ (Fin (2 * T)) :=
  EuclideanSpace.single (cIdx T hT) 1
private def strictDiagSign {T : ℕ} (S : FixedSchedule T) (k : Fin (T - 1)) : ℝ :=
  if 0 < S.eta k ⟨k.1, by omega⟩ then 1 else -1

private def strictRec {T : ℕ} (S : FixedSchedule T) : ℕ → EuclideanSpace ℝ (Fin (2 * T))
  | t => if ht : t < T - 1 then
      let t' : Fin (T - 1) := ⟨t, ht⟩
      let q := (∑ s : Fin T, S.eta t' s • gTilde T s) +
        ∑ s : Fin (T - 1), if _ : s.1 < t then S.beta t' s • strictRec S s.1 else 0
      let p : Fin (t + 1) → EuclideanSpace ℝ (Fin (2 * T)) :=
        fun j ↦ if j.1 = 0 then 0 else strictRec S (j.1 - 1)
      let π := ((Finset.univ : Finset (Fin (t + 1))).exists_min_image
        (fun j ↦ inner ℝ q (p j)) ⟨0, Finset.mem_univ _⟩).choose
      let υ := 1 - min (1 / 2 : ℝ) (|S.eta t' ⟨t, by omega⟩| / (2 * (1 + |inner ℝ q (p π)|)))
      υ • p π + xiVec T t' - strictDiagSign S t' • gTilde T ⟨t, by omega⟩
    else 0
termination_by t => t
decreasing_by all_goals omega

private def vTilde {T : ℕ} (S : FixedSchedule T) (r : Fin (T - 1)) :
    EuclideanSpace ℝ (Fin (2 * T)) := strictRec S r.1
private def qTilde {T : ℕ} (S : FixedSchedule T) (r : Fin (T - 1)) :
    EuclideanSpace ℝ (Fin (2 * T)) :=
  (∑ s : Fin T, S.eta r s • gTilde T s) + ∑ s : Fin (T - 1), S.beta r s • vTilde S s
private def sPar {T : ℕ} (S : FixedSchedule T) (r : Fin (T - 1)) (j : Fin (r.1 + 1)) :
    EuclideanSpace ℝ (Fin (2 * T)) := if j.1 = 0 then 0 else vTilde S ⟨j.1 - 1, by omega⟩

private lemma vTilde_spec {T : ℕ} (S : FixedSchedule T)
    (hη : ∀ t : Fin (T - 1), S.eta t ⟨t.1, by omega⟩ ≠ 0) (r : Fin (T - 1)) :
    ∃ (π : Fin (r.1 + 1)) (υ : ℝ), 1 / 2 ≤ υ ∧ υ < 1 ∧
      (∀ j : Fin (r.1 + 1),
        inner ℝ (qTilde S r) (sPar S r π) ≤ inner ℝ (qTilde S r) (sPar S r j)) ∧
      (1 - υ) * (-inner ℝ (qTilde S r) (sPar S r π)) ≤ |S.eta r ⟨r.1, by omega⟩| / 2 ∧
      vTilde S r =
        υ • sPar S r π + xiVec T r - strictDiagSign S r • gTilde T ⟨r.1, by omega⟩ := by
  let q0 : EuclideanSpace ℝ (Fin (2 * T)) := (∑ s : Fin T, S.eta r s • gTilde T s) +
    ∑ s : Fin (T - 1), if _ : s.1 < r.1 then S.beta r s • strictRec S s.1 else 0
  let p0 : Fin (r.1 + 1) → EuclideanSpace ℝ (Fin (2 * T)) :=
    fun j ↦ if j.1 = 0 then 0 else strictRec S (j.1 - 1)
  have hq : q0 = qTilde S r := congrArg (_ + ·) (Finset.sum_congr rfl fun s _ ↦ by
    split_ifs with hs; · rfl
    · rw [S.beta_causal r s (by omega), zero_smul])
  have hp0 : p0 = sPar S r := rfl
  have hex := (Finset.univ : Finset (Fin (r.1 + 1))).exists_min_image
    (fun j ↦ inner ℝ q0 (p0 j)) ⟨0, Finset.mem_univ _⟩
  let m0 := inner ℝ q0 (p0 hex.choose)
  let δ := min (1 / 2 : ℝ) (|S.eta r ⟨r.1, by omega⟩| / (2 * (1 + |m0|)))
  have hm0 : m0 ≤ 0 := by simpa [m0, p0] using hex.choose_spec.2 0 (Finset.mem_univ _)
  have hδm : δ * (-m0) ≤ |S.eta r ⟨r.1, by omega⟩| / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (neg_nonneg.mpr hm0)).trans ?_
    rw [abs_of_nonpos hm0, div_mul_eq_mul_div,
      div_le_div_iff₀ (by linarith [neg_nonneg.mpr hm0]) (by norm_num)]
    nlinarith [abs_nonneg (S.eta r ⟨r.1, by omega⟩), neg_nonneg.mpr hm0]
  refine ⟨hex.choose, 1 - δ, by linarith [min_le_left (1 / 2 : ℝ) (|S.eta r ⟨r.1, by omega⟩| /
      (2 * (1 + |m0|)))],
    sub_lt_self 1 (lt_min (by norm_num) (div_pos (abs_pos.mpr (hη r)) (by positivity))),
    fun j ↦ hq ▸ hp0 ▸ hex.choose_spec.2 j (Finset.mem_univ _),
    by rw [← hq, ← hp0]; linarith, ?_⟩
  dsimp [vTilde]; rw [strictRec]; simp only [r.2, ↓reduceDIte]; rfl

private lemma vTilde_coords {T : ℕ} (hT : 1 ≤ T) (S : FixedSchedule T)
    (hη : ∀ t : Fin (T - 1), S.eta t ⟨t.1, by omega⟩ ≠ 0) (r : Fin (T - 1)) :
    (∀ t : Fin T, r.1 + 1 ≤ t.1 → vTilde S r (gIdx T t) = 0) ∧
    (∀ (t : Fin T) (ht : t.1 < T - 1), 0 ≤ (-strictDiagSign S ⟨t.1, ht⟩) * vTilde S r (gIdx T t)
      ∧ (-strictDiagSign S ⟨t.1, ht⟩) * vTilde S r (gIdx T t) ≤ 1) ∧
    (∀ s : Fin (T - 1), r.1 + 1 ≤ s.1 → vTilde S r (oIdx T s) = 0) ∧
    (∀ s : Fin (T - 1), 0 ≤ vTilde S r (oIdx T s) ∧ vTilde S r (oIdx T s) ≤ 1) ∧
    vTilde S r (cIdx T hT) = 0 ∧ vTilde S r (oIdx T r) = 1 := by
  induction hn : r.1 using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    subst hn; obtain ⟨π, υ, hυ0, hυ1, _, _, hv⟩ := vTilde_spec S hη r
    have hp : (∀ t : Fin T, r.1 ≤ t.1 → sPar S r π (gIdx T t) = 0) ∧
        (∀ (t : Fin T) (ht : t.1 < T - 1), 0 ≤ (-strictDiagSign S ⟨t.1, ht⟩) *
          sPar S r π (gIdx T t) ∧ (-strictDiagSign S ⟨t.1, ht⟩) * sPar S r π (gIdx T t) ≤ 1) ∧
        (∀ s : Fin (T - 1), r.1 ≤ s.1 → sPar S r π (oIdx T s) = 0) ∧
        (∀ s : Fin (T - 1), 0 ≤ sPar S r π (oIdx T s) ∧ sPar S r π (oIdx T s) ≤ 1) ∧
        sPar S r π (cIdx T hT) = 0 := by
      dsimp [sPar]; split_ifs; · simp
      · have hb := ih (π.1 - 1) (by omega) ⟨π.1 - 1, by omega⟩ rfl
        exact ⟨fun t ht ↦ hb.1 t (by omega), hb.2.1, fun s hs ↦ hb.2.2.1 s (by omega),
          hb.2.2.2.1, hb.2.2.2.2.1⟩
    have hg t : vTilde S r (gIdx T t) = υ * sPar S r π (gIdx T t) -
        (if t.1 = r.1 then strictDiagSign S r else 0) := by
      rw [hv]; simp [PiLp.sub_apply, PiLp.add_apply, xiVec, gTilde, gIdx_ne_oIdx T t r,
        show (gIdx T t = gIdx T ⟨r.1, by omega⟩) ↔ t.1 = r.1 by rw [gIdx_eq, Fin.ext_iff]]
    have ho s : vTilde S r (oIdx T s) = υ * sPar S r π (oIdx T s) + (if s = r then 1 else 0) := by
      rw [hv]; simp [PiLp.sub_apply, PiLp.add_apply, xiVec, gTilde,
        (gIdx_ne_oIdx T ⟨r.1, by omega⟩ s).symm, oIdx_eq]
    refine ⟨fun t ht ↦ by simp [hg, hp.1 t (by omega), show t.1 ≠ r.1 by omega], fun t ht ↦ ?_,
      fun s hs ↦ by simp [ho, hp.2.2.1 s (by omega), show s ≠ r by intro h; subst h; omega],
      fun s ↦ ?_, by simp [hv, PiLp.sub_apply, PiLp.add_apply, hp.2.2.2.2, xiVec, gTilde,
        (oIdx_ne_cIdx hT r).symm, (gIdx_ne_cIdx hT ⟨r.1, by omega⟩).symm],
      by simp [ho, hp.2.2.1 r le_rfl]⟩
    · by_cases heq : t.1 = r.1
      · rw [hg, hp.1 t (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
          show (⟨t.1, ht⟩ : Fin (T - 1)) = r from Fin.ext heq]
        dsimp [strictDiagSign]; split_ifs <;> norm_num
      · obtain ⟨h0, h1⟩ := hp.2.1 t ht; rw [hg, ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
          sub_zero]; exact ⟨by nlinarith, by nlinarith⟩
    · by_cases heq : s = r; · subst heq; simp [ho, hp.2.2.1 s le_rfl]
      · obtain ⟨h0, h1⟩ := hp.2.2.2.1 s; rw [ho, ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
          add_zero]; exact ⟨by nlinarith, by nlinarith⟩

private lemma inner_gTilde_vTilde {T : ℕ} (hT : 1 ≤ T) (S : FixedSchedule T)
    (hη : ∀ t : Fin (T - 1), S.eta t ⟨t.1, by omega⟩ ≠ 0)
    {t : Fin T} {r : Fin (T - 1)} (hrt : r.1 < t.1) : inner ℝ (gTilde T t) (vTilde S r) = 0 := by
  rw [gTilde, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  exact (vTilde_coords hT S hη r).1 t hrt

private lemma inner_qTilde_eq {T : ℕ} (hT : 1 ≤ T) (S : FixedSchedule T)
    (hη : ∀ t : Fin (T - 1), S.eta t ⟨t.1, by omega⟩ ≠ 0) (s : Fin (T - 1)) :
    (∀ t : Fin T, s.1 ≤ t.1 → inner ℝ (qTilde S s) (gTilde T t) = S.eta s t) ∧
    (∀ t : Fin (T - 1), s.1 ≤ t.1 → inner ℝ (qTilde S s) (xiVec T t) = 0) ∧
    inner ℝ (qTilde S s) (uTilde T hT) = 0 := by
  have hq w (hw : ∀ r : Fin (T - 1), r.1 < s.1 → inner ℝ (vTilde S r) w = 0) :
      inner ℝ (qTilde S s) w = ∑ k : Fin T, S.eta s k * w (gIdx T k) := by
    have h0 : (∑ r : Fin (T - 1), inner ℝ (S.beta s r • vTilde S r) w) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [real_inner_smul_left]; by_cases hrs : s.1 ≤ r.1
        · rw [S.beta_causal s r hrs, zero_mul]
        · rw [hw r (by omega), mul_zero]
    dsimp [qTilde]; rw [inner_add_left, sum_inner, sum_inner, h0, add_zero]
    simp [real_inner_smul_left, gTilde, EuclideanSpace.inner_single_left]
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, ?_⟩
  · rw [hq _ fun r hr ↦ by rw [real_inner_comm]; exact inner_gTilde_vTilde hT S hη (by omega)]
    simp [gTilde, gIdx_eq]
  · rw [hq _ fun r _ ↦ by simpa [xiVec, EuclideanSpace.inner_single_right] using
      (vTilde_coords hT S hη r).2.2.1 t (by omega)]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [xiVec, gIdx_ne_oIdx T k t]
  · rw [hq _ fun r _ ↦ by simpa [uTilde, EuclideanSpace.inner_single_right] using
      (vTilde_coords hT S hη r).2.2.2.2.1]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [uTilde, gIdx_ne_cIdx hT k]

private def strictScale (T : ℕ) : ℝ := 1 / (2 * Real.sqrt (2 * ((T - 1 : ℕ) : ℝ) + 1))
private def vecUStr {T : ℕ} (S : FixedSchedule T) (hT : 1 ≤ T) :
    Fin (2 * T) → EuclideanSpace ℝ (Fin (2 * T)) :=
  vecTriple T (gTilde T) (vTilde S) (uTilde T hT)
private def vecStr {T : ℕ} (S : FixedSchedule T) (hT : 1 ≤ T) :
    Fin (2 * T) → EuclideanSpace ℝ (Fin (2 * T)) := fun i ↦ strictScale T • vecUStr S hT i

private lemma GStr_posDef_and_props {T : ℕ} (hT : 1 ≤ T) (S : FixedSchedule T)
    (hη : ∀ t : Fin (T - 1), S.eta t ⟨t.1, by omega⟩ ≠ 0) :
    (Matrix.gram ℝ (vecStr S hT)).PosDef ∧ GramProps hT S (vecStr S hT) (1 / 4) 0 True := by
  have hvc := vTilde_coords hT S hη; have hqi := inner_qTilde_eq hT S hη
  have hli : LinearIndependent ℝ (vecUStr S hT) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hat j : (∑ t : Fin T, c (gIdx T t) * gTilde T t j) + (∑ r : Fin (T - 1), c (oIdx T r) *
        vTilde S r j) + c (cIdx T hT) * uTilde T hT j = 0 := by
      have h0 := congrArg (inner ℝ (EuclideanSpace.single j (1 : ℝ))) hc
      rw [inner_zero_right, inner_sum, sum_two_mul hT] at h0
      simpa [vecUStr, gIdx_vecTriple, oIdx_vecTriple, cIdx_vecTriple hT,
        real_inner_smul_right, EuclideanSpace.inner_single_left] using h0
    have hcomp : c (cIdx T hT) = 0 := by simpa [gTilde, uTilde, (gIdx_ne_cIdx hT _).symm,
      fun r ↦ (hvc r).2.2.2.2.1] using hat (cIdx T hT)
    have hoall (r : Fin (T - 1)) : c (oIdx T r) = 0 := by
      induction hn : T - 1 - r.1 using Nat.strong_induction_on generalizing r with
      | ind m ih =>
        have h2 : (∑ s : Fin (T - 1), c (oIdx T s) * vTilde S s (oIdx T r)) = c (oIdx T r) := by
          rw [Finset.sum_eq_single r (fun s _ hsr ↦ ?_) (by simp), (hvc r).2.2.2.2.2, mul_one]
          by_cases hlt : s.1 < r.1
          · rw [(hvc s).2.2.1 r hlt, mul_zero]
          · rw [ih (T - 1 - s.1) (by have := Fin.val_ne_of_ne hsr; omega) s rfl, zero_mul]
        simpa [gTilde, uTilde, hcomp, h2, (gIdx_ne_oIdx T _ r).symm, oIdx_ne_cIdx hT r] using
          hat (oIdx T r)
    have hgrad t : c (gIdx T t) = 0 := by
      simpa [hoall, hcomp, uTilde, gIdx_ne_cIdx hT t, gTilde, gIdx_eq] using hat (gIdx T t)
    intro i; by_cases hi1 : i.1 < T; · exact hgrad ⟨i.1, hi1⟩
    · by_cases hi2 : i.1 < 2 * T - 1
      · exact (show i = oIdx T ⟨i.1 - T, by omega⟩ from
          Fin.ext (by dsimp [oIdx]; omega)) ▸ hoall _
      · exact (show i = cIdx T hT from Fin.ext (by dsimp [cIdx]; omega)) ▸ hcomp
  have hself (s : Fin (T - 1)) : inner ℝ (qTilde S s) (vTilde S s) < 0 ∧ ∀ k : Fin (s.1 + 1),
      inner ℝ (qTilde S s) (vTilde S s) < inner ℝ (qTilde S s) (sPar S s k) := by
    obtain ⟨π, υ, _, _, hmin, _, hv⟩ := vTilde_spec S hη s
    have hlt_m : inner ℝ (qTilde S s) (vTilde S s) < inner ℝ (qTilde S s) (sPar S s π) := by
      have hdiag : inner ℝ (qTilde S s) (vTilde S s) =
          υ * inner ℝ (qTilde S s) (sPar S s π) - |S.eta s ⟨s.1, by omega⟩| := by
        rw [hv, inner_sub_right, inner_add_right, real_inner_smul_right, (hqi s).2.1 s le_rfl,
          add_zero, real_inner_smul_right, (hqi s).1 ⟨s.1, by omega⟩ le_rfl]
        dsimp [strictDiagSign]; split_ifs with h
        · rw [one_mul, abs_of_pos h]
        · rw [abs_of_nonpos (le_of_not_gt h)]; ring
      have := abs_pos.mpr (hη s)
      linarith [show υ * inner ℝ (qTilde S s) (sPar S s π) = inner ℝ (qTilde S s) (sPar S s π) +
        (1 - υ) * (-inner ℝ (qTilde S s) (sPar S s π)) by ring]
    exact ⟨hlt_m.trans_le (by simpa [sPar] using hmin 0), fun k ↦ hlt_m.trans_le (hmin k)⟩
  have hvr (r s : Fin (T - 1)) : r ≠ s →
      inner ℝ (qTilde S s) (vTilde S s) < inner ℝ (qTilde S s) (vTilde S r) := by
    induction hn : r.1 using Nat.strong_induction_on generalizing r with
    | ind n ih =>
      subst hn; intro hrs; rcases lt_trichotomy r.1 s.1 with hlt | heq | hgt
      · simpa [sPar] using (hself s).2 ⟨r.1 + 1, by omega⟩
      · exact absurd (Fin.ext heq) hrs
      · obtain ⟨πt, υt, hυt0, hυt1, _, _, hvt⟩ := vTilde_spec S hη r
        have hlep : inner ℝ (qTilde S s) (vTilde S s) ≤ inner ℝ (qTilde S s) (sPar S r πt) := by
          dsimp [sPar]; split_ifs with hπ0
          · rw [inner_zero_right]; exact (hself s).1.le
          · let p' : Fin (T - 1) := ⟨πt.1 - 1, by have := πt.2; omega⟩
            by_cases hπs : p' = s; · rw [show (⟨πt.1 - 1, _⟩ : Fin (T - 1)) = s from hπs]
            · exact (ih p'.1 (by have := πt.2; dsimp [p']; omega) p' rfl hπs).le
        have hqv :
            inner ℝ (qTilde S s) (vTilde S r) = υt * inner ℝ (qTilde S s) (sPar S r πt) := by
          rw [hvt, inner_sub_right, inner_add_right, real_inner_smul_right, (hqi s).2.1 r hgt.le,
            add_zero, real_inner_smul_right, (hqi s).1 ⟨r.1, by omega⟩ hgt.le,
            S.eta_causal s ⟨r.1, by omega⟩ hgt, mul_zero, sub_zero]
        rw [hqv]; have hneg := (hself s).1
        exact (by nlinarith : inner ℝ (qTilde S s) (vTilde S s) <
          υt * inner ℝ (qTilde S s) (vTilde S s)).trans_le
          (mul_le_mul_of_nonneg_left hlep (by linarith))
  have hstrict (s : Fin (T - 1)) (j : Fin (T + 1)) (hne : j.1 ≠ s.1 + 1) :
      inner ℝ (qTilde S s) (vTilde S s) < inner ℝ (qTilde S s) (vertOf (vecUStr S hT) hT j) := by
    dsimp [vertOf, vecUStr]; split_ifs with h0 hTlt
    · rw [inner_zero_right]; exact (hself s).1
    · rw [oIdx_vecTriple]; exact hvr ⟨j.1 - 1, by omega⟩ s (fun h ↦ hne (by
        have := congrArg Fin.val h; dsimp at this; omega))
    · rw [cIdx_vecTriple hT, (hqi s).2.2]; exact (hself s).1
  have hdist_unscaled (i j : Fin (T + 1)) : ‖vertOf (vecUStr S hT) hT i -
      vertOf (vecUStr S hT) hT j‖ ^ 2 ≤ 2 * ((T - 1 : ℕ) : ℝ) + 1 := by
    have hb (k : Fin (T + 1)) : let w := vertOf (vecUStr S hT) hT k
        (∀ t : Fin T, T - 1 ≤ t.1 → w (gIdx T t) = 0) ∧
        (∀ (t : Fin T) (ht : t.1 < T - 1), 0 ≤ (-strictDiagSign S ⟨t.1, ht⟩) * w (gIdx T t) ∧
          (-strictDiagSign S ⟨t.1, ht⟩) * w (gIdx T t) ≤ 1) ∧
        (∀ s : Fin (T - 1), 0 ≤ w (oIdx T s) ∧ w (oIdx T s) ≤ 1) ∧
        (0 ≤ w (cIdx T hT) ∧ w (cIdx T hT) ≤ 1) := by
      dsimp [vertOf, vecUStr]; split_ifs
      · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ by simp, fun _ ↦ by simp, by simp⟩
      · rw [oIdx_vecTriple]; have hx := hvc ⟨k.1 - 1, by omega⟩
        exact ⟨fun t ht ↦ hx.1 t (by omega), hx.2.1, hx.2.2.2.1, by rw [hx.2.2.2.2.1]; norm_num⟩
      · rw [cIdx_vecTriple hT]; refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun s ↦ ?_, ?_⟩ <;>
          simp [uTilde, gIdx_ne_cIdx hT, oIdx_ne_cIdx hT]
    let d := vertOf (vecUStr S hT) hT i - vertOf (vecUStr S hT) hT j
    have hg_le t (ht : t.1 < T - 1) : d (gIdx T t) ^ 2 ≤ 1 := by
      let s := -strictDiagSign S ⟨t.1, ht⟩
      have hs2 : s ^ 2 = 1 := by dsimp [s, strictDiagSign]; split_ifs <;> norm_num
      rw [show d (gIdx T t) ^ 2 = (s * vertOf (vecUStr S hT) hT i (gIdx T t) -
          s * vertOf (vecUStr S hT) hT j (gIdx T t)) ^ 2 by
        rw [← mul_sub, mul_pow, hs2, one_mul]; rfl]
      nlinarith [(hb i).2.1 t ht, (hb j).2.1 t ht]
    rw [EuclideanSpace.real_norm_sq_eq, sum_two_mul hT]
    obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
    have h1 : (∑ t : Fin (m + 1), d (gIdx (m + 1) t) ^ 2) ≤ (m : ℝ) := by
      rw [Fin.sum_univ_castSucc, show d (gIdx (m + 1) (Fin.last m)) = 0 by
        simp [d, (hb i).1 (Fin.last m) (by simp), (hb j).1 (Fin.last m) (by simp)],
        zero_pow two_ne_zero, add_zero]
      exact (Finset.sum_le_sum fun t _ ↦ hg_le t.castSucc (by simp)).trans (by simp)
    have h2 : (∑ r : Fin (m + 1 - 1), d (oIdx (m + 1) r) ^ 2) ≤ (m : ℝ) :=
      (Finset.sum_le_sum fun r _ ↦ by
        change (vertOf (vecUStr S hT) hT i (oIdx (m + 1) r) -
          vertOf (vecUStr S hT) hT j (oIdx (m + 1) r)) ^ 2 ≤ 1
        nlinarith [(hb i).2.2.1 r, (hb j).2.2.1 r]).trans (by simp)
    have h3 : d (cIdx (m + 1) hT) ^ 2 ≤ 1 := by
      change (vertOf (vecUStr S hT) hT i (cIdx (m + 1) hT) -
        vertOf (vecUStr S hT) hT j (cIdx (m + 1) hT)) ^ 2 ≤ 1
      nlinarith [(hb i).2.2.2, (hb j).2.2.2]
    change (∑ t : Fin (m + 1), d (gIdx (m + 1) t) ^ 2) +
      (∑ r : Fin (m + 1 - 1), d (oIdx (m + 1) r) ^ 2) + d (cIdx (m + 1) hT) ^ 2 ≤ _
    simp only [Nat.add_sub_cancel]; linarith
  let ρ := strictScale T; have hρpos : 0 < ρ := by dsimp [ρ, strictScale]; positivity
  have hg_vec t : vecStr S hT (gIdx T t) = ρ • gTilde T t :=
    congrArg (ρ • ·) (gIdx_vecTriple _ _ _ t)
  have ho_vec r : vecStr S hT (oIdx T r) = ρ • vTilde S r :=
    congrArg (ρ • ·) (oIdx_vecTriple _ _ _ r)
  have hvert j : vertOf (vecStr S hT) hT j = ρ • vertOf (vecUStr S hT) hT j := by
    dsimp [vertOf, vecStr]; split_ifs <;> first | simp | rfl
  have hqlt (s : Fin (T - 1)) (j : Fin (T + 1)) (hne : j.1 ≠ s.1 + 1) :
      inner ℝ (qOf S (vecStr S hT) s) (vertOf (vecStr S hT) hT ⟨s.1 + 1, by omega⟩) <
        inner ℝ (qOf S (vecStr S hT) s) (vertOf (vecStr S hT) hT j) := by
    rw [show qOf S (vecStr S hT) s = ρ • qTilde S s by
        rw [qOf]; simp_rw [hg_vec, ho_vec, smul_comm _ ρ, ← Finset.smul_sum, ← smul_add]; rfl,
      hvert, hvert, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, vertOf_out, vecUStr, oIdx_vecTriple]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hstrict s j hne) hρpos) hρpos
  refine ⟨Matrix.posDef_gram_iff_linearIndependent.mpr (hli.units_smul fun _ ↦
      Units.mk0 _ (by dsimp [strictScale]; positivity)), fun t ↦ ?_, fun i j ↦ ?_,
      fun s j ↦ ?_, fun _ ↦ hqlt, ?_⟩
  · have h1 : (1 : ℝ) ≤ Real.sqrt (2 * ((T - 1 : ℕ) : ℝ) + 1) := Real.sqrt_one.symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ (T - 1 : ℕ) by positivity]))
    have hρle : ρ ≤ 1 / 2 := by
      dsimp [ρ, strictScale]; rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    simpa [hg_vec, norm_smul, Real.norm_of_nonneg hρpos.le, gTilde] using hρle.trans (by norm_num)
  · have hρsq : ρ ^ 2 = 1 / (4 * (2 * ((T - 1 : ℕ) : ℝ) + 1)) := by
      dsimp [ρ, strictScale]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hvert i, hvert j, ← smul_sub, norm_smul, Real.norm_of_nonneg hρpos.le, mul_pow, hρsq]
    have hden : (0 : ℝ) < 2 * ((T - 1 : ℕ) : ℝ) + 1 := by positivity
    exact (mul_le_mul_of_nonneg_left (hdist_unscaled i j) (by positivity)).trans_eq
      (by field_simp)
  · by_cases hne : j.1 = s.1 + 1; · rw [show j = ⟨s.1 + 1, by omega⟩ from Fin.ext hne]
    · exact (hqlt s j hne).le
  · refine le_of_eq (Eq.symm (Finset.sum_eq_zero fun t _ ↦ ?_))
    rw [dOf]; simp_rw [ho_vec, smul_comm _ ρ, ← Finset.smul_sum]
    rw [hg_vec, show vecStr S hT (cIdx T hT) = ρ • uTilde T hT from
        congrArg (ρ • ·) (cIdx_vecTriple hT _ _ _),
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, inner_sum, show inner ℝ (gTilde T t) (uTilde T hT) = 0 by
        simp [gTilde, uTilde, EuclideanSpace.inner_single_left, gIdx_ne_cIdx hT t],
      Finset.sum_eq_zero fun s _ ↦ by
        rw [real_inner_smul_right]; by_cases hts : t.1 ≤ s.1
        · rw [S.gamma_causal t s hts, zero_mul]
        · rw [inner_gTilde_vTilde hT S hη (by omega), mul_zero]]; ring

end StrictZeroObjectiveWitness

section ChainGramWitness

private def vecCh {T : ℕ} (S : FixedSchedule T) :
    Fin (2 * T) → EuclideanSpace ℝ (Fin (1 * (T - 1) + 1)) :=
  vecTriple T (pathGradient T 1 1 1)
    (S.runOutputs 0 (pathGradient T 1 1 1) (leastIndexVertexLMO (1 * (T - 1) + 1) 1))
    (pathVertex (1 * (T - 1) + 1) 1 ⟨1 * (T - 1) + 1, Nat.lt_succ_self _⟩)

private lemma runOutputs_chain_idx_le {T : ℕ} (S : FixedSchedule T) (r : Fin (T - 1)) :
    ∃ idx : Fin ((1 * (T - 1) + 1) + 1), idx.1 ≤ r.1 + 1 ∧
      S.runOutputs 0 (pathGradient T 1 1 1) (leastIndexVertexLMO (1 * (T - 1) + 1) 1) r =
        pathVertex (1 * (T - 1) + 1) 1 idx := by
  let M := 1 * (T - 1) + 1; let g := pathGradient T 1 1 1; let ora := leastIndexVertexLMO M 1
  induction hn : r.1 using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    subst hn; refine ⟨leastMinVertexIdx M 1 (S.runQuery 0 g ora r),
      leastMinVertexIdx_le_of_const_tail M 1 (S.runQuery 0 g ora r) r.1 (by dsimp [M]; omega)
        fun j hj ↦ ?_, by rw [S.runOutputs_apply]; exact leastIndexVertexLMO_eq M 1 _⟩
    rw [S.runQuery_def, inner_add_left, inner_add_left, sum_inner, sum_inner, sum_inner,
      sum_inner]; congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_left]; by_cases hrs : r.1 < s.1
      · rw [S.eta_causal r s hrs, zero_mul, zero_mul]
      · dsimp [g]; rw [inner_pathGradient_pathVertex zero_lt_one,
          inner_pathGradient_pathVertex zero_lt_one,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 * s.1 < j.1) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by change 1 * s.1 < r.1 + 1; omega) h)]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [sub_zero, real_inner_smul_left, real_inner_smul_left]; by_cases hrs : r.1 ≤ s.1
      · rw [S.beta_causal r s hrs, zero_mul, zero_mul]
      · obtain ⟨idx, _, hvs⟩ := ih s.1 (by omega) s rfl; rw [hvs]
        rcases eq_or_lt_of_le (Nat.zero_le idx.1) with h0 | hpos
        · simp [show idx = 0 from Fin.ext h0.symm, pathVertex_zero]
        · rw [inner_pathVertex_of_lt 1 hpos (by omega),
            inner_pathVertex_of_lt 1 hpos (by change idx.1 < r.1 + 1; omega)]

private lemma GCh_posSemidef_and_props {T : ℕ} (hT : 1 ≤ T) (S : FixedSchedule T) :
    (Matrix.gram ℝ (vecCh S)).PosSemidef ∧
    GramProps hT S (vecCh S) 1 ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) ^ ((3 : ℝ) / 4)) False := by
  let M := 1 * (T - 1) + 1; have hM : 1 ≤ M := by dsimp [M]; omega
  have hg t : vecCh S (gIdx T t) = pathGradient T 1 1 1 t := gIdx_vecTriple _ _ _ t
  have ho r : vecCh S (oIdx T r) =
      S.runOutputs 0 (pathGradient T 1 1 1) (leastIndexVertexLMO M 1) r := oIdx_vecTriple _ _ _ r
  have hc : vecCh S (cIdx T hT) = pathVertex M 1 ⟨M, Nat.lt_succ_self M⟩ :=
    cIdx_vecTriple hT _ _ _
  have hvmem j : vertOf (vecCh S) hT j ∈ pathDomain M 1 := by
    dsimp [vertOf]; split_ifs
    · exact subset_convexHull ℝ _ ⟨0, pathVertex_zero M 1⟩
    · rw [ho]; obtain ⟨idx, _, hidx⟩ := runOutputs_chain_idx_le S ⟨j.1 - 1, by omega⟩
      rw [hidx]; exact subset_convexHull ℝ _ ⟨idx, rfl⟩
    · rw [hc]; exact subset_convexHull ℝ _ ⟨⟨M, Nat.lt_succ_self M⟩, rfl⟩
  refine ⟨Matrix.posSemidef_gram ℝ (vecCh S), fun t ↦ ?_, fun i j ↦ ?_, fun s j ↦ ?_,
      fun h ↦ False.elim h, ?_⟩
  · rw [hg]; exact isAdmissibleGradientSeq_pathGradient T 1 zero_le_one zero_lt_one t
  · have hle1 : ‖vertOf (vecCh S) hT i - vertOf (vecCh S) hT j‖ ≤ 1 := by
      rw [← dist_eq_norm, ← diam_pathDomain hM zero_le_one]
      exact Metric.dist_le_diam_of_mem
        (isAdmissibleDomain_pathDomain hM zero_le_one).2.1.isBounded (hvmem i) (hvmem j)
    nlinarith [norm_nonneg (vertOf (vecCh S) hT i - vertOf (vecCh S) hT j)]
  · rw [show qOf S (vecCh S) s = S.runQuery 0 (pathGradient T 1 1 1) (leastIndexVertexLMO M 1) s
        by rw [qOf, S.runQuery_def]; simp only [hg, ho, sub_zero],
      vertOf_out, ho, S.runOutputs_apply]
    exact (isExactLMO_leastIndexVertexLMO M 1).le _ (hvmem j)
  · have hterm t : inner ℝ (vecCh S (gIdx T t)) (dOf S (vecCh S) t - vecCh S (cIdx T hT)) =
        pathGap M 1 1 := by
      rw [hg, dOf, inner_sub_right, inner_sum, Finset.sum_eq_zero (fun r _ ↦ by
        rw [real_inner_smul_right, ho]; by_cases htr : t.1 ≤ r.1
        · rw [S.gamma_causal t r htr, zero_mul]
        · obtain ⟨_, _, hreq⟩ := runOutputs_chain_idx_le S r
          rw [hreq, inner_pathGradient_pathVertex zero_lt_one,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]),
        hc, inner_pathGradient_pathVertex zero_lt_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by change 1 * t.1 < 1 * (T - 1) + 1; omega) h),
        zero_sub, neg_neg]
    have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pathGap_def, one_mul,
      show (M : ℝ) = (T : ℝ) by exact_mod_cast (by dsimp [M]; omega : M = T)]
    rw [mul_comm (T : ℝ), show ((3 : ℝ) / 4) = -(1 / 4 : ℝ) + 1 by norm_num, Real.rpow_add hTp,
      Real.rpow_one, ← mul_assoc, ← Real.mul_rpow (by norm_num) hTp.le]

end ChainGramWitness

section MixingAndMainTheorem

private lemma strict_min_on_convexHull_of_finite {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Finite ι] (p : ι → E) (q : E) (i₀ : ι)
    (hstrict : ∀ i : ι, i ≠ i₀ → inner ℝ q (p i₀) < inner ℝ q (p i)) :
    ∀ x ∈ convexHull ℝ (Set.range p), x ≠ p i₀ → inner ℝ q (p i₀) < inner ℝ q x := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι; intro x hx hne
  rw [show Set.range p = ↑(Finset.univ.image p) by simp, Finset.mem_convexHull'] at hx
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  have hmem0 : p i₀ ∈ Finset.univ.image p := Finset.mem_image_of_mem p (Finset.mem_univ i₀)
  obtain ⟨y₀, hy₀_mem, hy₀_ne, hy₀_pos⟩ : ∃ y ∈ Finset.univ.image p, y ≠ p i₀ ∧ 0 < w y := by
    by_contra hall; push Not at hall
    have hwz := fun y hy hyn ↦ le_antisymm (hall y hy hyn) (hw0 y hy)
    exact hne (by rw [← hwx, Finset.sum_eq_single (p i₀) (fun y hy hyn ↦ by
      rw [hwz y hy hyn, zero_smul]) (fun hm ↦ absurd hmem0 hm), show w (p i₀) = 1 from by
        rw [← hw1, Finset.sum_eq_single (p i₀) hwz (fun hm ↦ absurd hmem0 hm)], one_smul])
  obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hy₀_mem
  have hlt := Finset.sum_lt_sum (fun y hy ↦ mul_le_mul_of_nonneg_left (by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; by_cases hi : i = i₀
    · subst hi; exact le_rfl
    · exact (hstrict i hi).le) (hw0 y hy))
    ⟨p i₁, hy₀_mem, mul_lt_mul_of_pos_left (hstrict i₁ fun h ↦ hy₀_ne (congrArg p h)) hy₀_pos⟩
  rw [← Finset.sum_mul, hw1, one_mul] at hlt; rw [← hwx, inner_sum]
  simp_rw [real_inner_smul_right]; exact hlt

private lemma strict_minimizer_normalized {T : ℕ} (hT : 1 ≤ T) (S : FixedSchedule T)
    (hη : ∀ t : Fin (T - 1), S.eta t ⟨t.1, by omega⟩ ≠ 0) :
    ∃ (C₀ : Set (EuclideanSpace ℝ (Fin (2 * T + 1))))
      (g₀ : Fin T → EuclideanSpace ℝ (Fin (2 * T + 1))),
      IsAdmissibleDomain 1 C₀ ∧ Metric.diam C₀ = 1 ∧
      (0 : EuclideanSpace ℝ (Fin (2 * T + 1))) ∈ C₀ ∧ IsAdmissibleGradientSeq 1 g₀ ∧
      ∀ (oracle : EuclideanSpace ℝ (Fin (2 * T + 1)) → EuclideanSpace ℝ (Fin (2 * T + 1))),
        IsExactLMO C₀ oracle →
        (3 / 4 : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 4) ≤ regret g₀ (S.runDecision 0 g₀ oracle) C₀ ∧
        ∀ t : Fin (T - 1), ∀ v ∈ C₀,
          (∀ w ∈ C₀, inner ℝ (S.runQuery 0 g₀ oracle t) v ≤
            inner ℝ (S.runQuery 0 g₀ oracle t) w) →
          v = oracle (S.runQuery 0 g₀ oracle t) := by
  let ω : ℝ := 1 / 10; have ⟨hω0, hω1⟩ : 0 < ω ∧ 0 < 1 - ω := by norm_num [ω]
  obtain ⟨hCh_psd, hCh_gp⟩ := GCh_posSemidef_and_props hT S
  obtain ⟨hStr_pd, hStr_gp⟩ := GStr_posDef_and_props hT S hη
  let L := (Matrix.PosDef.posSemidef_add (hCh_psd.smul hω1.le)
    (hStr_pd.smul hω0)).posSemidef.choleskyLower
  let vecMix : Fin (2 * T) → EuclideanSpace ℝ (Fin (2 * T)) := fun i ↦ WithLp.toLp 2 (L · i)
  have hmix_gp := gramProps_mix hT S hω0 hω1 (by
    ext i j; rw [Matrix.gram_apply, PiLp.inner_apply,
      show (∑ k : Fin (2 * T), inner ℝ (vecMix i k) (vecMix j k)) = (Lᵀ * L) i j by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
          simp [vecMix, Matrix.transpose_apply, mul_comm],
      Matrix.PosSemidef.transpose_choleskyLower_mul_self]) hCh_gp hStr_gp
  have hobj_mix : (3 / 4 : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 4) ≤
      ∑ t : Fin T, inner ℝ (vecMix (gIdx T t)) (dOf S vecMix t - vecMix (cIdx T hT)) := by
    have hlt : (3 / 4 : ℝ) * (2 : ℝ) ^ ((1 / 4 : ℝ)) < 9 / 10 := lt_of_pow_lt_pow_left₀ 4
      (by norm_num) (by rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num)]; norm_num)
    have hc : (3 / 4 : ℝ) ≤ (1 - ω) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), show (1 - ω) * ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ =
        (9 / 10 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) by dsimp [ω]; ring, le_div_iff₀ (by positivity)]
      exact hlt.le
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
      (by simpa [mul_assoc] using hmix_gp.2.2.2.2)
  let emb : EuclideanSpace ℝ (Fin (2 * T)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * T + 1)) :=
    { toFun x := WithLp.toLp 2 (Fin.snoc x 0)
      map_add' x y := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      map_smul' c x := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      norm_map' x := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]; simp }
  let χ : ℝ := (Finset.univ : Finset (Fin (T + 1))).sup' ⟨0, Finset.mem_univ _⟩
    fun j ↦ ‖vertOf vecMix hT j‖ ^ 2
  have hχ_lt : χ < 1 := (Finset.sup'_le _ _ fun j _ ↦ by
    simpa [vertOf, sub_zero] using hmix_gp.2.1 j 0).trans_lt (by norm_num [ω])
  let pPlus : EuclideanSpace ℝ (Fin (2 * T + 1)) :=
    Real.sqrt (1 - χ) • EuclideanSpace.single (Fin.last (2 * T)) 1
  let verts : Fin (T + 2) → EuclideanSpace ℝ (Fin (2 * T + 1)) := fun k ↦
    if hk : k.1 < T + 1 then emb (vertOf vecMix hT ⟨k.1, hk⟩) else pPlus
  let C₀ : Set (EuclideanSpace ℝ (Fin (2 * T + 1))) := convexHull ℝ (Set.range verts)
  let g₀ : Fin T → EuclideanSpace ℝ (Fin (2 * T + 1)) := fun t ↦ emb (vecMix (gIdx T t))
  have hp_orth x : inner ℝ (emb x) pPlus = 0 := by
    simp [pPlus, emb, real_inner_smul_right, EuclideanSpace.inner_single_right]
  have hnorm_pPlus (x : EuclideanSpace ℝ (Fin (2 * T))) :
      ‖emb x - pPlus‖ ^ 2 = ‖x‖ ^ 2 + (1 - χ) := by
    have hp_sq : ‖pPlus‖ ^ 2 = 1 - χ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by linarith), show ‖(EuclideanSpace.single (Fin.last (2 * T)) 1 :
          EuclideanSpace ℝ (Fin (2 * T + 1)))‖ ^ 2 = 1 by simp, mul_one]
    rw [norm_sub_sq_real, emb.norm_map, hp_sq, hp_orth, mul_zero, sub_zero]
  have hC₀_diam : Metric.diam C₀ = 1 := by
    dsimp [C₀]; rw [convexHull_diam]
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one ?_) ?_
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩; rw [dist_eq_norm]
      have hsq : ‖verts k₁ - verts k₂‖ ^ 2 ≤ 1 := by
        dsimp [verts]; split_ifs with hk1 hk2 hk2'
        · rw [← map_sub, emb.norm_map]; exact (hmix_gp.2.1 _ _).trans (by norm_num [ω])
        · rw [hnorm_pPlus]; linarith [Finset.le_sup' (fun j : Fin (T + 1) ↦
            ‖vertOf vecMix hT j‖ ^ 2) (Finset.mem_univ ⟨k₁.1, hk1⟩)]
        · rw [← neg_sub, norm_neg, hnorm_pPlus]; linarith [Finset.le_sup' (fun j : Fin (T + 1) ↦
            ‖vertOf vecMix hT j‖ ^ 2) (Finset.mem_univ ⟨k₂.1, hk2'⟩)]
        · simp
      nlinarith [norm_nonneg (verts k₁ - verts k₂)]
    · obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup'
        (⟨0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (T + 1))).Nonempty)
        (fun j ↦ ‖vertOf vecMix hT j‖ ^ 2)
      have hsq : ‖verts ⟨jmax.1, by omega⟩ - verts ⟨T + 1, by omega⟩‖ ^ 2 = 1 := by
        simp only [verts, jmax.2, ↓reduceDIte, show ¬ (⟨T + 1, by omega⟩ : Fin (T + 2)).1 <
          T + 1 by dsimp; omega]
        rw [hnorm_pPlus]; change ‖vertOf vecMix hT jmax‖ ^ 2 + (1 - χ) = 1; linarith [hjmax]
      rw [← show dist (verts ⟨jmax.1, by omega⟩) (verts ⟨T + 1, by omega⟩) = 1 by
        rw [dist_eq_norm]; nlinarith [norm_nonneg (verts ⟨jmax.1, by omega⟩ -
          verts ⟨T + 1, by omega⟩)]]
      exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
        ⟨⟨jmax.1, by omega⟩, rfl⟩ ⟨⟨T + 1, by omega⟩, rfl⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin (2 * T + 1))) ∈ C₀ :=
    subset_convexHull ℝ _ ⟨0, by simp [verts, vertOf]⟩
  have hC₀_adm : IsAdmissibleDomain 1 C₀ :=
    ⟨⟨0, h0_mem⟩, (Set.finite_range _).isCompact_convexHull ℝ, convex_convexHull ℝ _, hC₀_diam.le⟩
  have hvo (s : Fin (T - 1)) : verts ⟨s.1 + 1, by omega⟩ = emb (vecMix (oIdx T s)) := by
    have h1 : (⟨s.1 + 1, by omega⟩ : Fin (T + 2)).1 < T + 1 := by dsimp; omega
    simp only [verts, h1, ↓reduceDIte]; exact congrArg emb (vertOf_out vecMix hT s)
  have hmin_pt (s : Fin (T - 1)) {q : EuclideanSpace ℝ (Fin (2 * T + 1))}
      (hq : q = emb (qOf S vecMix s)) v (hvC : v ∈ C₀)
      (hvmin : ∀ w ∈ C₀, inner ℝ q v ≤ inner ℝ q w) : v = emb (vecMix (oIdx T s)) := by
    by_contra hne
    have hstrict (k : Fin (T + 2)) (hk : k ≠ ⟨s.1 + 1, by omega⟩) :
        inner ℝ q (verts ⟨s.1 + 1, by omega⟩) < inner ℝ q (verts k) := by
      rw [hq, hvo s]; dsimp [verts]; split_ifs with hkt
      · rw [emb.inner_map_map, emb.inner_map_map]
        simpa [vertOf_out] using hmix_gp.2.2.2.1 trivial s ⟨k.1, hkt⟩ (fun e ↦ hk (Fin.ext e))
      · rw [hp_orth, emb.inner_map_map]
        have h0 := hmix_gp.2.2.2.1 trivial s 0 (by dsimp; omega)
        rwa [vertOf_out, show vertOf vecMix hT 0 = 0 by simp [vertOf], inner_zero_right] at h0
    have hlt := strict_min_on_convexHull_of_finite verts q ⟨s.1 + 1, by omega⟩ hstrict v hvC
      (by rwa [hvo s])
    rw [hvo s] at hlt; linarith [hvmin _ (subset_convexHull ℝ _ ⟨⟨s.1 + 1, by omega⟩, hvo s⟩)]
  refine ⟨C₀, g₀, hC₀_adm, hC₀_diam, h0_mem, fun t ↦ by
      dsimp [g₀]; rw [emb.norm_map]; exact hmix_gp.1 t, fun oracle hor ↦ ?_⟩
  have hq_of (s : Fin (T - 1)) (hprev : ∀ r : Fin (T - 1), r.1 < s.1 →
      S.runOutputs 0 g₀ oracle r = emb (vecMix (oIdx T r))) :
      S.runQuery 0 g₀ oracle s = emb (qOf S vecMix s) := by
    rw [S.runQuery_def, qOf, map_add, map_sum, map_sum]; congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ (map_smul emb _ _).symm
    · refine Finset.sum_congr rfl fun r _ ↦ ?_; by_cases hrs : s.1 ≤ r.1
      · rw [S.beta_causal s r hrs, zero_smul, zero_smul, map_zero]
      · rw [hprev r (by omega), sub_zero, map_smul]
  have hrun_out (s : Fin (T - 1)) : S.runOutputs 0 g₀ oracle s = emb (vecMix (oIdx T s)) := by
    induction hn : s.1 using Nat.strong_induction_on generalizing s with
    | ind m ih =>
      subst hn; rw [S.runOutputs_apply]; exact hmin_pt s
        (hq_of s (fun r hr ↦ ih r.1 (by omega) r rfl)) _ (hor.mem _) (fun _ hw ↦ hor.le _ hw)
  have hu_mem : emb (vecMix (cIdx T hT)) ∈ C₀ := subset_convexHull ℝ _ ⟨⟨T, by omega⟩, by
    have h1 : (⟨T, by omega⟩ : Fin (T + 2)).1 < T + 1 := by dsimp; omega
    simp only [verts, h1, ↓reduceDIte]; dsimp [vertOf]; split_ifs <;> first | rfl | omega⟩
  have hreg_eq : regretAgainst g₀ (S.runDecision 0 g₀ oracle) (emb (vecMix (cIdx T hT))) =
      ∑ t : Fin T, inner ℝ (vecMix (gIdx T t)) (dOf S vecMix t - vecMix (cIdx T hT)) := by
    rw [regretAgainst_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hdec : S.runDecision 0 g₀ oracle t = emb (dOf S vecMix t) := by
      rw [FixedSchedule.runDecision_def, zero_add, dOf, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hrun_out r, sub_zero, map_smul]
    rw [hdec, ← map_sub, show g₀ t = emb (vecMix (gIdx T t)) from rfl, emb.inner_map_map]
  refine ⟨hobj_mix.trans ((regretAgainst_le_regret g₀ _ hC₀_adm.2.1 hu_mem).trans_eq' hreg_eq),
    fun t v hvC hvmin ↦ (hmin_pt t (hq_of t (fun r _ ↦ hrun_out r)) v hvC hvmin).trans
      ((S.runOutputs_apply 0 g₀ oracle t).symm.trans (hrun_out t)).symm⟩

/-- **Corollary `\ref{cor-strict}` (Unique minimizers for fixed schedules)**:
For any horizon `T ≥ 1`, Lipschitz and diameter parameters `L, D > 0`, and fixed schedule `S`
with nonzero diagonal gradient weights `η_{t,t} ≠ 0`, there exist an admissible domain `C` of
exact diameter `D` in `ℝ^{2T+1}`, an initial point `x₁ ∈ C`, and an `L`-bounded gradient
sequence `g` such that every exact linear minimization oracle achieves regret at least
`(3 / 4) * L * D * T^{3/4}` and has a unique minimizer in `C` at every issued query. -/
theorem strict_minimizer_lower_bound
    {T : ℕ} (hT : 1 ≤ T) {L D : ℝ} (hL : 0 < L) (hD : 0 < D)
    (S : FixedSchedule T) (hη : ∀ t : Fin (T - 1), S.eta t ⟨t.1, by omega⟩ ≠ 0) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin (2 * T + 1))))
      (x₁ : EuclideanSpace ℝ (Fin (2 * T + 1)))
      (g : Fin T → EuclideanSpace ℝ (Fin (2 * T + 1))),
      IsAdmissibleDomain D C ∧ Metric.diam C = D ∧ x₁ ∈ C ∧ IsAdmissibleGradientSeq L g ∧
      ∀ (oracle : EuclideanSpace ℝ (Fin (2 * T + 1)) → EuclideanSpace ℝ (Fin (2 * T + 1))),
        IsExactLMO C oracle →
        (3 / 4 : ℝ) * L * D * (T : ℝ) ^ ((3 : ℝ) / 4) ≤
          regret g (S.runDecision x₁ g oracle) C ∧
        ∀ t : Fin (T - 1), ∀ v ∈ C,
          (∀ w ∈ C, inner ℝ (S.runQuery x₁ g oracle t) v ≤
            inner ℝ (S.runQuery x₁ g oracle t) w) →
          v = oracle (S.runQuery x₁ g oracle t) := by
  let S' : FixedSchedule T := S.rescaleEta (L / D)
  obtain ⟨C₀, g₀, hC₀_adm, hC₀_diam, h0_mem, hg₀_adm, hmain₀⟩ := strict_minimizer_normalized hT S'
    (fun t ↦ by
      simp only [S', FixedSchedule.rescaleEta_eta]
      exact mul_ne_zero (div_pos hL hD).ne' (hη t))
  let C : Set (EuclideanSpace ℝ (Fin (2 * T + 1))) := D • C₀
  let g : Fin T → EuclideanSpace ℝ (Fin (2 * T + 1)) := fun t ↦ L • g₀ t
  have hC_diam : Metric.diam C = D := by
    dsimp [C]; rw [diam_smul₀, hC₀_diam, Real.norm_of_nonneg hD.le, mul_one]
  refine ⟨C, 0, g, ⟨⟨0, ⟨0, h0_mem, smul_zero D⟩⟩, hC₀_adm.2.1.image (continuous_const_smul D),
      hC₀_adm.2.2.1.linear_image (LinearMap.lsmul ℝ _ D), hC_diam.le⟩,
    hC_diam, ⟨0, h0_mem, smul_zero D⟩, fun t ↦ by
      dsimp [g]; rw [norm_smul, Real.norm_of_nonneg hL.le]
      exact (mul_le_mul_of_nonneg_left (hg₀_adm t) hL.le).trans_eq (mul_one L),
    fun oracle hor ↦ ?_⟩
  let oracle₀ : EuclideanSpace ℝ (Fin (2 * T + 1)) → EuclideanSpace ℝ (Fin (2 * T + 1)) :=
    fun q ↦ D⁻¹ • oracle (D • q)
  have hor₀ : IsExactLMO C₀ oracle₀ := fun q ↦ by
    obtain ⟨v₀, hv₀, hv_eq⟩ := hor.mem (D • q)
    refine ⟨by dsimp [oracle₀]; rwa [← hv_eq, smul_smul, inv_mul_cancel₀ hD.ne', one_smul],
      fun w hw ↦ ?_⟩
    have hle := hor.le (D • q) ⟨w, hw, rfl⟩
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right] at hle
    dsimp [oracle₀]; rw [real_inner_smul_right]
    exact (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hle hD)
      (inv_nonneg.mpr hD.le)).trans_eq (by field_simp [hD.ne'])
  obtain ⟨hreg₀, huniq₀⟩ := hmain₀ oracle₀ hor₀
  have hrun_out (s : Fin (T - 1)) : S.runOutputs 0 g oracle s = D • S'.runOutputs 0 g₀ oracle₀ s ∧
      S.runQuery 0 g oracle s = D • S'.runQuery 0 g₀ oracle₀ s := by
    induction hn : s.1 using Nat.strong_induction_on generalizing s with
    | ind m ih =>
      subst hn
      have hq : S.runQuery 0 g oracle s = D • S'.runQuery 0 g₀ oracle₀ s := by
        rw [S.runQuery_def, S'.runQuery_def, smul_add, Finset.smul_sum, Finset.smul_sum]; congr 1
        · refine Finset.sum_congr rfl fun t _ ↦ ?_; simp only [S', FixedSchedule.rescaleEta_eta,
            g]; rw [smul_smul, smul_smul]; congr 1; field_simp [hD.ne']
        · refine Finset.sum_congr rfl fun r _ ↦ ?_; by_cases hrs : s.1 ≤ r.1
          · rw [S.beta_causal s r hrs, S'.beta_causal s r hrs, zero_smul, zero_smul, smul_zero]
          · obtain ⟨hr_out, _⟩ := ih r.1 (by omega) r rfl
            simp only [S', FixedSchedule.rescaleEta_beta, sub_zero]; rw [hr_out, smul_comm]
      refine ⟨?_, hq⟩; rw [S.runOutputs_apply, S'.runOutputs_apply, hq]
      dsimp [oracle₀]; rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
  have hdec (t : Fin T) : S.runDecision 0 g oracle t = D • S'.runDecision 0 g₀ oracle₀ t := by
    rw [S.runDecision_def, S'.runDecision_def, zero_add, zero_add, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change S.gamma t r • (S.runOutputs 0 g oracle r - 0) =
      D • (S'.gamma t r • (S'.runOutputs 0 g₀ oracle₀ r - 0))
    rw [show S'.gamma t r = S.gamma t r from rfl, (hrun_out r).1, sub_zero, sub_zero, smul_comm]
  have hreg_eq : regret g (S.runDecision 0 g oracle) C =
      L * D * regret g₀ (S'.runDecision 0 g₀ oracle₀) C₀ := by
    have him : ((fun u ↦ ∑ t : Fin T, inner ℝ (g t) u) '' C) =
        (L * D) • ((fun u ↦ ∑ t : Fin T, inner ℝ (g₀ t) u) '' C₀) := by
      ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, C, g]
      constructor <;> rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩ <;> refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩ <;>
        simp only [real_inner_smul_left, real_inner_smul_right, ← Finset.mul_sum] <;> ring
    have hsum_eq : (∑ t : Fin T, inner ℝ (g t) (S.runDecision 0 g oracle t)) =
        (L * D) * ∑ t : Fin T, inner ℝ (g₀ t) (S'.runDecision 0 g₀ oracle₀ t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [g]; rw [hdec t, real_inner_smul_left, real_inner_smul_right]; ring
    rw [regret_def, regret_def, him, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul,
      hsum_eq]; ring
  refine ⟨by rw [hreg_eq]; nlinarith [mul_le_mul_of_nonneg_left hreg₀ (by positivity :
      0 ≤ L * D)], fun t v hv hvmin ↦ ?_⟩
  obtain ⟨v₀, hv₀, rfl⟩ := hv
  have hv₀_min w₀ (hw₀ : w₀ ∈ C₀) : inner ℝ (S'.runQuery 0 g₀ oracle₀ t) v₀ ≤
      inner ℝ (S'.runQuery 0 g₀ oracle₀ t) w₀ := by
    have hle := hvmin (D • w₀) ⟨w₀, hw₀, rfl⟩
    rw [(hrun_out t).2, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right] at hle
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hle hD) hD
  have hor_eq : oracle (S.runQuery 0 g oracle t) = D • oracle₀ (S'.runQuery 0 g₀ oracle₀ t) := by
    rw [(hrun_out t).2]; dsimp [oracle₀]; rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
  change D • v₀ = oracle (S.runQuery 0 g oracle t); rw [huniq₀ t v₀ hv₀ hv₀_min, ← hor_eq]

/-- The tuned online Frank--Wolfe schedule of Section `\ref{sec-strict}` satisfies the
recurrence `q_t = θ • ∑_{s ≤ t} g_s + (x_t - x₁)` and `x_{t+1} = (1 - σ) • x_t + σ • v_t`. -/
theorem tunedSchedule_recurrence {T : ℕ} {L D : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin (2 * T + 1))) (g : Fin T → EuclideanSpace ℝ (Fin (2 * T + 1)))
    (oracle : EuclideanSpace ℝ (Fin (2 * T + 1)) → EuclideanSpace ℝ (Fin (2 * T + 1))) :
    let S := tunedSchedule T L D
    (∀ t : Fin (T - 1),
      S.runQuery x₁ g oracle t =
        tunedTheta T L D • (∑ s : Fin T, if s.1 ≤ t.1 then g s else 0) +
          (S.runDecision x₁ g oracle ⟨t.1, by omega⟩ - x₁)) ∧
    (∀ t : Fin (T - 1),
      S.runDecision x₁ g oracle ⟨t.1 + 1, by omega⟩ =
        (1 - tunedSigma T) • S.runDecision x₁ g oracle ⟨t.1, by omega⟩ +
          tunedSigma T • S.runOutputs x₁ g oracle t) := by
  intro S; let σ := tunedSigma T; let v := S.runOutputs x₁ g oracle
  have hdec_diff (t : Fin T) : S.runDecision x₁ g oracle t - x₁ = ∑ s : Fin (T - 1),
      if s.1 < t.1 then (σ * (1 - σ) ^ (t.1 - 1 - s.1)) • (v s - x₁) else 0 := by
    rw [FixedSchedule.runDecision_def, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; change (S.gamma t s) • (v s - x₁) = _
    rw [show S.gamma t s = if s.1 < t.1 then σ * (1 - σ) ^ (t.1 - 1 - s.1) else 0 from rfl]
    split_ifs <;> simp
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [FixedSchedule.runQuery_def, hdec_diff ⟨t.1, by omega⟩, Finset.smul_sum]; congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_; change (S.eta t s) • g s = _
      rw [show S.eta t s = if s.1 ≤ t.1 then tunedTheta T L D else 0 from rfl]; split_ifs <;> simp
    · refine Finset.sum_congr rfl fun s _ ↦ ?_; change (S.beta t s) • (v s - x₁) = _
      rw [show S.beta t s = if s.1 < t.1 then σ * (1 - σ) ^ (t.1 - 1 - s.1) else 0 from rfl]
      split_ifs <;> simp
  · have hsplit : S.runDecision x₁ g oracle ⟨t.1 + 1, by omega⟩ - x₁ =
        (1 - σ) • (S.runDecision x₁ g oracle ⟨t.1, by omega⟩ - x₁) + σ • (v t - x₁) := by
      have ht_term (s : Fin (T - 1)) :
          (if s.1 < t.1 + 1 then (σ * (1 - σ) ^ (t.1 + 1 - 1 - s.1)) • (v s - x₁) else 0) =
          ((1 - σ) • if s.1 < t.1 then (σ * (1 - σ) ^ (t.1 - 1 - s.1)) • (v s - x₁) else 0) +
          (if s = t then σ • (v t - x₁) else 0) := by
        rcases lt_trichotomy s.1 t.1 with hst | heq | hgt
        · have hne : s ≠ t := fun h ↦ by subst h; omega
          simp only [show s.1 < t.1 + 1 by omega, ↓reduceIte, hst, hne, add_zero,
            show t.1 + 1 - 1 - s.1 = (t.1 - 1 - s.1) + 1 by omega, pow_succ', smul_smul]
          congr 1; ring
        · have : s = t := Fin.ext heq; subst this; simp
        · simp [show ¬ s.1 < t.1 + 1 by omega, show ¬ s.1 < t.1 by omega,
            show s ≠ t by intro h; subst h; omega]
      rw [hdec_diff ⟨t.1 + 1, by omega⟩, hdec_diff ⟨t.1, by omega⟩, Finset.smul_sum,
        Finset.sum_congr rfl fun s _ ↦ ht_term s, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ t (fun _ ↦ σ • (v t - x₁)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ t) h)]
    exact (eq_add_of_sub_eq' hsplit).trans (by simp only [smul_sub, sub_smul, one_smul]; abel)

/-- Application of Corollary `\ref{cor-strict}` to `tunedSchedule T L D`. -/
theorem tunedSchedule_strict_lower_bound {T : ℕ} (hT : 1 ≤ T)
    {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin (2 * T + 1))))
      (x₁ : EuclideanSpace ℝ (Fin (2 * T + 1)))
      (g : Fin T → EuclideanSpace ℝ (Fin (2 * T + 1))),
      IsAdmissibleDomain D C ∧ Metric.diam C = D ∧ x₁ ∈ C ∧ IsAdmissibleGradientSeq L g ∧
      ∀ (oracle : EuclideanSpace ℝ (Fin (2 * T + 1)) → EuclideanSpace ℝ (Fin (2 * T + 1))),
        IsExactLMO C oracle →
        (3 / 4 : ℝ) * L * D * (T : ℝ) ^ ((3 : ℝ) / 4) ≤
          regret g ((tunedSchedule T L D).runDecision x₁ g oracle) C ∧
        ∀ t : Fin (T - 1), ∀ v ∈ C,
          (∀ w ∈ C, inner ℝ ((tunedSchedule T L D).runQuery x₁ g oracle t) v ≤
            inner ℝ ((tunedSchedule T L D).runQuery x₁ g oracle t) w) →
          v = oracle ((tunedSchedule T L D).runQuery x₁ g oracle t) :=
  strict_minimizer_lower_bound hT hL hD (tunedSchedule T L D)
    (tunedSchedule_eta_diag_ne_zero hT hL hD)

end MixingAndMainTheorem

end Papers.arxiv_2609_38375
