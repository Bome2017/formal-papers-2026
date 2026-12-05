module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quaternionic Coordinates, Vertex Sets, and Binary Polyhedral Group Structure on $S^3$

This module formalizes the quaternionic coordinate system on $\mathbb{H}$ (`Quaternion ℝ`), the
explicit unit-sphere vertex sets `v8`, `v16Plus`, `v16Minus`, `v16`, `v24`, `v24Dual`, and `v48`,
the `trialityIndex` coset homomorphism on `v24`, the index-2 coset laws in `v48`, and the inner
product spectrum on `v24` under standard Lean axioms. Edge graphs and dual 16-cell geodesic
compounds are formalized in `Papers.«arxiv-2602.06095».PolytopeCompounds`.

## Main declarations

* `Papers.«arxiv-2602.06095».qi`, `Papers.«arxiv-2602.06095».qj`, `Papers.«arxiv-2602.06095».qk`,
  `Papers.«arxiv-2602.06095».quatBasis`: standard imaginary quaternion units and orthonormal basis
  of $\mathbb{H}$.
* `Papers.«arxiv-2602.06095».omegaQuat`, `Papers.«arxiv-2602.06095».dualShift`: three-fold Hurwitz
  unit $\omega = \frac{1}{2}(1 + \mathbf{i} + \mathbf{j} + \mathbf{k})$ and four-fold duality shift
  $\frac{1}{\sqrt{2}}(1 + \mathbf{i})$.
* `Papers.«arxiv-2602.06095».star_eq_two_mul_re_sub`,
  `Papers.«arxiv-2602.06095».sq_eq_neg_one_iff_re_eq_zero_and_norm_eq_one`: quaternionic conjugate
  formula $\overline{q} = 2\,\mathrm{re}(q) - q$ and characterization of imaginary unit quaternions
  by $q^2 = -1$.
* `Papers.«arxiv-2602.06095».v8`, `Papers.«arxiv-2602.06095».v16Plus`,
  `Papers.«arxiv-2602.06095».v16Minus`, `Papers.«arxiv-2602.06095».v16`,
  `Papers.«arxiv-2602.06095».v24`, `Papers.«arxiv-2602.06095».v24Dual`,
  `Papers.«arxiv-2602.06095».v48`: explicit vertex `Finset`s on the unit sphere $S^3 \subset
  \mathbb{H}$.
* `Papers.«arxiv-2602.06095».trialityIndex`: $\mathbb{Z}/3\mathbb{Z}$-valued group homomorphism on
  `v24` classifying its normal 16-cell subgroup `v8` and cosets `v16Plus`, `v16Minus`, negated
  under conjugation by `v24Dual`.
* `Papers.«arxiv-2602.06095».inner_mem_spectrum_of_mem_v24`,
  `Papers.«arxiv-2602.06095».abs_inner_eq_half_iff`: inner product spectrum $\{-1, -1/2, 0, 1/2,
  1\}$ on `v24` and coset characterizations.

## Source correspondence

* `4DLO_bridges.tex`, lines 100, 185–208, 238, 258, 265–271 in
  `arXiv:2602.06095v1`.

-/

public section

open scoped Quaternion InnerProductSpace

namespace Papers.arxiv_2602_06095

/-! ### Quaternion Units, Imaginary Square Law, and Special Elements -/

/-- The first imaginary quaternion unit $\mathbf{i} = \langle 0, 1, 0, 0 \rangle$ in
$\mathbb{H}$. -/
def qi : ℍ := ⟨0, 1, 0, 0⟩

/-- The second imaginary quaternion unit $\mathbf{j} = \langle 0, 0, 1, 0 \rangle$ in
$\mathbb{H}$. -/
def qj : ℍ := ⟨0, 0, 1, 0⟩

/-- The third imaginary quaternion unit $\mathbf{k} = \langle 0, 0, 0, 1 \rangle$ in
$\mathbb{H}$. -/
def qk : ℍ := ⟨0, 0, 0, 1⟩

/-- The standard orthonormal basis $(1, \mathbf{i}, \mathbf{j}, \mathbf{k})$ of $\mathbb{H}$
indexed by `Fin 4`. -/
def quatBasis : Fin 4 → ℍ := ![1, qi, qj, qk]

/-- The Hurwitz unit $\omega = \frac{1}{2}(1 + \mathbf{i} + \mathbf{j} + \mathbf{k}) \in
\mathbb{H}$ generating a three-fold coset cycle on the 24-cell. -/
noncomputable def omegaQuat : ℍ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

/-- The unit quaternion $\frac{1}{\sqrt{2}}(1 + \mathbf{i}) \in \mathbb{H}$ mapping the vertex-down
24-cell to its dual cell-down 24-cell by left or right multiplication. -/
noncomputable def dualShift : ℍ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0⟩

theorem qi_def : qi = ⟨0, 1, 0, 0⟩ := by rfl
theorem qj_def : qj = ⟨0, 0, 1, 0⟩ := by rfl
theorem qk_def : qk = ⟨0, 0, 0, 1⟩ := by rfl
theorem quatBasis_def : quatBasis = ![1, qi, qj, qk] := by rfl
theorem omegaQuat_def : omegaQuat = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by rfl
theorem dualShift_def : dualShift = ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0⟩ := by rfl

@[simp, grind =] theorem re_qi : qi.re = 0 := by rfl
@[simp, grind =] theorem imI_qi : qi.imI = 1 := by rfl
@[simp, grind =] theorem imJ_qi : qi.imJ = 0 := by rfl
@[simp, grind =] theorem imK_qi : qi.imK = 0 := by rfl
@[simp, grind =] theorem re_qj : qj.re = 0 := by rfl
@[simp, grind =] theorem imI_qj : qj.imI = 0 := by rfl
@[simp, grind =] theorem imJ_qj : qj.imJ = 1 := by rfl
@[simp, grind =] theorem imK_qj : qj.imK = 0 := by rfl
@[simp, grind =] theorem re_qk : qk.re = 0 := by rfl
@[simp, grind =] theorem imI_qk : qk.imI = 0 := by rfl
@[simp, grind =] theorem imJ_qk : qk.imJ = 0 := by rfl
@[simp, grind =] theorem imK_qk : qk.imK = 1 := by rfl

@[simp, grind =] theorem star_qi : star qi = -qi := by ext <;> simp
@[simp, grind =] theorem star_qj : star qj = -qj := by ext <;> simp
@[simp, grind =] theorem star_qk : star qk = -qk := by ext <;> simp
@[simp, grind =] theorem qi_mul_qi : qi * qi = -1 := by ext <;> simp
@[simp, grind =] theorem qj_mul_qj : qj * qj = -1 := by ext <;> simp
@[simp, grind =] theorem qk_mul_qk : qk * qk = -1 := by ext <;> simp
@[simp, grind =] theorem qi_sq : qi ^ 2 = -1 := by rw [sq, qi_mul_qi]
@[simp, grind =] theorem qj_sq : qj ^ 2 = -1 := by rw [sq, qj_mul_qj]
@[simp, grind =] theorem qk_sq : qk ^ 2 = -1 := by rw [sq, qk_mul_qk]
@[simp, grind =] theorem qi_mul_qj : qi * qj = qk := by ext <;> simp
@[simp, grind =] theorem qj_mul_qi : qj * qi = -qk := by ext <;> simp
@[simp, grind =] theorem qj_mul_qk : qj * qk = qi := by ext <;> simp
@[simp, grind =] theorem qk_mul_qj : qk * qj = -qi := by ext <;> simp
@[simp, grind =] theorem qk_mul_qi : qk * qi = qj := by ext <;> simp
@[simp, grind =] theorem qi_mul_qk : qi * qk = -qj := by ext <;> simp

@[simp, grind =] theorem normSq_qi : Quaternion.normSq qi = 1 := by simp [Quaternion.normSq_def']
@[simp, grind =] theorem normSq_qj : Quaternion.normSq qj = 1 := by simp [Quaternion.normSq_def']
@[simp, grind =] theorem normSq_qk : Quaternion.normSq qk = 1 := by simp [Quaternion.normSq_def']

private lemma norm_eq_one_of_normSq_eq_one {q : ℍ} (h : Quaternion.normSq q = 1) : ‖q‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, h, Real.sqrt_one]

@[simp, grind =] theorem norm_qi : ‖qi‖ = 1 := norm_eq_one_of_normSq_eq_one normSq_qi
@[simp, grind =] theorem norm_qj : ‖qj‖ = 1 := norm_eq_one_of_normSq_eq_one normSq_qj
@[simp, grind =] theorem norm_qk : ‖qk‖ = 1 := norm_eq_one_of_normSq_eq_one normSq_qk
@[simp, grind =] theorem quatBasis_zero : quatBasis 0 = 1 := by rfl
@[simp, grind =] theorem quatBasis_one : quatBasis 1 = qi := by rfl
@[simp, grind =] theorem quatBasis_two : quatBasis 2 = qj := by rfl
@[simp, grind =] theorem quatBasis_three : quatBasis 3 = qk := by rfl

@[simp, grind =] theorem normSq_quatBasis (a : Fin 4) : Quaternion.normSq (quatBasis a) = 1 := by
  fin_cases a <;> simp

@[simp, grind =] theorem norm_quatBasis (a : Fin 4) : ‖quatBasis a‖ = 1 :=
  norm_eq_one_of_normSq_eq_one (normSq_quatBasis a)

/-- The standard quaternion basis $(1, \mathbf{i}, \mathbf{j}, \mathbf{k})$ is orthonormal with
respect to the real inner product on $\mathbb{H}$. -/
@[simp, grind =] theorem inner_quatBasis (a b : Fin 4) :
    ⟪quatBasis a, quatBasis b⟫_ℝ = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [Quaternion.inner_def]

/-- The basis indexing `quatBasis : Fin 4 → ℍ` is injective. -/
theorem quatBasis_injective : Function.Injective quatBasis := by
  intro a b hab
  have h : ⟪quatBasis a, quatBasis b⟫_ℝ = 1 := by simp [hab]
  rw [inner_quatBasis] at h
  split_ifs at h with heq
  · exact heq
  · norm_num at h

@[simp, grind =] theorem re_omegaQuat : omegaQuat.re = 1 / 2 := by rfl
@[simp, grind =] theorem imI_omegaQuat : omegaQuat.imI = 1 / 2 := by rfl
@[simp, grind =] theorem imJ_omegaQuat : omegaQuat.imJ = 1 / 2 := by rfl
@[simp, grind =] theorem imK_omegaQuat : omegaQuat.imK = 1 / 2 := by rfl

/-- Decomposition of `omegaQuat` in the basis $(1, \mathbf{i}, \mathbf{j}, \mathbf{k})$. -/
theorem omegaQuat_eq_smul : omegaQuat = (1 / 2 : ℝ) • (1 + qi + qj + qk) := by ext <;> simp

@[simp, grind =] theorem normSq_omegaQuat : Quaternion.normSq omegaQuat = 1 := by
  rw [Quaternion.normSq_def']; norm_num

@[simp, grind =] theorem norm_omegaQuat : ‖omegaQuat‖ = 1 :=
  norm_eq_one_of_normSq_eq_one normSq_omegaQuat

/-- Coordinate formula for $\omega^2 = \frac{1}{2}(-1 + \mathbf{i} + \mathbf{j} + \mathbf{k})$. -/
theorem omegaQuat_sq : omegaQuat ^ 2 = ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
  rw [sq]; ext <;> simp <;> norm_num

/-- The Hurwitz unit $\omega$ satisfies $\omega^3 = -1$, representing a three-fold rotation in
$\mathrm{SO}(3)$. -/
@[simp, grind =] theorem omegaQuat_pow_three : omegaQuat ^ 3 = -1 := by
  rw [pow_succ, omegaQuat_sq]; ext <;> simp <;> norm_num

@[simp, grind =] theorem re_dualShift : dualShift.re = 1 / Real.sqrt 2 := by rfl
@[simp, grind =] theorem imI_dualShift : dualShift.imI = 1 / Real.sqrt 2 := by rfl
@[simp, grind =] theorem imJ_dualShift : dualShift.imJ = 0 := by rfl
@[simp, grind =] theorem imK_dualShift : dualShift.imK = 0 := by rfl

/-- Decomposition of `dualShift` as $\frac{1}{\sqrt{2}}(1 + \mathbf{i})$. -/
theorem dualShift_eq_smul : dualShift = (1 / Real.sqrt 2) • (1 + qi) := by ext <;> simp

@[simp, grind =] theorem normSq_dualShift : Quaternion.normSq dualShift = 1 := by
  rw [Quaternion.normSq_def']
  simp only [re_dualShift, imI_dualShift, imJ_dualShift, imK_dualShift, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

@[simp, grind =] theorem norm_dualShift : ‖dualShift‖ = 1 :=
  norm_eq_one_of_normSq_eq_one normSq_dualShift

theorem dualShift_ne_zero : dualShift ≠ 0 := by
  intro h; have hn := norm_dualShift; simp [h] at hn

/-- Squaring `dualShift` yields the imaginary unit `qi`. -/
@[simp, grind =] theorem dualShift_sq : dualShift ^ 2 = qi := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [sq]; ext <;> simp [one_div, h2]; norm_num

/-- Conjugation on $\mathbb{H}$ satisfies $\overline{q} = 2\,\mathrm{re}(q) - q$. -/
theorem star_eq_two_mul_re_sub (q : ℍ) : star q = ((2 * q.re : ℝ) : ℍ) - q :=
  Quaternion.star_eq_two_re_sub q

/-- A quaternion satisfies $q^2 = -1$ if and only if it is purely imaginary ($\mathrm{re}(q) = 0$)
and has unit norm ($\|q\| = 1$). -/
theorem sq_eq_neg_one_iff_re_eq_zero_and_norm_eq_one (q : ℍ) :
    q ^ 2 = -1 ↔ q.re = 0 ∧ ‖q‖ = 1 := by
  constructor
  · intro h
    have hn2 : ‖q‖ * ‖q‖ = 1 := by rw [← norm_mul, ← sq, h, norm_neg, norm_one]
    have hn : ‖q‖ = 1 := by nlinarith [norm_nonneg q]
    have hnsq : Quaternion.normSq q = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hn, mul_one]
    exact ⟨by rw [← Quaternion.sq_eq_neg_normSq, hnsq, Quaternion.coe_one, h], hn⟩
  · rintro ⟨hre, hn⟩
    have hnsq : Quaternion.normSq q = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hn, mul_one]
    have hsq : q ^ 2 = -((Quaternion.normSq q : ℝ) : ℍ) := Quaternion.sq_eq_neg_normSq.mpr hre
    simpa [hnsq] using hsq

/-! ### Vertex `Finset`s on the Unit Hypersphere -/

private def signReal (b : Bool) : ℝ := if b then -1 else 1
private noncomputable def halfSign (b : Bool) : ℝ := if b then -1 / 2 else 1 / 2

private lemma halfSign_inj : Function.Injective halfSign := by
  intro a b h; cases a <;> cases b <;> simp [halfSign] at h ⊢ <;> norm_num at h

private def v8Map (p : Bool × Fin 4) : ℍ := signReal p.1 • quatBasis p.2

private lemma v8Map_injective : Function.Injective v8Map := by
  rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
  have hip : ⟪v8Map (b₁, i₁), quatBasis i₂⟫_ℝ = ⟪v8Map (b₂, i₂), quatBasis i₂⟫_ℝ := by rw [h]
  simp only [v8Map, real_inner_smul_left, inner_quatBasis, ↓reduceIte, mul_one] at hip
  by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceIte, mul_one] at hip
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> simp [signReal] at hip ⊢ <;> norm_num at hip
    subst hb; rfl
  · simp only [hi, ↓reduceIte, mul_zero] at hip; cases b₂ <;> simp [signReal] at hip

private noncomputable def v16Map (f : Fin 4 → Bool) : ℍ :=
  ⟨halfSign (f 0), halfSign (f 1), halfSign (f 2), halfSign (f 3)⟩

private lemma v16Map_injective : Function.Injective v16Map := by
  intro f g h; rw [QuaternionAlgebra.ext_iff] at h; ext i; fin_cases i
  exacts [halfSign_inj h.1, halfSign_inj h.2.1, halfSign_inj h.2.2.1, halfSign_inj h.2.2.2]

private def signParity (f : Fin 4 → Bool) : Bool := xor (xor (f 0) (f 1)) (xor (f 2) (f 3))
private def dualPairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2
private lemma card_dualPairs : dualPairs.card = 6 := by decide

private noncomputable def v24DualMap (x : {p : Fin 4 × Fin 4 // p ∈ dualPairs} × Bool × Bool) : ℍ :=
  (1 / Real.sqrt 2) •
    (signReal x.2.1 • quatBasis x.1.1.1 + signReal x.2.2 • quatBasis x.1.1.2)

private lemma v24DualMap_injective : Function.Injective v24DualMap := by
  rintro ⟨⟨⟨a₁, b₁⟩, h₁⟩, s₁, t₁⟩ ⟨⟨⟨a₂, b₂⟩, h₂⟩, s₂, t₂⟩ heq
  have ha₁b₁ : a₁ < b₁ := (Finset.mem_filter.mp h₁).2
  have ha₂b₂ : a₂ < b₂ := (Finset.mem_filter.mp h₂).2
  have hne₁ : a₁ ≠ b₁ := ne_of_lt ha₁b₁
  have hne₂ : a₂ ≠ b₂ := ne_of_lt ha₂b₂
  have hproj (c : Fin 4) :
      signReal s₁ * (if a₁ = c then 1 else 0) + signReal t₁ * (if b₁ = c then 1 else 0) =
      signReal s₂ * (if a₂ = c then 1 else 0) + signReal t₂ * (if b₂ = c then 1 else 0) := by
    have hc : ⟪v24DualMap ⟨⟨⟨a₁, b₁⟩, h₁⟩, s₁, t₁⟩, quatBasis c⟫_ℝ =
        ⟪v24DualMap ⟨⟨⟨a₂, b₂⟩, h₂⟩, s₂, t₂⟩, quatBasis c⟫_ℝ := by rw [heq]
    simp only [v24DualMap, real_inner_smul_left, inner_add_left, inner_quatBasis] at hc
    exact mul_left_cancel₀ (by positivity) hc
  have hsupp (c : Fin 4) : (c = a₁ ∨ c = b₁) ↔ (c = a₂ ∨ c = b₂) := by
    have hp := hproj c; constructor <;> intro hm <;> by_contra hnot <;> push Not at hnot
    · simp only [Ne.symm hnot.1, Ne.symm hnot.2, ↓reduceIte, mul_zero, add_zero] at hp
      rcases hm with rfl | rfl
      · simp only [↓reduceIte, mul_one, hne₁.symm, mul_zero, add_zero] at hp
        cases s₁ <;> simp [signReal] at hp
      · simp only [hne₁, ↓reduceIte, mul_zero, zero_add, mul_one] at hp
        cases t₁ <;> simp [signReal] at hp
    · simp only [Ne.symm hnot.1, Ne.symm hnot.2, ↓reduceIte, mul_zero, add_zero] at hp
      rcases hm with rfl | rfl
      · simp only [↓reduceIte, mul_one, hne₂.symm, mul_zero, add_zero] at hp
        cases s₂ <;> simp [signReal] at hp
      · simp only [hne₂, ↓reduceIte, mul_zero, zero_add, mul_one] at hp
        cases t₂ <;> simp [signReal] at hp
  have ha_eq : a₁ = a₂ := by
    rcases (hsupp a₁).mp (Or.inl rfl) with h1 | h1
    · exact h1
    · rcases (hsupp a₂).mpr (Or.inl rfl) with h2 | h2
      · exact h2.symm
      · exfalso; exact lt_asymm (h1 ▸ ha₂b₂) (h2 ▸ ha₁b₁)
  have hb_eq : b₁ = b₂ := by
    rcases (hsupp b₁).mp (Or.inr rfl) with h1 | h1
    · exfalso; exact ne_of_gt ha₁b₁ (h1.trans ha_eq.symm)
    · exact h1
  subst ha_eq hb_eq
  have hp_a := hproj a₁; simp only [↓reduceIte, mul_one, hne₁.symm, mul_zero, add_zero] at hp_a
  have hs : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp [signReal] at hp_a ⊢ <;> norm_num at hp_a
  have hp_b := hproj b₁; simp only [hne₁, ↓reduceIte, mul_zero, zero_add, mul_one] at hp_b
  have ht : t₁ = t₂ := by cases t₁ <;> cases t₂ <;> simp [signReal] at hp_b ⊢ <;> norm_num at hp_b
  subst hs ht; rfl

/-- The 8 vertices $\{\pm 1, \pm \mathbf{i}, \pm \mathbf{j}, \pm \mathbf{k}\}$ of the vertex-down
16-cell (the quaternion group $Q_8$). -/
noncomputable def v8 : Finset ℍ := by classical exact Finset.univ.image v8Map

/-- The 8 even-sign vertices of the cell-down tesseract $\frac{1}{2}(\pm 1 \pm \mathbf{i} \pm
\mathbf{j} \pm \mathbf{k})$ having an even number of minus signs. -/
noncomputable def v16Plus : Finset ℍ :=
  by classical exact (Finset.univ.filter fun f : Fin 4 → Bool => signParity f = false).image v16Map

/-- The 8 odd-sign vertices of the cell-down tesseract $\frac{1}{2}(\pm 1 \pm \mathbf{i} \pm
\mathbf{j} \pm \mathbf{k})$ having an odd number of minus signs. -/
noncomputable def v16Minus : Finset ℍ :=
  by classical exact (Finset.univ.filter fun f : Fin 4 → Bool => signParity f = true).image v16Map

/-- The 16 vertices $\frac{1}{2}(\pm 1 \pm \mathbf{i} \pm \mathbf{j} \pm \mathbf{k})$ of the
cell-down tesseract, equal to `v16Plus ∪ v16Minus`. -/
noncomputable def v16 : Finset ℍ := by classical exact v16Plus ∪ v16Minus

/-- The 24 vertices `v16 ∪ v8` of the vertex-down 24-cell (the binary tetrahedral group $T^*$). -/
noncomputable def v24 : Finset ℍ := by classical exact v16 ∪ v8

/-- The 24 vertices $\frac{1}{\sqrt{2}}(\pm e_a \pm e_b)$ ($a \neq b$) of the cell-down dual
24-cell. -/
noncomputable def v24Dual : Finset ℍ := by classical exact Finset.univ.image v24DualMap

/-- The 48 vertices `v24 ∪ v24Dual` of the compound of two dual 24-cells (the binary octahedral
group $O^*$). -/
noncomputable def v48 : Finset ℍ := by classical exact v24 ∪ v24Dual

theorem v16_def : v16 = (by classical exact v16Plus ∪ v16Minus) := by rfl
theorem v24_def : v24 = (by classical exact v16 ∪ v8) := by rfl
theorem v48_def : v48 = (by classical exact v24 ∪ v24Dual) := by rfl

/-- Membership characterization for the 8-element vertex-down 16-cell `v8`. -/
theorem mem_v8_iff (q : ℍ) :
    q ∈ v8 ↔ q = 1 ∨ q = -1 ∨ q = qi ∨ q = -qi ∨ q = qj ∨ q = -qj ∨ q = qk ∨ q = -qk := by
  classical
  simp only [v8, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨b, i, rfl⟩; cases b <;> fin_cases i <;> simp [v8Map, signReal]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨false, 0, by simp [v8Map, signReal]⟩, ⟨true, 0, by simp [v8Map, signReal]⟩,
      ⟨false, 1, by simp [v8Map, signReal]⟩, ⟨true, 1, by simp [v8Map, signReal]⟩,
      ⟨false, 2, by simp [v8Map, signReal]⟩, ⟨true, 2, by simp [v8Map, signReal]⟩,
      ⟨false, 3, by simp [v8Map, signReal]⟩, ⟨true, 3, by simp [v8Map, signReal]⟩]

@[simp] theorem one_mem_v8 : (1 : ℍ) ∈ v8 := (mem_v8_iff 1).mpr (Or.inl rfl)
theorem neg_one_mem_v8 : (-1 : ℍ) ∈ v8 := (mem_v8_iff _).mpr (Or.inr (Or.inl rfl))
@[simp] theorem qi_mem_v8 : qi ∈ v8 := (mem_v8_iff _).mpr (Or.inr <| Or.inr <| Or.inl rfl)
theorem neg_qi_mem_v8 : -qi ∈ v8 := by simp [mem_v8_iff]
@[simp] theorem qj_mem_v8 : qj ∈ v8 := by simp [mem_v8_iff]
theorem neg_qj_mem_v8 : -qj ∈ v8 := by simp [mem_v8_iff]
@[simp] theorem qk_mem_v8 : qk ∈ v8 := by simp [mem_v8_iff]
theorem neg_qk_mem_v8 : -qk ∈ v8 := by simp [mem_v8_iff]

/-- Every basis element `quatBasis a` belongs to `v8`. -/
theorem quatBasis_mem_v8 (a : Fin 4) : quatBasis a ∈ v8 := by fin_cases a <;> simp [mem_v8_iff]
theorem neg_quatBasis_mem_v8 (a : Fin 4) : -quatBasis a ∈ v8 := by fin_cases a <;> simp [mem_v8_iff]

/-- Coordinate characterization of the 16-element cell-down tesseract `v16`. -/
theorem mem_v16_iff (q : ℍ) :
    q ∈ v16 ↔
      (q.re = 1 / 2 ∨ q.re = -1 / 2) ∧ (q.imI = 1 / 2 ∨ q.imI = -1 / 2) ∧
      (q.imJ = 1 / 2 ∨ q.imJ = -1 / 2) ∧ (q.imK = 1 / 2 ∨ q.imK = -1 / 2) := by
  classical
  have hunion : v16 = Finset.univ.image v16Map := by
    ext x; simp only [v16, v16Plus, v16Minus, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨by rintro (⟨f, _, rfl⟩ | ⟨f, _, rfl⟩) <;> exact ⟨f, rfl⟩,
      fun ⟨f, h⟩ => by cases hp : signParity f; exacts [Or.inl ⟨f, hp, h⟩, Or.inr ⟨f, hp, h⟩]⟩
  rw [hunion]; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
  · rintro ⟨f, rfl⟩
    have hc (b : Bool) : halfSign b = 1 / 2 ∨ halfSign b = -1 / 2 := by cases b <;> simp [halfSign]
    exact ⟨hc (f 0), hc (f 1), hc (f 2), hc (f 3)⟩
  · rintro ⟨h0, h1, h2, h3⟩
    have hcoord (x : ℝ) (hx : x = 1 / 2 ∨ x = -1 / 2) : halfSign (decide (x = -1 / 2)) = x := by
      rcases hx with rfl | rfl <;> norm_num [halfSign]
    refine ⟨![decide (q.re = -1 / 2), decide (q.imI = -1 / 2),
      decide (q.imJ = -1 / 2), decide (q.imK = -1 / 2)], ?_⟩
    ext; exacts [hcoord q.re h0, hcoord q.imI h1, hcoord q.imJ h2, hcoord q.imK h3]

private lemma prod_halfSign (f : Fin 4 → Bool) :
    halfSign (f 0) * halfSign (f 1) * halfSign (f 2) * halfSign (f 3) =
      if signParity f then -1 / 16 else 1 / 16 := by
  have : ∀ b0 b1 b2 b3 : Bool, halfSign b0 * halfSign b1 * halfSign b2 * halfSign b3 =
      if xor (xor b0 b1) (xor b2 b3) then -1 / 16 else 1 / 16 := by
    intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [halfSign] <;>
      norm_num
  exact this (f 0) (f 1) (f 2) (f 3)

/-- Membership in `v16Plus` is equivalent to lying in `v16` with positive coordinate product. -/
theorem mem_v16Plus_iff (q : ℍ) :
    q ∈ v16Plus ↔ q ∈ v16 ∧ 0 < q.re * q.imI * q.imJ * q.imK := by
  classical
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨f, hf, rfl⟩
    refine ⟨by rw [v16_def]; exact Finset.mem_union_left _ hq, ?_⟩
    change 0 < halfSign (f 0) * halfSign (f 1) * halfSign (f 2) * halfSign (f 3)
    rw [prod_halfSign, (Finset.mem_filter.mp hf).2]; norm_num
  · rintro ⟨hq, hpos⟩
    rw [v16_def, Finset.mem_union] at hq
    rcases hq with hp | hm; · exact hp
    rcases Finset.mem_image.mp hm with ⟨f, hf, rfl⟩
    change 0 < halfSign (f 0) * halfSign (f 1) * halfSign (f 2) * halfSign (f 3) at hpos
    rw [prod_halfSign, (Finset.mem_filter.mp hf).2] at hpos; norm_num at hpos

/-- Membership in `v16Minus` is equivalent to lying in `v16` with negative coordinate product. -/
theorem mem_v16Minus_iff (q : ℍ) :
    q ∈ v16Minus ↔ q ∈ v16 ∧ q.re * q.imI * q.imJ * q.imK < 0 := by
  classical
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨f, hf, rfl⟩
    refine ⟨by rw [v16_def]; exact Finset.mem_union_right _ hq, ?_⟩
    change halfSign (f 0) * halfSign (f 1) * halfSign (f 2) * halfSign (f 3) < 0
    rw [prod_halfSign, (Finset.mem_filter.mp hf).2]; norm_num
  · rintro ⟨hq, hneg⟩
    rw [v16_def, Finset.mem_union] at hq
    rcases hq with hp | hm
    · rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
      change halfSign (f 0) * halfSign (f 1) * halfSign (f 2) * halfSign (f 3) < 0 at hneg
      rw [prod_halfSign, (Finset.mem_filter.mp hf).2] at hneg; norm_num at hneg
    · exact hm

@[simp, grind =] theorem mem_v24_iff (q : ℍ) : q ∈ v24 ↔ q ∈ v16 ∨ q ∈ v8 := by classical simp [v24]
@[simp, grind =] theorem mem_v48_iff (q : ℍ) : q ∈ v48 ↔ q ∈ v24 ∨ q ∈ v24Dual := by
  classical simp [v48]

@[simp] theorem omegaQuat_mem_v16Plus : omegaQuat ∈ v16Plus := by
  rw [mem_v16Plus_iff, mem_v16_iff]; norm_num

@[simp] theorem omegaQuat_mem_v16 : omegaQuat ∈ v16 := by
  classical rw [v16_def]; exact Finset.mem_union_left _ omegaQuat_mem_v16Plus

theorem omegaQuat_mem_v24 : omegaQuat ∈ v24 := by simp [omegaQuat_mem_v16]

/-- Membership characterization for the dual cell-down 24-cell `v24Dual` as
$\frac{1}{\sqrt{2}}(\pm e_a \pm e_b)$ for distinct basis indices $a \neq b$. -/
theorem mem_v24Dual_iff (q : ℍ) :
    q ∈ v24Dual ↔ ∃ a b : Fin 4, a ≠ b ∧ ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      q = (1 / Real.sqrt 2) • (s₁ • quatBasis a + s₂ • quatBasis b) := by
  classical
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨⟨⟨⟨a, b⟩, hab⟩, b1, b2⟩, _, rfl⟩
    refine ⟨a, b, ne_of_lt (Finset.mem_filter.mp hab).2, signReal b1, signReal b2, ?_, ?_, rfl⟩
    · cases b1 <;> simp [signReal]
    · cases b2 <;> simp [signReal]
  · rintro ⟨a, b, hne, s₁, s₂, hs₁, hs₂, rfl⟩
    have hsign (s : ℝ) (hs : s = 1 ∨ s = -1) : ∃ flag : Bool, signReal flag = s := by
      rcases hs with rfl | rfl; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    obtain ⟨f1, rfl⟩ := hsign s₁ hs₁; obtain ⟨f2, rfl⟩ := hsign s₂ hs₂
    rw [v24Dual, Finset.mem_image]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, f1, f2⟩,
        Finset.mem_univ _, rfl⟩
    · refine ⟨⟨⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩, f2, f1⟩,
        Finset.mem_univ _, ?_⟩
      dsimp [v24DualMap]; rw [add_comm]

@[simp] theorem dualShift_mem_v24Dual : dualShift ∈ v24Dual := by
  rw [mem_v24Dual_iff]; refine ⟨0, 1, by decide, 1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
  simp [dualShift_eq_smul]

/-- Pairwise disjointness of the even and odd half-tesseracts `v16Plus` and `v16Minus`. -/
theorem disjoint_v16Plus_v16Minus : Disjoint v16Plus v16Minus := by
  rw [Finset.disjoint_left]; intro q hp hm
  linarith [((mem_v16Plus_iff q).mp hp).2, ((mem_v16Minus_iff q).mp hm).2]

/-- Pairwise disjointness of `v16` and `v8`. -/
theorem disjoint_v16_v8 : Disjoint v16 v8 := by
  rw [Finset.disjoint_left]; intro q h16 h8; have hre := ((mem_v16_iff q).mp h16).1
  rcases (mem_v8_iff q).mp h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at hre <;> norm_num at hre

private lemma inner_quatBasis_right (x : ℍ) (a : Fin 4) :
    ⟪x, quatBasis a⟫_ℝ = ![x.re, x.imI, x.imJ, x.imK] a := by
  fin_cases a <;> simp [Quaternion.inner_def]

/-- Pairwise disjointness of the vertex-down 24-cell `v24` and its dual `v24Dual`. -/
theorem disjoint_v24_v24Dual : Disjoint v24 v24Dual := by
  rw [Finset.disjoint_left]; intro q h24 hdual
  rcases (mem_v24Dual_iff q).mp hdual with ⟨a, b, hne, s₁, s₂, hs₁, hs₂, hq⟩
  have hip : ⟪q, quatBasis a⟫_ℝ = (1 / Real.sqrt 2) * s₁ := by
    rw [hq]; simp [real_inner_smul_left, inner_add_left, inner_quatBasis, hne.symm]
  have habs_s1 : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have habs_ip : |⟪q, quatBasis a⟫_ℝ| = 1 / Real.sqrt 2 := by
    rw [hip, abs_mul, habs_s1, mul_one, abs_of_pos (by positivity)]
  have hnot_rat : (1 / Real.sqrt 2 : ℝ) ≠ 0 ∧ (1 / Real.sqrt 2 : ℝ) ≠ 1 / 2 ∧
      (1 / Real.sqrt 2 : ℝ) ≠ 1 := by
    refine ⟨by positivity, ?_, ?_⟩ <;> intro heq <;> have hsq := congrArg (· ^ 2) heq <;>
      norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hcoord : |⟪q, quatBasis a⟫_ℝ| = 0 ∨ |⟪q, quatBasis a⟫_ℝ| = 1 / 2 ∨
      |⟪q, quatBasis a⟫_ℝ| = 1 := by
    rw [mem_v24_iff] at h24; rcases h24 with h16 | h8
    · rcases (mem_v16_iff q).mp h16 with ⟨h0, h1, h2, h3⟩; rw [inner_quatBasis_right]
      have hhalf (r : ℝ) (hr : r = 1 / 2 ∨ r = -1 / 2) : |r| = 1 / 2 := by
        rcases hr with rfl | rfl <;> norm_num
      fin_cases a
      · exact Or.inr (Or.inl (hhalf q.re h0))
      · exact Or.inr (Or.inl (hhalf q.imI h1))
      · exact Or.inr (Or.inl (hhalf q.imJ h2))
      · exact Or.inr (Or.inl (hhalf q.imK h3))
    · rw [inner_quatBasis_right]
      rcases (mem_v8_iff q).mp h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        fin_cases a <;> simp
  rw [habs_ip] at hcoord
  rcases hcoord with h | h | h; exacts [hnot_rat.1 h, hnot_rat.2.1 h, hnot_rat.2.2 h]

@[simp, grind =] theorem card_v8 : v8.card = 8 := by
  classical rw [v8, Finset.card_image_of_injective _ v8Map_injective, Finset.card_univ]; decide

@[simp, grind =] theorem card_v16Plus : v16Plus.card = 8 := by
  classical rw [v16Plus, Finset.card_image_of_injective _ v16Map_injective]; decide

@[simp, grind =] theorem card_v16Minus : v16Minus.card = 8 := by
  classical rw [v16Minus, Finset.card_image_of_injective _ v16Map_injective]; decide

@[simp, grind =] theorem card_v16 : v16.card = 16 := by
  classical
  rw [v16_def, Finset.card_union_of_disjoint disjoint_v16Plus_v16Minus, card_v16Plus, card_v16Minus]

@[simp, grind =] theorem card_v24 : v24.card = 24 := by
  classical rw [v24_def, Finset.card_union_of_disjoint disjoint_v16_v8, card_v16, card_v8]

@[simp, grind =] theorem card_v24Dual : v24Dual.card = 24 := by
  classical
  rw [v24Dual, Finset.card_image_of_injective _ v24DualMap_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, card_dualPairs]
  decide

@[simp, grind =] theorem card_v48 : v48.card = 48 := by
  classical rw [v48_def, Finset.card_union_of_disjoint disjoint_v24_v24Dual, card_v24, card_v24Dual]

/-- Every vertex of `v8` has unit squared norm. -/
theorem normSq_eq_one_of_mem_v8 {q : ℍ} (hq : q ∈ v8) : Quaternion.normSq q = 1 := by
  rcases (mem_v8_iff q).mp hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Every vertex of `v16` has unit squared norm. -/
theorem normSq_eq_one_of_mem_v16 {q : ℍ} (hq : q ∈ v16) : Quaternion.normSq q = 1 := by
  rcases (mem_v16_iff q).mp hq with ⟨h0, h1, h2, h3⟩; rw [Quaternion.normSq_def']
  have hsq (x : ℝ) (hx : x = 1 / 2 ∨ x = -1 / 2) : x ^ 2 = 1 / 4 := by
    rcases hx with rfl | rfl <;> norm_num
  rw [hsq _ h0, hsq _ h1, hsq _ h2, hsq _ h3]; norm_num

/-- Every vertex of `v24` has unit squared norm. -/
theorem normSq_eq_one_of_mem_v24 {q : ℍ} (hq : q ∈ v24) : Quaternion.normSq q = 1 :=
  (mem_v24_iff q).mp hq |>.elim normSq_eq_one_of_mem_v16 normSq_eq_one_of_mem_v8

/-- Every vertex of `v24Dual` has unit squared norm. -/
theorem normSq_eq_one_of_mem_v24Dual {q : ℍ} (hq : q ∈ v24Dual) : Quaternion.normSq q = 1 := by
  rcases (mem_v24Dual_iff q).mp hq with ⟨a, b, hne, s₁, s₂, hs₁, hs₂, rfl⟩
  rw [Quaternion.normSq_smul, Quaternion.normSq_add, Quaternion.normSq_smul, Quaternion.normSq_smul]
  have hs1_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs2_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have horth : (s₁ • quatBasis a * star (s₂ • quatBasis b)).re = 0 := by
    rw [← Quaternion.inner_def, real_inner_smul_left, real_inner_smul_right, inner_quatBasis]
    simp [hne]
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs1_sq, hs2_sq,
    normSq_quatBasis, normSq_quatBasis, horth]; norm_num

/-- Every vertex of `v48` has unit squared norm. -/
theorem normSq_eq_one_of_mem_v48 {q : ℍ} (hq : q ∈ v48) : Quaternion.normSq q = 1 :=
  (mem_v48_iff q).mp hq |>.elim normSq_eq_one_of_mem_v24 normSq_eq_one_of_mem_v24Dual

theorem norm_eq_one_of_mem_v8 {q : ℍ} (hq : q ∈ v8) : ‖q‖ = 1 :=
  norm_eq_one_of_normSq_eq_one (normSq_eq_one_of_mem_v8 hq)
theorem norm_eq_one_of_mem_v16Plus {q : ℍ} (hq : q ∈ v16Plus) : ‖q‖ = 1 :=
  norm_eq_one_of_normSq_eq_one (normSq_eq_one_of_mem_v16 ((mem_v16Plus_iff q).mp hq).1)
theorem norm_eq_one_of_mem_v16Minus {q : ℍ} (hq : q ∈ v16Minus) : ‖q‖ = 1 :=
  norm_eq_one_of_normSq_eq_one (normSq_eq_one_of_mem_v16 ((mem_v16Minus_iff q).mp hq).1)
theorem norm_eq_one_of_mem_v16 {q : ℍ} (hq : q ∈ v16) : ‖q‖ = 1 :=
  norm_eq_one_of_normSq_eq_one (normSq_eq_one_of_mem_v16 hq)
theorem norm_eq_one_of_mem_v24 {q : ℍ} (hq : q ∈ v24) : ‖q‖ = 1 :=
  norm_eq_one_of_normSq_eq_one (normSq_eq_one_of_mem_v24 hq)
theorem norm_eq_one_of_mem_v24Dual {q : ℍ} (hq : q ∈ v24Dual) : ‖q‖ = 1 :=
  norm_eq_one_of_normSq_eq_one (normSq_eq_one_of_mem_v24Dual hq)
theorem norm_eq_one_of_mem_v48 {q : ℍ} (hq : q ∈ v48) : ‖q‖ = 1 :=
  norm_eq_one_of_normSq_eq_one (normSq_eq_one_of_mem_v48 hq)

/-- Every vertex of `v48` lies on the unit hypersphere $S^3 = \mathrm{sphere}(0, 1) \subset
\mathbb{H}$. -/
theorem mem_sphere_of_mem_v48 {q : ℍ} (hq : q ∈ v48) : q ∈ Metric.sphere (0 : ℍ) 1 := by
  simp [norm_eq_one_of_mem_v48 hq]
theorem mem_sphere_of_mem_v24 {q : ℍ} (hq : q ∈ v24) : q ∈ Metric.sphere (0 : ℍ) 1 :=
  mem_sphere_of_mem_v48 ((mem_v48_iff q).mpr (Or.inl hq))
theorem mem_sphere_of_mem_v24Dual {q : ℍ} (hq : q ∈ v24Dual) : q ∈ Metric.sphere (0 : ℍ) 1 :=
  mem_sphere_of_mem_v48 ((mem_v48_iff q).mpr (Or.inr hq))

/-- For any unit quaternion in `v48`, its multiplicative inverse equals its conjugate `star q`. -/
theorem inv_eq_star_of_mem_v48 {q : ℍ} (hq : q ∈ v48) : q⁻¹ = star q := by
  rw [Quaternion.inv_def, normSq_eq_one_of_mem_v48 hq, inv_one, one_smul]
theorem inv_eq_star_of_mem_v24 {q : ℍ} (hq : q ∈ v24) : q⁻¹ = star q :=
  inv_eq_star_of_mem_v48 ((mem_v48_iff q).mpr (Or.inl hq))
theorem inv_eq_star_of_mem_v24Dual {q : ℍ} (hq : q ∈ v24Dual) : q⁻¹ = star q :=
  inv_eq_star_of_mem_v48 ((mem_v48_iff q).mpr (Or.inr hq))

@[simp, grind =] theorem neg_mem_v8_iff {q : ℍ} : -q ∈ v8 ↔ q ∈ v8 := by
  have haux {x : ℍ} (hx : x ∈ v8) : -x ∈ v8 := by
    rcases (mem_v8_iff x).mp hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mem_v8_iff]
  exact ⟨fun h => by simpa using haux h, haux⟩

@[simp, grind =] theorem neg_mem_v16_iff {q : ℍ} : -q ∈ v16 ↔ q ∈ v16 := by
  have haux {x : ℍ} (hx : x ∈ v16) : -x ∈ v16 := by
    rcases (mem_v16_iff x).mp hx with ⟨h0, h1, h2, h3⟩; rw [mem_v16_iff]
    have hn (r : ℝ) (hr : r = 1 / 2 ∨ r = -1 / 2) : -r = 1 / 2 ∨ -r = -1 / 2 := by
      rcases hr with rfl | rfl <;> norm_num
    exact ⟨hn _ h0, hn _ h1, hn _ h2, hn _ h3⟩
  exact ⟨fun h => by simpa using haux h, haux⟩

@[simp, grind =] theorem neg_mem_v16Plus_iff {q : ℍ} : -q ∈ v16Plus ↔ q ∈ v16Plus := by
  simp only [mem_v16Plus_iff, neg_mem_v16_iff, Quaternion.re_neg, Quaternion.imI_neg,
    Quaternion.imJ_neg, Quaternion.imK_neg]
  have hprod : -q.re * -q.imI * -q.imJ * -q.imK = q.re * q.imI * q.imJ * q.imK := by ring
  rw [hprod]

@[simp, grind =] theorem neg_mem_v16Minus_iff {q : ℍ} : -q ∈ v16Minus ↔ q ∈ v16Minus := by
  simp only [mem_v16Minus_iff, neg_mem_v16_iff, Quaternion.re_neg, Quaternion.imI_neg,
    Quaternion.imJ_neg, Quaternion.imK_neg]
  have hprod : -q.re * -q.imI * -q.imJ * -q.imK = q.re * q.imI * q.imJ * q.imK := by ring
  rw [hprod]

@[grind =] theorem neg_mem_v24_iff {q : ℍ} : -q ∈ v24 ↔ q ∈ v24 := by simp [mem_v24_iff]

@[simp, grind =] theorem neg_mem_v24Dual_iff {q : ℍ} : -q ∈ v24Dual ↔ q ∈ v24Dual := by
  have haux {x : ℍ} (hx : x ∈ v24Dual) : -x ∈ v24Dual := by
    rcases (mem_v24Dual_iff x).mp hx with ⟨a, b, hne, s₁, s₂, hs₁, hs₂, rfl⟩
    rw [mem_v24Dual_iff]; refine ⟨a, b, hne, -s₁, -s₂, ?_, ?_, ?_⟩
    · rcases hs₁ with rfl | rfl <;> norm_num
    · rcases hs₂ with rfl | rfl <;> norm_num
    · simp [neg_smul, smul_add, neg_add_rev, add_comm]
  exact ⟨fun h => by simpa using haux h, haux⟩

@[grind =] theorem neg_mem_v48_iff {q : ℍ} : -q ∈ v48 ↔ q ∈ v48 := by simp [mem_v48_iff]

private lemma sum_eq_zero_of_neg_closed {S : Finset ℍ} (hneg : ∀ q ∈ S, -q ∈ S) :
    ∑ q ∈ S, q = 0 := by
  have hbij : ∑ q ∈ S, -q = ∑ q ∈ S, q :=
    Finset.sum_bij (fun q _ => -q) (fun q hq => hneg q hq) (fun _ _ _ _ hab => neg_inj.mp hab)
      (fun b hb => ⟨-b, hneg b hb, neg_neg b⟩) (fun _ _ => rfl)
  rw [Finset.sum_neg_distrib] at hbij
  have htwo : (2 : ℝ) • ∑ q ∈ S, q = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero.mp hbij]
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

@[simp, grind =] theorem sum_v8 : ∑ q ∈ v8, q = 0 :=
  sum_eq_zero_of_neg_closed fun _ => neg_mem_v8_iff.mpr
@[simp, grind =] theorem sum_v16Plus : ∑ q ∈ v16Plus, q = 0 :=
  sum_eq_zero_of_neg_closed fun _ => neg_mem_v16Plus_iff.mpr
@[simp, grind =] theorem sum_v16Minus : ∑ q ∈ v16Minus, q = 0 :=
  sum_eq_zero_of_neg_closed fun _ => neg_mem_v16Minus_iff.mpr
@[simp, grind =] theorem sum_v16 : ∑ q ∈ v16, q = 0 :=
  sum_eq_zero_of_neg_closed fun _ => neg_mem_v16_iff.mpr
@[simp, grind =] theorem sum_v24 : ∑ q ∈ v24, q = 0 :=
  sum_eq_zero_of_neg_closed fun _ => neg_mem_v24_iff.mpr
@[simp, grind =] theorem sum_v24Dual : ∑ q ∈ v24Dual, q = 0 :=
  sum_eq_zero_of_neg_closed fun _ => neg_mem_v24Dual_iff.mpr
@[simp, grind =] theorem sum_v48 : ∑ q ∈ v48, q = 0 :=
  sum_eq_zero_of_neg_closed fun _ => neg_mem_v48_iff.mpr

/-! ### Multiplicative Closure, Dual Coset Law, and Triality Index -/

@[simp, grind =] theorem star_mem_v8_iff {q : ℍ} : star q ∈ v8 ↔ q ∈ v8 := by
  have haux {x : ℍ} (hx : x ∈ v8) : star x ∈ v8 := by
    rcases (mem_v8_iff x).mp hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mem_v8_iff]
  exact ⟨fun h => by simpa using haux h, haux⟩

@[simp, grind =] theorem star_mem_v16_iff {q : ℍ} : star q ∈ v16 ↔ q ∈ v16 := by
  have haux {x : ℍ} (hx : x ∈ v16) : star x ∈ v16 := by
    rcases (mem_v16_iff x).mp hx with ⟨h0, h1, h2, h3⟩; rw [mem_v16_iff]
    have hn (r : ℝ) (hr : r = 1 / 2 ∨ r = -1 / 2) : -r = 1 / 2 ∨ -r = -1 / 2 := by
      rcases hr with rfl | rfl <;> norm_num
    simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    exact ⟨h0, hn _ h1, hn _ h2, hn _ h3⟩
  exact ⟨fun h => by simpa using haux h, haux⟩

/-- Conjugation swaps `v16Plus` and `v16Minus` because it negates the three imaginary
coordinates. -/
@[simp, grind =] theorem star_mem_v16Plus_iff {q : ℍ} : star q ∈ v16Plus ↔ q ∈ v16Minus := by
  simp only [mem_v16Plus_iff, mem_v16Minus_iff, star_mem_v16_iff, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  have hprod : q.re * -q.imI * -q.imJ * -q.imK = -(q.re * q.imI * q.imJ * q.imK) := by ring
  rw [hprod]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩

@[simp, grind =] theorem star_mem_v16Minus_iff {q : ℍ} : star q ∈ v16Minus ↔ q ∈ v16Plus := by
  rw [← star_mem_v16Plus_iff, star_star]

@[grind =] theorem star_mem_v24_iff {q : ℍ} : star q ∈ v24 ↔ q ∈ v24 := by simp [mem_v24_iff]

@[simp, grind =] theorem star_mem_v24Dual_iff {q : ℍ} : star q ∈ v24Dual ↔ q ∈ v24Dual := by
  have haux {x : ℍ} (hx : x ∈ v24Dual) : star x ∈ v24Dual := by
    rcases (mem_v24Dual_iff x).mp hx with ⟨a, b, hne, s₁, s₂, hs₁, hs₂, rfl⟩
    have hsb (c : Fin 4) : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ star (quatBasis c) = t • quatBasis c := by
      fin_cases c; exacts [⟨1, Or.inl rfl, by simp⟩, ⟨-1, Or.inr rfl, by simp⟩,
        ⟨-1, Or.inr rfl, by simp⟩, ⟨-1, Or.inr rfl, by simp⟩]
    obtain ⟨t₁, ht₁, h1⟩ := hsb a; obtain ⟨t₂, ht₂, h2⟩ := hsb b
    rw [mem_v24Dual_iff]; refine ⟨a, b, hne, s₁ * t₁, s₂ * t₂, ?_, ?_, ?_⟩
    · rcases hs₁ with rfl | rfl <;> rcases ht₁ with rfl | rfl <;> norm_num
    · rcases hs₂ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> norm_num
    · simp [star_add, h1, h2, mul_smul]
  exact ⟨fun h => by simpa using haux h, haux⟩

@[grind =] theorem star_mem_v48_iff {q : ℍ} : star q ∈ v48 ↔ q ∈ v48 := by simp [mem_v48_iff]

theorem inv_mem_v8 {q : ℍ} (hq : q ∈ v8) : q⁻¹ ∈ v8 := by
  rw [inv_eq_star_of_mem_v24 ((mem_v24_iff q).mpr (Or.inr hq)), star_mem_v8_iff]; exact hq
theorem inv_mem_v24 {q : ℍ} (hq : q ∈ v24) : q⁻¹ ∈ v24 := by
  rw [inv_eq_star_of_mem_v24 hq, star_mem_v24_iff]; exact hq
theorem inv_mem_v24Dual {q : ℍ} (hq : q ∈ v24Dual) : q⁻¹ ∈ v24Dual := by
  rw [inv_eq_star_of_mem_v24Dual hq, star_mem_v24Dual_iff]; exact hq
theorem inv_mem_v48 {q : ℍ} (hq : q ∈ v48) : q⁻¹ ∈ v48 := by
  rw [inv_eq_star_of_mem_v48 hq, star_mem_v48_iff]; exact hq

/-- `v8` is closed under quaternion multiplication (forming the quaternion group $Q_8$). -/
theorem mul_mem_v8 {p q : ℍ} (hp : p ∈ v8) (hq : q ∈ v8) : p * q ∈ v8 := by
  rcases (mem_v8_iff p).mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (mem_v8_iff q).mp hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mem_v8_iff]

private lemma omegaQuat_mul_mem_v16Plus {u : ℍ} (hu : u ∈ v8) : omegaQuat * u ∈ v16Plus := by
  rw [mem_v16Plus_iff, mem_v16_iff]
  rcases (mem_v8_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> norm_num

private lemma omegaQuat_mul_v8_conj {u : ℍ} (hu : u ∈ v8) :
    star omegaQuat * u * omegaQuat ∈ v8 := by
  have hcheck (x y : ℍ) (hy : y ∈ v8) (hxy : x = y) : x ∈ v8 := hxy ▸ hy
  rcases (mem_v8_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcheck _ 1 one_mem_v8 (by ext <;> simp; norm_num)
  · exact hcheck _ (-1) neg_one_mem_v8 (by ext <;> simp; norm_num)
  · exact hcheck _ qk qk_mem_v8 (by ext <;> simp; norm_num)
  · exact hcheck _ (-qk) neg_qk_mem_v8 (by ext <;> simp; norm_num)
  · exact hcheck _ qi qi_mem_v8 (by ext <;> simp; norm_num)
  · exact hcheck _ (-qi) neg_qi_mem_v8 (by ext <;> simp; norm_num)
  · exact hcheck _ qj qj_mem_v8 (by ext <;> simp; norm_num)
  · exact hcheck _ (-qj) neg_qj_mem_v8 (by ext <;> simp; norm_num)

/-- `v16Plus` is simultaneously the left coset `omegaQuat * v8` and right coset `v8 * omegaQuat`. -/
theorem image_omegaQuat_mul_v8 : (by classical exact v8.image (omegaQuat * ·)) = v16Plus := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact omegaQuat_mul_mem_v16Plus hu
  · have hinj : Function.Injective (omegaQuat * · : ℍ → ℍ) :=
      mul_right_injective₀ (by intro h; have hn := norm_omegaQuat; simp [h] at hn)
    rw [Finset.card_image_of_injective _ hinj, card_v8, card_v16Plus]

theorem image_mul_omegaQuat_v8 : (by classical exact v8.image (· * omegaQuat)) = v16Plus := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rw [← image_omegaQuat_mul_v8]
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    refine Finset.mem_image.mpr ⟨star omegaQuat * u * omegaQuat, omegaQuat_mul_v8_conj hu, ?_⟩
    rw [← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, normSq_omegaQuat, Quaternion.coe_one,
      one_mul]
  · have hinj : Function.Injective (· * omegaQuat : ℍ → ℍ) :=
      mul_left_injective₀ (by intro h; have hn := norm_omegaQuat; simp [h] at hn)
    rw [Finset.card_image_of_injective _ hinj, card_v8, card_v16Plus]

/-- `v16Minus` is simultaneously the left coset `omegaQuat^2 * v8` and right coset
`v8 * omegaQuat^2`. -/
theorem image_omegaQuat_sq_mul_v8 :
    (by classical exact v8.image (omegaQuat ^ 2 * ·)) = v16Minus := by
  classical
  have hstar_om2 : star omegaQuat = -omegaQuat ^ 2 := by
    rw [omegaQuat_sq]; ext <;> simp; norm_num
  ext x; rw [← star_mem_v16Plus_iff, ← image_mul_omegaQuat_v8, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩; refine ⟨-star u, neg_mem_v8_iff.mpr (star_mem_v8_iff.mpr hu), ?_⟩
    have h2 : star (omegaQuat ^ 2) = -omegaQuat := by
      rw [← neg_eq_iff_eq_neg.mpr hstar_om2, star_neg, star_star]
    rw [star_mul, h2, neg_mul, mul_neg]
  · rintro ⟨v, hv, hvx⟩; refine ⟨-star v, neg_mem_v8_iff.mpr (star_mem_v8_iff.mpr hv), ?_⟩
    have hx := congrArg star hvx
    rw [star_star, star_mul, hstar_om2, neg_mul, ← mul_neg] at hx; exact hx

theorem image_mul_omegaQuat_sq_v8 :
    (by classical exact v8.image (· * omegaQuat ^ 2)) = v16Minus := by
  classical
  have hstar_om2 : star omegaQuat = -omegaQuat ^ 2 := by
    rw [omegaQuat_sq]; ext <;> simp; norm_num
  ext x; rw [← star_mem_v16Plus_iff, ← image_omegaQuat_mul_v8, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩; refine ⟨-star u, neg_mem_v8_iff.mpr (star_mem_v8_iff.mpr hu), ?_⟩
    have h2 : star (omegaQuat ^ 2) = -omegaQuat := by
      rw [← neg_eq_iff_eq_neg.mpr hstar_om2, star_neg, star_star]
    rw [star_mul, h2, mul_neg, neg_mul]
  · rintro ⟨v, hv, hvx⟩; refine ⟨-star v, neg_mem_v8_iff.mpr (star_mem_v8_iff.mpr hv), ?_⟩
    have hx := congrArg star hvx
    rw [star_star, star_mul, hstar_om2, mul_neg, ← neg_mul] at hx; exact hx

private lemma mem_v16Plus_iff_exists_v8 (q : ℍ) :
    q ∈ v16Plus ↔ ∃ u ∈ v8, q = omegaQuat * u := by
  classical rw [← image_omegaQuat_mul_v8, Finset.mem_image]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩

private lemma mem_v16Minus_iff_exists_v8 (q : ℍ) :
    q ∈ v16Minus ↔ ∃ u ∈ v8, q = omegaQuat ^ 2 * u := by
  classical rw [← image_omegaQuat_sq_mul_v8, Finset.mem_image]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩

/-- Left and right cyclic permutation of `{v8, v16Plus, v16Minus}` by `omegaQuat`. -/
theorem image_omegaQuat_mul_v16Plus :
    (by classical exact v16Plus.image (omegaQuat * ·)) = v16Minus := by
  classical
  rw [← image_omegaQuat_mul_v8, Finset.image_image]
  have hcomp : ((omegaQuat * ·) ∘ (omegaQuat * ·)) = (omegaQuat ^ 2 * ·) := by
    funext u; simp [sq, mul_assoc]
  rw [hcomp, image_omegaQuat_sq_mul_v8]

theorem image_omegaQuat_mul_v16Minus :
    (by classical exact v16Minus.image (omegaQuat * ·)) = v8 := by
  classical
  rw [← image_omegaQuat_sq_mul_v8, Finset.image_image]
  have hcomp : ((omegaQuat * ·) ∘ (omegaQuat ^ 2 * ·)) = fun u => -u := by
    funext u
    have h3 : omegaQuat * omegaQuat ^ 2 = -1 := by simpa [pow_succ'] using omegaQuat_pow_three
    rw [Function.comp_apply, ← mul_assoc, h3, neg_one_mul]
  rw [hcomp]; ext x
  simp only [Finset.mem_image]
  exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ neg_mem_v8_iff.mpr ha,
    fun hx => ⟨-x, neg_mem_v8_iff.mpr hx, neg_neg x⟩⟩

theorem image_mul_omegaQuat_v16Plus :
    (by classical exact v16Plus.image (· * omegaQuat)) = v16Minus := by
  classical
  rw [← image_mul_omegaQuat_v8, Finset.image_image]
  have hcomp : ((· * omegaQuat) ∘ (· * omegaQuat)) = (· * omegaQuat ^ 2) := by
    funext u; simp [sq, mul_assoc]
  rw [hcomp, image_mul_omegaQuat_sq_v8]

theorem image_mul_omegaQuat_v16Minus :
    (by classical exact v16Minus.image (· * omegaQuat)) = v8 := by
  classical
  rw [← image_mul_omegaQuat_sq_v8, Finset.image_image]
  have hcomp : ((· * omegaQuat) ∘ (· * omegaQuat ^ 2)) = fun u => -u := by
    funext u
    have h3 : omegaQuat ^ 2 * omegaQuat = -1 := by simpa [pow_succ] using omegaQuat_pow_three
    rw [Function.comp_apply, mul_assoc, h3, mul_neg_one]
  rw [hcomp]; ext x
  simp only [Finset.mem_image]
  exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ neg_mem_v8_iff.mpr ha,
    fun hx => ⟨-x, neg_mem_v8_iff.mpr hx, neg_neg x⟩⟩

/-- The $\mathbb{Z}/3\mathbb{Z}$-valued triality coset index on `v24`, assigning `0` to `v8`,
`1` to `v16Plus`, and `2` to `v16Minus`. -/
noncomputable def trialityIndex (q : ℍ) : ZMod 3 :=
  by classical exact if q ∈ v16Plus then 1 else if q ∈ v16Minus then 2 else 0

theorem trialityIndex_def (q : ℍ) :
    trialityIndex q =
      (by classical exact if q ∈ v16Plus then 1 else if q ∈ v16Minus then 2 else 0) := by rfl

@[simp, grind =] theorem trialityIndex_eq_one_iff {q : ℍ} :
    trialityIndex q = 1 ↔ q ∈ v16Plus := by
  classical rw [trialityIndex_def]; split_ifs with hp hm
  · simp [hp]
  · exact ⟨fun h => absurd h (by decide), fun h => (hp h).elim⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (hp h).elim⟩

@[simp, grind =] theorem trialityIndex_eq_two_iff {q : ℍ} :
    trialityIndex q = 2 ↔ q ∈ v16Minus := by
  classical rw [trialityIndex_def]; split_ifs with hp hm
  · have hnot : q ∉ v16Minus := Finset.disjoint_left.mp disjoint_v16Plus_v16Minus hp
    exact ⟨fun h => absurd h (by decide), fun h => (hnot h).elim⟩
  · simp [hm]
  · exact ⟨fun h => absurd h (by decide), fun h => (hm h).elim⟩

/-- On `v24`, vanishing of `trialityIndex` characterizes the normal subgroup `v8`. -/
theorem mem_v8_iff_trialityIndex_eq_zero {q : ℍ} (hq : q ∈ v24) :
    q ∈ v8 ↔ trialityIndex q = 0 := by
  by_cases hp : q ∈ v16Plus
  · have h16 : q ∈ v16 := by classical rw [v16_def]; exact Finset.mem_union_left _ hp
    rw [trialityIndex_eq_one_iff.mpr hp]
    exact ⟨fun h8 => (Finset.disjoint_left.mp disjoint_v16_v8 h16 h8).elim,
      fun h => absurd h (by decide)⟩
  · by_cases hm : q ∈ v16Minus
    · have h16 : q ∈ v16 := by classical rw [v16_def]; exact Finset.mem_union_right _ hm
      rw [trialityIndex_eq_two_iff.mpr hm]
      exact ⟨fun h8 => (Finset.disjoint_left.mp disjoint_v16_v8 h16 h8).elim,
        fun h => absurd h (by decide)⟩
    · have h8 : q ∈ v8 := by
        classical
        rw [mem_v24_iff, v16_def, Finset.mem_union] at hq
        exact hq.elim (fun h => h.elim (fun h1 => (hp h1).elim) (fun h2 => (hm h2).elim)) id
      have h0 : trialityIndex q = 0 := by classical simp [trialityIndex_def, hp, hm]
      simp [h8, h0]

@[simp, grind =] theorem trialityIndex_of_mem_v8 {q : ℍ} (hq : q ∈ v8) :
    trialityIndex q = 0 :=
  (mem_v8_iff_trialityIndex_eq_zero ((mem_v24_iff q).mpr (Or.inr hq))).mp hq

@[grind =] theorem trialityIndex_one : trialityIndex 1 = 0 :=
  trialityIndex_of_mem_v8 one_mem_v8

@[simp, grind =] theorem trialityIndex_omegaQuat : trialityIndex omegaQuat = 1 :=
  trialityIndex_eq_one_iff.mpr omegaQuat_mem_v16Plus

@[simp, grind =] theorem trialityIndex_neg (q : ℍ) :
    trialityIndex (-q) = trialityIndex q := by classical simp [trialityIndex_def]

@[simp, grind =] theorem trialityIndex_star (q : ℍ) :
    trialityIndex (star q) = -trialityIndex q := by
  by_cases hp : q ∈ v16Plus
  · have hs : star q ∈ v16Minus := star_mem_v16Minus_iff.mpr hp
    rw [trialityIndex_eq_one_iff.mpr hp, trialityIndex_eq_two_iff.mpr hs]; decide
  · by_cases hm : q ∈ v16Minus
    · have hs : star q ∈ v16Plus := star_mem_v16Plus_iff.mpr hm
      rw [trialityIndex_eq_two_iff.mpr hm, trialityIndex_eq_one_iff.mpr hs]; decide
    · have h0 : trialityIndex q = 0 := by classical simp [trialityIndex_def, hp, hm]
      have hs0 : trialityIndex (star q) = 0 := by
        classical simp [trialityIndex_def, star_mem_v16Plus_iff, star_mem_v16Minus_iff, hp, hm]
      rw [h0, hs0, neg_zero]

private lemma exists_coset_rep_of_mem_v24 {q : ℍ} (hq : q ∈ v24) :
    ∃ (i : Fin 3) (u : ℍ), u ∈ v8 ∧ q = omegaQuat ^ (i : ℕ) * u ∧
      trialityIndex q = ((i : ℕ) : ZMod 3) := by
  classical
  rw [mem_v24_iff, v16_def, Finset.mem_union] at hq
  rcases hq with (hp | hm) | h8
  · obtain ⟨u, hu, hq_eq⟩ := (mem_v16Plus_iff_exists_v8 q).mp hp
    exact ⟨1, u, hu, by simpa using hq_eq, by rw [trialityIndex_eq_one_iff.mpr hp]; rfl⟩
  · obtain ⟨u, hu, hq_eq⟩ := (mem_v16Minus_iff_exists_v8 q).mp hm
    exact ⟨2, u, hu, by simpa using hq_eq, by rw [trialityIndex_eq_two_iff.mpr hm]; rfl⟩
  · exact ⟨0, q, h8, by simp, by rw [trialityIndex_of_mem_v8 h8]; rfl⟩

private lemma conj_v8_by_omegaQuat_pow (j : ℕ) {u : ℍ} (hu : u ∈ v8) :
    star (omegaQuat ^ j) * u * omegaQuat ^ j ∈ v8 := by
  induction j with
  | zero => simpa using hu
  | succ k ih =>
    have hpow : star (omegaQuat ^ (k + 1)) * u * omegaQuat ^ (k + 1) =
        star omegaQuat * (star (omegaQuat ^ k) * u * omegaQuat ^ k) * omegaQuat := by
      rw [pow_succ, star_mul]; simp only [mul_assoc]
    rw [hpow]; exact omegaQuat_mul_v8_conj ih

private lemma omegaQuat_pow_mul_v8_mem_and_index :
    ∀ n : ℕ, ∀ {w : ℍ}, w ∈ v8 →
      omegaQuat ^ n * w ∈ v24 ∧ trialityIndex (omegaQuat ^ n * w) = (n : ZMod 3)
  | 0, w, hw => by
      rw [pow_zero, one_mul, Nat.cast_zero]
      exact ⟨(mem_v24_iff w).mpr (Or.inr hw), trialityIndex_of_mem_v8 hw⟩
  | 1, w, hw => by
      rw [pow_one, Nat.cast_one]
      have hm : omegaQuat * w ∈ v16Plus := omegaQuat_mul_mem_v16Plus hw
      have h16 : omegaQuat * w ∈ v16 := by classical rw [v16_def]; exact Finset.mem_union_left _ hm
      exact ⟨(mem_v24_iff _).mpr (Or.inl h16), trialityIndex_eq_one_iff.mpr hm⟩
  | 2, w, hw => by
      have hm : omegaQuat ^ 2 * w ∈ v16Minus := (mem_v16Minus_iff_exists_v8 _).mpr ⟨w, hw, rfl⟩
      have h16 : omegaQuat ^ 2 * w ∈ v16 := by
        classical rw [v16_def]; exact Finset.mem_union_right _ hm
      exact ⟨(mem_v24_iff _).mpr (Or.inl h16), by rw [trialityIndex_eq_two_iff.mpr hm]; rfl⟩
  | m + 3, w, hw => by
      have hrew : omegaQuat ^ (m + 3) * w = omegaQuat ^ m * (-w) := by
        rw [pow_add, omegaQuat_pow_three, mul_neg_one, neg_mul, ← mul_neg]
      rw [hrew]
      obtain ⟨hmem, hti⟩ := omegaQuat_pow_mul_v8_mem_and_index m (neg_mem_v8_iff.mpr hw)
      refine ⟨hmem, ?_⟩
      rw [hti, Nat.cast_add]; simp [show (3 : ZMod 3) = 0 by decide]

/-- `v24` is closed under quaternion multiplication, and `trialityIndex : v24 → ZMod 3` is a
group homomorphism (`v24 / v8 ≅ ℤ/3ℤ`). -/
theorem mul_mem_v24_and_trialityIndex {p q : ℍ} (hp : p ∈ v24) (hq : q ∈ v24) :
    p * q ∈ v24 ∧ trialityIndex (p * q) = trialityIndex p + trialityIndex q := by
  obtain ⟨i, u, hu, rfl, hti⟩ := exists_coset_rep_of_mem_v24 hp
  obtain ⟨j, v, hv, rfl, htj⟩ := exists_coset_rep_of_mem_v24 hq
  have hu' : star (omegaQuat ^ (j : ℕ)) * u * omegaQuat ^ (j : ℕ) ∈ v8 :=
    conj_v8_by_omegaQuat_pow j hu
  have hcomm : u * omegaQuat ^ (j : ℕ) =
      omegaQuat ^ (j : ℕ) * (star (omegaQuat ^ (j : ℕ)) * u * omegaQuat ^ (j : ℕ)) := by
    have hns : Quaternion.normSq (omegaQuat ^ (j : ℕ)) = 1 := by
      rw [map_pow, normSq_omegaQuat, one_pow]
    rw [← mul_assoc, ← mul_assoc (omegaQuat ^ (j : ℕ)), Quaternion.self_mul_star, hns,
      Quaternion.coe_one, one_mul]
  set w := (star (omegaQuat ^ (j : ℕ)) * u * omegaQuat ^ (j : ℕ)) * v
  have hprod : omegaQuat ^ (i : ℕ) * u * (omegaQuat ^ (j : ℕ) * v) =
      omegaQuat ^ ((i : ℕ) + (j : ℕ)) * w := by
    calc
      omegaQuat ^ (i : ℕ) * u * (omegaQuat ^ (j : ℕ) * v)
          = omegaQuat ^ (i : ℕ) * (u * omegaQuat ^ (j : ℕ)) * v := by simp [mul_assoc]
      _ = omegaQuat ^ (i : ℕ) *
            (omegaQuat ^ (j : ℕ) * (star (omegaQuat ^ (j : ℕ)) * u * omegaQuat ^ (j : ℕ))) * v := by
            rw [hcomm]
      _ = omegaQuat ^ ((i : ℕ) + (j : ℕ)) * w := by rw [pow_add]; simp [w, mul_assoc]
  rw [hprod, hti, htj]
  obtain ⟨hmem, hidx⟩ := omegaQuat_pow_mul_v8_mem_and_index ((i : ℕ) + (j : ℕ)) (mul_mem_v8 hu' hv)
  refine ⟨hmem, ?_⟩
  rw [hidx, Nat.cast_add]

theorem mul_mem_v24 {p q : ℍ} (hp : p ∈ v24) (hq : q ∈ v24) : p * q ∈ v24 :=
  (mul_mem_v24_and_trialityIndex hp hq).1

theorem trialityIndex_mul {p q : ℍ} (hp : p ∈ v24) (hq : q ∈ v24) :
    trialityIndex (p * q) = trialityIndex p + trialityIndex q :=
  (mul_mem_v24_and_trialityIndex hp hq).2

private lemma dualShift_conj_v8 {u : ℍ} (hu : u ∈ v8) :
    dualShift * u * star dualShift ∈ v8 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hcheck (x y : ℍ) (hy : y ∈ v8) (hxy : x = y) : x ∈ v8 := hxy ▸ hy
  rcases (mem_v8_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcheck _ 1 one_mem_v8 (by ext <;> simp [one_div, h2]; norm_num)
  · exact hcheck _ (-1) neg_one_mem_v8 (by ext <;> simp [one_div, h2]; norm_num)
  · exact hcheck _ qi qi_mem_v8 (by ext <;> simp [one_div, h2]; norm_num)
  · exact hcheck _ (-qi) neg_qi_mem_v8 (by ext <;> simp [one_div, h2]; norm_num)
  · exact hcheck _ qk qk_mem_v8 (by ext <;> simp [one_div, h2]; norm_num)
  · exact hcheck _ (-qk) neg_qk_mem_v8 (by ext <;> simp [one_div, h2]; norm_num)
  · exact hcheck _ (-qj) neg_qj_mem_v8 (by ext <;> simp [one_div, h2]; norm_num)
  · exact hcheck _ qj qj_mem_v8 (by ext <;> simp [one_div, h2]; norm_num)

private lemma dualShift_conj_omegaQuat :
    dualShift * omegaQuat * star dualShift ∈ v16Minus := by
  have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have heq : dualShift * omegaQuat * star dualShift = ⟨1 / 2, 1 / 2, -1 / 2, 1 / 2⟩ := by
    rw [dualShift_eq_smul, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      smul_smul, h2]
    ext <;> (simp; norm_num)
  rw [heq, mem_v16Minus_iff, mem_v16_iff]; norm_num

private lemma dualShift_conj_v24 {q : ℍ} (hq : q ∈ v24) :
    dualShift * q * star dualShift ∈ v24 ∧
      trialityIndex (dualShift * q * star dualShift) = -trialityIndex q := by
  classical
  obtain ⟨i, u, hu, rfl, hti⟩ := exists_coset_rep_of_mem_v24 hq
  have hom : dualShift * omegaQuat * star dualShift ∈ v24 :=
    (mem_v24_iff _).mpr
      (Or.inl (by rw [v16_def]; exact Finset.mem_union_right _ dualShift_conj_omegaQuat))
  have hu_d : dualShift * u * star dualShift ∈ v8 := dualShift_conj_v8 hu
  have hu_24 : dualShift * u * star dualShift ∈ v24 := (mem_v24_iff _).mpr (Or.inr hu_d)
  have htom : trialityIndex (dualShift * omegaQuat * star dualShift) = 2 :=
    trialityIndex_eq_two_iff.mpr dualShift_conj_omegaQuat
  have hcancel (x y : ℍ) :
      (dualShift * x * star dualShift) * (dualShift * y * star dualShift) =
        dualShift * (x * y) * star dualShift := by
    calc
      (dualShift * x * star dualShift) * (dualShift * y * star dualShift)
          = dualShift * x * (star dualShift * dualShift) * y * star dualShift := by simp [mul_assoc]
      _ = dualShift * x * y * star dualShift := by
          rw [Quaternion.star_mul_self, normSq_dualShift, Quaternion.coe_one, mul_one]
      _ = dualShift * (x * y) * star dualShift := by simp [mul_assoc]
  rw [hti]
  fin_cases i
  · change dualShift * (omegaQuat ^ 0 * u) * star dualShift ∈ v24 ∧ _
    rw [pow_zero, one_mul, trialityIndex_of_mem_v8 hu_d]
    exact ⟨hu_24, by decide⟩
  · change dualShift * (omegaQuat ^ 1 * u) * star dualShift ∈ v24 ∧ _
    rw [pow_one, ← hcancel]
    refine ⟨mul_mem_v24 hom hu_24, ?_⟩
    rw [trialityIndex_mul hom hu_24, htom, trialityIndex_of_mem_v8 hu_d]; decide
  · change dualShift * (omegaQuat ^ 2 * u) * star dualShift ∈ v24 ∧ _
    rw [sq, ← hcancel (omegaQuat * omegaQuat) u, ← hcancel omegaQuat omegaQuat]
    have hom2 := mul_mem_v24 hom hom
    refine ⟨mul_mem_v24 hom2 hu_24, ?_⟩
    rw [trialityIndex_mul hom2 hu_24, trialityIndex_mul hom hom, htom,
      trialityIndex_of_mem_v8 hu_d]; decide

private lemma mul_v8_right_mem_v24Dual {z v : ℍ} (hz : z ∈ v24Dual) (hv : v ∈ v8) :
    z * v ∈ v24Dual := by
  rcases (mem_v24Dual_iff z).mp hz with ⟨a, b, hne, s₁, s₂, hs₁, hs₂, rfl⟩
  have hbasis_mul (c : Fin 4) :
      ∃ (c' : Fin 4) (t : ℝ), (t = 1 ∨ t = -1) ∧ quatBasis c * v = t • quatBasis c' := by
    have hm : quatBasis c * v ∈ v8 := mul_mem_v8 (quatBasis_mem_v8 c) hv
    rcases (mem_v8_iff _).mp hm with h | h | h | h | h | h | h | h
    · exact ⟨0, 1, Or.inl rfl, by simp [h]⟩
    · exact ⟨0, -1, Or.inr rfl, by simp [h]⟩
    · exact ⟨1, 1, Or.inl rfl, by simp [h]⟩
    · exact ⟨1, -1, Or.inr rfl, by simp [h]⟩
    · exact ⟨2, 1, Or.inl rfl, by simp [h]⟩
    · exact ⟨2, -1, Or.inr rfl, by simp [h]⟩
    · exact ⟨3, 1, Or.inl rfl, by simp [h]⟩
    · exact ⟨3, -1, Or.inr rfl, by simp [h]⟩
  obtain ⟨a', t₁, ht₁, ha'⟩ := hbasis_mul a; obtain ⟨b', t₂, ht₂, hb'⟩ := hbasis_mul b
  have hne' : a' ≠ b' := by
    intro heq; subst heq
    have hv0 : v ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v8 hv; simp [h0] at hn
    have ht_eq : (t₁⁻¹ * t₂) • (quatBasis a * v) = quatBasis b * v := by
      rw [ha', hb', smul_smul, mul_comm t₁⁻¹ t₂, mul_assoc,
        inv_mul_cancel₀ (by rcases ht₁ with rfl | rfl <;> norm_num), mul_one]
    rw [← smul_mul_assoc] at ht_eq
    have hip := congrArg (⟪·, quatBasis b⟫_ℝ) (mul_right_cancel₀ hv0 ht_eq)
    simp [real_inner_smul_left, inner_quatBasis, hne] at hip
  rw [mem_v24Dual_iff]; refine ⟨a', b', hne', s₁ * t₁, s₂ * t₂, ?_, ?_, ?_⟩
  · rcases hs₁ with rfl | rfl <;> rcases ht₁ with rfl | rfl <;> norm_num
  · rcases hs₂ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> norm_num
  · rw [smul_mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc, ha', hb', smul_smul, smul_smul]

private lemma mul_v24_v24Dual_aux :
    (by classical exact v24.image (dualShift * ·)) = v24Dual := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    obtain ⟨i, u, hu, rfl, _⟩ := exists_coset_rep_of_mem_v24 hq
    fin_cases i
    · simpa using mul_v8_right_mem_v24Dual dualShift_mem_v24Dual hu
    · change dualShift * (omegaQuat ^ 1 * u) ∈ v24Dual
      rw [pow_one, ← mul_assoc]
      have hd1 : dualShift * omegaQuat ∈ v24Dual := by
        have hom1 : dualShift * omegaQuat = (1 / Real.sqrt 2) • (qi + qk) := by
          rw [dualShift_eq_smul, omegaQuat_eq_smul, smul_mul_smul_comm]
          have h : (1 + qi) * (1 + qi + qj + qk) = (2 : ℝ) • (qi + qk) := by ext <;> simp <;> ring
          rw [h, ← mul_smul]; congr 1; ring
        rw [hom1, mem_v24Dual_iff]
        exact ⟨1, 3, by decide, 1, 1, Or.inl rfl, Or.inl rfl, by simp⟩
      exact mul_v8_right_mem_v24Dual hd1 hu
    · change dualShift * (omegaQuat ^ 2 * u) ∈ v24Dual
      rw [← mul_assoc]
      have hd2 : dualShift * omegaQuat ^ 2 ∈ v24Dual := by
        have hom2 : dualShift * omegaQuat ^ 2 = (1 / Real.sqrt 2) • (-(1 : ℍ) + qk) := by
          rw [dualShift_eq_smul, omegaQuat_sq, smul_mul_assoc]
          have h : (1 + qi) * ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ = -(1 : ℍ) + qk := by
            ext <;> simp
            all_goals norm_num
          rw [h]
        rw [hom2, mem_v24Dual_iff]
        exact ⟨0, 3, by decide, -1, 1, Or.inr rfl, Or.inl rfl, by simp⟩
      exact mul_v8_right_mem_v24Dual hd2 hu
  · rw [Finset.card_image_of_injective _ (mul_right_injective₀ dualShift_ne_zero), card_v24,
      card_v24Dual]

/-- Index-2 coset multiplication law: `v24 * v24Dual ⊆ v24Dual`. -/
theorem mul_mem_v24Dual_of_v24_v24Dual {p q : ℍ} (hp : p ∈ v24) (hq : q ∈ v24Dual) :
    p * q ∈ v24Dual := by
  classical
  rw [← mul_v24_v24Dual_aux, Finset.mem_image] at hq ⊢
  obtain ⟨r, hr, rfl⟩ := hq
  have hp' : star dualShift * p * dualShift ∈ v24 := by
    have hsd : star dualShift = -qi * dualShift := by ext <;> simp
    have hd : dualShift = star dualShift * qi := by ext <;> simp
    have heq : star dualShift * p * dualShift =
        -qi * (dualShift * p * star dualShift) * qi := by
      calc
        star dualShift * p * dualShift
            = (-qi * dualShift) * p * (star dualShift * qi) := by rw [← hsd, ← hd]
        _ = -qi * (dualShift * p * star dualShift) * qi := by simp [mul_assoc]
    rw [heq]
    have hqi : qi ∈ v24 := (mem_v24_iff _).mpr (Or.inr qi_mem_v8)
    have hnqi : -qi ∈ v24 := neg_mem_v24_iff.mpr hqi
    exact mul_mem_v24 (mul_mem_v24 hnqi (dualShift_conj_v24 hp).1) hqi
  refine ⟨(star dualShift * p * dualShift) * r, mul_mem_v24 hp' hr, ?_⟩
  calc
    dualShift * (star dualShift * p * dualShift * r)
        = (dualShift * star dualShift) * (p * (dualShift * r)) := by simp [mul_assoc]
    _ = p * (dualShift * r) := by
        rw [Quaternion.self_mul_star, normSq_dualShift, Quaternion.coe_one, one_mul]

/-- Index-2 coset multiplication law: `v24Dual * v24 ⊆ v24Dual`. -/
theorem mul_mem_v24Dual_of_v24Dual_v24 {p q : ℍ} (hp : p ∈ v24Dual) (hq : q ∈ v24) :
    p * q ∈ v24Dual := by
  rw [← star_mem_v24Dual_iff, star_mul]
  exact mul_mem_v24Dual_of_v24_v24Dual (star_mem_v24_iff.mpr hq) (star_mem_v24Dual_iff.mpr hp)

/-- Index-2 coset multiplication law: the product of two elements of `v24Dual` lies in `v24`. -/
theorem mul_mem_v24_of_v24Dual {p q : ℍ} (hp : p ∈ v24Dual) (hq : q ∈ v24Dual) :
    p * q ∈ v24 := by
  classical
  have hq' : star q ∈ v24Dual := star_mem_v24Dual_iff.mpr hq
  rw [← mul_v24_v24Dual_aux, Finset.mem_image] at hp hq'
  obtain ⟨r₁, hr₁, rfl⟩ := hp; obtain ⟨r₂, hr₂, hsr₂⟩ := hq'
  have hq_eq : q = star r₂ * star dualShift := by
    have h := congrArg star hsr₂; simpa [star_mul] using h.symm
  rw [hq_eq]
  have hassoc : dualShift * r₁ * (star r₂ * star dualShift) =
      dualShift * (r₁ * star r₂) * star dualShift := by simp [mul_assoc]
  rw [hassoc]
  exact (dualShift_conj_v24 (mul_mem_v24 hr₁ (star_mem_v24_iff.mpr hr₂))).1

/-- `v48 = v24 ∪ v24Dual` is closed under quaternion multiplication (forming the binary octahedral
group $O^*$ of order 48). -/
theorem mul_mem_v48 {p q : ℍ} (hp : p ∈ v48) (hq : q ∈ v48) : p * q ∈ v48 := by
  rcases (mem_v48_iff p).mp hp with hp24 | hpd <;> rcases (mem_v48_iff q).mp hq with hq24 | hqd
  · exact (mem_v48_iff _).mpr (Or.inl (mul_mem_v24 hp24 hq24))
  · exact (mem_v48_iff _).mpr (Or.inr (mul_mem_v24Dual_of_v24_v24Dual hp24 hqd))
  · exact (mem_v48_iff _).mpr (Or.inr (mul_mem_v24Dual_of_v24Dual_v24 hpd hq24))
  · exact (mem_v48_iff _).mpr (Or.inl (mul_mem_v24_of_v24Dual hpd hqd))

/-- Left multiplication by any `u ∈ v24Dual` maps `v24` bijectively onto `v24Dual`. -/
theorem image_mul_left_v24_eq_v24Dual {u : ℍ} (hu : u ∈ v24Dual) :
    (by classical exact v24.image (u * ·)) = v24Dual := by
  classical
  have hu0 : u ≠ 0 := by intro h; have hn := norm_eq_one_of_mem_v24Dual hu; simp [h] at hn
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩; exact mul_mem_v24Dual_of_v24Dual_v24 hu hq
  · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hu0), card_v24, card_v24Dual]

/-- Right multiplication by any `u ∈ v24Dual` maps `v24` bijectively onto `v24Dual`. -/
theorem image_mul_right_v24_eq_v24Dual {u : ℍ} (hu : u ∈ v24Dual) :
    (by classical exact v24.image (· * u)) = v24Dual := by
  classical
  have hu0 : u ≠ 0 := by intro h; have hn := norm_eq_one_of_mem_v24Dual hu; simp [h] at hn
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩; exact mul_mem_v24Dual_of_v24_v24Dual hq hu
  · rw [Finset.card_image_of_injective _ (mul_left_injective₀ hu0), card_v24, card_v24Dual]

/-- Left multiplication by any `u ∈ v24Dual` maps `v24Dual` bijectively onto `v24`. -/
theorem image_mul_left_v24Dual_eq_v24 {u : ℍ} (hu : u ∈ v24Dual) :
    (by classical exact v24Dual.image (u * ·)) = v24 := by
  classical
  have hu0 : u ≠ 0 := by intro h; have hn := norm_eq_one_of_mem_v24Dual hu; simp [h] at hn
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩; exact mul_mem_v24_of_v24Dual hu hq
  · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hu0), card_v24Dual, card_v24]

/-- Right multiplication by any `u ∈ v24Dual` maps `v24Dual` bijectively onto `v24`. -/
theorem image_mul_right_v24Dual_eq_v24 {u : ℍ} (hu : u ∈ v24Dual) :
    (by classical exact v24Dual.image (· * u)) = v24 := by
  classical
  have hu0 : u ≠ 0 := by intro h; have hn := norm_eq_one_of_mem_v24Dual hu; simp [h] at hn
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩; exact mul_mem_v24_of_v24Dual hq hu
  · rw [Finset.card_image_of_injective _ (mul_left_injective₀ hu0), card_v24Dual, card_v24]

/-- Conjugation of `q ∈ v24` by any `p ∈ v24Dual` stays in `v24` and negates `trialityIndex`. -/
theorem conj_v24Dual_mem_v24_and_trialityIndex {p q : ℍ} (hp : p ∈ v24Dual) (hq : q ∈ v24) :
    p * q * star p ∈ v24 ∧ trialityIndex (p * q * star p) = -trialityIndex q := by
  have hr : star dualShift * p ∈ v24 :=
    mul_mem_v24_of_v24Dual (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) hp
  set r := star dualShift * p
  have hp_eq : p = dualShift * r := by
    simp only [r, ← mul_assoc, Quaternion.self_mul_star, normSq_dualShift, Quaternion.coe_one,
      one_mul]
  have hinner : r * q * star r ∈ v24 :=
    mul_mem_v24 (mul_mem_v24 hr hq) (star_mem_v24_iff.mpr hr)
  have hti_inner : trialityIndex (r * q * star r) = trialityIndex q := by
    rw [trialityIndex_mul (mul_mem_v24 hr hq) (star_mem_v24_iff.mpr hr),
      trialityIndex_mul hr hq, trialityIndex_star]; abel
  have hrew : p * q * star p = dualShift * (r * q * star r) * star dualShift := by
    rw [hp_eq, star_mul]; simp [mul_assoc]
  rw [hrew]
  obtain ⟨hmem, hneg⟩ := dualShift_conj_v24 hinner
  exact ⟨hmem, hneg.trans (congrArg Neg.neg hti_inner)⟩

/-- Inner-product spectrum on `v24`: for `p, q ∈ v24`, `⟪p, q⟫_ℝ ∈ {-1, -1/2, 0, 1/2, 1}`. -/
theorem inner_mem_spectrum_of_mem_v24 {p q : ℍ} (hp : p ∈ v24) (hq : q ∈ v24) :
    ⟪p, q⟫_ℝ ∈ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ) := by
  have hprod : p * star q ∈ v24 := mul_mem_v24 hp (star_mem_v24_iff.mpr hq)
  rw [Quaternion.inner_def]
  rcases (mem_v24_iff _).mp hprod with h16 | h8
  · rcases ((mem_v16_iff _).mp h16).1 with h | h <;> rw [h] <;> simp
  · rcases (mem_v8_iff _).mp h8 with h | h | h | h | h | h | h | h <;> rw [h] <;> simp

/-- For `p, q ∈ v24`, `⟪p, q⟫_ℝ ∈ {-1, 0, 1}` iff `p * star q ∈ v8`. -/
theorem inner_mem_v8_spectrum_iff {p q : ℍ} (hp : p ∈ v24) (hq : q ∈ v24) :
    ⟪p, q⟫_ℝ ∈ ({-1, 0, 1} : Set ℝ) ↔ p * star q ∈ v8 := by
  have hprod : p * star q ∈ v24 := mul_mem_v24 hp (star_mem_v24_iff.mpr hq)
  rw [Quaternion.inner_def]; constructor
  · intro hre
    rcases (mem_v24_iff _).mp hprod with h16 | h8
    · rcases ((mem_v16_iff _).mp h16).1 with h | h <;> rw [h] at hre <;> norm_num at hre
    · exact h8
  · intro h8; rcases (mem_v8_iff _).mp h8 with h | h | h | h | h | h | h | h <;> rw [h] <;> simp

theorem mul_star_mem_v8_iff_trialityIndex_eq {p q : ℍ} (hp : p ∈ v24) (hq : q ∈ v24) :
    p * star q ∈ v8 ↔ trialityIndex p = trialityIndex q := by
  have hprod : p * star q ∈ v24 := mul_mem_v24 hp (star_mem_v24_iff.mpr hq)
  rw [mem_v8_iff_trialityIndex_eq_zero hprod,
    trialityIndex_mul hp (star_mem_v24_iff.mpr hq), trialityIndex_star, ← sub_eq_add_neg,
    sub_eq_zero]

/-- For `p, q ∈ v24`, `|⟪p, q⟫_ℝ| = 1/2` iff `p * star q ∈ v16`. -/
theorem abs_inner_eq_half_iff {p q : ℍ} (hp : p ∈ v24) (hq : q ∈ v24) :
    |⟪p, q⟫_ℝ| = 1 / 2 ↔ p * star q ∈ v16 := by
  have hprod : p * star q ∈ v24 := mul_mem_v24 hp (star_mem_v24_iff.mpr hq)
  rw [Quaternion.inner_def]; constructor
  · intro habs
    rcases (mem_v24_iff _).mp hprod with h16 | h8
    · exact h16
    · rcases (mem_v8_iff _).mp h8 with h | h | h | h | h | h | h | h <;>
        · rw [h] at habs; norm_num [re_qi, re_qj, re_qk] at habs
  · intro h16; rcases ((mem_v16_iff _).mp h16).1 with h | h <;> rw [h] <;> norm_num

theorem mul_star_mem_v16_iff_trialityIndex_ne {p q : ℍ} (hp : p ∈ v24) (hq : q ∈ v24) :
    p * star q ∈ v16 ↔ trialityIndex p ≠ trialityIndex q := by
  have hprod : p * star q ∈ v24 := mul_mem_v24 hp (star_mem_v24_iff.mpr hq)
  rw [ne_eq, ← mul_star_mem_v8_iff_trialityIndex_eq hp hq]
  exact ⟨fun h16 h8 => Finset.disjoint_left.mp disjoint_v16_v8 h16 h8,
    fun hnot8 => ((mem_v24_iff _).mp hprod).resolve_right hnot8⟩

end Papers.arxiv_2602_06095
