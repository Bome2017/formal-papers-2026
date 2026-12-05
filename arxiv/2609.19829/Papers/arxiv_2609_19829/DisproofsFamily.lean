module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gopal Datt, Ritesh Pal, "On φ-Normality
   of Harmonic Mappings and Their Families", arXiv:2609.19829 (v1),
   https://arxiv.org/abs/2609.19829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19829.Defs
public import PaperLib.Analysis.HarmonicMapping.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2609_19829.SingleCounterexample

/-!
# Family Counterexample and Disproof Theorems for `arXiv:2609.19829v1`

This module constructs an explicit family `famEx` of non-constant sense-preserving harmonic
mappings on the unit ball `Metric.ball (0 : ℂ) 1`, consisting of `id` together with the affine
harmonic mappings `famFnEx n` for `n ≥ 2`.

We prove that:
1. `(phiEx, famEx)` jointly inhabits all standing family hypotheses (`famEx.Nonempty`, all members
   harmonic, sense-preserving, non-constant on `ball 0 1`, admitting `h + conj ∘ g` decompositions
   with `g 0 = 0`, nonempty zero preimage, and nonempty test-set preimages for `famTestSet m`).
2. `famEx` fails to be `φ`-normal for every smoothly increasing `φ` (in particular `phiEx`).
3. No rescaled sequence `((ρ n / φ ‖z n‖) ^ β) * f n (z n + ρ n * η / φ ‖z n‖)` with
   `f n ∈ famEx` and `β ∈ Ioc (-1 : ℝ) 0` converges pointwise on `ℂ` to a non-constant limit.
4. Standard-Lean-axioms disproofs hold for `Result 1.3` (`\label{threevalue}`), `Theorem 1.2`
   (`\label{mainfamily}`), `Theorem 1.4` (`\label{twovaluefamily}`),
   `Result 1.4` (`\label{bharti3}`, both intended family and literal typo forms),
   `Theorem 1.6` (`\label{K: twovaluefamily}`), and `Lemma 2.2` (`\label{zalcmann}`).
-/

namespace Papers.arxiv_2609_19829

open Complex Filter Metric Set Topology InnerProductSpace
open scoped ComplexConjugate

public section

/-! ### Explicit family counterexample `famFnEx` and `famEx` -/

/-- Explicit family member `famFnEx n z = n + ((1 + n^3)/2) * z + ((1 - n^3)/2) * conj z`. -/
noncomputable def famFnEx (n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) + ((1 + (n : ℂ) ^ 3) / 2) * z + ((1 - (n : ℂ) ^ 3) / 2) * conj z

/-- Function-level unfolding of `famFnEx`. -/
lemma famFnEx_def (n : ℕ) :
    famFnEx n = fun z ↦
      (n : ℂ) + ((1 + (n : ℂ) ^ 3) / 2) * z + ((1 - (n : ℂ) ^ 3) / 2) * conj z := by rfl

/-- Pointwise evaluation of `famFnEx`. -/
@[simp]
lemma famFnEx_apply (n : ℕ) (z : ℂ) :
    famFnEx n z = (n : ℂ) + ((1 + (n : ℂ) ^ 3) / 2) * z + ((1 - (n : ℂ) ^ 3) / 2) * conj z := by
  rfl

/-- Explicit family `famEx = {id} ∪ {famFnEx n | n ≥ 2}` of sense-preserving harmonic mappings
on `ball (0 : ℂ) 1`. -/
noncomputable def famEx : Set (ℂ → ℂ) :=
  {(id : ℂ → ℂ)} ∪ Set.range (fun n : {n : ℕ // 2 ≤ n} ↦ famFnEx n.1)

/-- Set-level unfolding of `famEx`. -/
lemma famEx_def :
    famEx = {(id : ℂ → ℂ)} ∪ Set.range (fun n : {n : ℕ // 2 ≤ n} ↦ famFnEx n.1) := by rfl

/-- Membership characterization for `famEx`. -/
lemma mem_famEx_iff {f : ℂ → ℂ} :
    f ∈ famEx ↔ f = id ∨ ∃ n : ℕ, 2 ≤ n ∧ f = famFnEx n := by
  rw [famEx_def, mem_union, mem_singleton_iff, mem_range]
  constructor
  · rintro (rfl | ⟨⟨n, hn⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨n, hn, rfl⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨n, hn⟩, rfl⟩

/-- `id` belongs to `famEx`. -/
lemma id_mem_famEx : (id : ℂ → ℂ) ∈ famEx :=
  mem_famEx_iff.mpr (Or.inl rfl)

/-- For every `n ≥ 2`, `famFnEx n` belongs to `famEx`. -/
lemma famFnEx_mem_famEx {n : ℕ} (hn : 2 ≤ n) : famFnEx n ∈ famEx :=
  mem_famEx_iff.mpr (Or.inr ⟨n, hn, rfl⟩)

/-- `famEx` is nonempty. -/
theorem famEx_nonempty : famEx.Nonempty :=
  ⟨id, id_mem_famEx⟩

/-- Real and imaginary part representation `famFnEx n z = (n + Re z) + i * (n^3 * Im z)`. -/
theorem famFnEx_eq_re_add_I_im (n : ℕ) (z : ℂ) :
    famFnEx n z = (((n : ℝ) + z.re : ℝ) : ℂ) + Complex.I * (((n : ℝ) ^ 3 * z.im : ℝ) : ℂ) := by
  have hfac : (n : ℂ) + ((1 + (n : ℂ) ^ 3) / 2) * z + ((1 - (n : ℂ) ^ 3) / 2) * conj z =
      (n : ℂ) + (z + conj z) / 2 + ((n : ℂ) ^ 3) * ((z - conj z) / 2) := by ring
  rw [famFnEx_apply, hfac, Complex.add_conj, Complex.sub_conj]
  push_cast
  ring

/-- Real part formula `(famFnEx n z).re = n + z.re`. -/
theorem re_famFnEx (n : ℕ) (z : ℂ) : (famFnEx n z).re = (n : ℝ) + z.re := by
  rw [famFnEx_eq_re_add_I_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im]
  ring

/-- Imaginary part formula `(famFnEx n z).im = n^3 * z.im`. -/
lemma im_famFnEx (n : ℕ) (z : ℂ) : (famFnEx n z).im = (n : ℝ) ^ 3 * z.im := by
  rw [famFnEx_eq_re_add_I_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re]
  ring

/-- Difference formula for `famFnEx n`. -/
lemma famFnEx_sub_famFnEx (n : ℕ) (z w : ℂ) :
    famFnEx n (z + w) - famFnEx n z = (w.re : ℂ) + Complex.I * (((n : ℝ) ^ 3 * w.im : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.sub_re, re_famFnEx, re_famFnEx, Complex.add_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  · rw [Complex.sub_im, im_famFnEx, im_famFnEx, Complex.add_im, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
    ring

/-- Lower real-part bound `n - 1 < (famFnEx n z).re` for `z ∈ ball 0 1`. -/
theorem sub_one_lt_re_famFnEx (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (n : ℝ) - 1 < (famFnEx n z).re := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : -1 < z.re := by
    have h := neg_le_abs z.re
    have h2 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    linarith
  rw [re_famFnEx]
  linarith

/-- For `n ≥ 2` and `z ∈ ball 0 1`, `1 < (famFnEx n z).re`. -/
theorem one_lt_re_famFnEx {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 : ℝ) < (famFnEx n z).re := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [sub_one_lt_re_famFnEx n hz]

/-- For `n ≥ 2`, `famFnEx n` omits every `a` with `a.re ≤ 1` on `ball 0 1`. -/
theorem famFnEx_ne_of_re_le_one {n : ℕ} (hn : 2 ≤ n) {z a : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (ha : a.re ≤ 1) : famFnEx n z ≠ a := by
  intro h
  have hre : (famFnEx n z).re = a.re := congrArg Complex.re h
  linarith [one_lt_re_famFnEx hn hz]

/-- For `n ≥ 2`, `famFnEx n` omits `0` on `ball 0 1`. -/
lemma famFnEx_ne_zero {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    famFnEx n z ≠ 0 :=
  famFnEx_ne_of_re_le_one hn hz (by simp)

/-- For `n ≥ 2`, `famFnEx n` omits every `a ∈ ball 0 1` on `ball 0 1`. -/
lemma famFnEx_ne_of_mem_ball {n : ℕ} (hn : 2 ≤ n) {z a : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (ha : a ∈ ball (0 : ℂ) 1) : famFnEx n z ≠ a :=
  famFnEx_ne_of_re_le_one hn hz ((Complex.re_le_norm a).trans (mem_ball_zero_iff.mp ha).le)

/-! ### Analytic decompositions, harmonicity, sense-preserving, and non-constancy -/

private noncomputable def famH (n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) + ((1 + (n : ℂ) ^ 3) / 2) * z

private noncomputable def famG (n : ℕ) (z : ℂ) : ℂ :=
  ((1 - (n : ℂ) ^ 3) / 2) * z

private lemma famFnEx_eq_famH_add_conj (n : ℕ) (z : ℂ) :
    famFnEx n z = famH n z + conj (famG n z) := by
  have hreal : (1 - (n : ℂ) ^ 3) / 2 = (((1 - (n : ℝ) ^ 3) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hconj : conj ((1 - (n : ℂ) ^ 3) / 2) = (1 - (n : ℂ) ^ 3) / 2 := by
    rw [hreal, Complex.conj_ofReal]
  rw [famFnEx_apply, famH, famG, map_mul, hconj]

private lemma analyticOnNhd_famH (n : ℕ) : AnalyticOnNhd ℂ (famH n) (ball (0 : ℂ) 1) :=
  analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)

private lemma analyticOnNhd_famG (n : ℕ) : AnalyticOnNhd ℂ (famG n) (ball (0 : ℂ) 1) :=
  analyticOnNhd_const.mul analyticOnNhd_id

private lemma deriv_famH (n : ℕ) (z : ℂ) : deriv (famH n) z = (1 + (n : ℂ) ^ 3) / 2 := by
  have hd : HasDerivAt (famH n) (((1 + (n : ℂ) ^ 3) / 2) * 1) z := by
    change HasDerivAt (fun w ↦ (n : ℂ) + ((1 + (n : ℂ) ^ 3) / 2) * w) _ z
    exact ((hasDerivAt_id z).const_mul ((1 + (n : ℂ) ^ 3) / 2)).const_add (n : ℂ)
  simpa only [mul_one] using hd.deriv

private lemma deriv_famG (n : ℕ) (z : ℂ) : deriv (famG n) z = (1 - (n : ℂ) ^ 3) / 2 := by
  have hd : HasDerivAt (famG n) (((1 - (n : ℂ) ^ 3) / 2) * 1) z := by
    change HasDerivAt (fun w ↦ ((1 - (n : ℂ) ^ 3) / 2) * w) _ z
    exact (hasDerivAt_id z).const_mul ((1 - (n : ℂ) ^ 3) / 2)
  simpa only [mul_one] using hd.deriv

/-- `famFnEx n` admits an analytic decomposition `h + conj ∘ g` on `ball 0 1` with `g 0 = 0`. -/
theorem exists_add_conj_famFnEx (n : ℕ) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, famFnEx n z = h z + conj (g z) :=
  ⟨famH n, famG n, analyticOnNhd_famH n, analyticOnNhd_famG n,
    by simp [famG], fun z _ ↦ famFnEx_eq_famH_add_conj n z⟩

/-- Every `f ∈ famEx` admits an analytic decomposition `h + conj ∘ g` on `ball 0 1` with
`g 0 = 0`. -/
theorem exists_add_conj_of_mem_famEx {f : ℂ → ℂ} (hf : f ∈ famEx) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z) := by
  rcases mem_famEx_iff.mp hf with rfl | ⟨n, _, rfl⟩
  · exact ⟨id, fun _ ↦ 0, analyticOnNhd_id, analyticOnNhd_const, rfl, fun z _ ↦ by simp⟩
  · exact exists_add_conj_famFnEx n

/-- `famFnEx n` is harmonic on `ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_famFnEx (n : ℕ) : HarmonicOnNhd (famFnEx n) (ball (0 : ℂ) 1) := by
  have heq : famFnEx n = fun z ↦ famH n z + conj (famG n z) :=
    funext (famFnEx_eq_famH_add_conj n)
  rw [heq]
  exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
    (analyticOnNhd_famH n) (analyticOnNhd_famG n)

/-- Every `f ∈ famEx` is harmonic on `ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_of_mem_famEx {f : ℂ → ℂ} (hf : f ∈ famEx) :
    HarmonicOnNhd f (ball (0 : ℂ) 1) := by
  rcases mem_famEx_iff.mp hf with rfl | ⟨n, _, rfl⟩
  · exact fun _ _ ↦ analyticAt_id.harmonicAt
  · exact harmonicOnNhd_famFnEx n

/-- For `n ≥ 1`, `famFnEx n` is sense-preserving on `ball (0 : ℂ) 1`. -/
theorem isSensePreservingOn_famFnEx {n : ℕ} (hn : 1 ≤ n) :
    IsSensePreservingOn (famFnEx n) (ball (0 : ℂ) 1) := by
  have heq : famFnEx n = fun z ↦ famH n z + conj (famG n z) :=
    funext (famFnEx_eq_famH_add_conj n)
  rw [heq, Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ (analyticOnNhd_famH n z hz).differentiableAt)
    (fun z hz ↦ (analyticOnNhd_famG n z hz).differentiableAt)]
  intro z _
  rw [deriv_famG, deriv_famH]
  have h1 : (1 - (n : ℂ) ^ 3) / 2 = (((1 - (n : ℝ) ^ 3) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (1 + (n : ℂ) ^ 3) / 2 = (((1 + (n : ℝ) ^ 3) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcub : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
  have hr : |(1 + (n : ℝ) ^ 3) / 2| = (1 + (n : ℝ) ^ 3) / 2 := abs_of_pos (by linarith)
  rw [hr, abs_lt]
  constructor <;> linarith

/-- Every `f ∈ famEx` is sense-preserving on `ball (0 : ℂ) 1`. -/
theorem isSensePreservingOn_of_mem_famEx {f : ℂ → ℂ} (hf : f ∈ famEx) :
    IsSensePreservingOn f (ball (0 : ℂ) 1) := by
  rcases mem_famEx_iff.mp hf with rfl | ⟨n, hn, rfl⟩
  · exact Complex.isSensePreservingOn_id _
  · exact isSensePreservingOn_famFnEx (by omega)

/-- `famFnEx n` is non-constant on `ball (0 : ℂ) 1`. -/
theorem not_const_famFnEx (n : ℕ) :
    ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, famFnEx n z = c := by
  rintro ⟨c, hc⟩
  have h0 : famFnEx n 0 = c := hc 0 (mem_ball_self one_pos)
  have h1 : famFnEx n ((1 / 2 : ℝ) : ℂ) = c := hc ((1 / 2 : ℝ) : ℂ) (by
    rw [mem_ball_zero_iff, Complex.norm_real]
    norm_num)
  have hre := congrArg Complex.re (h0.trans h1.symm)
  rw [re_famFnEx, re_famFnEx] at hre
  simp at hre

/-- Every `f ∈ famEx` is non-constant on `ball (0 : ℂ) 1`. -/
theorem not_const_of_mem_famEx {f : ℂ → ℂ} (hf : f ∈ famEx) :
    ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c := by
  rcases mem_famEx_iff.mp hf with rfl | ⟨n, _, rfl⟩
  · rintro ⟨c, hc⟩
    have h0 : (0 : ℂ) = c := hc 0 (mem_ball_self one_pos)
    have h1 : ((1 / 2 : ℝ) : ℂ) = c := hc ((1 / 2 : ℝ) : ℂ) (by
      rw [mem_ball_zero_iff, Complex.norm_real]
      norm_num)
    have hre := congrArg Complex.re (h0.trans h1.symm)
    simp at hre
  · exact not_const_famFnEx n

/-! ### Test sets `famTestSet`, failure of `φ`-normality, and non-vacuity -/

/-- Explicit test set `famTestSet m = { j / (m + 1) : j = 0, ..., m - 1 }` of cardinality `m` in
`[0, 1) ⊂ ball 0 1`. -/
noncomputable def famTestSet (m : ℕ) : Finset ℂ :=
  (Finset.range m).image (fun j : ℕ ↦ (((j : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ))

/-- Definition-level unfolding of `famTestSet`. -/
lemma famTestSet_def (m : ℕ) :
    famTestSet m = (Finset.range m).image (fun j : ℕ ↦ (((j : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ)) := by
  rfl

/-- `famTestSet m` has exact cardinality `m`. -/
theorem card_famTestSet (m : ℕ) : (famTestSet m).card = m := by
  rw [famTestSet_def, Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro j₁ j₂ h
  have hreal : (j₁ : ℝ) / ((m : ℝ) + 1) = (j₂ : ℝ) / ((m : ℝ) + 1) := Complex.ofReal_injective h
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  exact Nat.cast_injective ((div_left_inj₀ hm).mp hreal)

/-- `famTestSet m` lies inside `ball (0 : ℂ) 1`. -/
theorem famTestSet_subset_ball (m : ℕ) : (famTestSet m : Set ℂ) ⊆ ball (0 : ℂ) 1 := by
  intro a ha
  rw [Finset.mem_coe, famTestSet_def, Finset.mem_image] at ha
  rcases ha with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  have hjr : (j : ℝ) < (m : ℝ) := by exact_mod_cast hj
  have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [div_lt_one hden]
  linarith

/-- Every point of `famTestSet m` satisfies `a.re ≤ 1`. -/
lemma re_le_one_of_mem_famTestSet {m : ℕ} {a : ℂ} (ha : a ∈ (famTestSet m : Set ℂ)) :
    a.re ≤ 1 :=
  (Complex.re_le_norm a).trans (mem_ball_zero_iff.mp (famTestSet_subset_ball m ha)).le

/-- Any `f ∈ famEx` taking a value of `famTestSet m` on `ball 0 1` must equal `id`. -/
lemma eq_id_of_mem_famEx_of_mem_famTestSet {f : ℂ → ℂ} (hf : f ∈ famEx) {m : ℕ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hfz : f z ∈ (famTestSet m : Set ℂ)) : f = id := by
  rcases mem_famEx_iff.mp hf with rfl | ⟨n, hn, rfl⟩
  · rfl
  · exact False.elim (famFnEx_ne_of_re_le_one hn hz (re_le_one_of_mem_famTestSet hfz) rfl)

/-- Any `f ∈ famEx` vanishing at a point of `ball 0 1` must equal `id`. -/
lemma eq_id_of_mem_famEx_of_eq_zero {f : ℂ → ℂ} (hf : f ∈ famEx) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hfz : f z = 0) : f = id := by
  rcases mem_famEx_iff.mp hf with rfl | ⟨n, hn, rfl⟩
  · rfl
  · exact False.elim (famFnEx_ne_zero hn hz hfz)

/-- Exact spherical derivative at the origin:
`harmonicSphericalDeriv (famFnEx n) 0 = n^3 / (1 + n^2)`. -/
theorem harmonicSphericalDeriv_famFnEx_zero {n : ℕ} (hn : 1 ≤ n) :
    harmonicSphericalDeriv (famFnEx n) 0 = (n : ℝ) ^ 3 / (1 + (n : ℝ) ^ 2) := by
  have heq : famFnEx n =ᶠ[𝓝 (0 : ℂ)] fun z ↦ famH n z + conj (famG n z) :=
    Eventually.of_forall (famFnEx_eq_famH_add_conj n)
  rw [harmonicSphericalDeriv_add_conj
    (analyticOnNhd_famH n 0 (mem_ball_self one_pos))
    (analyticOnNhd_famG n 0 (mem_ball_self one_pos)) heq,
    deriv_famH, deriv_famG]
  have h1 : (1 - (n : ℂ) ^ 3) / 2 = (((1 - (n : ℝ) ^ 3) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (1 + (n : ℂ) ^ 3) / 2 = (((1 + (n : ℝ) ^ 3) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hf0 : famFnEx n 0 = (n : ℂ) := by simp [famFnEx_apply]
  rw [h1, h2, hf0, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcub : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
  rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]
  ring

private lemma div_two_le_cube_div_one_add_sq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 2 ≤ (n : ℝ) ^ 3 / (1 + (n : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ zero_lt_two hpos]
  nlinarith

/-- For every smoothly increasing weight `φ`, `famEx` is not `φ`-normal on `ball (0 : ℂ) 1`. -/
theorem not_isPhiNormalHarmonicFamily_famEx {φ : ℝ → ℝ} (hφ : IsSmoothlyIncreasing φ) :
    ¬ IsPhiNormalHarmonicFamily φ famEx := by
  rw [isSmoothlyIncreasing_def] at hφ
  have hφ0_pos : 0 < φ 0 := hφ.2.1 0 ⟨le_rfl, one_pos⟩
  rw [isPhiNormalHarmonicFamily_iff]
  rintro ⟨_, hfam⟩
  obtain ⟨M, hM_pos, hM⟩ := hfam {(0 : ℂ)}
    (singleton_subset_iff.mpr (mem_ball_self one_pos)) isCompact_singleton
  let n : ℕ := max 2 (Nat.ceil (2 * M * φ 0) + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := by omega
  have hceil : 2 * M * φ 0 ≤ (Nat.ceil (2 * M * φ 0) : ℝ) := Nat.le_ceil _
  have hn_ge : 2 * M * φ 0 + 1 ≤ (n : ℝ) := by
    have hle : Nat.ceil (2 * M * φ 0) + 1 ≤ n := le_max_right _ _
    have hle' : ((Nat.ceil (2 * M * φ 0) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith
  have hbound := hM (famFnEx n) (famFnEx_mem_famEx hn2) 0 (mem_singleton 0)
  rw [norm_zero, harmonicSphericalDeriv_famFnEx_zero hn1] at hbound
  have hlt : M < ((n : ℝ) ^ 3 / (1 + (n : ℝ) ^ 2)) / φ 0 := by
    rw [lt_div_iff₀ hφ0_pos]
    have h1 : M * φ 0 < (n : ℝ) / 2 := by linarith
    exact h1.trans_le (div_two_le_cube_div_one_add_sq hn1)
  linarith

/-- Non-vacuity of the standing family hypotheses on `(phiEx, famEx)`: `phiEx` is smoothly
increasing, `famEx` is nonempty, every member is harmonic, sense-preserving, non-constant, and
admits a canonical `h + conj ∘ g` decomposition with `g 0 = 0`, `id ∈ famEx` vanishes at `0`, and
for every `m > 0`, `famTestSet m` has cardinality `m` in `ball 0 1` with every test value
attained by `id ∈ famEx`. -/
theorem standing_hypotheses_family_inhabited :
    ∃ φ : ℝ → ℝ, IsSmoothlyIncreasing φ ∧
      famEx.Nonempty ∧
      (∀ f ∈ famEx, HarmonicOnNhd f (ball (0 : ℂ) 1)) ∧
      (∀ f ∈ famEx, IsSensePreservingOn f (ball (0 : ℂ) 1)) ∧
      (∀ f ∈ famEx, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) ∧
      (∀ f ∈ famEx, ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
      (∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z = 0) ∧
      (∀ m : ℕ, 0 < m → (famTestSet m).card = m ∧
        (famTestSet m : Set ℂ) ⊆ ball (0 : ℂ) 1 ∧
        ∀ a ∈ famTestSet m, ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z = a) := by
  refine ⟨phiEx, isSmoothlyIncreasing_phiEx, famEx_nonempty,
    fun _ hf ↦ harmonicOnNhd_of_mem_famEx hf,
    fun _ hf ↦ isSensePreservingOn_of_mem_famEx hf,
    fun _ hf ↦ not_const_of_mem_famEx hf,
    fun _ hf ↦ exists_add_conj_of_mem_famEx hf,
    ⟨id, id_mem_famEx, 0, mem_ball_self one_pos, rfl⟩,
    fun m _ ↦ ⟨card_famTestSet m, famTestSet_subset_ball m, fun a ha ↦
      ⟨id, id_mem_famEx, a, famTestSet_subset_ball m ha, rfl⟩⟩⟩

/-! ### Non-existence of rescaling limits for `famEx` when `β ∈ (-1, 0]` -/

private lemma one_le_of_isSmoothlyIncreasing {φ : ℝ → ℝ} (hφ : IsSmoothlyIncreasing φ)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 1 ≤ φ r := by
  rw [isSmoothlyIncreasing_def] at hφ
  have hpos : 0 < φ r := hφ.2.1 r hr
  have hmul : 1 ≤ φ r * (1 - r) := hφ.2.2.2.1 r hr
  have h1r : 1 - r ≤ 1 := by linarith [hr.1]
  exact hmul.trans (mul_le_of_le_one_right hpos.le h1r)

/-- For every smoothly increasing `φ` (in particular `phiEx`) and every `β ∈ Ioc (-1 : ℝ) 0`, no
rescaling sequence `((ρ n / φ ‖z n‖) ^ β) * f n (z n + ρ n * η / φ ‖z n‖)` with `f n ∈ famEx`,
`z n ∈ ball 0 1`, `ρ n ∈ Ioo 0 1`, `ρ n → 0` can converge pointwise on `ℂ` (hence in particular
locally uniformly) to a non-constant mapping `F : ℂ → ℂ`. -/
theorem not_exists_rescaling_famEx {φ : ℝ → ℝ} (hφ : IsSmoothlyIncreasing φ)
    {β : ℝ} (hβ : β ∈ Ioc (-1 : ℝ) 0) :
    ¬ ∃ (z : ℕ → ℂ) (f : ℕ → ℂ → ℂ) (ρ : ℕ → ℝ) (F : ℂ → ℂ),
      (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
      (∀ n, f n ∈ famEx) ∧
      (∀ n, ρ n ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      (¬ ∃ c : ℂ, ∀ η : ℂ, F η = c) ∧
      (∀ η : ℂ, Tendsto (fun n ↦ (((ρ n / φ ‖z n‖) ^ β : ℝ) : ℂ) *
        f n (z n + (ρ n : ℂ) * η / (φ ‖z n‖ : ℂ))) atTop (𝓝 (F η))) := by
  rintro ⟨z, f, ρ, F, hz, hf, hρ, hρ_lim, hF_nonconst, hpt⟩
  let c : ℕ → ℝ := fun n ↦ ρ n / φ ‖z n‖
  let Fn : ℕ → ℂ → ℂ := fun n η ↦
    (((c n) ^ β : ℝ) : ℂ) * f n (z n + (ρ n : ℂ) * η / (φ ‖z n‖ : ℂ))
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    have hzn : ‖z n‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg _, mem_ball_zero_iff.mp (hz n)⟩
    have hφ1 : 1 ≤ φ ‖z n‖ := one_le_of_isSmoothlyIncreasing hφ hzn
    exact div_pos (hρ n).1 (by linarith)
  have hc_le_ρ : ∀ n, c n ≤ ρ n := fun n ↦ by
    have hzn : ‖z n‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg _, mem_ball_zero_iff.mp (hz n)⟩
    exact div_le_self (hρ n).1.le (one_le_of_isSmoothlyIncreasing hφ hzn)
  have hc_lt_one : ∀ n, c n < 1 := fun n ↦ (hc_le_ρ n).trans_lt (hρ n).2
  have hc_lim : Tendsto c atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hρ_lim
      (fun n ↦ (hc_pos n).le) hc_le_ρ
  have hc_rpow_ge : ∀ n, 1 ≤ (c n) ^ β := fun n ↦ by
    simpa using Real.rpow_le_rpow_of_nonpos (hc_pos n) (hc_lt_one n).le hβ.2
  have hc_pow_succ_lim : Tendsto (fun n ↦ (c n) ^ (β + 1)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (β + 1)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hβ.1])).continuousAt
    have h0 : (0 : ℝ) ^ (β + 1) = 0 := Real.zero_rpow (by linarith [hβ.1])
    simpa [Function.comp_def, h0] using hcont.tendsto.comp hc_lim
  have hc_mul : ∀ n, (c n) ^ β * c n = (c n) ^ (β + 1) := fun n ↦ by
    conv_lhs => rhs; rw [← Real.rpow_one (c n)]
    exact (Real.rpow_add (hc_pos n) β 1).symm
  have harg_eq : ∀ n (η : ℂ),
      z n + (ρ n : ℂ) * η / (φ ‖z n‖ : ℂ) = z n + (c n : ℂ) * η := fun n η ↦ by
    simp only [c]; push_cast; ring
  have hF0_lim : Tendsto (fun n ↦ Fn n 0) atTop (𝓝 (F 0)) := hpt 0
  have hconst : ∀ η : ℂ, F η = F 0 := by
    intro η
    have hdiff_F : Tendsto (fun n ↦ Fn n η - Fn n 0) atTop (𝓝 (F η - F 0)) :=
      (hpt η).sub hF0_lim
    by_cases hfreq : ∃ᶠ n in atTop, f n = id
    · let l : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | f n = id}
      have hl_ne : l.NeBot := Filter.inf_principal_neBot_iff.mpr fun U hU ↦
        let ⟨n, hn, hU'⟩ := (hfreq.and_eventually hU).exists
        ⟨n, hU', hn⟩
      have hdiff_Fl : Tendsto (fun n ↦ Fn n η - Fn n 0) l (𝓝 (F η - F 0)) :=
        hdiff_F.mono_left inf_le_left
      have hdiff_zero_top :
          Tendsto (fun n ↦ (((c n) ^ (β + 1) : ℝ) : ℂ) * η) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n ↦ (((c n) ^ (β + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp hc_pow_succ_lim
        simpa using h0.mul_const η
      have hdiff_zero_l : Tendsto (fun n ↦ Fn n η - Fn n 0) l (𝓝 0) := by
        refine (hdiff_zero_top.mono_left inf_le_left).congr' ?_
        filter_upwards [mem_inf_of_right (mem_principal_self _)] with n hn
        change f n = id at hn
        simp only [Fn, hn, id_eq, mul_zero, add_zero, harg_eq]
        rw [← hc_mul n]
        push_cast
        ring
      exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_Fl hdiff_zero_l)
    · have hev_ne_id : ∀ᶠ n in atTop, f n ≠ id := not_frequently.mp hfreq
      have hev_norm : ∀ᶠ n in atTop, ‖Fn n 0‖ ≤ ‖F 0‖ + 1 :=
        hF0_lim.norm.eventually (Iio_mem_nhds (by linarith [norm_nonneg (F 0)])) |>.mono
          fun _ hn ↦ hn.le
      let M : ℝ := ‖F 0‖ + 2
      have hM_nonneg : 0 ≤ M := by positivity
      have hev_m : ∀ᶠ n in atTop, ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) ≤ M ∧ f n = famFnEx m := by
        refine (hev_ne_id.and hev_norm).mono fun n ⟨hne, hnorm⟩ ↦ ?_
        rcases mem_famEx_iff.mp (hf n) with hid | ⟨m, hm2, hfm⟩
        · exact False.elim (hne hid)
        · refine ⟨m, hm2, ?_, hfm⟩
          have hre_pos : 0 < (famFnEx m (z n)).re :=
            lt_trans zero_lt_one (one_lt_re_famFnEx hm2 (hz n))
          have hfn0 : Fn n 0 = (((c n) ^ β : ℝ) : ℂ) * famFnEx m (z n) := by
            simp [Fn, hfm]
          have hre_fn0 : (Fn n 0).re = (c n) ^ β * (famFnEx m (z n)).re := by
            rw [hfn0]
            simp
          have hm1 : (m : ℝ) - 1 ≤ (famFnEx m (z n)).re := (sub_one_lt_re_famFnEx m (hz n)).le
          have hle1 : (m : ℝ) - 1 ≤ (c n) ^ β * (famFnEx m (z n)).re :=
            hm1.trans (le_mul_of_one_le_left hre_pos.le (hc_rpow_ge n))
          have hle2 : (Fn n 0).re ≤ ‖Fn n 0‖ := Complex.re_le_norm _
          linarith
      let C : ℝ := |η.re| + M ^ 3 * |η.im|
      have hC_nonneg : 0 ≤ C := by positivity
      have hev_diff : ∀ᶠ n in atTop, ‖Fn n η - Fn n 0‖ ≤ (c n) ^ (β + 1) * C := by
        refine hev_m.mono fun n ⟨m, _, hmM, hfm⟩ ↦ ?_
        have hstep : Fn n η - Fn n 0 =
            (((c n) ^ (β + 1) : ℝ) : ℂ) *
              ((η.re : ℂ) + Complex.I * (((m : ℝ) ^ 3 * η.im : ℝ) : ℂ)) := by
          simp only [Fn, hfm, mul_zero, add_zero, harg_eq, ← mul_sub]
          rw [famFnEx_sub_famFnEx]
          have hcre : ((c n : ℂ) * η).re = c n * η.re := by simp
          have hcim : ((c n : ℂ) * η).im = c n * η.im := by simp
          rw [hcre, hcim]
          have heq_fac : ((((c n) * η.re : ℝ) : ℂ) +
              Complex.I * (((m : ℝ) ^ 3 * (c n * η.im) : ℝ) : ℂ)) =
              (c n : ℂ) * ((η.re : ℂ) + Complex.I * (((m : ℝ) ^ 3 * η.im : ℝ) : ℂ)) := by
            push_cast; ring
          rw [heq_fac, ← mul_assoc, ← Complex.ofReal_mul, hc_mul n]
        rw [hstep, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (hc_pos n).le _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hc_pos n).le _)
        have htri : ‖(η.re : ℂ) + Complex.I * (((m : ℝ) ^ 3 * η.im : ℝ) : ℂ)‖ ≤
            |η.re| + (m : ℝ) ^ 3 * |η.im| := by
          refine (norm_add_le _ _).trans ?_
          have hm3 : |(m : ℝ) ^ 3| = (m : ℝ) ^ 3 :=
            abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) 3)
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hm3]
        have hcub : (m : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmM 3
        exact htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcub (abs_nonneg _)))
      have hdiff_zero : Tendsto (fun n ↦ Fn n η - Fn n 0) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim_rhs : Tendsto (fun n ↦ (c n) ^ (β + 1) * C) atTop (𝓝 0) := by
          simpa using hc_pow_succ_lim.mul_const C
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_diff
      exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_F hdiff_zero)
  exact hF_nonconst ⟨F 0, hconst⟩

/-! ### Helper estimates on `id` for the family preimage suprema -/

private lemma iteratedDeriv_id_of_two_le {m : ℕ} (hm : 2 ≤ m) (z : ℂ) :
    iteratedDeriv m (id : ℂ → ℂ) z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [iteratedDeriv_succ', deriv_id', iteratedDeriv_succ', deriv_const']
  simp

private lemma harmonicAnalyticDeriv_id_of_two_le {m : ℕ} (hm : 2 ≤ m) (z : ℂ) :
    harmonicAnalyticDeriv id m z = 0 := by
  have heq : (id : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ id w + conj (0 : ℂ) :=
    Eventually.of_forall fun w ↦ by simp
  rw [harmonicAnalyticDeriv_add_conj analyticAt_id analyticAt_const heq (by omega)]
  exact iteratedDeriv_id_of_two_le hm z

private lemma harmonicCoanalyticDeriv_id (m : ℕ) (z : ℂ) :
    harmonicCoanalyticDeriv id m z = 0 := by
  cases m with
  | zero => rw [harmonicCoanalyticDeriv_zero]
  | succ k =>
      have heq : (id : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ id w + conj (0 : ℂ) :=
        Eventually.of_forall fun w ↦ by simp
      rw [harmonicCoanalyticDeriv_add_conj analyticAt_id analyticAt_const heq (Nat.succ_pos k)]
      simp

private lemma harmonicSphericalDeriv_id_le_one (z : ℂ) :
    harmonicSphericalDeriv id z ≤ 1 := by
  have heq : (id : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ id w + conj (0 : ℂ) :=
    Eventually.of_forall fun w ↦ by simp
  rw [harmonicSphericalDeriv_add_conj analyticAt_id analyticAt_const heq]
  simp only [deriv_id, deriv_const', norm_one, norm_zero, add_zero, id_eq]
  exact div_le_self zero_le_one (by linarith [sq_nonneg ‖z‖])

private lemma norm_harmonicIteratedDeriv_id_le_one (i : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicIteratedDeriv id i z‖ ≤ 1 := by
  rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
  · have : i = 0 := by omega
    subst this
    rw [harmonicIteratedDeriv_zero]
    exact (mem_ball_zero_iff.mp hz).le
  · have heq : (id : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ id w + conj (0 : ℂ) :=
      Eventually.of_forall fun w ↦ by simp
    rw [harmonicIteratedDeriv_succ,
      harmonicAnalyticDeriv_add_conj analyticAt_id analyticAt_const heq le_rfl,
      harmonicCoanalyticDeriv_add_conj analyticAt_id analyticAt_const heq le_rfl]
    simp
  · rw [show i = (i - 1) + 1 by omega, harmonicIteratedDeriv_succ,
      harmonicAnalyticDeriv_id_of_two_le (by omega) z,
      harmonicCoanalyticDeriv_id (i - 1 + 1) z, map_zero, add_zero, norm_zero]
    exact zero_le_one

private lemma harmonicExtendedSphericalDeriv_id_div_phiEx_le_one {k : ℕ} (hk : 1 ≤ k)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicExtendedSphericalDeriv id k z / phiEx ‖z‖ ^ k ≤ 1 := by
  have hφ : 1 ≤ phiEx ‖z‖ := one_le_phiEx_of_mem_Ico ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  have hden : 1 ≤ phiEx ‖z‖ ^ k := one_le_pow₀ hφ
  refine (div_le_self (harmonicExtendedSphericalDeriv_nonneg id k z) hden).trans ?_
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [harmonicExtendedSphericalDeriv_one]
    exact harmonicSphericalDeriv_id_le_one z
  · rw [harmonicExtendedSphericalDeriv_apply, harmonicAnalyticDeriv_id_of_two_le hk2 z,
      harmonicCoanalyticDeriv_id k z, norm_zero, add_zero, zero_div]
    exact zero_le_one

private lemma bddAbove_famEx_zero_preimage (k : ℕ) :
    BddAbove {r : ℝ | ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z = 0 ∧
      ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} := by
  refine ⟨1, ?_⟩
  rintro r ⟨f, hf, z, hz, hfz, i, _, rfl⟩
  have hid : f = id := eq_id_of_mem_famEx_of_eq_zero hf hz hfz
  subst hid
  exact norm_harmonicIteratedDeriv_id_le_one i hz

private lemma bddAbove_famEx_extendedSpherical_preimage (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    BddAbove {r : ℝ | ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1,
      f z ∈ (famTestSet m : Set ℂ) ∧
      r = harmonicExtendedSphericalDeriv f k z / phiEx ‖z‖ ^ k} := by
  refine ⟨1, ?_⟩
  rintro r ⟨f, hf, z, hz, hfz, rfl⟩
  have hid : f = id := eq_id_of_mem_famEx_of_mem_famTestSet hf hz hfz
  subst hid
  exact harmonicExtendedSphericalDeriv_id_div_phiEx_le_one hk hz

private lemma bddAbove_famEx_higherDerivRatio_preimage (m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (h g : (ℂ → ℂ) → ℂ → ℂ)
    (hrep : ∀ f ∈ famEx, AnalyticOnNhd ℂ (h f) (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (g f) (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = h f z + conj (g f z)) :
    BddAbove {r : ℝ | ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1,
      f z ∈ (famTestSet m : Set ℂ) ∧
      r = (‖iteratedDeriv (k + 1) (h f) z‖ + ‖iteratedDeriv (k + 1) (g f) z‖) /
        (1 + (‖iteratedDeriv k (h f) z‖ + ‖iteratedDeriv k (g f) z‖) ^ (k + 1))} := by
  refine ⟨0, ?_⟩
  rintro r ⟨f, hf, z, hz, hfz, rfl⟩
  have hid : f = id := eq_id_of_mem_famEx_of_mem_famTestSet hf hz hfz
  subst hid
  rcases hrep id id_mem_famEx with ⟨hh, hg, heq⟩
  have hev : (id : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ h id w + conj (g id w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact heq w hw
  have hh_eq : iteratedDeriv (k + 1) (h id) z = 0 := by
    rw [← harmonicAnalyticDeriv_add_conj (hh z hz) (hg z hz) hev (by omega)]
    exact harmonicAnalyticDeriv_id_of_two_le (by omega) z
  have hg_eq : iteratedDeriv (k + 1) (g id) z = 0 := by
    rw [← harmonicCoanalyticDeriv_add_conj (hh z hz) (hg z hz) hev (by omega)]
    exact harmonicCoanalyticDeriv_id (k + 1) z
  rw [hh_eq, hg_eq, norm_zero, add_zero, zero_div]

private lemma bddAbove_famEx_spherical_preimage (m : ℕ) :
    BddAbove {r : ℝ | ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1,
      f z ∈ (famTestSet m : Set ℂ) ∧ r = harmonicSphericalDeriv f z / phiEx ‖z‖} := by
  refine ⟨1, ?_⟩
  rintro r ⟨f, hf, z, hz, hfz, rfl⟩
  have hid : f = id := eq_id_of_mem_famEx_of_mem_famTestSet hf hz hfz
  subst hid
  simpa only [← harmonicExtendedSphericalDeriv_one, pow_one] using
    harmonicExtendedSphericalDeriv_id_div_phiEx_le_one le_rfl hz

private lemma famEx_not_isPhiNormalHarmonicFamily_of_criterion
    (hH : IsSmoothlyIncreasing phiEx →
      famEx.Nonempty →
      (∀ f ∈ famEx, HarmonicOnNhd f (ball (0 : ℂ) 1)) →
      (∀ f ∈ famEx, IsSensePreservingOn f (ball (0 : ℂ) 1)) →
      (∀ f ∈ famEx, ∃ h₀ g₀ : ℂ → ℂ, AnalyticOnNhd ℂ h₀ (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g₀ (ball (0 : ℂ) 1) ∧ g₀ 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h₀ z + conj (g₀ z)) →
      (∀ f ∈ famEx, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      IsPhiNormalHarmonicFamily phiEx famEx) :
    False :=
  not_isPhiNormalHarmonicFamily_famEx isSmoothlyIncreasing_phiEx
    (hH isSmoothlyIncreasing_phiEx famEx_nonempty
      (fun _ hf ↦ harmonicOnNhd_of_mem_famEx hf)
      (fun _ hf ↦ isSensePreservingOn_of_mem_famEx hf)
      (fun _ hf ↦ exists_add_conj_of_mem_famEx hf)
      (fun _ hf ↦ not_const_of_mem_famEx hf))

private lemma famEx_not_isPhiNormalHarmonicFamily_of_k_criterion {k : ℕ} (m : ℕ) (hk : 1 ≤ k)
    (hH : IsSmoothlyIncreasing phiEx →
      famEx.Nonempty →
      (∀ f ∈ famEx, HarmonicOnNhd f (ball (0 : ℂ) 1)) →
      (∀ f ∈ famEx, IsSensePreservingOn f (ball (0 : ℂ) 1)) →
      (∀ f ∈ famEx, ∃ h₀ g₀ : ℂ → ℂ, AnalyticOnNhd ℂ h₀ (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g₀ (ball (0 : ℂ) 1) ∧ g₀ 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h₀ z + conj (g₀ z)) →
      (∀ f ∈ famEx, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      (∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z = 0) →
      BddAbove {r : ℝ | ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z = 0 ∧
        ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} →
      (famTestSet m).card = m →
      (∀ a ∈ famTestSet m, ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z = a) →
      BddAbove {r : ℝ | ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (famTestSet m : Set ℂ) ∧
        r = harmonicExtendedSphericalDeriv f k z / phiEx ‖z‖ ^ k} →
      IsPhiNormalHarmonicFamily phiEx famEx) :
    False :=
  famEx_not_isPhiNormalHarmonicFamily_of_criterion fun hφ hne hharm hsp hrep hnc ↦
    hH hφ hne hharm hsp hrep hnc
      ⟨id, id_mem_famEx, 0, mem_ball_self one_pos, rfl⟩
      (bddAbove_famEx_zero_preimage k)
      (card_famTestSet m)
      (fun a ha ↦ ⟨id, id_mem_famEx, a, famTestSet_subset_ball m ha, rfl⟩)
      (bddAbove_famEx_extendedSpherical_preimage m hk)

private lemma famEx_not_isPhiNormalHarmonicFamily_of_k_higherDeriv_criterion {k : ℕ} (m : ℕ)
    (hk : 1 ≤ k)
    (hH : IsSmoothlyIncreasing phiEx →
      famEx.Nonempty →
      (∀ f ∈ famEx, HarmonicOnNhd f (ball (0 : ℂ) 1)) →
      (∀ f ∈ famEx, IsSensePreservingOn f (ball (0 : ℂ) 1)) →
      (∀ f ∈ famEx, ∃ h₀ g₀ : ℂ → ℂ, AnalyticOnNhd ℂ h₀ (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g₀ (ball (0 : ℂ) 1) ∧ g₀ 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h₀ z + conj (g₀ z)) →
      (∀ f ∈ famEx, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      (∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z = 0) →
      BddAbove {r : ℝ | ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z = 0 ∧
        ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} →
      (famTestSet m).card = m →
      (∀ a ∈ famTestSet m, ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z = a) →
      BddAbove {r : ℝ | ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (famTestSet m : Set ℂ) ∧
        r = harmonicExtendedSphericalDeriv f k z / phiEx ‖z‖ ^ k} →
      (∀ h g : (ℂ → ℂ) → ℂ → ℂ,
        (∀ f ∈ famEx, AnalyticOnNhd ℂ (h f) (ball (0 : ℂ) 1) ∧
          AnalyticOnNhd ℂ (g f) (ball (0 : ℂ) 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, f z = h f z + conj (g f z)) →
        BddAbove {r : ℝ | ∃ f ∈ famEx, ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (famTestSet m : Set ℂ) ∧
          r = (‖iteratedDeriv (k + 1) (h f) z‖ + ‖iteratedDeriv (k + 1) (g f) z‖) /
            (1 + (‖iteratedDeriv k (h f) z‖ + ‖iteratedDeriv k (g f) z‖) ^ (k + 1))}) →
      IsPhiNormalHarmonicFamily phiEx famEx) :
    False :=
  famEx_not_isPhiNormalHarmonicFamily_of_k_criterion m hk fun
    hφ hne hharm hsp hrep hnc hz0 hbdd0 hcard hatt hbddE ↦
    hH hφ hne hharm hsp hrep hnc hz0 hbdd0 hcard hatt hbddE
      (fun h g hrep' ↦ bddAbove_famEx_higherDerivRatio_preimage m hk h g hrep')

/-! ### Public disproof theorems (standard Lean axioms only) -/

/-- Disproof of `Result 1.3` (`\label{threevalue}`, `Results_on_harmonic.tex:360-376`),
for `E.card = 3`. -/
theorem disproof_result_1_3 :
    ¬ ∀ (φ : ℝ → ℝ) (F : Set (ℂ → ℂ)) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      F.Nonempty →
      (∀ f ∈ F, HarmonicOnNhd f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, IsSensePreservingOn f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) →
      (∀ f ∈ F, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      E.card = 3 →
      (∀ a ∈ E, ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = a) →
      BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1,
        f z ∈ (E : Set ℂ) ∧ r = harmonicSphericalDeriv f z / φ ‖z‖} →
      IsPhiNormalHarmonicFamily φ F := by
  intro H
  exact famEx_not_isPhiNormalHarmonicFamily_of_criterion fun hφ hne hharm hsp hrep hnc ↦
    H phiEx famEx (famTestSet 3) hφ hne hharm hsp hrep hnc
      (card_famTestSet 3)
      (fun a ha ↦ ⟨id, id_mem_famEx, a, famTestSet_subset_ball 3 ha, rfl⟩)
      (bddAbove_famEx_spherical_preimage 3)

/-- Disproof of `Theorem 1.2` (`\label{mainfamily}`, `Results_on_harmonic.tex:389-413`),
for every `k ≥ 1` (`E.card = k + 2`). -/
theorem disproof_theorem_1_2 {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ (φ : ℝ → ℝ) (F : Set (ℂ → ℂ)) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      F.Nonempty →
      (∀ f ∈ F, HarmonicOnNhd f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, IsSensePreservingOn f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) →
      (∀ f ∈ F, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      (∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = 0) →
      BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = 0 ∧
        ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} →
      E.card = k + 2 →
      (∀ a ∈ E, ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = a) →
      BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (E : Set ℂ) ∧
        r = harmonicExtendedSphericalDeriv f k z / φ ‖z‖ ^ k} →
      IsPhiNormalHarmonicFamily φ F := by
  intro H
  exact famEx_not_isPhiNormalHarmonicFamily_of_k_criterion (k + 2) hk
    (H phiEx famEx (famTestSet (k + 2)))

/-- Disproof of `Theorem 1.4` (`\label{twovaluefamily}`, `Results_on_harmonic.tex:462-488`),
for `E.card = 2`, quantifying over arbitrary analytic decompositions `(h, g)` representing each
`f ∈ F` on `ball (0 : ℂ) 1`. -/
theorem disproof_theorem_1_4 :
    ¬ ∀ (φ : ℝ → ℝ) (F : Set (ℂ → ℂ)) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      F.Nonempty →
      (∀ f ∈ F, HarmonicOnNhd f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, IsSensePreservingOn f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, ∃ h₀ g₀ : ℂ → ℂ, AnalyticOnNhd ℂ h₀ (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g₀ (ball (0 : ℂ) 1) ∧ g₀ 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h₀ z + conj (g₀ z)) →
      (∀ f ∈ F, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      E.card = 2 →
      (∀ a ∈ E, ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = a) →
      BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (E : Set ℂ) ∧
        r = harmonicSphericalDeriv f z / φ ‖z‖} →
      (∀ h g : (ℂ → ℂ) → ℂ → ℂ,
        (∀ f ∈ F, AnalyticOnNhd ℂ (h f) (ball (0 : ℂ) 1) ∧
          AnalyticOnNhd ℂ (g f) (ball (0 : ℂ) 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, f z = h f z + conj (g f z)) →
        BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (E : Set ℂ) ∧
          r = (‖iteratedDeriv 2 (h f) z‖ + ‖iteratedDeriv 2 (g f) z‖) /
            (1 + (‖deriv (h f) z‖ + ‖deriv (g f) z‖) ^ 2)}) →
      IsPhiNormalHarmonicFamily φ F := by
  intro H
  exact famEx_not_isPhiNormalHarmonicFamily_of_criterion fun hφ hne hharm hsp hrep hnc ↦
    H phiEx famEx (famTestSet 2) hφ hne hharm hsp hrep hnc
      (card_famTestSet 2)
      (fun a ha ↦ ⟨id, id_mem_famEx, a, famTestSet_subset_ball 2 ha, rfl⟩)
      (bddAbove_famEx_spherical_preimage 2)
      (fun h g hrep' ↦ by
        simpa only [iteratedDeriv_one] using
          bddAbove_famEx_higherDerivRatio_preimage 2 le_rfl h g hrep')

/-- Disproof of the intended family statement of `Result 1.4` (`\label{bharti3}`,
`Results_on_harmonic.tex:494-527`), for every `k ≥ 1` (`E.card = k / 2 + 4`), quantifying over
arbitrary analytic decompositions `(h, g)` representing each `f ∈ F` on `ball (0 : ℂ) 1`. -/
theorem disproof_result_1_4_intended {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ (φ : ℝ → ℝ) (F : Set (ℂ → ℂ)) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      F.Nonempty →
      (∀ f ∈ F, HarmonicOnNhd f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, IsSensePreservingOn f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, ∃ h₀ g₀ : ℂ → ℂ, AnalyticOnNhd ℂ h₀ (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g₀ (ball (0 : ℂ) 1) ∧ g₀ 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h₀ z + conj (g₀ z)) →
      (∀ f ∈ F, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      (∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = 0) →
      BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = 0 ∧
        ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} →
      E.card = k / 2 + 4 →
      (∀ a ∈ E, ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = a) →
      BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (E : Set ℂ) ∧
        r = harmonicExtendedSphericalDeriv f k z / φ ‖z‖ ^ k} →
      (∀ h g : (ℂ → ℂ) → ℂ → ℂ,
        (∀ f ∈ F, AnalyticOnNhd ℂ (h f) (ball (0 : ℂ) 1) ∧
          AnalyticOnNhd ℂ (g f) (ball (0 : ℂ) 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, f z = h f z + conj (g f z)) →
        BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (E : Set ℂ) ∧
          r = (‖iteratedDeriv (k + 1) (h f) z‖ + ‖iteratedDeriv (k + 1) (g f) z‖) /
            (1 + (‖iteratedDeriv k (h f) z‖ + ‖iteratedDeriv k (g f) z‖) ^ (k + 1))}) →
      IsPhiNormalHarmonicFamily φ F := by
  intro H
  exact famEx_not_isPhiNormalHarmonicFamily_of_k_higherDeriv_criterion (k / 2 + 4) hk
    (H phiEx famEx (famTestSet (k / 2 + 4)))

/-- Disproof of the literal typo statement of `Result 1.4` (`\label{bharti3}`,
`Results_on_harmonic.tex:494-527`), where the third supremum ranges over a fixed `f ∈ F` and the
conclusion asserts `IsPhiNormalHarmonic φ f`, refuted via `F = {fEx}` and `f = fEx`. -/
theorem disproof_result_1_4_literal {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ (φ : ℝ → ℝ) (F : Set (ℂ → ℂ)) (f : ℂ → ℂ) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      F.Nonempty →
      (∀ g ∈ F, HarmonicOnNhd g (ball (0 : ℂ) 1)) →
      (∀ g ∈ F, IsSensePreservingOn g (ball (0 : ℂ) 1)) →
      (∀ g ∈ F, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, g z = c) →
      f ∈ F →
      (∃ h₀ g₀ : ℂ → ℂ, AnalyticOnNhd ℂ h₀ (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g₀ (ball (0 : ℂ) 1) ∧ g₀ 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h₀ z + conj (g₀ z)) →
      (ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ)).Nonempty →
      BddAbove {r : ℝ | ∃ g ∈ F, ∃ z ∈ ball (0 : ℂ) 1, g z = 0 ∧
        ∃ i < k, r = ‖harmonicIteratedDeriv g i z‖} →
      E.card = k / 2 + 4 →
      (∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) →
      BddAbove {r : ℝ | ∃ g ∈ F, ∃ z ∈ ball (0 : ℂ) 1, g z ∈ (E : Set ℂ) ∧
        r = harmonicExtendedSphericalDeriv g k z / φ ‖z‖ ^ k} →
      (∀ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) →
        BddAbove {r : ℝ | ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (E : Set ℂ) ∧
          r = (‖iteratedDeriv (k + 1) h z‖ + ‖iteratedDeriv (k + 1) g z‖) /
            (1 + (‖iteratedDeriv k h z‖ + ‖iteratedDeriv k g z‖) ^ (k + 1))}) →
      IsPhiNormalHarmonic φ f := by
  intro H
  have hnorm : IsPhiNormalHarmonic phiEx fEx := by
    refine H phiEx {fEx} fEx (famTestSet (k / 2 + 4)) isSmoothlyIncreasing_phiEx
      (singleton_nonempty fEx) ?_ ?_ ?_ (mem_singleton fEx) ?_ ?_ ?_
      (card_famTestSet (k / 2 + 4)) ?_ ?_ ?_
    · rintro g rfl; exact harmonicOnNhd_fEx
    · rintro g rfl; exact isSensePreservingOn_fEx
    · rintro g rfl; exact not_const_fEx
    · exact ⟨hEx, gEx, analyticOnNhd_hEx, analyticOnNhd_gEx, gEx_zero, fun z _ ↦ fEx_apply z⟩
    · exact ⟨0, mem_ball_self one_pos, fEx_zero⟩
    · obtain ⟨M, hM⟩ := bddAbove_norm_harmonicIteratedDeriv_of_zero_preimage k
      refine ⟨M, ?_⟩
      rintro r ⟨g, hg, z, hz, hgz, i, hi, rfl⟩
      rw [mem_singleton_iff] at hg
      subst hg
      exact hM ⟨z, ⟨hz, by simpa using hgz⟩, i, hi, rfl⟩
    · intro a ha
      rw [famTestSet_def, Finset.mem_image] at ha
      rcases ha with ⟨j, _, rfl⟩
      have hy : 0 ≤ (j : ℝ) / (((k / 2 + 4 : ℕ) : ℝ) + 1) := by positivity
      obtain ⟨x, _, hx_ball, hx_eq⟩ := exists_mem_ball_fEx_eq_ofReal hy
      exact ⟨(x : ℂ), hx_ball, Set.mem_singleton_iff.mpr hx_eq⟩
    · obtain ⟨M, hM⟩ := bddAbove_harmonicExtendedSphericalDeriv_div_phiEx_preimage
        (famTestSet (k / 2 + 4)) k
      refine ⟨M, ?_⟩
      rintro r ⟨g, hg, z, hz, hgz, rfl⟩
      rw [mem_singleton_iff] at hg
      subst hg
      exact hM ⟨z, ⟨hz, hgz⟩, rfl⟩
    · intro h g hh hg heq
      obtain ⟨M, hM⟩ := bddAbove_higherDerivRatio_preimage (famTestSet (k / 2 + 4)) k
      refine ⟨M, ?_⟩
      rintro r ⟨z, hz, hfz, rfl⟩
      have hev : fEx =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact heq w hw
      have hhk : iteratedDeriv k h z = harmonicAnalyticDeriv fEx k z :=
        (harmonicAnalyticDeriv_add_conj (hh z hz) (hg z hz) hev hk).symm
      have hgk : iteratedDeriv k g z = harmonicCoanalyticDeriv fEx k z :=
        (harmonicCoanalyticDeriv_add_conj (hh z hz) (hg z hz) hev hk).symm
      have hhk1 : iteratedDeriv (k + 1) h z = harmonicAnalyticDeriv fEx (k + 1) z :=
        (harmonicAnalyticDeriv_add_conj (hh z hz) (hg z hz) hev (by omega)).symm
      have hgk1 : iteratedDeriv (k + 1) g z = harmonicCoanalyticDeriv fEx (k + 1) z :=
        (harmonicCoanalyticDeriv_add_conj (hh z hz) (hg z hz) hev (by omega)).symm
      rw [hhk, hgk, hhk1, hgk1]
      exact hM ⟨z, ⟨hz, hfz⟩, rfl⟩
  exact not_isPhiNormalHarmonic_fEx hnorm

/-- Disproof of `Theorem 1.6` (`\label{K: twovaluefamily}`, `Results_on_harmonic.tex:580-612`),
for every `k ≥ 1` (`E.card = k / 2 + 2`), quantifying over arbitrary analytic decompositions
`(h, g)` representing each `f ∈ F` on `ball (0 : ℂ) 1`. -/
theorem disproof_theorem_1_6 {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ (φ : ℝ → ℝ) (F : Set (ℂ → ℂ)) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      F.Nonempty →
      (∀ f ∈ F, HarmonicOnNhd f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, IsSensePreservingOn f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, ∃ h₀ g₀ : ℂ → ℂ, AnalyticOnNhd ℂ h₀ (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g₀ (ball (0 : ℂ) 1) ∧ g₀ 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h₀ z + conj (g₀ z)) →
      (∀ f ∈ F, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      (∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = 0) →
      BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = 0 ∧
        ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} →
      E.card = k / 2 + 2 →
      (∀ a ∈ E, ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z = a) →
      BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (E : Set ℂ) ∧
        r = harmonicExtendedSphericalDeriv f k z / φ ‖z‖ ^ k} →
      (∀ h g : (ℂ → ℂ) → ℂ → ℂ,
        (∀ f ∈ F, AnalyticOnNhd ℂ (h f) (ball (0 : ℂ) 1) ∧
          AnalyticOnNhd ℂ (g f) (ball (0 : ℂ) 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, f z = h f z + conj (g f z)) →
        BddAbove {r : ℝ | ∃ f ∈ F, ∃ z ∈ ball (0 : ℂ) 1, f z ∈ (E : Set ℂ) ∧
          r = (‖iteratedDeriv (k + 1) (h f) z‖ + ‖iteratedDeriv (k + 1) (g f) z‖) /
            (1 + (‖iteratedDeriv k (h f) z‖ + ‖iteratedDeriv k (g f) z‖) ^ (k + 1))}) →
      IsPhiNormalHarmonicFamily φ F := by
  intro H
  exact famEx_not_isPhiNormalHarmonicFamily_of_k_higherDeriv_criterion (k / 2 + 2) hk
    (H phiEx famEx (famTestSet (k / 2 + 2)))

/-- Disproof of `Lemma 2.2` (`\label{zalcmann}`, `Results_on_harmonic.tex:667-692`) at every
`β ∈ Ioc (-1 : ℝ) 0`. -/
theorem disproof_lemma_2_2_of_mem_Ioc {β : ℝ} (hβ : β ∈ Ioc (-1 : ℝ) 0) :
    ¬ ∀ (φ : ℝ → ℝ) (F : Set (ℂ → ℂ)),
      IsSmoothlyIncreasing φ →
      F.Nonempty →
      (∀ f ∈ F, HarmonicOnNhd f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, IsSensePreservingOn f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) →
      (∀ f ∈ F, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      ¬ IsPhiNormalHarmonicFamily φ F →
      ∃ (z : ℕ → ℂ) (f : ℕ → ℂ → ℂ) (ρ : ℕ → ℝ) (G : ℂ → ℂ),
        (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
        (∀ n, f n ∈ F) ∧
        (∀ n, ρ n ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto ρ atTop (𝓝 0) ∧
        HarmonicOnNhd G univ ∧
        (¬ ∃ c : ℂ, ∀ η : ℂ, G η = c) ∧
        (∀ η : ℂ, harmonicSphericalDeriv G η ≤ harmonicSphericalDeriv G 0) ∧
        harmonicSphericalDeriv G 0 = 1 ∧
        TendstoLocallyUniformlyOn
          (fun n η ↦ (((ρ n / φ ‖z n‖) ^ β : ℝ) : ℂ) *
            f n (z n + (ρ n : ℂ) * η / (φ ‖z n‖ : ℂ))) G atTop univ := by
  intro H
  obtain ⟨z, f, ρ, G, hz, hf, hρ, hρ_lim, _, hG_nonconst, _, _, hconv⟩ :=
    H phiEx famEx isSmoothlyIncreasing_phiEx famEx_nonempty
      (fun _ hg ↦ harmonicOnNhd_of_mem_famEx hg)
      (fun _ hg ↦ isSensePreservingOn_of_mem_famEx hg)
      (fun _ hg ↦ exists_add_conj_of_mem_famEx hg)
      (fun _ hg ↦ not_const_of_mem_famEx hg)
      (not_isPhiNormalHarmonicFamily_famEx isSmoothlyIncreasing_phiEx)
  exact not_exists_rescaling_famEx isSmoothlyIncreasing_phiEx hβ
    ⟨z, f, ρ, G, hz, hf, hρ, hρ_lim, hG_nonconst, fun η ↦ hconv.tendsto_at (mem_univ η)⟩

/-- Disproof of `Lemma 2.2` (`\label{zalcmann}`, `Results_on_harmonic.tex:667-692`), refuting the
universal quantification over `β ∈ Ioi (-1 : ℝ)` (at `β = 0`, and in fact on `Ioc (-1 : ℝ) 0`). -/
theorem disproof_lemma_2_2 :
    ¬ ∀ (φ : ℝ → ℝ) (β : ℝ) (F : Set (ℂ → ℂ)),
      IsSmoothlyIncreasing φ →
      β ∈ Ioi (-1 : ℝ) →
      F.Nonempty →
      (∀ f ∈ F, HarmonicOnNhd f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, IsSensePreservingOn f (ball (0 : ℂ) 1)) →
      (∀ f ∈ F, ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) →
      (∀ f ∈ F, ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      ¬ IsPhiNormalHarmonicFamily φ F →
      ∃ (z : ℕ → ℂ) (f : ℕ → ℂ → ℂ) (ρ : ℕ → ℝ) (G : ℂ → ℂ),
        (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
        (∀ n, f n ∈ F) ∧
        (∀ n, ρ n ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto ρ atTop (𝓝 0) ∧
        HarmonicOnNhd G univ ∧
        (¬ ∃ c : ℂ, ∀ η : ℂ, G η = c) ∧
        (∀ η : ℂ, harmonicSphericalDeriv G η ≤ harmonicSphericalDeriv G 0) ∧
        harmonicSphericalDeriv G 0 = 1 ∧
        TendstoLocallyUniformlyOn
          (fun n η ↦ (((ρ n / φ ‖z n‖) ^ β : ℝ) : ℂ) *
            f n (z n + (ρ n : ℂ) * η / (φ ‖z n‖ : ℂ))) G atTop univ := by
  intro H
  have h0_Ioc : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have h0_Ioi : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
  exact disproof_lemma_2_2_of_mem_Ioc h0_Ioc
    fun φ F hφ hF_ne hF_harm hF_sp hF_rep hF_nc hF_not ↦
      H φ 0 F hφ h0_Ioi hF_ne hF_harm hF_sp hF_rep hF_nc hF_not

end

end Papers.arxiv_2609_19829
