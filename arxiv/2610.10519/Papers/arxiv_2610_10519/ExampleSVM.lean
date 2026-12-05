module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import Papers.arxiv_2610_10519.Impossibility

/-!
# Example 4: Hard-Margin Homogeneous Linear SVM and Gaussian Impossibility

This module formalizes Example 4 (`\label{ex:svm}`, `section_impossibility.tex` lines 181–218)
and its construction (`\label{app:proof-svm}`, `appendix_impossibility_proofs.tex` lines 452–530)
from Radić, Singhal, and Sanyal, *Why Forget-Only Unlearning Needs Memorization*
(`arXiv:2610.10519`):

1. **Hard-margin homogeneous linear SVM (`Papers.«arxiv-2610.10519».IsHardMarginSVM`,
   `Papers.«arxiv-2610.10519».hardMarginSVMLearner`)**:
   Minimum-norm separator $w \in \mathbb{R}^d$ satisfying $y \langle w, x \rangle \ge 1$ on all
   $(x, y) \in S$, with uniqueness via Hilbert-space strict convexity (`IsHardMarginSVM.unique`).
2. **Unbounded separation for unnormalized SVM
   (`Papers.«arxiv-2610.10519».admitsSharedDeletionExample_hardMarginSVM`)**:
   For $d \ge 2$, $n > 2$, $m \ge 1$, and any $\Delta > 0$, every hard-margin homogeneous linear
   SVM learner admits a $(2, m, \Delta, \|\cdot\|_2; 0, 0)$-shared-deletion example supported on
   the Euclidean unit ball.
3. **Constant separation $\sqrt{2}$ for normalized SVM
   (`Papers.«arxiv-2610.10519».admitsSharedDeletionExample_normalizedHardMarginSVM`)**:
   Normalizing $w \mapsto w / \|w\|_2$ yields a $(2, m, \sqrt{2}, \|\cdot\|_2; 0, 0)$-s.d.e.
4. **Gaussian empty-request unlearning impossibility
   (`Papers.«arxiv-2610.10519».gaussian_exactCollision_le_hardMarginSVM`,
   `Papers.«arxiv-2610.10519».not_exists_renyiUnlearning_hardMarginSVM_gaussian`)**:
   Combined with Theorem 3.1 and Example 1, no forget-only unlearner with isotropic Gaussian
   empty-request post-processing `gaussianEmptyRequestKernel d σ` ($\sigma > 0$) can satisfy
   uniform $(\alpha, \varepsilon)$-Rényi unlearning for any finite $\varepsilon \in \mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2610.10519».IsHardMarginSVM`, `Papers.«arxiv-2610.10519».IsHardMarginSVM.unique`,
  `Papers.«arxiv-2610.10519».hardMarginSVMLearner`,
  `Papers.«arxiv-2610.10519».isHardMarginSVM_hardMarginSVMLearner`:
  hard-margin homogeneous linear SVM specification, uniqueness, and canonical learner.
* `Papers.«arxiv-2610.10519».exists_hardMarginSVM_sharedDeletion_witness`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_hardMarginSVM`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_normalizedHardMarginSVM`: Example 4
  (`\label{ex:svm}`, `\label{app:proof-svm}`).
* `Papers.«arxiv-2610.10519».gaussian_exactCollision_le_hardMarginSVM`,
  `Papers.«arxiv-2610.10519».not_exists_renyiUnlearning_hardMarginSVM_gaussian`: Gaussian
  empty-request
  divergence lower bound and impossibility of uniform $(\alpha, \varepsilon)$-Rényi unlearning.

## Source correspondence

* `section_impossibility.tex`:
  - `\label{ex:svm}` (Example 4, lines 181–218).
* `appendix_impossibility_proofs.tex`:
  - `\label{app:proof-svm}` (lines 452–530).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_10519

section HardMarginSVM

/-- **Hard-margin homogeneous linear separator**:
$w \in \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) is a hard-margin homogeneous linear SVM
solution on $S \colon \mathrm{Multiset}\, (\mathbb{R}^d \times \mathbb{R})$ if
$y \langle w, x \rangle \ge 1$ for every $(x, y) \in S$ and $w$ minimizes $\|w\|_2$ among all
feasible separators (`section_impossibility.tex` lines 183–188). -/
def IsHardMarginSVM {d : ℕ} (S : Multiset (EuclideanSpace ℝ (Fin d) × ℝ))
    (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ p ∈ S, 1 ≤ p.2 * @inner ℝ _ _ w p.1) ∧
    ∀ w' : EuclideanSpace ℝ (Fin d), (∀ p ∈ S, 1 ≤ p.2 * @inner ℝ _ _ w' p.1) → ‖w‖ ≤ ‖w'‖

/-- Uniqueness of the minimum-norm hard-margin homogeneous linear SVM solution by strict convexity
of the Hilbert norm (`parallelogram_law_with_norm`). -/
theorem IsHardMarginSVM.unique {d : ℕ} {S : Multiset (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : IsHardMarginSVM S w₁) (h₂ : IsHardMarginSVM S w₂) : w₁ = w₂ := by
  have hnorm_eq : ‖w₁‖ = ‖w₂‖ := le_antisymm (h₁.2 w₂ h₂.1) (h₂.2 w₁ h₁.1)
  have hmid_feas : ∀ p ∈ S, 1 ≤ p.2 * @inner ℝ _ _ ((1 / 2 : ℝ) • (w₁ + w₂)) p.1 := by
    intro p hp
    rw [inner_smul_left, inner_add_left]
    simp only [RCLike.conj_to_real]
    have hp₁ := h₁.1 p hp
    have hp₂ := h₂.1 p hp
    linarith
  have hmid_norm : ‖w₁‖ ≤ ‖(1 / 2 : ℝ) • (w₁ + w₂)‖ := h₁.2 _ hmid_feas
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid_norm
  have hpara := parallelogram_law_with_norm ℝ w₁ w₂
  have hsq : 4 * ‖w₁‖ ^ 2 ≤ ‖w₁ + w₂‖ ^ 2 := by nlinarith [norm_nonneg w₁, norm_nonneg (w₁ + w₂)]
  have hnorm_sq : ‖w₁‖ ^ 2 = ‖w₂‖ ^ 2 := by rw [hnorm_eq]
  have hdiff_sq : ‖w₁ - w₂‖ ^ 2 ≤ 0 := by linarith
  have hdiff_zero : ‖w₁ - w₂‖ = 0 := by nlinarith [norm_nonneg (w₁ - w₂)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hdiff_zero)

/-- Canonical hard-margin homogeneous linear SVM learner returning the unique minimum-norm
separator when feasible and `0` otherwise. -/
noncomputable def hardMarginSVMLearner (d : ℕ)
    (S : Multiset (EuclideanSpace ℝ (Fin d) × ℝ)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM S w then Classical.choose h else 0

/-- `hardMarginSVMLearner` satisfies `IsHardMarginSVM` whenever a hard-margin solution exists. -/
theorem isHardMarginSVM_hardMarginSVMLearner {d : ℕ}
    {S : Multiset (EuclideanSpace ℝ (Fin d) × ℝ)}
    (h : ∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM S w) :
    IsHardMarginSVM S (hardMarginSVMLearner d S) := by
  classical
  simp only [hardMarginSVMLearner, dite_eq_left h]
  exact Classical.choose_spec h

/-- Helper: inner product of `w : EuclideanSpace ℝ (Fin d)` with `EuclideanSpace.single i 1`. -/
private lemma inner_single_one {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    @inner ℝ _ _ w (EuclideanSpace.single i (1 : ℝ)) = w.ofLp i := by
  rw [EuclideanSpace.inner_single_right]
  simp

/-- Helper: norm of `EuclideanSpace.single i (1 : ℝ)` is `1`. -/
private lemma norm_single_one {d : ℕ} (i : Fin d) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  simp

/-- Helper: norm of `e₁ + e₂` for distinct coordinates `i₁ ≠ i₂` is `√2`. -/
private lemma norm_single_add_single {d : ℕ} {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) :
    ‖(EuclideanSpace.single i₁ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) +
      EuclideanSpace.single i₂ (1 : ℝ)‖ = Real.sqrt 2 := by
  have horth : @inner ℝ _ _ (EuclideanSpace.single i₁ (1 : ℝ) : EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single i₂ (1 : ℝ)) = 0 := by
    rw [EuclideanSpace.inner_single_right, PiLp.single_apply,
      ite_eq_right (fun h ↦ absurd h hne.symm)]
    simp
  have hsq : ‖(EuclideanSpace.single i₁ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) +
      EuclideanSpace.single i₂ (1 : ℝ)‖ ^ 2 = 2 := by
    rw [@norm_add_sq_real, norm_single_one, norm_single_one, horth]
    norm_num
  exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).2 hsq.symm).symm

/-- Helper: norm of `e₁ - e₂` for distinct coordinates `i₁ ≠ i₂` is `√2`. -/
private lemma norm_single_sub_single {d : ℕ} {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) :
    ‖(EuclideanSpace.single i₁ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) -
      EuclideanSpace.single i₂ (1 : ℝ)‖ = Real.sqrt 2 := by
  have horth : @inner ℝ _ _ (EuclideanSpace.single i₁ (1 : ℝ) : EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single i₂ (1 : ℝ)) = 0 := by
    rw [EuclideanSpace.inner_single_right, PiLp.single_apply,
      ite_eq_right (fun h ↦ absurd h hne.symm)]
    simp
  have hsq : ‖(EuclideanSpace.single i₁ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) -
      EuclideanSpace.single i₂ (1 : ℝ)‖ ^ 2 = 2 := by
    rw [@norm_sub_sq_real, norm_single_one, norm_single_one, horth]
    norm_num
  exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).2 hsq.symm).symm

/-- Explicit witness construction for Example 4 (`\label{app:proof-svm}`, lines 454–528):
for $d \ge 2$, $n > 2$, $1 \le m \le n - 2$, and any $\Delta > 0$, constructs datasets
$S_1, S_2$ of size $n$ supported on $\{x \in \mathbb{R}^d : \|x\|_2 \le 1\} \times \{-1, +1\}$
and a singleton deletion request $U$ ($|U| = 1 \le m$) on which every hard-margin homogeneous
linear SVM agrees on $S_1, S_2$ and separates $S_1 \setminus U, S_2 \setminus U$ by at least
$\Delta$, while the normalized SVM agrees on $S_1, S_2$ and separates $S_1 \setminus U,
S_2 \setminus U$ by $\sqrt{2}$. -/
theorem exists_hardMarginSVM_sharedDeletion_witness {d : ℕ} (hd : 2 ≤ d)
    {n : ℕ} (hn : 2 < n) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (S : Fin 2 → Multiset (EuclideanSpace ℝ (Fin d) × ℝ))
      (U : Multiset (EuclideanSpace ℝ (Fin d) × ℝ)),
      (∀ i : Fin 2, (S i).card = n) ∧
      (∀ i : Fin 2, U ≤ S i) ∧
      U.card = 1 ∧
      (∀ i : Fin 2, ∀ p ∈ S i, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) ∧
      ∀ (f : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
        (∀ D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ),
          (∀ p ∈ D, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
          (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM D w) → IsHardMarginSVM D (f D)) →
        f (S 0) = f (S 1) ∧
        ‖f (S 0)‖ ≠ 0 ∧
        Δ ≤ ‖f (retainedDataset (S 0) U) - f (retainedDataset (S 1) U)‖ ∧
        (1 / ‖f (S 0)‖) • f (S 0) = (1 / ‖f (S 1)‖) • f (S 1) ∧
        ‖(1 / ‖f (retainedDataset (S 0) U)‖) • f (retainedDataset (S 0) U) -
          (1 / ‖f (retainedDataset (S 1) U)‖) • f (retainedDataset (S 1) U)‖ = Real.sqrt 2 := by
  let i₁ : Fin d := ⟨0, by omega⟩
  let i₂ : Fin d := ⟨1, by omega⟩
  have hi_ne : i₁ ≠ i₂ := by simp [i₁, i₂]
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  let e₂ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₂ 1
  let ρ : ℝ := min (1 / Real.sqrt 2) (1 / Δ)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_sqrt : ρ * Real.sqrt 2 ≤ 1 := by
    have h1 : ρ ≤ 1 / Real.sqrt 2 := min_le_left _ _
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact (le_div_iff₀ h2).1 h1
  have hρ_inv_ge : Δ ≤ 1 / ρ := by
    have h1 : ρ ≤ 1 / Δ := min_le_right _ _
    rw [le_div_iff₀ hρ_pos]
    have := (le_div_iff₀ hΔ).1 h1
    linarith
  let x₀ : EuclideanSpace ℝ (Fin d) := ρ • e₁
  let x₁ : EuclideanSpace ℝ (Fin d) := ρ • (e₁ + e₂)
  let x₂ : EuclideanSpace ℝ (Fin d) := ρ • (e₁ - e₂)
  let U : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) := {(x₀, 1)}
  let q : ℕ := (n - 1) / 2
  let base₁ : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) :=
    Multiset.replicate q (-x₁, -1) + Multiset.replicate q (x₁, 1)
  let base₂ : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) :=
    Multiset.replicate q (-x₂, -1) + Multiset.replicate q (x₂, 1)
  let extra₁ : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) :=
    if Even n then {(x₁, 1)} else 0
  let extra₂ : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) :=
    if Even n then {(x₂, 1)} else 0
  let S₁ : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) := U + base₁ + extra₁
  let S₂ : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) := U + base₂ + extra₂
  have hq_pos : 1 ≤ q := by dsimp [q]; omega
  have hcard₁ : S₁.card = n := by
    dsimp [S₁, U, base₁, extra₁, q]
    split_ifs with heven
    · rw [Nat.even_iff] at heven; simp; omega
    · rw [Nat.not_even_iff] at heven; simp; omega
  have hcard₂ : S₂.card = n := by
    dsimp [S₂, U, base₂, extra₂, q]
    split_ifs with heven
    · rw [Nat.even_iff] at heven; simp; omega
    · rw [Nat.not_even_iff] at heven; simp; omega
  have hUS₁ : U ≤ S₁ := le_add_of_le_left (le_add_right le_rfl)
  have hUS₂ : U ≤ S₂ := le_add_of_le_left (le_add_right le_rfl)
  have hx₀_norm : ‖x₀‖ ≤ 1 := by
    dsimp [x₀, e₁]
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, norm_single_one, mul_one]
    exact (min_le_left _ _).trans
      ((div_le_one (by positivity)).2 (Real.one_le_sqrt.2 (by norm_num)))
  have hx₁_norm : ‖x₁‖ ≤ 1 := by
    dsimp [x₁, e₁, e₂]
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, norm_single_add_single hi_ne]
    exact hρ_sqrt
  have hx₂_norm : ‖x₂‖ ≤ 1 := by
    dsimp [x₂, e₁, e₂]
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, norm_single_sub_single hi_ne]
    exact hρ_sqrt
  have hsupp : ∀ i : Fin 2, ∀ p ∈ (![S₁, S₂] i), ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1) := by
    intro i p hp
    fin_cases i
    · change p ∈ S₁ at hp
      simp only [S₁, U, base₁, extra₁, Multiset.mem_add,
        Multiset.mem_singleton, Multiset.mem_replicate] at hp
      rcases hp with (h | ⟨⟨_, h⟩ | ⟨_, h⟩⟩) | h
      · subst h; exact ⟨hx₀_norm, Or.inr rfl⟩
      · subst h; rw [norm_neg]; exact ⟨hx₁_norm, Or.inl rfl⟩
      · subst h; exact ⟨hx₁_norm, Or.inr rfl⟩
      · split_ifs at h with heven
        · rw [Multiset.mem_singleton] at h; subst h; exact ⟨hx₁_norm, Or.inr rfl⟩
        · simp at h
    · change p ∈ S₂ at hp
      simp only [S₂, U, base₂, extra₂,
        Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hp
      rcases hp with (h | ⟨⟨_, h⟩ | ⟨_, h⟩⟩) | h
      · subst h; exact ⟨hx₀_norm, Or.inr rfl⟩
      · subst h; rw [norm_neg]; exact ⟨hx₂_norm, Or.inl rfl⟩
      · subst h; exact ⟨hx₂_norm, Or.inr rfl⟩
      · split_ifs at h with heven
        · rw [Multiset.mem_singleton] at h; subst h; exact ⟨hx₂_norm, Or.inr rfl⟩
        · simp at h
  refine ⟨![S₁, S₂], U, fun i ↦ by fin_cases i <;> assumption,
    fun i ↦ by fin_cases i <;> assumption, by simp [U], hsupp, ?_⟩
  · intro f hf
    let w_full : EuclideanSpace ℝ (Fin d) := (1 / ρ) • e₁
    let w_ret₁ : EuclideanSpace ℝ (Fin d) := (1 / (2 * ρ)) • (e₁ + e₂)
    let w_ret₂ : EuclideanSpace ℝ (Fin d) := (1 / (2 * ρ)) • (e₁ - e₂)
    have horth : @inner ℝ _ _ e₁ e₂ = 0 := by
      dsimp [e₁, e₂]; rw [EuclideanSpace.inner_single_right, PiLp.single_apply,
        ite_eq_right (fun h ↦ absurd h hi_ne.symm)]
      simp
    have horth' : @inner ℝ _ _ e₂ e₁ = 0 := by rw [real_inner_comm, horth]
    have he₁_sq : @inner ℝ _ _ e₁ e₁ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_single_one, one_pow]
    have he₂_sq : @inner ℝ _ _ e₂ e₂ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_single_one, one_pow]
    have hw_full_norm : ‖w_full‖ = 1 / ρ := by
      dsimp [w_full, e₁]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_single_one, mul_one]
    have hw_full_S₁ : IsHardMarginSVM S₁ w_full := by
      refine ⟨fun p hp ↦ ?_, fun w' hw' ↦ ?_⟩
      · have h_x₀ : 1 ≤ (1 : ℝ) * @inner ℝ _ _ w_full x₀ := by
          dsimp [w_full, x₀]
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, he₁_sq]
          field_simp; linarith
        have h_x₁ : 1 ≤ (1 : ℝ) * @inner ℝ _ _ w_full x₁ := by
          dsimp [w_full, x₁]
          rw [inner_smul_left, inner_smul_right, inner_add_right, RCLike.conj_to_real,
            he₁_sq, horth]
          field_simp; linarith
        have h_neg_x₁ : 1 ≤ (-1 : ℝ) * @inner ℝ _ _ w_full (-x₁) := by
          rw [inner_neg_right]; linarith
        simp only [S₁, U, base₁, extra₁, Multiset.mem_add, Multiset.mem_singleton,
          Multiset.mem_replicate] at hp
        rcases hp with (h | ⟨⟨_, h⟩ | ⟨_, h⟩⟩) | h
        · subst h; exact h_x₀
        · subst h; exact h_neg_x₁
        · subst h; exact h_x₁
        · split_ifs at h with heven
          · rw [Multiset.mem_singleton] at h; subst h; exact h_x₁
          · simp at h
      · have h0 := hw' (x₀, 1) (by simp [S₁, U])
        dsimp [x₀] at h0
        rw [one_mul, inner_smul_right, inner_single_one] at h0
        have hw'_coord : 1 / ρ ≤ |w'.ofLp i₁| :=
          ((div_le_iff₀' hρ_pos).2 h0).trans (le_abs_self (w'.ofLp i₁))
        have hcoord_norm : |w'.ofLp i₁| ≤ ‖w'‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w' i₁
        linarith
    have hw_full_S₂ : IsHardMarginSVM S₂ w_full := by
      refine ⟨fun p hp ↦ ?_, fun w' hw' ↦ ?_⟩
      · have h_x₀ : 1 ≤ (1 : ℝ) * @inner ℝ _ _ w_full x₀ := by
          dsimp [w_full, x₀]
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, he₁_sq]
          field_simp; linarith
        have h_x₂ : 1 ≤ (1 : ℝ) * @inner ℝ _ _ w_full x₂ := by
          dsimp [w_full, x₂]
          rw [inner_smul_left, inner_smul_right, inner_sub_right, RCLike.conj_to_real,
            he₁_sq, horth]
          field_simp; linarith
        have h_neg_x₂ : 1 ≤ (-1 : ℝ) * @inner ℝ _ _ w_full (-x₂) := by
          rw [inner_neg_right]; linarith
        simp only [S₂, U, base₂, extra₂, Multiset.mem_add, Multiset.mem_singleton,
          Multiset.mem_replicate] at hp
        rcases hp with (h | ⟨⟨_, h⟩ | ⟨_, h⟩⟩) | h
        · subst h; exact h_x₀
        · subst h; exact h_neg_x₂
        · subst h; exact h_x₂
        · split_ifs at h with heven
          · rw [Multiset.mem_singleton] at h; subst h; exact h_x₂
          · simp at h
      · have h0 := hw' (x₀, 1) (by simp [S₂, U])
        dsimp [x₀] at h0
        rw [one_mul, inner_smul_right, inner_single_one] at h0
        have hw'_coord : 1 / ρ ≤ |w'.ofLp i₁| :=
          ((div_le_iff₀' hρ_pos).2 h0).trans (le_abs_self (w'.ofLp i₁))
        have hcoord_norm : |w'.ofLp i₁| ≤ ‖w'‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w' i₁
        linarith
    have hret₁_eq : retainedDataset S₁ U = base₁ + extra₁ := by
      dsimp [S₁]; rw [add_assoc, retainedDataset_add_left]
    have hret₂_eq : retainedDataset S₂ U = base₂ + extra₂ := by
      dsimp [S₂]; rw [add_assoc, retainedDataset_add_left]
    have hw_ret₁ : IsHardMarginSVM (retainedDataset S₁ U) w_ret₁ := by
      refine ⟨fun p hp ↦ ?_, fun w' hw' ↦ ?_⟩
      · have h_x₁ : 1 ≤ (1 : ℝ) * @inner ℝ _ _ w_ret₁ x₁ := by
          dsimp [w_ret₁, x₁]
          rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
            inner_add_right, RCLike.conj_to_real, he₁_sq, horth, horth', he₂_sq]
          field_simp; linarith
        have h_neg_x₁ : 1 ≤ (-1 : ℝ) * @inner ℝ _ _ w_ret₁ (-x₁) := by
          rw [inner_neg_right]; linarith
        rw [hret₁_eq] at hp
        simp only [base₁, extra₁, Multiset.mem_add, Multiset.mem_replicate] at hp
        rcases hp with (⟨_, h⟩ | ⟨_, h⟩) | h
        · subst h; exact h_neg_x₁
        · subst h; exact h_x₁
        · split_ifs at h with heven
          · rw [Multiset.mem_singleton] at h; subst h; exact h_x₁
          · simp at h
      · have hx₁_mem : (x₁, 1) ∈ retainedDataset S₁ U := by
          rw [hret₁_eq]
          refine Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr ?_)))
          exact Multiset.mem_replicate.2 ⟨by omega, rfl⟩
        have h1 := hw' (x₁, 1) hx₁_mem
        dsimp [x₁] at h1
        rw [one_mul, inner_smul_right] at h1
        have hcs : @inner ℝ _ _ w' (e₁ + e₂) ≤ ‖w'‖ * ‖e₁ + e₂‖ := real_inner_le_norm w' (e₁ + e₂)
        have hnorm_e : ‖e₁ + e₂‖ = Real.sqrt 2 := norm_single_add_single hi_ne
        have hnorm_ret₁ : ‖w_ret₁‖ = 1 / (ρ * Real.sqrt 2) := by
          dsimp [w_ret₁]
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_e]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp; linarith
        rw [hnorm_ret₁, div_le_iff₀ (by positivity)]
        rw [hnorm_e] at hcs
        nlinarith
    have hw_ret₂ : IsHardMarginSVM (retainedDataset S₂ U) w_ret₂ := by
      refine ⟨fun p hp ↦ ?_, fun w' hw' ↦ ?_⟩
      · have h_x₂ : 1 ≤ (1 : ℝ) * @inner ℝ _ _ w_ret₂ x₂ := by
          dsimp [w_ret₂, x₂]
          rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
            inner_sub_right, RCLike.conj_to_real, he₁_sq, horth, horth', he₂_sq]
          field_simp; linarith
        have h_neg_x₂ : 1 ≤ (-1 : ℝ) * @inner ℝ _ _ w_ret₂ (-x₂) := by
          rw [inner_neg_right]; linarith
        rw [hret₂_eq] at hp
        simp only [base₂, extra₂, Multiset.mem_add, Multiset.mem_replicate] at hp
        rcases hp with (⟨_, h⟩ | ⟨_, h⟩) | h
        · subst h; exact h_neg_x₂
        · subst h; exact h_x₂
        · split_ifs at h with heven
          · rw [Multiset.mem_singleton] at h; subst h; exact h_x₂
          · simp at h
      · have hx₂_mem : (x₂, 1) ∈ retainedDataset S₂ U := by
          rw [hret₂_eq]
          refine Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr ?_)))
          exact Multiset.mem_replicate.2 ⟨by omega, rfl⟩
        have h1 := hw' (x₂, 1) hx₂_mem
        dsimp [x₂] at h1
        rw [one_mul, inner_smul_right] at h1
        have hcs : @inner ℝ _ _ w' (e₁ - e₂) ≤ ‖w'‖ * ‖e₁ - e₂‖ := real_inner_le_norm w' (e₁ - e₂)
        have hnorm_e : ‖e₁ - e₂‖ = Real.sqrt 2 := norm_single_sub_single hi_ne
        have hnorm_ret₂ : ‖w_ret₂‖ = 1 / (ρ * Real.sqrt 2) := by
          dsimp [w_ret₂]
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_e]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp; linarith
        rw [hnorm_ret₂, div_le_iff₀ (by positivity)]
        rw [hnorm_e] at hcs
        nlinarith
    have hsupp_ret : ∀ i : Fin 2, ∀ p ∈ retainedDataset (![S₁, S₂] i) U,
        ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1) := fun i p hp ↦
      hsupp i p
        (Multiset.mem_of_le (by rw [retainedDataset_eq_sub]; exact Multiset.sub_le_self _ _) hp)
    have hf₀ : f (![S₁, S₂] 0) = w_full :=
      (hf _ (hsupp 0) ⟨w_full, hw_full_S₁⟩).unique hw_full_S₁
    have hf₁ : f (![S₁, S₂] 1) = w_full :=
      (hf _ (hsupp 1) ⟨w_full, hw_full_S₂⟩).unique hw_full_S₂
    have hfr₀ : f (retainedDataset (![S₁, S₂] 0) U) = w_ret₁ :=
      (hf _ (hsupp_ret 0) ⟨w_ret₁, hw_ret₁⟩).unique hw_ret₁
    have hfr₁ : f (retainedDataset (![S₁, S₂] 1) U) = w_ret₂ :=
      (hf _ (hsupp_ret 1) ⟨w_ret₂, hw_ret₂⟩).unique hw_ret₂
    have hdiff_unnorm : ‖w_ret₁ - w_ret₂‖ = 1 / ρ := by
      have hvec : w_ret₁ - w_ret₂ = (1 / ρ) • e₂ := by
        dsimp [w_ret₁, w_ret₂]
        ext k; simp; ring
      rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity), norm_single_one, mul_one]
    have hnorm_r₁ : ‖w_ret₁‖ = 1 / (ρ * Real.sqrt 2) := by
      dsimp [w_ret₁]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_single_add_single hi_ne]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp; linarith
    have hnorm_r₂ : ‖w_ret₂‖ = 1 / (ρ * Real.sqrt 2) := by
      dsimp [w_ret₂]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_single_sub_single hi_ne]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp; linarith
    have hdiff_norm : ‖(1 / ‖w_ret₁‖) • w_ret₁ - (1 / ‖w_ret₂‖) • w_ret₂‖ = Real.sqrt 2 := by
      have hvec : (1 / ‖w_ret₁‖) • w_ret₁ - (1 / ‖w_ret₂‖) • w_ret₂ = Real.sqrt 2 • e₂ := by
        rw [hnorm_r₁, hnorm_r₂]
        dsimp [w_ret₁, w_ret₂]
        ext k
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, one_div, inv_inv]
        have hρ0 : ρ ≠ 0 := hρ_pos.ne'
        field_simp; ring
      rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity), norm_single_one, mul_one]
    refine ⟨hf₀.trans hf₁.symm, ?_, ?_, ?_, ?_⟩
    · rw [hf₀, hw_full_norm]; positivity
    · rw [hfr₀, hfr₁, hdiff_unnorm]; exact hρ_inv_ge
    · rw [hf₀, hf₁]
    · rw [hfr₀, hfr₁]; exact hdiff_norm

/-- **Example 4 (Unnormalized hard-margin linear SVM, `\label{ex:svm}`)**:
for dimension $d \ge 2$, dataset size $n > 2$, deletion budget $m \ge 1$, and any $\Delta > 0$,
any hard-margin homogeneous linear SVM learner admits a $(2, m, \Delta, \|\cdot\|_2; 0, 0)$-s.d.e.
-/
theorem admitsSharedDeletionExample_hardMarginSVM {d : ℕ} (hd : 2 ≤ d)
    {n m : ℕ} (hn : 2 < n) (hm : 1 ≤ m) {α Δ : ℝ} (hα : 1 < α) (hΔ : 0 < Δ)
    (f : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ),
      (∀ p ∈ D, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
      (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM D w) → IsHardMarginSVM D (f D)) :
    AdmitsSharedDeletionExample n 2 m α Δ 0 0 (deterministicLearner f) := by
  obtain ⟨S, U, hcard, hUS, hU1, _, hprops⟩ :=
    exists_hardMarginSVM_sharedDeletion_witness hd hn hΔ
  obtain ⟨hcoll, _, hsep, _, _⟩ := hprops f hf
  rw [admitsSharedDeletionExample_iff]
  refine ⟨S, U, isSharedDeletionExample_deterministicLearner le_rfl hα hΔ f
    hcard hUS (by omega) ?_ ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hcoll]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsep
    · rw [norm_sub_rev]; exact hsep
    · exact absurd rfl hij

/-- **Example 4 (Normalized hard-margin linear SVM, `\label{ex:svm}` lines 193–195)**:
for dimension $d \ge 2$, dataset size $n > 2$, and deletion budget $m \ge 1$, the normalized
hard-margin homogeneous linear SVM learner $D \mapsto f(D) / \|f(D)\|_2$ admits a
$(2, m, \sqrt{2}, \|\cdot\|_2; 0, 0)$-shared-deletion example. -/
theorem admitsSharedDeletionExample_normalizedHardMarginSVM {d : ℕ} (hd : 2 ≤ d)
    {n m : ℕ} (hn : 2 < n) (hm : 1 ≤ m) {α : ℝ} (hα : 1 < α)
    (f : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ),
      (∀ p ∈ D, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
      (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM D w) → IsHardMarginSVM D (f D)) :
    AdmitsSharedDeletionExample n 2 m α (Real.sqrt 2) 0 0
      (deterministicLearner fun D ↦ (1 / ‖f D‖) • f D) := by
  obtain ⟨S, U, hcard, hUS, hU1, _, hprops⟩ :=
    exists_hardMarginSVM_sharedDeletion_witness hd hn zero_lt_one
  obtain ⟨_, _, _, hcoll_norm, hsep_norm⟩ := hprops f hf
  rw [admitsSharedDeletionExample_iff]
  refine ⟨S, U, isSharedDeletionExample_deterministicLearner le_rfl hα (by positivity)
    (fun D ↦ (1 / ‖f D‖) • f D) hcard hUS (by omega) ?_ ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · simpa only [one_div, Fin.zero_eta, Fin.mk_one] using hcoll_norm
    · simpa only [one_div, Fin.zero_eta, Fin.mk_one] using hcoll_norm.symm
    · rfl
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsep_norm.ge
    · rw [norm_sub_rev]; exact hsep_norm.ge
    · exact absurd rfl hij

/-- **Gaussian post-processing lower bound for hard-margin SVM
(`section_impossibility.tex` lines 202–212)**:
for any $\Delta > 4 \sigma \sqrt{d}$ ($\sigma > 0$, $d \ge 2$), any $(\alpha, \varepsilon)$-Rényi
unlearner ($\varepsilon \ge 0$) for `deterministicLearner f` using the isotropic Gaussian
empty-request kernel `gaussianEmptyRequestKernel d σ` must satisfy
$$\varepsilon \ge \frac{(\Delta / 4 - \sigma \sqrt{d})^2}{2\sigma^2} - \frac{\log 2}{\gamma}.$$ -/
theorem gaussian_exactCollision_le_hardMarginSVM {d : ℕ} (hd : 2 ≤ d)
    {n m : ℕ} (hn : 2 < n) (hm : 1 ≤ m) {α ε σ Δ : ℝ}
    (hα : 1 < α) (hε : 0 ≤ ε) (hσ : 0 < σ) (hΔ : 4 * (σ * Real.sqrt d) < Δ)
    (f : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ),
      (∀ p ∈ D, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
      (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM D w) → IsHardMarginSVM D (f D))
    {unlearn : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) →
      Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    [∀ D, IsMarkovKernel (unlearn D)]
    (hunlearn0 : unlearn 0 = gaussianEmptyRequestKernel d σ)
    (hru : IsRenyiUnlearningAtSize n m α ε (deterministicLearner f) unlearn) :
    (Δ / 4 - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) - Real.log 2 / ((α - 1) / α) ≤ ε := by
  have hΔ_pos : 0 < Δ := by have := Real.sqrt_nonneg d; nlinarith
  exact gaussian_exactCollision_le_of_admitsSharedDeletionExample hε hσ hΔ hru
    (hasNormEmptyRequestUtility_gaussianEmptyRequestKernel d hσ unlearn hunlearn0)
    (admitsSharedDeletionExample_hardMarginSVM hd hn hm hα hΔ_pos f hf)

/-- **Unbounded unlearning cost for hard-margin linear SVM under Gaussian empty-request maps
(`section_impossibility.tex` lines 212–217)**:
for $d \ge 2$, $n > 2$, $m \ge 1$, $\alpha > 1$, and $\sigma > 0$, no forget-only unlearner with
Gaussian empty-request post-processing `gaussianEmptyRequestKernel d σ` can satisfy uniform
$(\alpha, \varepsilon)$-Rényi unlearning with finite $\varepsilon \in \mathbb{R}$. -/
theorem not_exists_renyiUnlearning_hardMarginSVM_gaussian {d : ℕ} (hd : 2 ≤ d)
    {n m : ℕ} (hn : 2 < n) (hm : 1 ≤ m) {α σ : ℝ} (hα : 1 < α) (hσ : 0 < σ)
    (f : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ),
      (∀ p ∈ D, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
      (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM D w) → IsHardMarginSVM D (f D))
    {unlearn : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) →
      Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    [∀ D, IsMarkovKernel (unlearn D)]
    (hunlearn0 : unlearn 0 = gaussianEmptyRequestKernel d σ) :
    ¬ ∃ ε : ℝ, IsRenyiUnlearningAtSize n m α ε (deterministicLearner f) unlearn := by
  rintro ⟨ε, hru⟩
  have hru0 : IsRenyiUnlearningAtSize n m α (max 0 ε) (deterministicLearner f) unlearn := by
    rw [isRenyiUnlearningAtSize_iff] at hru ⊢
    intro S hS U hUS hUm
    exact (hru S hS U hUS hUm).trans (ENNReal.ofReal_le_ofReal (le_max_right 0 ε))
  have hγ : 0 < (α - 1) / α := div_pos (by linarith) (by linarith)
  set B : ℝ := max 0 (max 0 ε + Real.log 2 / ((α - 1) / α))
  set Δ : ℝ := 4 * (σ * Real.sqrt d + σ * Real.sqrt (2 * B) + 1)
  have hΔ : 4 * (σ * Real.sqrt d) < Δ := by
    dsimp [Δ]
    have : 0 ≤ σ * Real.sqrt (2 * B) := mul_nonneg hσ.le (Real.sqrt_nonneg _)
    linarith
  have hlb := gaussian_exactCollision_le_hardMarginSVM hd hn hm hα (le_max_left 0 ε) hσ hΔ
    f hf hunlearn0 hru0
  have hstep : σ * Real.sqrt (2 * B) + 1 ≤ Δ / 4 - σ * Real.sqrt d := by
    dsimp [Δ]; ring_nf; linarith
  have hsq : 2 * σ ^ 2 * B < (Δ / 4 - σ * Real.sqrt d) ^ 2 := by
    have h1 : 0 ≤ σ * Real.sqrt (2 * B) := mul_nonneg hσ.le (Real.sqrt_nonneg _)
    have h2 : (σ * Real.sqrt (2 * B)) ^ 2 = 2 * σ ^ 2 * B := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith
  have hdiv : B < (Δ / 4 - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hB : max 0 ε + Real.log 2 / ((α - 1) / α) ≤ B := le_max_right _ _
  linarith

/-- **Domain-restricted Gaussian post-processing lower bound for hard-margin SVM
(`section_impossibility.tex` lines 202–212)**:
same bound as `gaussian_exactCollision_le_hardMarginSVM`, assuming $(\alpha, \varepsilon)$-Rényi
unlearning only over realizable size-$n$ datasets $S$ supported on $\{x : \|x\|_2 \le 1\} \times
\{-1, +1\}$. -/
theorem gaussian_exactCollision_le_hardMarginSVM_on_realizable {d : ℕ} (hd : 2 ≤ d)
    {n m : ℕ} (hn : 2 < n) (hm : 1 ≤ m) {α ε σ Δ : ℝ}
    (hα : 1 < α) (hε : 0 ≤ ε) (hσ : 0 < σ) (hΔ : 4 * (σ * Real.sqrt d) < Δ)
    (f : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ),
      (∀ p ∈ D, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
      (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM D w) → IsHardMarginSVM D (f D))
    {unlearn : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) →
      Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    [∀ D, IsMarkovKernel (unlearn D)]
    (hunlearn0 : unlearn 0 = gaussianEmptyRequestKernel d σ)
    (hru : ∀ S : Multiset (EuclideanSpace ℝ (Fin d) × ℝ), S.card = n →
      (∀ p ∈ S, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
      (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM S w) →
      ∀ U ≤ S, U.card ≤ m →
        symMaxRenyiDiv α ((unlearn U) ∘ₘ (deterministicLearner f S))
          ((unlearn 0) ∘ₘ (deterministicLearner f (retainedDataset S U))) ≤ ENNReal.ofReal ε) :
    (Δ / 4 - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) - Real.log 2 / ((α - 1) / α) ≤ ε := by
  classical
  have hΔ_pos : 0 < Δ := by have := Real.sqrt_nonneg d; nlinarith
  obtain ⟨S, U, hcard, hUS, hU1, hsupp, hprops⟩ :=
    exists_hardMarginSVM_sharedDeletion_witness hd hn hΔ_pos
  obtain ⟨hcoll, _, hsep, _, _⟩ := hprops f hf
  have hsde : IsSharedDeletionExample n 2 m α Δ 0 0 (deterministicLearner f) S U := by
    refine isSharedDeletionExample_deterministicLearner le_rfl hα hΔ_pos f hcard hUS
      (by omega) ?_ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hcoll]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hsep
      · rw [norm_sub_rev]; exact hsep
      · exact absurd rfl hij
  let f_test : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun D ↦ if h : ∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM D w then
      Classical.choose h else 0
  have hf_test : ∀ D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ),
      (∀ p ∈ D, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
      (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM D w) → IsHardMarginSVM D (f_test D) :=
    fun D _ h ↦ by dsimp [f_test]; split_ifs; exact Classical.choose_spec h
  obtain ⟨htest_eq, htest_ne, _, _, _⟩ := hprops f_test hf_test
  have hreal : ∀ i : Fin 2, ∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM (S i) w := by
    intro i
    by_contra hno
    have h0 : f_test (S i) = 0 := by dsimp [f_test]; split_ifs; rfl
    fin_cases i
    · change f_test (S 0) = 0 at h0
      exact htest_ne (by rw [h0, norm_zero])
    · change f_test (S 1) = 0 at h0
      rw [← htest_eq] at h0
      exact htest_ne (by rw [h0, norm_zero])
  exact gaussian_exactCollision_le_of_isSharedDeletionExample_pointwise hε hσ hΔ
    (hasNormEmptyRequestUtility_gaussianEmptyRequestKernel d hσ unlearn hunlearn0)
    hsde fun i ↦ hru (S i) (hcard i) (hsupp i) (hreal i) U (hUS i) (by omega)

/-- **Domain-restricted unbounded unlearning cost for hard-margin linear SVM
(`section_impossibility.tex` lines 212–217)**:
even when $(\alpha, \varepsilon)$-Rényi unlearning is assumed only over realizable size-$n$
unit-ball datasets, no forget-only unlearner with Gaussian empty-request kernel can achieve finite
$\varepsilon \in \mathbb{R}$. -/
theorem not_exists_renyiUnlearning_hardMarginSVM_gaussian_on_realizable {d : ℕ} (hd : 2 ≤ d)
    {n m : ℕ} (hn : 2 < n) (hm : 1 ≤ m) {α σ : ℝ} (hα : 1 < α) (hσ : 0 < σ)
    (f : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ),
      (∀ p ∈ D, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
      (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM D w) → IsHardMarginSVM D (f D))
    {unlearn : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) →
      Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    [∀ D, IsMarkovKernel (unlearn D)]
    (hunlearn0 : unlearn 0 = gaussianEmptyRequestKernel d σ) :
    ¬ ∃ ε : ℝ, ∀ S : Multiset (EuclideanSpace ℝ (Fin d) × ℝ), S.card = n →
      (∀ p ∈ S, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
      (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM S w) →
      ∀ U ≤ S, U.card ≤ m →
        symMaxRenyiDiv α ((unlearn U) ∘ₘ (deterministicLearner f S))
          ((unlearn 0) ∘ₘ (deterministicLearner f (retainedDataset S U))) ≤ ENNReal.ofReal ε := by
  rintro ⟨ε, hru⟩
  have hru0 : ∀ S : Multiset (EuclideanSpace ℝ (Fin d) × ℝ), S.card = n →
      (∀ p ∈ S, ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = 1)) →
      (∃ w : EuclideanSpace ℝ (Fin d), IsHardMarginSVM S w) →
      ∀ U ≤ S, U.card ≤ m →
        symMaxRenyiDiv α ((unlearn U) ∘ₘ (deterministicLearner f S))
          ((unlearn 0) ∘ₘ (deterministicLearner f (retainedDataset S U))) ≤
          ENNReal.ofReal (max 0 ε) := fun S hS hsupp hreal U hUS hUm ↦
    (hru S hS hsupp hreal U hUS hUm).trans (ENNReal.ofReal_le_ofReal (le_max_right 0 ε))
  set B : ℝ := max 0 (max 0 ε + Real.log 2 / ((α - 1) / α))
  set Δ : ℝ := 4 * (σ * Real.sqrt d + σ * Real.sqrt (2 * B) + 1)
  have hΔ : 4 * (σ * Real.sqrt d) < Δ := by
    dsimp [Δ]
    have : 0 ≤ σ * Real.sqrt (2 * B) := mul_nonneg hσ.le (Real.sqrt_nonneg _)
    linarith
  have hlb := gaussian_exactCollision_le_hardMarginSVM_on_realizable hd hn hm hα (le_max_left 0 ε)
    hσ hΔ f hf hunlearn0 hru0
  have hstep : σ * Real.sqrt (2 * B) + 1 ≤ Δ / 4 - σ * Real.sqrt d := by
    dsimp [Δ]; ring_nf; linarith
  have hsq : 2 * σ ^ 2 * B < (Δ / 4 - σ * Real.sqrt d) ^ 2 := by
    have h1 : 0 ≤ σ * Real.sqrt (2 * B) := mul_nonneg hσ.le (Real.sqrt_nonneg _)
    have h2 : (σ * Real.sqrt (2 * B)) ^ 2 = 2 * σ ^ 2 * B := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith
  have hdiv : B < (Δ / 4 - σ * Real.sqrt d) ^ 2 / (2 * σ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hB : max 0 ε + Real.log 2 / ((α - 1) / α) ≤ B := le_max_right _ _
  linarith

end HardMarginSVM

end Papers.arxiv_2610_10519
