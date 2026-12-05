module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Zhang, Jingming Zhu, "Quantitative
   decomposition and approximation for quasi-local operators", arXiv:2609.23004,
   https://arxiv.org/abs/2609.23004. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23004/README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2609_23004.Operators
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Finset.Sort

/-!
# Spectral Gap Pigeonhole, Newton Interpolation, and Finite-Rank Spectral Projections

This module formalizes the spectral-gap pigeonhole argument, the Newton divided-difference
interpolation estimate (Equation (2.5)), and the polynomial spectral projection construction
(Equation (2.4)) used in the proof of Theorem 2.6 (`thm:quantitative decomposition general case`,
`Quantitative_decomposition.tex`, lines 399–460) of Jiawen Zhang and Jingming Zhu, *Quantitative
decomposition and approximation for quasi-local operators* (`arXiv:2609.23004`).

## Main definitions and results

* `Papers.arxiv_2609_23004.exists_spectral_gap_interval`:
  pigeonhole construction of a spectral gap $[a, b] \subseteq [\delta, 2\delta]$ avoiding a finite
  set of at most $M$ points with $b - a \ge \delta / (2(M + 1))$.
* `Papers.arxiv_2609_23004.newtonDivDiff`,
  `Papers.arxiv_2609_23004.newtonInterpPoly`,
  `Papers.arxiv_2609_23004.exists_step_poly_coeffs`:
  Newton divided differences, interpolating polynomial, and $\ell^1$ coefficient bound
  (Equation (2.5)).
* `Papers.arxiv_2609_23004.localizedGram`,
  `Papers.arxiv_2609_23004.exists_spectral_poly_projection`:
  finite-rank positive contraction spectral projection $P = \sum_{j=1}^r c_j S^j$ onto a subspace
  $V \subseteq (\ker T)^\perp$ satisfying $\|\chi_Y T (1 - P)\| \le \sqrt{2\delta}$
  (Equation (2.4)) and the $\ell^1$ coefficient bound on $(c_j)$.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_23004

universe u v

/-! ## Part 1: Spectral Gap Pigeonhole and Newton Divided-Difference Bound -/

section SpectralGapAndNewton

/-- **Spectral Gap Pigeonhole** (`Quantitative_decomposition.tex`, lines 399–402):
Given $M \in \mathbb{N}$, $\delta > 0$, and a finite set $\sigma \subseteq \mathbb{R}$ of
cardinality at most $M$, there exists a closed interval $[a, b] \subseteq [\delta, 2\delta]$
disjoint from $\sigma$ with $b - a \ge \delta / (2(M + 1))$. -/
theorem exists_spectral_gap_interval (M : ℕ) {δ : ℝ} (hδ : 0 < δ) (σ : Finset ℝ)
    (hcard : σ.card ≤ M) :
    ∃ a b : ℝ, δ ≤ a ∧ a < b ∧ b ≤ 2 * δ ∧ (∀ x ∈ σ, x ∉ Set.Icc a b) ∧
      δ / (2 * ((M : ℝ) + 1)) ≤ b - a := by
  let L : ℝ := δ / ((M : ℝ) + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hL : 0 < L := div_pos hδ hMpos
  let J : Fin (M + 1) → Set ℝ := fun k ↦
    Set.Ico (δ + (k.1 : ℝ) * L) (δ + ((k.1 : ℝ) + 1) * L)
  have hdisj : Pairwise fun k₁ k₂ : Fin (M + 1) ↦ Disjoint (J k₁) (J k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hle : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : δ + ((k₁.1 : ℝ) + 1) * L ≤ δ + (k₂.1 : ℝ) * L := by nlinarith
      linarith [hx₁.2, hx₂.1]
    · have hle : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : δ + ((k₂.1 : ℝ) + 1) * L ≤ δ + (k₁.1 : ℝ) * L := by nlinarith
      linarith [hx₂.2, hx₁.1]
  have hex : ∃ k : Fin (M + 1), ∀ x ∈ σ, x ∉ J k := by
    by_contra hall
    push Not at hall
    choose g hgσ hgJ using hall
    have hinj : Function.Injective g := by
      intro k₁ k₂ heq
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hgJ k₁) (heq ▸ hgJ k₂)
    have hle : (Finset.univ : Finset (Fin (M + 1))).card ≤ σ.card :=
      Finset.card_le_card_of_injOn g (fun k _ ↦ hgσ k) (fun k₁ _ k₂ _ h ↦ hinj h)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  rcases hex with ⟨k, hk⟩
  refine ⟨δ + (k.1 : ℝ) * L + L / 4, δ + ((k.1 : ℝ) + 1) * L - L / 4, ?_, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) ≤ (k.1 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    linarith
  · linarith
  · have hk_le : (k.1 : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast k.2
    have hmul : ((k.1 : ℝ) + 1) * L ≤ ((M : ℝ) + 1) * L :=
      mul_le_mul_of_nonneg_right hk_le hL.le
    have hML : ((M : ℝ) + 1) * L = δ := by
      dsimp [L]
      field_simp
    linarith
  · intro x hxσ hxIcc
    have hxnot := hk x hxσ
    rw [Set.mem_Ico] at hxnot
    have : δ + (k.1 : ℝ) * L ≤ x ∧ x < δ + ((k.1 : ℝ) + 1) * L := by
      constructor <;> linarith [hxIcc.1, hxIcc.2]
    exact hxnot this
  · have hhalf : δ / (2 * ((M : ℝ) + 1)) = L / 2 := by
      dsimp [L]
      rw [div_div, mul_comm 2]
    linarith

/-- Recursive Newton divided differences $f[\lambda_i, \ldots, \lambda_{i+k}]$
(`Quantitative_decomposition.tex`, lines 413–416). -/
noncomputable def newtonDivDiff (lam : ℕ → ℝ) (f : ℝ → ℝ) : ℕ → ℕ → ℝ
  | i, 0 => f (lam i)
  | i, k + 1 =>
    (newtonDivDiff lam f (i + 1) k - newtonDivDiff lam f i k) / (lam (i + k + 1) - lam i)

@[simp]
theorem newtonDivDiff_zero (lam : ℕ → ℝ) (f : ℝ → ℝ) (i : ℕ) :
    newtonDivDiff lam f i 0 = f (lam i) := by rfl

@[simp]
theorem newtonDivDiff_succ (lam : ℕ → ℝ) (f : ℝ → ℝ) (i k : ℕ) :
    newtonDivDiff lam f i (k + 1) =
      (newtonDivDiff lam f (i + 1) k - newtonDivDiff lam f i k) / (lam (i + k + 1) - lam i) := by
  rfl

private theorem newtonDivDiff_congr {lam : ℕ → ℝ} {f g : ℝ → ℝ} {i k : ℕ}
    (h : ∀ j, i ≤ j → j ≤ i + k → f (lam j) = g (lam j)) :
    newtonDivDiff lam f i k = newtonDivDiff lam g i k := by
  induction k generalizing i with
  | zero => exact h i le_rfl (by omega)
  | succ k ih =>
    simp only [newtonDivDiff_succ]
    rw [ih (i := i + 1) (fun j h1 h2 ↦ h j (by omega) (by omega)),
      ih (i := i) (fun j h1 h2 ↦ h j h1 (by omega))]

private theorem newtonDivDiff_add (lam : ℕ → ℝ) (f g : ℝ → ℝ) (i k : ℕ) :
    newtonDivDiff lam (fun t ↦ f t + g t) i k =
      newtonDivDiff lam f i k + newtonDivDiff lam g i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [newtonDivDiff_succ, ih]
    ring

private theorem newtonDivDiff_const_eq_zero (lam : ℕ → ℝ) (c : ℝ) {i k : ℕ} (hk : 1 ≤ k) :
    newtonDivDiff lam (fun _ ↦ c) i k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [newtonDivDiff_succ, ih, ih]
    ring

private theorem newtonDivDiff_eq_zero_of_const_on {lam : ℕ → ℝ} {f : ℝ → ℝ} {i k : ℕ}
    (hk : 1 ≤ k) (c : ℝ) (h : ∀ j, i ≤ j → j ≤ i + k → f (lam j) = c) :
    newtonDivDiff lam f i k = 0 := by
  rw [newtonDivDiff_congr (g := fun _ ↦ c) h, newtonDivDiff_const_eq_zero lam c hk]

private theorem newtonDivDiff_mul_sub_succ {lam : ℕ → ℝ} (a : ℝ) (g : ℝ → ℝ) {i k : ℕ}
    (hdist : ∀ m n, i ≤ m → m < n → n ≤ i + k + 1 → lam m ≠ lam n) :
    newtonDivDiff lam (fun t ↦ (t - a) * g t) i (k + 1) =
      (lam i - a) * newtonDivDiff lam g i (k + 1) + newtonDivDiff lam g (i + 1) k := by
  induction k generalizing i with
  | zero =>
    simp only [newtonDivDiff_succ, newtonDivDiff_zero]
    have hne : lam (i + 1) - lam i ≠ 0 :=
      sub_ne_zero.mpr (hdist i (i + 1) le_rfl (by omega) (by omega)).symm
    field_simp
    ring
  | succ k ih =>
    have h1 := ih (i := i + 1) (fun m n hm hmn hn ↦ hdist m n (by omega) hmn (by omega))
    have h2 := ih (i := i) (fun m n hm hmn hn ↦ hdist m n hm hmn (by omega))
    have hne1 : lam (i + k + 2) - lam (i + 1) ≠ 0 :=
      sub_ne_zero.mpr (hdist (i + 1) (i + k + 2) (by omega) (by omega) (by omega)).symm
    have hne2 : lam (i + k + 2) - lam i ≠ 0 :=
      sub_ne_zero.mpr (hdist i (i + k + 2) le_rfl (by omega) (by omega)).symm
    have hrel : newtonDivDiff lam g (i + 2) k - newtonDivDiff lam g (i + 1) k =
        (lam (i + k + 2) - lam (i + 1)) * newtonDivDiff lam g (i + 1) (k + 1) := by
      have hs := newtonDivDiff_succ lam g (i + 1) k
      have hidx : i + 1 + k + 1 = i + k + 2 := by omega
      rw [hidx] at hs
      rw [hs]
      field_simp [hne1]
    rw [newtonDivDiff_succ, newtonDivDiff_succ lam g i (k + 1), h1, h2]
    have hidx1 : i + (k + 1) + 1 = i + k + 2 := by omega
    have hidx2 : i + 1 + 1 = i + 2 := by omega
    rw [hidx1, hidx2]
    have hnum :
        ((lam (i + 1) - a) * newtonDivDiff lam g (i + 1) (k + 1) +
            newtonDivDiff lam g (i + 2) k) -
          ((lam i - a) * newtonDivDiff lam g i (k + 1) + newtonDivDiff lam g (i + 1) k) =
        (lam i - a) * (newtonDivDiff lam g (i + 1) (k + 1) - newtonDivDiff lam g i (k + 1)) +
          (lam (i + k + 2) - lam i) * newtonDivDiff lam g (i + 1) (k + 1) := by
      linear_combination hrel
    rw [hnum]
    field_simp [hne2]

/-- The Newton interpolation polynomial of degree at most $r$ for $f$ on the nodes
$\lambda_0, \ldots, \lambda_r$ (`Quantitative_decomposition.tex`, lines 409–412). -/
noncomputable def newtonInterpPoly (lam : ℕ → ℝ) (f : ℝ → ℝ) (r : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (r + 1),
    Polynomial.C (newtonDivDiff lam f 0 k) *
      ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lam j))

lemma newtonInterpPoly_def (lam : ℕ → ℝ) (f : ℝ → ℝ) (r : ℕ) :
    newtonInterpPoly lam f r =
      ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (newtonDivDiff lam f 0 k) *
          ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lam j)) := by rfl

private noncomputable def newtonPolyFrom (lam : ℕ → ℝ) (f : ℝ → ℝ) (m r : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (r + 1),
    Polynomial.C (newtonDivDiff lam f m k) *
      ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lam (m + j)))

private theorem newtonPolyFrom_eval (lam : ℕ → ℝ) (f : ℝ → ℝ) (m r : ℕ)
    (hdist : ∀ i j, m ≤ i → i < j → j ≤ m + r → lam i ≠ lam j)
    {i : ℕ} (hi : i ≤ r) :
    (newtonPolyFrom lam f m r).eval (lam (m + i)) = f (lam (m + i)) := by
  induction r generalizing m f i with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    simp [newtonPolyFrom]
  | succ r ih =>
    let g : ℝ → ℝ := fun t ↦ (f t - f (lam m)) / (t - lam m)
    have hf_eq : ∀ j, m ≤ j → j ≤ m + (r + 1) →
        f (lam j) = (lam j - lam m) * g (lam j) + f (lam m) := by
      intro j hmj hjm
      by_cases hj : j = m
      · subst hj; simp
      · have hlt : m < j := lt_of_le_of_ne hmj (Ne.symm hj)
        have hne : lam j - lam m ≠ 0 := sub_ne_zero.mpr (hdist m j le_rfl hlt hjm).symm
        dsimp [g]
        field_simp
        ring
    have hdd : ∀ k ≤ r, newtonDivDiff lam f m (k + 1) = newtonDivDiff lam g (m + 1) k := by
      intro k hk
      rw [newtonDivDiff_congr (g := fun t ↦ (t - lam m) * g t + f (lam m))
        (fun j h1 h2 ↦ hf_eq j h1 (by omega))]
      rw [newtonDivDiff_add, newtonDivDiff_const_eq_zero lam (f (lam m)) (by omega), add_zero]
      rw [newtonDivDiff_mul_sub_succ (lam m) g
        (fun a b ha hab hb ↦ hdist a b ha hab (by omega))]
      simp
    have hpoly : newtonPolyFrom lam f m (r + 1) =
        Polynomial.C (f (lam m)) +
          (Polynomial.X - Polynomial.C (lam m)) * newtonPolyFrom lam g (m + 1) r := by
      unfold newtonPolyFrom
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, newtonDivDiff_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [hdd k hkr, Finset.prod_range_succ']
      simp only [add_zero]
      have hprod : ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lam (m + (j + 1)))) =
          ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lam (m + 1 + j))) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have : m + (j + 1) = m + 1 + j := by omega
        rw [this]
      rw [hprod]
      ring
    rw [hpoly]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X]
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' ≤ r := Nat.le_of_succ_le_succ hi
      have hidx : m + (i' + 1) = (m + 1) + i' := by omega
      rw [hidx]
      have heval := ih g (m + 1)
        (fun a b ha hab hb ↦ hdist a b (by omega) hab (by omega)) hi'
      rw [heval]
      have hfg := hf_eq ((m + 1) + i') (by omega) (by omega)
      linarith

/-- The Newton polynomial `newtonInterpPoly lam f r` interpolates `f` at every node `lam i`
for `i ≤ r` whenever the nodes `lam 0, ..., lam r` are pairwise distinct. -/
theorem newtonInterpPoly_eval {lam : ℕ → ℝ} (f : ℝ → ℝ) {r : ℕ}
    (hdist : ∀ i j, i < j → j ≤ r → lam i ≠ lam j) {i : ℕ} (hi : i ≤ r) :
    (newtonInterpPoly lam f r).eval (lam i) = f (lam i) := by
  have h : newtonInterpPoly lam f r = newtonPolyFrom lam f 0 r := by
    unfold newtonInterpPoly newtonPolyFrom
    simp
  rw [h]
  simpa using newtonPolyFrom_eval lam f 0 r (fun a b _ hab hb ↦ hdist a b hab (by omega)) hi

private theorem abs_newtonDivDiff_step_le {lam : ℕ → ℝ} {a b : ℝ} (hab : a < b) {r : ℕ}
    (hmono : ∀ i j, i < j → j ≤ r → lam i < lam j)
    (hgap : ∀ i ≤ r, lam i < a ∨ b < lam i) :
    ∀ k ≥ 1, ∀ i, i + k ≤ r →
      |newtonDivDiff lam (fun t ↦ if t < a then (0 : ℝ) else 1) i k| ≤
        (2 : ℝ) ^ (k - 1) / (b - a) ^ k := by
  let f : ℝ → ℝ := fun t ↦ if t < a then 0 else 1
  have hba : 0 < b - a := sub_pos.mpr hab
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    intro i hi
    change |newtonDivDiff lam f i 1| ≤ (2 : ℝ) ^ 0 / (b - a) ^ 1
    simp only [pow_zero, pow_one, newtonDivDiff_succ, newtonDivDiff_zero]
    have hlt : lam i < lam (i + 1) := hmono i (i + 1) (by omega) hi
    by_cases h1 : lam i < a
    · by_cases h2 : lam (i + 1) < a
      · simp only [f, h1, h2, ↓reduceIte, sub_self, zero_div, abs_zero]
        exact div_nonneg zero_le_one hba.le
      · have hb2 : b < lam (i + 1) := (hgap (i + 1) hi).resolve_left h2
        have hdiff : b - a ≤ lam (i + 1) - lam i := by linarith
        have hdiff_pos : 0 < lam (i + 1) - lam i := lt_of_lt_of_le hba hdiff
        simp only [f, h1, h2, ↓reduceIte, sub_zero, abs_div, abs_one,
          abs_of_pos hdiff_pos]
        exact one_div_le_one_div_of_le hba hdiff
    · have h2 : ¬ lam (i + 1) < a := fun hlt' ↦ h1 (hlt.trans hlt')
      simp only [f, h1, h2, ↓reduceIte, sub_self, zero_div, abs_zero]
      exact div_nonneg zero_le_one hba.le
  | succ m ih =>
    intro i hi
    by_cases h1 : lam i < a
    · by_cases h2 : lam (i + (m + 1) + 1) < a
      · have hzero : newtonDivDiff lam f i (m + 2) = 0 := by
          refine newtonDivDiff_eq_zero_of_const_on (by omega) 0 fun j hj1 hj2 ↦ ?_
          have hja : lam j < a := by
            rcases eq_or_lt_of_le hj2 with rfl | hlt
            · exact h2
            · exact (hmono j (i + (m + 1) + 1) (by omega) (by omega)).trans h2
          simp [f, hja]
        change |newtonDivDiff lam f i (m + 2)| ≤ _
        rw [hzero, abs_zero]
        positivity
      · have hb2 : b < lam (i + (m + 1) + 1) := (hgap (i + (m + 1) + 1) (by omega)).resolve_left h2
        have hdiff : b - a ≤ lam (i + (m + 1) + 1) - lam i := by linarith
        have hdiff_pos : 0 < lam (i + (m + 1) + 1) - lam i := lt_of_lt_of_le hba hdiff
        have hIH1 : |newtonDivDiff lam f (i + 1) (m + 1)| ≤ (2 : ℝ) ^ m / (b - a) ^ (m + 1) := by
          simpa [f] using ih (i + 1) (by omega)
        have hIH2 : |newtonDivDiff lam f i (m + 1)| ≤ (2 : ℝ) ^ m / (b - a) ^ (m + 1) := by
          simpa [f] using ih i (by omega)
        change |newtonDivDiff lam f i (m + 1 + 1)| ≤ (2 : ℝ) ^ (m + 1) / (b - a) ^ (m + 1 + 1)
        rw [newtonDivDiff_succ, abs_div, abs_of_pos hdiff_pos]
        calc
          |newtonDivDiff lam f (i + 1) (m + 1) - newtonDivDiff lam f i (m + 1)| /
              (lam (i + (m + 1) + 1) - lam i)
              ≤ (|newtonDivDiff lam f (i + 1) (m + 1)| + |newtonDivDiff lam f i (m + 1)|) /
                (b - a) := by
            have hnum : |newtonDivDiff lam f (i + 1) (m + 1) - newtonDivDiff lam f i (m + 1)| ≤
                |newtonDivDiff lam f (i + 1) (m + 1)| + |newtonDivDiff lam f i (m + 1)| :=
              abs_sub _ _
            exact (div_le_div_of_nonneg_right hnum hdiff_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) hba hdiff)
          _ ≤ ((2 : ℝ) ^ m / (b - a) ^ (m + 1) + (2 : ℝ) ^ m / (b - a) ^ (m + 1)) / (b - a) := by
            gcongr
          _ = (2 : ℝ) ^ (m + 1) / (b - a) ^ (m + 1 + 1) := by
            rw [pow_succ, pow_succ (b - a) (m + 1)]
            field_simp [hba.ne']
            ring
    · have hzero : newtonDivDiff lam f i (m + 2) = 0 := by
        refine newtonDivDiff_eq_zero_of_const_on (by omega) 1 fun j hj1 hj2 ↦ ?_
        have hja : ¬ lam j < a := by
          rcases eq_or_lt_of_le hj1 with rfl | hlt
          · exact h1
          · exact fun hlt' ↦ h1 ((hmono i j hlt (by omega)).trans hlt')
        simp [f, hja]
      change |newtonDivDiff lam f i (m + 2)| ≤ _
      rw [hzero, abs_zero]
      positivity

private noncomputable def polyL1Norm (p : Polynomial ℝ) : ℝ :=
  p.sum fun _ c ↦ |c|

private theorem polyL1Norm_eq_sum_range {p : Polynomial ℝ} {N : ℕ} (hN : p.natDegree ≤ N) :
    polyL1Norm p = ∑ j ∈ Finset.range (N + 1), |p.coeff j| := by
  unfold polyL1Norm Polynomial.sum
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp n hn).trans hN)
  · intro n _ hn
    simp [Polynomial.notMem_support_iff.mp hn]

private theorem polyL1Norm_nonneg (p : Polynomial ℝ) : 0 ≤ polyL1Norm p := by
  unfold polyL1Norm Polynomial.sum
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem polyL1Norm_add_le (p q : Polynomial ℝ) :
    polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  let N := max p.natDegree q.natDegree
  have hp : p.natDegree ≤ N := le_max_left _ _
  have hq : q.natDegree ≤ N := le_max_right _ _
  have hpq : (p + q).natDegree ≤ N := Polynomial.natDegree_add_le_of_degree_le hp hq
  rw [polyL1Norm_eq_sum_range hpq, polyL1Norm_eq_sum_range hp, polyL1Norm_eq_sum_range hq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

private theorem polyL1Norm_sub_le (p q : Polynomial ℝ) :
    polyL1Norm (p - q) ≤ polyL1Norm p + polyL1Norm q := by
  have hneg : polyL1Norm (-q) = polyL1Norm q := by
    rw [polyL1Norm_eq_sum_range (N := q.natDegree) (by simp),
      polyL1Norm_eq_sum_range (N := q.natDegree) le_rfl]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  rw [sub_eq_add_neg]
  exact (polyL1Norm_add_le p (-q)).trans_eq (by rw [hneg])

private theorem polyL1Norm_C_mul (c : ℝ) (p : Polynomial ℝ) :
    polyL1Norm (Polynomial.C c * p) = |c| * polyL1Norm p := by
  have hdeg : (Polynomial.C c * p).natDegree ≤ p.natDegree := by
    calc (Polynomial.C c * p).natDegree
        ≤ (Polynomial.C c).natDegree + p.natDegree := Polynomial.natDegree_mul_le
      _ = p.natDegree := by simp
  rw [polyL1Norm_eq_sum_range hdeg, polyL1Norm_eq_sum_range le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [abs_mul]

private theorem polyL1Norm_mul_X (p : Polynomial ℝ) :
    polyL1Norm (p * Polynomial.X) = polyL1Norm p := by
  have hdeg : (p * Polynomial.X).natDegree ≤ p.natDegree + 1 := by
    calc (p * Polynomial.X).natDegree
        ≤ p.natDegree + (Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_mul_le
      _ = p.natDegree + 1 := by simp
  rw [polyL1Norm_eq_sum_range hdeg, polyL1Norm_eq_sum_range (N := p.natDegree) le_rfl,
    Finset.sum_range_succ']
  simp

private theorem polyL1Norm_prod_linear_le {lam : ℕ → ℝ} {k : ℕ}
    (hlam : ∀ j < k, 0 ≤ lam j ∧ lam j ≤ 1) :
    polyL1Norm (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lam j))) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero]
    rw [polyL1Norm_eq_sum_range (N := 0) (by simp)]
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    let q := ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lam j))
    have hq : q * (Polynomial.X - Polynomial.C (lam k)) =
        q * Polynomial.X - Polynomial.C (lam k) * q := by ring
    rw [hq]
    have hle : polyL1Norm (q * Polynomial.X - Polynomial.C (lam k) * q) ≤
        polyL1Norm (q * Polynomial.X) + polyL1Norm (Polynomial.C (lam k) * q) :=
      polyL1Norm_sub_le _ _
    rw [polyL1Norm_mul_X, polyL1Norm_C_mul] at hle
    have hk := hlam k (Nat.lt_succ_self k)
    have habs : |lam k| ≤ 1 := by rw [abs_of_nonneg hk.1]; exact hk.2
    have hih : polyL1Norm q ≤ (2 : ℝ) ^ k :=
      ih fun j hj ↦ hlam j (Nat.lt_succ_of_lt hj)
    have hqnn : 0 ≤ polyL1Norm q := polyL1Norm_nonneg q
    nlinarith

private theorem polyL1Norm_sum_le {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℝ) :
    polyL1Norm (∑ i ∈ s, p i) ≤ ∑ i ∈ s, polyL1Norm (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [polyL1Norm_eq_sum_range (N := 0) (by simp)]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1Norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem sum_two_pow_odd (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k =
      2 * ((4 : ℝ) ^ M - 1) / 3 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hpow : (2 : ℝ) ^ (M + 1 - 1) * (2 : ℝ) ^ (M + 1) = 2 * (4 : ℝ) ^ M := by
      have : (2 : ℝ) ^ M * (2 : ℝ) ^ (M + 1) = 2 * ((2 : ℝ) ^ 2) ^ M := by
        rw [pow_succ, ← pow_mul, mul_comm 2 M, pow_mul]
        ring
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using this
    rw [hpow, pow_succ]
    ring

/-- **Newton Interpolation and $\ell^1$ Coefficient Bound** (Equation (2.5), `EQ:Newton`,
`Quantitative_decomposition.tex`, lines 399–421):
Given $r \le M$, $\delta \in (0, 1]$, and strictly increasing nodes
$0 = \lambda_0 < \lambda_1 < \cdots < \lambda_r \le 1$, there exist $a, b \in [\delta, 2\delta]$
with $a < b$ avoiding all $\lambda_i$ and coefficients $c_1, \ldots, c_r \in \mathbb{R}$ such that
$p(t) = \sum_{j=1}^r c_j t^j$ satisfies $p(\lambda_i) = \mathbf{1}_{[\lambda_i \ge a]}$ and
$\sum_{j=1}^r |c_j| \le \bigl(\frac{2M + 2}{\delta}\bigr)^M \cdot \frac{2(4^M - 1)}{3}$. -/
theorem exists_step_poly_coeffs (M r : ℕ) (hr : r ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (lam : Fin (r + 1) → ℝ) (hmono : StrictMono lam) (hlam0 : lam 0 = 0)
    (hlam1 : ∀ i : Fin (r + 1), lam i ≤ 1) :
    ∃ (a b : ℝ) (c : Fin r → ℝ),
      δ ≤ a ∧ a < b ∧ b ≤ 2 * δ ∧ (∀ i : Fin (r + 1), lam i < a ∨ b < lam i) ∧
      (∀ i : Fin (r + 1),
        (∑ j : Fin r, c j * (lam i) ^ (j.1 + 1)) = if lam i < a then 0 else 1) ∧
      ∑ j : Fin r, |c j| ≤ ((2 * (M : ℝ) + 2) / δ) ^ M * (2 * ((4 : ℝ) ^ M - 1) / 3) := by
  let σ : Finset ℝ := (Finset.univ.filter (fun i : Fin (r + 1) ↦ 0 < i.1)).image lam
  have hσ_card : σ.card ≤ M := by
    calc σ.card
        ≤ (Finset.univ.filter (fun i : Fin (r + 1) ↦ 0 < i.1)).card := Finset.card_image_le
      _ ≤ r := by
          have hsub : Finset.univ.filter (fun i : Fin (r + 1) ↦ 0 < i.1) ⊆
              Finset.univ.erase (0 : Fin (r + 1)) := by
            intro i hi
            rw [Finset.mem_erase]
            exact ⟨Fin.ne_of_val_ne (Nat.ne_of_gt (Finset.mem_filter.mp hi).2), Finset.mem_univ i⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            at hle
          omega
      _ ≤ M := hr
  obtain ⟨a, b, hδa, hab, hb2δ, hσgap, hgap_len⟩ :=
    exists_spectral_gap_interval M hδ0 σ hσ_card
  have hlam_gap : ∀ i : Fin (r + 1), lam i < a ∨ b < lam i := by
    intro i
    by_cases hi : i.1 = 0
    · left
      have : i = 0 := Fin.ext hi
      rw [this, hlam0]
      linarith
    · have hmem : lam i ∈ σ := Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩, rfl⟩
      have hnot := hσgap (lam i) hmem
      rw [Set.mem_Icc] at hnot
      by_contra h
      push Not at h
      exact hnot h
  let lamN : ℕ → ℝ := fun n ↦ if h : n < r + 1 then lam ⟨n, h⟩ else 0
  let f : ℝ → ℝ := fun t ↦ if t < a then 0 else 1
  let p : Polynomial ℝ := newtonInterpPoly lamN f r
  have hlamN_eq : ∀ i : Fin (r + 1), lamN i.1 = lam i := fun i ↦ by
    dsimp only [lamN]
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  have hlamN_mono : ∀ i j, i < j → j ≤ r → lamN i < lamN j := by
    intro i j hij hj
    have hi' : i < r + 1 := by omega
    have hj' : j < r + 1 := by omega
    simp only [lamN, hi', hj', ↓reduceDIte]
    exact hmono (show (⟨i, hi'⟩ : Fin (r + 1)) < ⟨j, hj'⟩ from hij)
  have hlamN_gap : ∀ i ≤ r, lamN i < a ∨ b < lamN i := by
    intro i hi
    have hi' : i < r + 1 := by omega
    simp only [lamN, hi', ↓reduceDIte]
    exact hlam_gap ⟨i, hi'⟩
  have hlamN_zero : lamN 0 = 0 := by
    have h0 : 0 < r + 1 := Nat.succ_pos r
    simp only [lamN, h0, ↓reduceDIte]
    exact hlam0
  have hlamN_bounds : ∀ j < r, 0 ≤ lamN j ∧ lamN j ≤ 1 := by
    intro j hj
    have hj' : j < r + 1 := by omega
    simp only [lamN, hj', ↓reduceDIte]
    refine ⟨?_, hlam1 ⟨j, hj'⟩⟩
    rw [← hlam0]
    exact hmono.monotone (Fin.zero_le _)
  have hp_deg : p.natDegree ≤ r := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le r, fun k hk ↦ ?_⟩
    have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    calc (Polynomial.C (newtonDivDiff lamN f 0 k) *
            ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lamN j))).natDegree
        ≤ (Polynomial.C (newtonDivDiff lamN f 0 k)).natDegree +
            (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lamN j))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + ∑ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lamN j)).natDegree := by
          rw [Polynomial.natDegree_C]
          exact add_le_add le_rfl (Polynomial.natDegree_prod_le _ _)
      _ ≤ k := by
          rw [zero_add]
          have h1 : ∀ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lamN j)).natDegree ≤ 1 :=
            fun j _ ↦ by rw [Polynomial.natDegree_X_sub_C]
          exact (Finset.sum_le_sum h1).trans (by simp)
      _ ≤ r := hkr
  have hp_coeff0 : p.coeff 0 = 0 := by
    change (Polynomial.lcoeff ℝ 0) p = 0
    dsimp only [p]
    rw [newtonInterpPoly_def, map_sum, Finset.sum_range_succ']
    have h0 : newtonDivDiff lamN f 0 0 = 0 := by
      simp [f, hlamN_zero, show (0 : ℝ) < a by linarith]
    simp only [h0, map_zero, zero_mul, add_zero, Polynomial.lcoeff_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.prod_range_succ', hlamN_zero, Polynomial.C_0, sub_zero, Polynomial.coeff_C_mul]
    have : ((∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lamN (j + 1)))) *
        Polynomial.X).coeff 0 = 0 := by simp
    rw [this, mul_zero]
  let c : Fin r → ℝ := fun j ↦ p.coeff (j.1 + 1)
  have hp_eval_sum : ∀ t : ℝ, p.eval t = ∑ j : Fin r, c j * t ^ (j.1 + 1) := by
    intro t
    rw [Polynomial.eval_eq_sum_range' (n := r + 1) (Nat.lt_succ_of_le hp_deg),
      Finset.sum_range_succ', hp_coeff0, zero_mul, add_zero, ← Fin.sum_univ_eq_sum_range]
  refine ⟨a, b, c, hδa, hab, hb2δ, hlam_gap, ?_, ?_⟩
  · intro i
    rw [← hp_eval_sum (lam i), ← hlamN_eq i]
    exact newtonInterpPoly_eval f
      (fun u v huv hv ↦ (hlamN_mono u v huv hv).ne) (Nat.le_of_lt_succ i.2)
  · have hsum_c : ∑ j : Fin r, |c j| = polyL1Norm p := by
      rw [polyL1Norm_eq_sum_range hp_deg, Finset.sum_range_succ', hp_coeff0, abs_zero, add_zero,
        ← Fin.sum_univ_eq_sum_range]
    rw [hsum_c]
    have hp_Icc : p = ∑ k ∈ Finset.Icc 1 r,
        Polynomial.C (newtonDivDiff lamN f 0 k) *
          ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lamN j)) := by
      dsimp only [p]
      rw [newtonInterpPoly_def, Finset.sum_range_succ']
      have h0 : newtonDivDiff lamN f 0 0 = 0 := by
        simp [f, hlamN_zero, show (0 : ℝ) < a by linarith]
      simp only [h0, map_zero, zero_mul, add_zero]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc]
        exact ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩
      · intro k₁ _ k₂ _ h; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hba_le1 : b - a ≤ 1 := by linarith
    have hinv_le : (b - a)⁻¹ ≤ (2 * (M : ℝ) + 2) / δ := by
      have hpos : 0 < δ / (2 * ((M : ℝ) + 1)) := by positivity
      have h1 : (b - a)⁻¹ ≤ (δ / (2 * ((M : ℝ) + 1)))⁻¹ :=
        inv_anti₀ hpos hgap_len
      have h2 : (δ / (2 * ((M : ℝ) + 1)))⁻¹ = (2 * (M : ℝ) + 2) / δ := by
        rw [inv_div]
        ring
      exact h1.trans_eq h2
    calc polyL1Norm p
        ≤ ∑ k ∈ Finset.Icc 1 r,
            polyL1Norm (Polynomial.C (newtonDivDiff lamN f 0 k) *
              ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (lamN j))) := by
          rw [hp_Icc]
          exact polyL1Norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 r, ((2 : ℝ) ^ (k - 1) / (b - a) ^ k) * (2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          rw [polyL1Norm_C_mul]
          have h1 := abs_newtonDivDiff_step_le hab hlamN_mono hlamN_gap k hk.1 0 (by omega)
          have h2 := polyL1Norm_prod_linear_le (lam := lamN) (k := k)
            fun j hj ↦ hlamN_bounds j (lt_of_lt_of_le hj hk.2)
          exact mul_le_mul h1 h2 (polyL1Norm_nonneg _) (by positivity)
      _ ≤ ∑ k ∈ Finset.Icc 1 r, ((b - a)⁻¹) ^ M * ((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hpow_le : (b - a) ^ M ≤ (b - a) ^ k :=
            pow_le_pow_of_le_one hba_pos.le hba_le1 (hk.2.trans hr)
          have hdiv_le : ((b - a) ^ k)⁻¹ ≤ ((b - a)⁻¹) ^ M := by
            rw [inv_pow]
            exact inv_anti₀ (pow_pos hba_pos M) hpow_le
          calc ((2 : ℝ) ^ (k - 1) / (b - a) ^ k) * (2 : ℝ) ^ k
              = ((b - a) ^ k)⁻¹ * ((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k) := by ring
            _ ≤ ((b - a)⁻¹) ^ M * ((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = ((b - a)⁻¹) ^ M * ∑ k ∈ Finset.Icc 1 r, (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
      _ ≤ ((2 * (M : ℝ) + 2) / δ) ^ M * ∑ k ∈ Finset.Icc 1 M, (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hinv_le M) ?_ ?_ (by positivity)
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hr)
              (fun _ _ _ ↦ by positivity)
          · exact Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = ((2 * (M : ℝ) + 2) / δ) ^ M * (2 * ((4 : ℝ) ^ M - 1) / 3) := by
          rw [sum_two_pow_odd M]

end SpectralGapAndNewton

/-! ## Part 2: Finite-Rank Positive Contraction Spectral Projection -/

section SpectralProjection

variable {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [CompleteSpace H₀]

/-- The operator $S := T^* \chi_Y T$ associated with a subset $Y \subseteq X$ and an operator
$T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ (`Quantitative_decomposition.tex`, line 399). -/
noncomputable def localizedGram (Y : Set X) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    Ell2 X H₀ →L[ℂ] Ell2 X H₀ :=
  T.adjoint.comp ((indicatorProj Y).comp T)

lemma localizedGram_def (Y : Set X) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    localizedGram Y T = T.adjoint.comp ((indicatorProj Y).comp T) := by rfl

@[simp]
theorem localizedGram_apply (Y : Set X) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (v : Ell2 X H₀) :
    localizedGram Y T v = T.adjoint (indicatorProj Y (T v)) := by rfl

@[simp]
theorem adjoint_localizedGram (Y : Set X) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    (localizedGram Y T).adjoint = localizedGram Y T := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  simp only [localizedGram_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right, inner_indicatorProj_left]

theorem inner_localizedGram_self (Y : Set X) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (v : Ell2 X H₀) :
    ⟪localizedGram Y T v, v⟫_ℂ = ((‖indicatorProj Y (T v)‖ ^ 2 : ℝ) : ℂ) := by
  rw [localizedGram_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_indicatorProj_self_eq_norm_sq]

theorem re_inner_localizedGram_self_nonneg (Y : Set X) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀)
    (v : Ell2 X H₀) :
    0 ≤ (⟪localizedGram Y T v, v⟫_ℂ).re := by
  rw [inner_localizedGram_self, Complex.ofReal_re]
  positivity

theorem norm_localizedGram_le (Y : Set X) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀} (hT : ‖T‖ ≤ 1) :
    ‖localizedGram Y T‖ ≤ 1 := by
  calc ‖localizedGram Y T‖
      ≤ ‖T.adjoint‖ * ‖(indicatorProj Y).comp T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T.adjoint‖ * (‖(indicatorProj Y : Ell2 X H₀ →L[ℂ] Ell2 X H₀)‖ * ‖T‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖T‖ * (‖(indicatorProj Y : Ell2 X H₀ →L[ℂ] Ell2 X H₀)‖ * ‖T‖) := by
        rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ 1 * (1 * 1) :=
        mul_le_mul hT (mul_le_mul (norm_indicatorProj_le Y) hT (norm_nonneg T) zero_le_one)
          (mul_nonneg (norm_nonneg _) (norm_nonneg T)) zero_le_one
    _ = 1 := by ring

theorem range_localizedGram_le_ker_orthogonal (Y : Set X) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    LinearMap.range (localizedGram Y T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀) ≤
      (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ := by
  rintro _ ⟨v, rfl⟩ u hu
  change ⟪u, localizedGram Y T v⟫_ℂ = 0
  rw [localizedGram_apply, ContinuousLinearMap.adjoint_inner_right]
  have hTu : T u = 0 := hu
  rw [hTu, inner_zero_left]

private theorem hasOrthogonalProjection_ker (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)).HasOrthogonalProjection := by
  have hcl : IsClosed ((LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀) : Set (Ell2 X H₀))) :=
    isClosed_eq T.continuous continuous_const
  have : CompleteSpace (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) := hcl.completeSpace_coe
  infer_instance

/-- The restriction of $T$ to $(\ker T)^\perp$ gives a linear equivalence
$(\ker T)^\perp \simeq_{\mathbb{C}} \mathrm{Ran}(T)$. -/
private noncomputable def kerOrthogonalEquivRange (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ ≃ₗ[ℂ]
      LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀) := by
  have : (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)).HasOrthogonalProjection :=
    hasOrthogonalProjection_ker T
  refine LinearEquiv.ofBijective
    { toFun := fun w ↦ ⟨T w.1, ⟨w.1, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add T u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul T c u.1) } ⟨?_, ?_⟩
  · intro u v huv
    apply Subtype.ext
    have hker : u.1 - v.1 ∈ LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀) := by
      change T (u.1 - v.1) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val huv
    have horth : u.1 - v.1 ∈ (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ :=
      Submodule.sub_mem _ u.2 v.2
    have h0 : ⟪u.1 - v.1, u.1 - v.1⟫_ℂ = 0 := horth (u.1 - v.1) hker
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  · rintro ⟨y, v, rfl⟩
    let K := LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)
    have hdecomp : K.starProjection v + Kᗮ.starProjection v = v :=
      Submodule.starProjection_add_starProjection_orthogonal v
    refine ⟨⟨Kᗮ.starProjection v, Submodule.starProjection_apply_mem Kᗮ v⟩, Subtype.ext ?_⟩
    have hKv : T (K.starProjection v) = 0 := Submodule.starProjection_apply_mem K v
    calc T (Kᗮ.starProjection v)
        = T (K.starProjection v) + T (Kᗮ.starProjection v) := by rw [hKv, zero_add]
      _ = T (K.starProjection v + Kᗮ.starProjection v) := (map_add T _ _).symm
      _ = T v := by rw [hdecomp]

/-- If $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ has rank $M$, then $(\ker T)^\perp$ is
finite-dimensional of dimension $M$. -/
theorem finiteDimensional_ker_orthogonal {M : ℕ} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasRank M T) :
    FiniteDimensional ℂ (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ := by
  have : FiniteDimensional ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) :=
    ((hasRank_iff M T).mp hT).1
  exact (kerOrthogonalEquivRange T).symm.finiteDimensional

/-- If $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ has rank $M$, then
$\dim_{\mathbb{C}} (\ker T)^\perp = M$. -/
theorem finrank_ker_orthogonal {M : ℕ} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀} (hT : HasRank M T) :
    Module.finrank ℂ (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ = M := by
  rw [(kerOrthogonalEquivRange T).finrank_eq, ((hasRank_iff M T).mp hT).2]

/-- If $T$ has rank $M$, then $S = T^* \chi_Y T$ has rank at most $M$. -/
theorem hasRankLE_localizedGram {M : ℕ} (Y : Set X) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasRank M T) :
    HasRankLE M (localizedGram Y T) := by
  have : FiniteDimensional ℂ (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ :=
    finiteDimensional_ker_orthogonal hT
  have hle := range_localizedGram_le_ker_orthogonal Y T
  have : FiniteDimensional ℂ (LinearMap.range (localizedGram Y T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) :=
    Submodule.finiteDimensional_of_le hle
  exact (hasRankLE_iff M (localizedGram Y T)).mpr
    ⟨inferInstance, (Submodule.finrank_mono hle).trans_eq (finrank_ker_orthogonal hT)⟩

private theorem pow_localizedGram_apply_ker {Y : Set X} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    {z : Ell2 X H₀} (hz : z ∈ LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) (n : ℕ) :
    ((localizedGram Y T) ^ (n + 1)) z = 0 := by
  rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hTz : T z = 0 := hz
  have hSz : localizedGram Y T z = 0 := by
    rw [localizedGram_apply, hTz, map_zero, map_zero]
  rw [hSz, map_zero]

omit [CompleteSpace H₀] in
private theorem pow_apply_eigenvector {S : Ell2 X H₀ →L[ℂ] Ell2 X H₀} {v : Ell2 X H₀} {μ : ℂ}
    (hv : S v = μ • v) (n : ℕ) :
    (S ^ n) v = (μ ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv, map_smul, ih,
      smul_smul, pow_succ']

/-- **Finite-Rank Spectral Projection via Newton Polynomial** (Equations (2.4) and (2.5),
`Quantitative_decomposition.tex`, lines 399–421, 447–460):
For a contraction $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ of rank $M$, a subset
$Y \subseteq X$, and $\delta \in (0, 1]$, let $S = T^* \chi_Y T$. There exist $r \le M$,
real coefficients $c_1, \ldots, c_r$, and a finite-dimensional subspace
$V \subseteq (\ker T)^\perp$ of dimension at most $M$ such that the orthogonal projection
$P = P_V$ satisfies:
1. $P = \sum_{j=1}^r c_j S^j$,
2. $\sum_{j=1}^r |c_j| \le \bigl(\frac{2M + 2}{\delta}\bigr)^M \cdot \frac{2(4^M - 1)}{3}$,
3. $\|\chi_Y T (1 - P)\| \le \sqrt{2\delta}$. -/
theorem exists_spectral_poly_projection {M : ℕ} (Y : Set X) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT_norm : ‖T‖ ≤ 1) (hT_rank : HasRank M T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (r : ℕ) (_ : r ≤ M) (c : Fin r → ℝ) (V : Submodule ℂ (Ell2 X H₀))
      (_ : FiniteDimensional ℂ V),
      V ≤ (LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀))ᗮ ∧
      Module.finrank ℂ V ≤ M ∧
      subspaceProj V = ∑ j : Fin r, (c j : ℂ) • ((localizedGram Y T) ^ (j.1 + 1)) ∧
      ∑ j : Fin r, |c j| ≤ ((2 * (M : ℝ) + 2) / δ) ^ M * (2 * ((4 : ℝ) ^ M - 1) / 3) ∧
      ‖((indicatorProj Y).comp T).comp
          (ContinuousLinearMap.id ℂ (Ell2 X H₀) - subspaceProj V)‖ ≤ Real.sqrt (2 * δ) := by
  classical
  let S := localizedGram Y T
  let K := LinearMap.ker (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)
  let W := Kᗮ
  have : K.HasOrthogonalProjection := hasOrthogonalProjection_ker T
  have : FiniteDimensional ℂ W := finiteDimensional_ker_orthogonal hT_rank
  have hfinW : Module.finrank ℂ W = M := finrank_ker_orthogonal hT_rank
  have hSW_mem : ∀ w : Ell2 X H₀, S w ∈ W := fun w ↦
    range_localizedGram_le_ker_orthogonal Y T ⟨w, rfl⟩
  let S_W : W →ₗ[ℂ] W :=
    { toFun := fun w ↦ ⟨S w.1, hSW_mem w.1⟩
      map_add' := fun u v ↦ Subtype.ext (map_add S u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul S c u.1) }
  have hS_W_symm : S_W.IsSymmetric := by
    intro u v
    change ⟪S u.1, v.1⟫_ℂ = ⟪u.1, S v.1⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_localizedGram]
  let e : OrthonormalBasis (Fin M) ℂ W := hS_W_symm.eigenvectorBasis hfinW
  let μ : Fin M → ℝ := hS_W_symm.eigenvalues hfinW
  have he_eig : ∀ k : Fin M, S (e k : Ell2 X H₀) = (μ k : ℂ) • (e k : Ell2 X H₀) := fun k ↦
    congrArg Subtype.val (hS_W_symm.apply_eigenvectorBasis hfinW k)
  have hμ_bounds : ∀ k : Fin M, 0 ≤ μ k ∧ μ k ≤ 1 := by
    intro k
    have hnorm1 : ‖(e k : Ell2 X H₀)‖ = 1 := e.orthonormal.1 k
    have hinner : ⟪S (e k : Ell2 X H₀), (e k : Ell2 X H₀)⟫_ℂ = (μ k : ℂ) := by
      rw [he_eig k, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hnorm1]
      simp
    have hnn : 0 ≤ μ k := by
      have hre : 0 ≤ (⟪S (e k : Ell2 X H₀), (e k : Ell2 X H₀)⟫_ℂ).re :=
        re_inner_localizedGram_self_nonneg Y T (e k : Ell2 X H₀)
      rwa [hinner, Complex.ofReal_re] at hre
    have hle1 : μ k ≤ 1 := by
      have h1 : |μ k| = ‖S (e k : Ell2 X H₀)‖ := by
        rw [he_eig k, norm_smul, Complex.norm_real, hnorm1, mul_one]
        rfl
      have h2 : ‖S (e k : Ell2 X H₀)‖ ≤ 1 := by
        calc ‖S (e k : Ell2 X H₀)‖
            ≤ ‖S‖ * ‖(e k : Ell2 X H₀)‖ := S.le_opNorm _
          _ ≤ 1 * 1 := mul_le_mul (norm_localizedGram_le Y hT_norm) hnorm1.le (norm_nonneg _)
              zero_le_one
          _ = 1 := one_mul 1
      rw [abs_of_nonneg hnn] at h1
      linarith
    exact ⟨hnn, hle1⟩
  let nz : Finset ℝ := (Finset.univ.image μ).filter (0 < ·)
  let r : ℕ := nz.card
  have hr : r ≤ M := by
    calc r = nz.card := rfl
      _ ≤ (Finset.univ.image μ).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
      _ = M := by simp
  let emb : Fin r ↪o ℝ := nz.orderEmbOfFin rfl
  let lam : Fin (r + 1) → ℝ := fun i ↦
    if h : i.1 = 0 then 0 else emb ⟨i.1 - 1, by omega⟩
  have hlam0 : lam 0 = 0 := by simp [lam]
  have hlam_mono : StrictMono lam := by
    intro i j hij
    by_cases hi : i.1 = 0
    · have hj : j.1 ≠ 0 := by omega
      simp only [lam, hi, hj, ↓reduceDIte]
      have hmem : emb ⟨j.1 - 1, by omega⟩ ∈ nz := Finset.orderEmbOfFin_mem nz rfl _
      exact (Finset.mem_filter.mp hmem).2
    · have hj : j.1 ≠ 0 := by omega
      simp only [lam, hi, hj, ↓reduceDIte]
      exact emb.strictMono (show (⟨i.1 - 1, by omega⟩ : Fin r) < ⟨j.1 - 1, by omega⟩ by
        exact Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi) hij)
  have hlam1 : ∀ i : Fin (r + 1), lam i ≤ 1 := by
    intro i
    by_cases hi : i.1 = 0
    · simp only [lam, hi, ↓reduceDIte]
      exact zero_le_one
    · simp only [lam, hi, ↓reduceDIte]
      have hmem : emb ⟨i.1 - 1, by omega⟩ ∈ nz := Finset.orderEmbOfFin_mem nz rfl _
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmem).1
      rw [← hk]
      exact (hμ_bounds k).2
  obtain ⟨a, b, c, hδa, hab, hb2δ, hlam_gap, hlam_eval, hc_bound⟩ :=
    exists_step_poly_coeffs M r hr hδ0 hδ1 lam hlam_mono hlam0 hlam1
  have hμ_in_lam : ∀ k : Fin M, ∃ i : Fin (r + 1), lam i = μ k := by
    intro k
    by_cases h0 : μ k = 0
    · exact ⟨0, by rw [hlam0, h0]⟩
    · have hpos : 0 < μ k := lt_of_le_of_ne (hμ_bounds k).1 (Ne.symm h0)
      have hmem : μ k ∈ nz :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hpos⟩
      have hrange : μ k ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hmem
      obtain ⟨j, hj⟩ := hrange
      refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
      simp [lam, hj]
  have hμ_eval : ∀ k : Fin M,
      (∑ j : Fin r, c j * (μ k) ^ (j.1 + 1)) = if μ k < a then 0 else 1 := by
    intro k
    obtain ⟨i, hi⟩ := hμ_in_lam k
    rw [← hi]
    exact hlam_eval i
  let V : Submodule ℂ (Ell2 X H₀) :=
    Submodule.span ℂ ((fun k : Fin M ↦ (e k : Ell2 X H₀)) '' {k : Fin M | ¬ μ k < a})
  have hVW : V ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨k, _, rfl⟩
    exact (e k).2
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hVW
  have hfinV : Module.finrank ℂ V ≤ M := (Submodule.finrank_mono hVW).trans_eq hfinW
  let Q : Ell2 X H₀ →L[ℂ] Ell2 X H₀ := ∑ j : Fin r, (c j : ℂ) • (S ^ (j.1 + 1))
  have hP_ker : ∀ z ∈ K, subspaceProj V z = 0 := by
    intro z hz
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro v hv
    rw [← inner_conj_symm, hVW hv z hz, map_zero]
  have hQ_ker : ∀ z ∈ K, Q z = 0 := by
    intro z hz
    simp only [Q, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [pow_localizedGram_apply_ker hz j.1, smul_zero]
  have hP_eig : ∀ k : Fin M,
      subspaceProj V (e k : Ell2 X H₀) = if μ k < a then 0 else (e k : Ell2 X H₀) := by
    intro k
    by_cases hka : μ k < a
    · simp only [hka, ↓reduceIte]
      rw [Submodule.starProjection_apply_eq_zero_iff]
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [inner_add_left, hx, hy, add_zero]) (fun α x _ hx ↦ by
        rw [inner_smul_left, hx, mul_zero]) hv
      rintro _ ⟨l, hl, rfl⟩
      have hne : l ≠ k := fun h ↦ hl (h ▸ hka)
      exact e.orthonormal.2 hne
    · simp only [hka, ↓reduceIte]
      rw [Submodule.starProjection_eq_self_iff]
      exact Submodule.subset_span ⟨k, hka, rfl⟩
  have hQ_eig : ∀ k : Fin M,
      Q (e k : Ell2 X H₀) = if μ k < a then 0 else (e k : Ell2 X H₀) := by
    intro k
    simp only [Q, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    have hterm : ∀ j : Fin r,
        (c j : ℂ) • (S ^ (j.1 + 1)) (e k : Ell2 X H₀) =
          (((c j * (μ k) ^ (j.1 + 1) : ℝ) : ℂ)) • (e k : Ell2 X H₀) := by
      intro j
      rw [pow_apply_eigenvector (he_eig k), smul_smul]
      push_cast
      rfl
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hμ_eval k]
    split_ifs <;> simp
  have hPQ : subspaceProj V = Q := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hdecomp : K.starProjection v + W.starProjection v = v :=
      Submodule.starProjection_add_starProjection_orthogonal v
    let z := K.starProjection v
    let w : W := ⟨W.starProjection v, Submodule.starProjection_apply_mem W v⟩
    have hw_sum : (w : Ell2 X H₀) = ∑ k : Fin M, ⟪e k, w⟫_ℂ • (e k : Ell2 X H₀) := by
      have hrepr := e.sum_repr' w
      exact (congrArg Subtype.val hrepr).symm.trans (by simp)
    have hv : v = z + ∑ k : Fin M, ⟪e k, w⟫_ℂ • (e k : Ell2 X H₀) := by
      rw [← hw_sum]
      exact hdecomp.symm
    rw [hv, map_add, map_add, hP_ker z (Submodule.starProjection_apply_mem K v),
      hQ_ker z (Submodule.starProjection_apply_mem K v), zero_add, zero_add,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, hP_eig k, hQ_eig k]
  refine ⟨r, hr, c, V, inferInstance, hVW, hfinV, hPQ, hc_bound, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsq_le : ‖(((indicatorProj Y).comp T).comp
      (ContinuousLinearMap.id ℂ (Ell2 X H₀) - subspaceProj V)) v‖ ^ 2 ≤
      (2 * δ) * ‖v‖ ^ 2 := by
    let z := K.starProjection v
    let w : W := ⟨W.starProjection v, Submodule.starProjection_apply_mem W v⟩
    have hv_decomp : z + (w : Ell2 X H₀) = v :=
      Submodule.starProjection_add_starProjection_orthogonal v
    have hw_sum : (w : Ell2 X H₀) = ∑ k : Fin M, ⟪e k, w⟫_ℂ • (e k : Ell2 X H₀) := by
      have hrepr := e.sum_repr' w
      exact (congrArg Subtype.val hrepr).symm.trans (by simp)
    let u : W := ∑ k : Fin M, (if μ k < a then ⟪e k, w⟫_ℂ else 0) • e k
    have hu_val : (u : Ell2 X H₀) =
        ∑ k : Fin M, (if μ k < a then ⟪e k, w⟫_ℂ else 0) • (e k : Ell2 X H₀) := by
      simp only [u, Submodule.coe_sum, SetLike.val_smul]
    have hv_sub : v - subspaceProj V v = z + (u : Ell2 X H₀) := by
      have hPv : subspaceProj V v =
          ∑ k : Fin M, (if μ k < a then 0 else ⟪e k, w⟫_ℂ) • (e k : Ell2 X H₀) := by
        rw [← hv_decomp, map_add, hP_ker z (Submodule.starProjection_apply_mem K v), zero_add,
          hw_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, hP_eig k]
        split_ifs <;> simp
      calc v - subspaceProj V v
          = (z + (w : Ell2 X H₀)) - subspaceProj V v := by rw [hv_decomp]
        _ = z + ((w : Ell2 X H₀) - subspaceProj V v) := by rw [add_sub_assoc]
        _ = z + (u : Ell2 X H₀) := by
            congr 1
            rw [hw_sum, hPv, hu_val, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> simp
    have hnorm_sq : ‖indicatorProj Y (T (v - subspaceProj V v))‖ ^ 2 =
        (⟪S (u : Ell2 X H₀), (u : Ell2 X H₀)⟫_ℂ).re := by
      have h1 := inner_localizedGram_self Y T (v - subspaceProj V v)
      have h2 : (⟪S (v - subspaceProj V v), v - subspaceProj V v⟫_ℂ).re =
          ‖indicatorProj Y (T (v - subspaceProj V v))‖ ^ 2 := by
        change (⟪localizedGram Y T (v - subspaceProj V v), v - subspaceProj V v⟫_ℂ).re = _
        rw [h1, Complex.ofReal_re]
      rw [← h2, hv_sub]
      have hTz : T z = 0 := Submodule.starProjection_apply_mem K v
      have hSz : S z = 0 := by
        change localizedGram Y T z = 0
        rw [localizedGram_apply, hTz, map_zero, map_zero]
      have hSu_orth : ⟪S (u : Ell2 X H₀), z⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        have h0 : ⟪z, S (u : Ell2 X H₀)⟫_ℂ = 0 :=
          hSW_mem (u : Ell2 X H₀) z (Submodule.starProjection_apply_mem K v)
        rw [h0, map_zero]
      rw [map_add, hSz, zero_add, inner_add_right, hSu_orth, zero_add]
    have hSu : S (u : Ell2 X H₀) =
        ∑ k : Fin M, ((if μ k < a then ⟪e k, w⟫_ℂ else 0) * (μ k : ℂ)) • (e k : Ell2 X H₀) := by
      rw [hu_val, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, he_eig k, smul_smul]
    have hinner_u : (⟪S (u : Ell2 X H₀), (u : Ell2 X H₀)⟫_ℂ).re =
        ∑ k : Fin M, if μ k < a then μ k * ‖⟪e k, w⟫_ℂ‖ ^ 2 else 0 := by
      rw [hSu, hu_val, sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_sum]
      have hsingle : ∀ l : Fin M,
          ⟪((if μ k < a then ⟪e k, w⟫_ℂ else 0) * (μ k : ℂ)) • (e k : Ell2 X H₀),
            (if μ l < a then ⟪e l, w⟫_ℂ else 0) • (e l : Ell2 X H₀)⟫_ℂ =
          if l = k then
            (if μ k < a then ((μ k * ‖⟪e k, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) else 0)
          else 0 := by
        intro l
        by_cases hlk : l = k
        · subst hlk
          simp only [↓reduceIte, inner_smul_left, inner_smul_right]
          have h1 : ⟪(e l : Ell2 X H₀), (e l : Ell2 X H₀)⟫_ℂ = 1 := by
            change ⟪e l, e l⟫_ℂ = 1
            rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 l]
            simp
          rw [h1, mul_one]
          split_ifs
          · rw [map_mul, Complex.conj_ofReal]
            have hconj : (starRingEnd ℂ) ⟪e l, w⟫_ℂ * ⟪e l, w⟫_ℂ =
                ((‖⟪e l, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast at hconj ⊢
            linear_combination (μ l : ℂ) * hconj
          · simp
        · simp only [hlk, ↓reduceIte, inner_smul_left, inner_smul_right]
          have h0 : ⟪(e k : Ell2 X H₀), (e l : Ell2 X H₀)⟫_ℂ = 0 :=
            e.orthonormal.2 (Ne.symm hlk)
          rw [h0, mul_zero, mul_zero]
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs
      · exact Complex.ofReal_re _
      · exact Complex.zero_re
    have hparseval : ∑ k : Fin M, ‖⟪e k, w⟫_ℂ‖ ^ 2 = ‖w‖ ^ 2 := by
      have hrepr := e.repr.norm_map w
      have hlp : ‖e.repr w‖ ^ 2 = ∑ k : Fin M, ‖e.repr w k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hrepr] at hlp
      rw [hlp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [e.repr_apply_apply]
    have hw_le_v : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hle : ‖(w : Ell2 X H₀)‖ ≤ ‖v‖ :=
        (W.starProjection.le_opNorm v).trans
          (mul_le_of_le_one_left (norm_nonneg v) (Submodule.starProjection_norm_le W))
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    change ‖indicatorProj Y (T (v - subspaceProj V v))‖ ^ 2 ≤ (2 * δ) * ‖v‖ ^ 2
    rw [hnorm_sq, hinner_u]
    calc ∑ k : Fin M, (if μ k < a then μ k * ‖⟪e k, w⟫_ℂ‖ ^ 2 else 0)
        ≤ ∑ k : Fin M, (2 * δ) * ‖⟪e k, w⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          split_ifs with hka
          · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          · positivity
      _ = (2 * δ) * ∑ k : Fin M, ‖⟪e k, w⟫_ℂ‖ ^ 2 := by rw [Finset.mul_sum]
      _ = (2 * δ) * ‖w‖ ^ 2 := by rw [hparseval]
      _ ≤ (2 * δ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hw_le_v (by positivity)
  have hsqrt : Real.sqrt ((2 * δ) * ‖v‖ ^ 2) = Real.sqrt (2 * δ) * ‖v‖ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)]
  rw [← hsqrt]
  exact Real.le_sqrt_of_sq_le hsq_le

end SpectralProjection

end Papers.arxiv_2609_23004
