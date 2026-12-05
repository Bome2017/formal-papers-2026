module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_28853.Defs

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Maximal Giant Gravitons: Finite-$N$ Coefficients and Classical Measure

This module formalizes the finite-$N$ tree-level Wick coefficients $c_{nm}$, $S_3$ crossing
symmetry, Euclidean R-symmetry self-dual line $r = 1/2 + i y$, planar EFT saddle factors, limiting
characteristic function $\phi^{(\mathrm{GG})}$, and uniform diagonal classical measure
$\nu^{(\mathrm{GG})}$ from Section 4.3 of Poland and Rogelberg, `arXiv:2603.28853v1`, under
standard Lean axioms.

## Main declarations

- `giantGravitonCoeffSymm`, `giantGravitonCoeff`, `giantGravitonCoeff_n_zero`,
  `giantGravitonCoeff_crossing_symm`, `giantGravitonTree`, `giantGravitonTree_crossing`:
  finite-$N$ tree-level Wick coefficients $c_{nm}$ (`c_{n0} = 1`), $S_3$ symmetry, and
  superconformal $s$-$t$ crossing symmetry.
- `rSymSelfDual`, `sigmaOfY`, `planarSaddleF`, `planarSaddleFC`, `planarSaddleF_sum_eq`,
  `planarSaddleFC_sum_eq`: Euclidean R-symmetry self-dual line, $\sigma(y) = (1/4 + y^2)^{-1}$,
  and exact algebraic combination of the leading planar EFT saddles.
- `phiGG`, `nuGG`, `isClassicalMeasure_nuGG`, `support_nuGG`, `charFunClassical_nuGG`: uniform
  diagonal classical measure $\nu^{(\mathrm{GG})}$ on $\mathcal{D}^{\langle \mathcal{C} \rangle}$
  and its exact Fourier transform $\phi^{(\mathrm{GG})}$.

## Source correspondence

- `\label{giant graviton example}`: `giantGravitonCoeff`, `giantGravitonCoeff_n_zero`,
  `giantGravitonTree`, `giantGravitonTree_crossing`, `rSymSelfDual`, `sigmaOfY`,
  `planarSaddleF`, `planarSaddleFC`.
- `\label{eq:GGsaddles}`: `planarSaddleF_sum_eq`, `planarSaddleFC_sum_eq`.
- `\label{GGclassicalmeasure}`: `phiGG`, `nuGG`, `isClassicalMeasure_nuGG`, `support_nuGG`,
  `charFunClassical_nuGG`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_28853

open Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Finite-$N$ giant graviton coefficients and crossing symmetry -/

private noncomputable def ggTerm (N n m p q s : ℕ) : ℝ :=
  (((2 * n + p + q - N).factorial * s.factorial * (q + s - p).factorial : ℕ) : ℝ)⁻¹ *
    (((n.factorial * m.factorial * (N - n - m).factorial : ℕ) : ℝ) /
      (((m - p).factorial * (N - n - m - q).factorial * (p - s).factorial : ℕ) : ℝ)) ^ 2

private noncomputable def ggSymmTerm (k₁ k₂ k₃ x₁ x₂ x₃ : ℕ) : ℝ :=
  (((k₁ - x₁ - x₂).factorial * (k₂ - x₁ - x₃).factorial *
      (k₃ - x₂ - x₃).factorial : ℕ) : ℝ)⁻¹ *
    (((k₁.factorial * k₂.factorial * k₃.factorial : ℕ) : ℝ) /
      ((x₁.factorial * x₂.factorial * x₃.factorial : ℕ) : ℝ)) ^ 2

/-- Symmetric three-parameter formulation of the tree-level giant graviton coefficient on
$k_1 + k_2 + k_3 = N$. -/
noncomputable def giantGravitonCoeffSymm (k₁ k₂ k₃ : ℕ) : ℝ :=
  ((k₁ + k₂ + k₃).factorial : ℝ)⁻¹ *
    ∑ x ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₃ + 1) ×ˢ Finset.range (k₂ + 1)).filter
        (fun x ↦ x.1 + x.2.1 ≤ k₁ ∧ x.1 + x.2.2 ≤ k₂ ∧ x.2.1 + x.2.2 ≤ k₃),
      ggSymmTerm k₁ k₂ k₃ x.1 x.2.1 x.2.2

/-- Tree-level giant graviton Wick coefficient $c_{nm}$ for $0 \le n \le N$ and
$0 \le m \le N - n$. -/
noncomputable def giantGravitonCoeff (N n m : ℕ) : ℝ :=
  (N.factorial : ℝ)⁻¹ *
    ∑ p ∈ Finset.Icc 0 m,
      ∑ q ∈ Finset.Icc (N - (2 * n + p)) (N - n - m),
        ∑ s ∈ Finset.Icc (p - q) p,
          ggTerm N n m p q s

theorem giantGravitonCoeff_nonneg (N n m : ℕ) : 0 ≤ giantGravitonCoeff N n m := by
  rw [giantGravitonCoeff]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_)
  dsimp only [ggTerm]; positivity

private lemma giantGravitonCoeff_eq_symm {N n m : ℕ} (hnm : n + m ≤ N) :
    giantGravitonCoeff N n m = giantGravitonCoeffSymm n m (N - n - m) := by
  rw [giantGravitonCoeff, giantGravitonCoeffSymm, show n + m + (N - n - m) = N by omega]
  congr 1
  let B₁ := Finset.Icc 0 m ×ˢ Finset.Icc 0 (N - n - m) ×ˢ Finset.Icc 0 m
  let S₁ := B₁.filter (fun t ↦ N - (2 * n + t.1) ≤ t.2.1 ∧ t.1 - t.2.1 ≤ t.2.2 ∧ t.2.2 ≤ t.1)
  have h1 : (∑ p ∈ Finset.Icc 0 m, ∑ q ∈ Finset.Icc (N - (2 * n + p)) (N - n - m),
      ∑ s ∈ Finset.Icc (p - q) p, ggTerm N n m p q s) =
      ∑ t ∈ S₁, ggTerm N n m t.1 t.2.1 t.2.2 := by
    have hsplit : ∑ p ∈ Finset.Icc 0 m, ∑ q ∈ Finset.Icc 0 (N - n - m),
        ∑ s ∈ Finset.Icc 0 m,
          (if N - (2 * n + p) ≤ q ∧ p - q ≤ s ∧ s ≤ p then ggTerm N n m p q s else 0) =
        ∑ p ∈ Finset.Icc 0 m, ∑ q ∈ Finset.Icc (N - (2 * n + p)) (N - n - m),
          ∑ s ∈ Finset.Icc (p - q) p, ggTerm N n m p q s := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpm : p ≤ m := (Finset.mem_Icc.mp hp).2
      have hinner : ∑ q ∈ Finset.Icc 0 (N - n - m),
          ∑ s ∈ Finset.Icc 0 m,
            (if N - (2 * n + p) ≤ q ∧ p - q ≤ s ∧ s ≤ p then ggTerm N n m p q s else 0) =
          ∑ q ∈ Finset.Icc 0 (N - n - m),
            if N - (2 * n + p) ≤ q then
              ∑ s ∈ Finset.Icc (p - q) p, ggTerm N n m p q s else 0 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hq : N - (2 * n + p) ≤ q
        · simp only [hq, true_and, ↓reduceIte, ← Finset.sum_filter]
          congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        · simp [hq]
      rw [hinner, ← Finset.sum_filter]
      congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [← hsplit]
    simp_rw [← Finset.sum_product']
    rw [← Finset.sum_filter]
  rw [h1]
  refine Finset.sum_bij' (fun t _ ↦ (m - t.1, N - n - m - t.2.1, t.1 - t.2.2))
    (fun u _ ↦ (m - u.1, N - n - m - u.2.1, m - u.1 - u.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, q, s⟩ ht
    simp only [S₁, B₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      at ht ⊢
    omega
  · rintro ⟨x₁, x₂, x₃⟩ hu
    simp only [S₁, B₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      at hu ⊢
    omega
  · rintro ⟨p, q, s⟩ ht
    simp only [S₁, B₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
    ext <;> dsimp <;> omega
  · rintro ⟨x₁, x₂, x₃⟩ hu
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu
    ext <;> dsimp <;> omega
  · rintro ⟨p, q, s⟩ ht
    simp only [S₁, B₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
    dsimp [ggTerm, ggSymmTerm]
    rw [show n - (m - p) - (N - n - m - q) = 2 * n + p + q - N by omega,
      show m - (m - p) - (p - s) = s by omega,
      show N - n - m - (N - n - m - q) - (p - s) = q + s - p by omega]

private lemma giantGravitonCoeffSymm_swap_outer {k₁ k₂ k₃ : ℕ} :
    giantGravitonCoeffSymm k₁ k₂ k₃ = giantGravitonCoeffSymm k₃ k₂ k₁ := by
  rw [giantGravitonCoeffSymm, giantGravitonCoeffSymm, show k₃ + k₂ + k₁ = k₁ + k₂ + k₃ by omega]
  congr 1
  refine Finset.sum_bij' (fun t _ ↦ (t.2.2, t.2.1, t.1)) (fun u _ ↦ (u.2.2, u.2.1, u.1))
    ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  · rintro ⟨x₁, x₂, x₃⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢; omega
  · rintro ⟨x₁, x₂, x₃⟩ hu
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu ⊢; omega
  · rintro ⟨x₁, x₂, x₃⟩ _; dsimp [ggSymmTerm]
    rw [Nat.sub_right_comm k₁ x₁ x₂, Nat.sub_right_comm k₂ x₁ x₃, Nat.sub_right_comm k₃ x₂ x₃]
    push_cast; ring

/-- Crossing symmetry $c_{n, m} = c_{N - n - m, m}$ for tree-level giant graviton coefficients. -/
theorem giantGravitonCoeff_crossing_symm {N n m : ℕ} (hnm : n + m ≤ N) :
    giantGravitonCoeff N n m = giantGravitonCoeff N (N - n - m) m := by
  rw [giantGravitonCoeff_eq_symm hnm, giantGravitonCoeff_eq_symm (by omega : N - n - m + m ≤ N),
    show N - (N - n - m) - m = n by omega]
  exact giantGravitonCoeffSymm_swap_outer

/-- Exact identity $c_{n, 0} = 1$ for every $0 \le n \le N$ via Vandermonde's identity. -/
theorem giantGravitonCoeff_n_zero {N n : ℕ} (hn : n ≤ N) : giantGravitonCoeff N n 0 = 1 := by
  rw [giantGravitonCoeff]
  have hsum0 : (∑ p ∈ Finset.Icc 0 0, ∑ q ∈ Finset.Icc (N - (2 * n + p)) (N - n - 0),
      ∑ s ∈ Finset.Icc (p - q) p, ggTerm N n 0 p q s) =
      ∑ q ∈ Finset.Icc (N - 2 * n) (N - n), ggTerm N n 0 0 q 0 := by simp
  rw [hsum0]
  have hterm : ∀ q ∈ Finset.Icc (N - 2 * n) (N - n), ggTerm N n 0 0 q 0 =
      ((n.factorial * (N - n).factorial : ℕ) : ℝ) *
        ((n.choose (N - n - q) * (N - n).choose q : ℕ) : ℝ) := by
    intro q hq; rw [Finset.mem_Icc] at hq
    have hc1 : (n.choose (N - n - q) : ℝ) *
        ((2 * n + q - N).factorial * (N - n - q).factorial : ℝ) = (n.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : N - n - q ≤ n)
      rw [show n - (N - n - q) = 2 * n + q - N by omega] at h
      calc (n.choose (N - n - q) : ℝ) *
            ((2 * n + q - N).factorial * (N - n - q).factorial : ℝ)
          = ((n.choose (N - n - q) * (N - n - q).factorial *
              (2 * n + q - N).factorial : ℕ) : ℝ) := by push_cast; ring
        _ = (n.factorial : ℝ) := by exact_mod_cast h
    have hc2 : ((N - n).choose q : ℝ) *
        (q.factorial * (N - n - q).factorial : ℝ) = ((N - n).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hq.2
      calc ((N - n).choose q : ℝ) * (q.factorial * (N - n - q).factorial : ℝ)
          = (((N - n).choose q * q.factorial * ((N - n) - q).factorial : ℕ) : ℝ) := by
            push_cast; ring
        _ = ((N - n).factorial : ℝ) := by exact_mod_cast h
    dsimp only [ggTerm]
    simp only [add_zero, Nat.factorial_zero, tsub_zero, one_mul, mul_one]
    have hfa : (0 : ℝ) < (2 * n + q - N).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfq : (0 : ℝ) < q.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfnq : (0 : ℝ) < (N - n - q).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    push_cast; rw [← hc1, ← hc2]; field_simp [hfa.ne', hfq.ne', hfnq.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hvand : ∑ q ∈ Finset.Icc (N - 2 * n) (N - n),
      n.choose (N - n - q) * (N - n).choose q = N.choose (N - n) := by
    have hadd := Nat.add_choose_eq (N - n) n (N - n)
    rw [show N - n + n = N by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hadd
    rw [hadd]
    have hcomm : ∑ q ∈ Finset.range (N - n + 1), (N - n).choose q * n.choose (N - n - q) =
        ∑ q ∈ Finset.range (N - n + 1), n.choose (N - n - q) * (N - n).choose q :=
      Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    rw [hcomm]
    refine Finset.sum_subset (fun q hq ↦ by
      rw [Finset.mem_Icc] at hq; exact Finset.mem_range.mpr (by omega)) ?_
    intro q hq1 hq2
    simp only [Finset.mem_range, Finset.mem_Icc] at hq1 hq2
    rw [Nat.choose_eq_zero_of_lt (by omega : n < N - n - q), zero_mul]
  rw [show (∑ q ∈ Finset.Icc (N - 2 * n) (N - n),
      ((n.choose (N - n - q) * (N - n).choose q : ℕ) : ℝ)) = (N.choose (N - n) : ℝ) by
      exact_mod_cast hvand]
  have hcn : (N.choose (N - n) : ℝ) * ((N - n).factorial * n.factorial : ℝ) =
      (N.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le N n)
    rw [show N - (N - n) = n by omega] at h
    calc (N.choose (N - n) : ℝ) * ((N - n).factorial * n.factorial : ℝ)
        = ((N.choose (N - n) * (N - n).factorial * n.factorial : ℕ) : ℝ) := by push_cast; ring
      _ = (N.factorial : ℝ) := by exact_mod_cast h
  have hfN : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc_pos : (0 : ℝ) < N.choose (N - n) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le N n))
  rw [← hcn]; field_simp [hfN.ne', hc_pos.ne']; push_cast; ring

/-- Tree-level four-point correlator $\mathrm{GG}^{(0)}(\mathfrak{u}, \mathfrak{v})$ of
maximal giant gravitons at rank $N$. -/
noncomputable def giantGravitonTree (N : ℕ) (u v : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N - n + 1),
    giantGravitonCoeff N n m * u ^ (N - n) * v ^ ((n + m : ℤ) - N)

theorem giantGravitonTree_def (N : ℕ) (u v : ℝ) :
    giantGravitonTree N u v =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N - n + 1),
        giantGravitonCoeff N n m * u ^ (N - n) * v ^ ((n + m : ℤ) - N) := by rfl

/-- Exact $s$-$t$ crossing symmetry
$\mathrm{GG}^{(0)}(\mathfrak{u}, \mathfrak{v}) = (\mathfrak{u} / \mathfrak{v})^N
\mathrm{GG}^{(0)}(\mathfrak{v}, \mathfrak{u})$ of the finite-$N$ tree-level giant graviton
correlator. -/
theorem giantGravitonTree_crossing {N : ℕ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    giantGravitonTree N u v = (u / v) ^ N * giantGravitonTree N v u := by
  rw [giantGravitonTree, giantGravitonTree, Finset.mul_sum]
  let S := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N)
  have hfold (f : ℕ → ℕ → ℝ) :
      (∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N - n + 1), f n m) =
        ∑ p ∈ S, f p.1 p.2 := by
    have h1 : (∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N - n + 1), f n m) =
        ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
          if n + m ≤ N then f n m else 0 :=
      Finset.sum_congr rfl fun n hn ↦ by
        have : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [← Finset.sum_filter]
        congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [h1, ← Finset.sum_product', ← Finset.sum_filter]
  rw [hfold (fun n m ↦ giantGravitonCoeff N n m * u ^ (N - n) * v ^ ((n + m : ℤ) - N)),
    show (∑ n ∈ Finset.range (N + 1), (u / v) ^ N * ∑ m ∈ Finset.range (N - n + 1),
        giantGravitonCoeff N n m * v ^ (N - n) * u ^ ((n + m : ℤ) - N)) =
      ∑ p ∈ S, (u / v) ^ N *
        (giantGravitonCoeff N p.1 p.2 * v ^ (N - p.1) * u ^ ((p.1 + p.2 : ℤ) - N)) by
      simp_rw [Finset.mul_sum]; exact hfold _]
  refine Finset.sum_bij' (fun p _ ↦ (N - p.1 - p.2, p.2)) (fun q _ ↦ (N - q.1 - q.2, q.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, m⟩ hp; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      at hp ⊢; omega
  · rintro ⟨n, m⟩ hq; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      at hq ⊢; omega
  · rintro ⟨n, m⟩ hp; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      at hp; exact Prod.ext (by dsimp; omega) rfl
  · rintro ⟨n, m⟩ hq; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      at hq; exact Prod.ext (by dsimp; omega) rfl
  · rintro ⟨n, m⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    dsimp only
    rw [giantGravitonCoeff_crossing_symm hp.2, div_pow, ← zpow_natCast u N,
      ← zpow_natCast v N, ← zpow_natCast u (N - n), ← zpow_natCast v (N - (N - n - m)),
      show (u ^ (N : ℤ) / v ^ (N : ℤ)) *
        (giantGravitonCoeff N (N - n - m) m * v ^ ((N - (N - n - m) : ℕ) : ℤ) *
          u ^ (((N - n - m : ℕ) : ℤ) + (m : ℤ) - (N : ℤ))) =
        giantGravitonCoeff N (N - n - m) m *
          (u ^ (N : ℤ) * u ^ (((N - n - m : ℕ) : ℤ) + (m : ℤ) - (N : ℤ))) *
          (v ^ ((N - (N - n - m) : ℕ) : ℤ) / v ^ (N : ℤ)) by ring,
      ← zpow_add₀ hu.ne', ← zpow_sub₀ hv.ne']
    congr 2 <;> [congr 1; congr 1] <;> omega

/-! ### 2. Euclidean R-symmetry self-dual line and giant graviton classical measure -/

/-- Euclidean R-symmetry self-dual line $r(y) = 1/2 + i y$. -/
noncomputable def rSymSelfDual (y : ℝ) : ℂ := (1 / 2 : ℂ) + Complex.I * (y : ℂ)

theorem rSymSelfDual_def (y : ℝ) :
    rSymSelfDual y = (1 / 2 : ℂ) + Complex.I * (y : ℂ) := by rfl

/-- R-symmetry scaling factor $\sigma(y) = (1/4 + y^2)^{-1}$. -/
noncomputable def sigmaOfY (y : ℝ) : ℝ := (1 / 4 + y ^ 2)⁻¹

theorem sigmaOfY_def (y : ℝ) : sigmaOfY y = (1 / 4 + y ^ 2)⁻¹ := by rfl

theorem normSq_rSymSelfDual (y : ℝ) : Complex.normSq (rSymSelfDual y) = 1 / 4 + y ^ 2 := by
  rw [rSymSelfDual, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, one_div]
  norm_num; ring

theorem normSq_one_sub_rSymSelfDual (y : ℝ) :
    Complex.normSq (1 - rSymSelfDual y) = 1 / 4 + y ^ 2 := by
  rw [rSymSelfDual, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
    Complex.add_im, Complex.mul_im, one_div]
  norm_num; ring

theorem sigmaOfY_pos (y : ℝ) : 0 < sigmaOfY y := by rw [sigmaOfY]; positivity

theorem sigmaOfY_lt_four {y : ℝ} (hy : y ≠ 0) : sigmaOfY y < 4 := by
  rw [sigmaOfY, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith [sq_pos_of_pos (abs_pos.mpr hy), sq_abs y]

theorem sigmaOfY_sqrt_three_div_two : sigmaOfY (Real.sqrt 3 / 2) = 1 := by
  rw [sigmaOfY, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Leading planar EFT saddle prefactor $f(a, b) = b / ((1 - a)(b - a))$ on $\mathbb{R}$. -/
noncomputable def planarSaddleF (a b : ℝ) : ℝ := b / ((1 - a) * (b - a))

theorem planarSaddleF_def (a b : ℝ) :
    planarSaddleF a b = b / ((1 - a) * (b - a)) := by rfl

/-- Complexified planar EFT saddle prefactor $f(a, b) = b / ((1 - a)(b - a))$ on $\mathbb{C}$. -/
noncomputable def planarSaddleFC (a b : ℂ) : ℂ := b / ((1 - a) * (b - a))

theorem planarSaddleFC_def (a b : ℂ) :
    planarSaddleFC a b = b / ((1 - a) * (b - a)) := by rfl

/-- Exact combination of the two leading planar EFT saddles on the R-symmetry self-dual line. -/
theorem planarSaddleF_sum_eq {σ u v : ℝ} (N : ℕ) (huv : u ≠ v) (hσu : σ * u ≠ 1)
    (hσv : σ * v ≠ 1) (hσ0 : σ ≠ 0) :
    planarSaddleF (σ * u) (σ * v) + planarSaddleF (σ * v) (σ * u) * (u / v) ^ N =
      (u / (1 - σ * v) * (u / v) ^ N - v / (1 - σ * u)) / (u - v) := by
  rw [planarSaddleF, planarSaddleF]
  have h1 : 1 - σ * u ≠ 0 := sub_ne_zero.mpr hσu.symm
  have h2 : 1 - σ * v ≠ 0 := sub_ne_zero.mpr hσv.symm
  have h3 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h4 : σ * v - σ * u ≠ 0 := by rw [← mul_sub]; exact mul_ne_zero hσ0 (sub_ne_zero.mpr huv.symm)
  have h5 : σ * u - σ * v ≠ 0 := by rw [← mul_sub]; exact mul_ne_zero hσ0 h3
  field_simp [h1, h2, h3, h4, h5]; ring

/-- Complexified exact combination of the two leading planar EFT saddles on the R-symmetry
self-dual line. -/
theorem planarSaddleFC_sum_eq {σ u v : ℂ} (N : ℕ) (huv : u ≠ v) (hσu : σ * u ≠ 1)
    (hσv : σ * v ≠ 1) (hσ0 : σ ≠ 0) :
    planarSaddleFC (σ * u) (σ * v) + planarSaddleFC (σ * v) (σ * u) * (u / v) ^ N =
      (u / (1 - σ * v) * (u / v) ^ N - v / (1 - σ * u)) / (u - v) := by
  rw [planarSaddleFC, planarSaddleFC]
  have h1 : 1 - σ * u ≠ 0 := sub_ne_zero.mpr hσu.symm
  have h2 : 1 - σ * v ≠ 0 := sub_ne_zero.mpr hσv.symm
  have h3 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h4 : σ * v - σ * u ≠ 0 := by rw [← mul_sub]; exact mul_ne_zero hσ0 (sub_ne_zero.mpr huv.symm)
  have h5 : σ * u - σ * v ≠ 0 := by rw [← mul_sub]; exact mul_ne_zero hσ0 h3
  field_simp [h1, h2, h3, h4, h5]; ring

/-- Limiting giant graviton characteristic function
$\phi^{(\mathrm{GG})}(\boldsymbol{t}) = (e^{i 2\sqrt{2}\pi(t_0 + t_1)} - 1) /
(i\, 2\sqrt{2}\pi(t_0 + t_1))$, extended by $1$ on the anti-diagonal $t_0 + t_1 = 0$. -/
noncomputable def phiGG (t : R2) : ℂ :=
  if t 0 + t 1 = 0 then 1
  else (Complex.exp (Complex.I * ((2 * Real.sqrt 2 * Real.pi * (t 0 + t 1) : ℝ) : ℂ)) - 1) /
    (Complex.I * ((2 * Real.sqrt 2 * Real.pi * (t 0 + t 1) : ℝ) : ℂ))

theorem phiGG_def (t : R2) :
    phiGG t =
      if t 0 + t 1 = 0 then 1
      else (Complex.exp (Complex.I * ((2 * Real.sqrt 2 * Real.pi * (t 0 + t 1) : ℝ) : ℂ)) - 1) /
        (Complex.I * ((2 * Real.sqrt 2 * Real.pi * (t 0 + t 1) : ℝ) : ℂ)) := by rfl

@[simp] theorem phiGG_zero : phiGG 0 = 1 := by simp [phiGG]

private noncomputable def nuGGRaw : Measure R2 :=
  (ENNReal.ofReal (Real.sqrt 2)⁻¹ •
    (volume.restrict (Set.Icc (0 : ℝ) (Real.sqrt 2)))).map (fun η : ℝ ↦ vec2 η η)

private lemma isProbabilityMeasure_nuGGRaw : IsProbabilityMeasure nuGGRaw := by
  constructor
  have hmeas : Measurable (fun η : ℝ ↦ vec2 η η) :=
    (Continuous.vec2_mk continuous_id continuous_id).measurable
  rw [nuGGRaw, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
    smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', ENNReal.ofReal_one]

/-- Limiting classical measure
$d\nu^{(\mathrm{GG})}(\boldsymbol{\eta}) = \frac{1}{\sqrt{2}} \delta(\bar{\eta} - \eta)
\mathbf{1}_{\eta \in [0, \sqrt{2}]} d\boldsymbol{\eta}$ supported uniformly on the diagonal
$\mathcal{D}^{\langle \mathcal{C} \rangle}$. -/
noncomputable def nuGG : ProbabilityMeasure R2 := ⟨nuGGRaw, isProbabilityMeasure_nuGGRaw⟩

theorem isClassicalMeasure_nuGG : IsClassicalMeasure nuGG := by
  rw [isClassicalMeasure_iff]
  have hvec : Measurable (fun η : ℝ ↦ vec2 η η) :=
    (Continuous.vec2_mk continuous_id continuous_id).measurable
  refine ⟨?_, ?_, ?_⟩
  · change nuGGRaw ClassicalSquareᶜ = 0
    rw [nuGGRaw, Measure.map_apply hvec measurableSet_classicalSquare.compl, smul_apply,
      smul_eq_mul, Measure.restrict_apply (measurableSet_classicalSquare.compl.preimage hvec)]
    have hdisj : (fun η : ℝ ↦ vec2 η η) ⁻¹' ClassicalSquareᶜ ∩
        Set.Icc (0 : ℝ) (Real.sqrt 2) = ∅ := by
      ext η
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, mem_classicalSquare_iff,
        vec2_zero, vec2_one, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, η_mem⟩; exact h ⟨η_mem, η_mem⟩
    rw [hdisj, measure_empty, mul_zero]
  · change nuGGRaw.map reflR = nuGGRaw
    ext s hs
    have hsubm : Measurable (fun η : ℝ ↦ Real.sqrt 2 - η) :=
      (continuous_sub_left (Real.sqrt 2)).measurable
    rw [Measure.map_apply measurable_reflR hs, nuGGRaw,
      Measure.map_apply hvec (hs.preimage measurable_reflR), smul_apply, smul_eq_mul,
      Measure.map_apply hvec hs, smul_apply, smul_eq_mul]
    congr 1
    rw [Measure.restrict_apply ((hs.preimage measurable_reflR).preimage hvec),
      Measure.restrict_apply (hs.preimage hvec)]
    have hpre : (fun η : ℝ ↦ vec2 η η) ⁻¹' (reflR ⁻¹' s) ∩ Set.Icc 0 (Real.sqrt 2) =
        (fun η : ℝ ↦ Real.sqrt 2 - η) ⁻¹'
          ((fun η : ℝ ↦ vec2 η η) ⁻¹' s ∩ Set.Icc 0 (Real.sqrt 2)) := by
      ext η; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      have hrv : reflR (vec2 η η) = vec2 (Real.sqrt 2 - η) (Real.sqrt 2 - η) := by
        ext i; fin_cases i <;> simp
      rw [hrv]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [hpre, ← Measure.map_apply hsubm ((hs.preimage hvec).inter measurableSet_Icc),
      ((volume : Measure ℝ).measurePreserving_sub_left (Real.sqrt 2)).map_eq]
  · change nuGGRaw.map chiralSwap = nuGGRaw
    rw [nuGGRaw, Measure.map_map measurable_chiralSwap hvec]; congr 1 with η; simp

/-- Exact support $\mathrm{supp}(\nu^{(\mathrm{GG})}) =
\{(\eta, \eta) \mid \eta \in [0, \sqrt{2}]\}$ of the giant graviton classical measure. -/
theorem support_nuGG :
    (nuGG : Measure R2).support = {p : R2 | ∃ η ∈ Set.Icc 0 (Real.sqrt 2), p = vec2 η η} := by
  let D : Set R2 := {p : R2 | ∃ η ∈ Set.Icc 0 (Real.sqrt 2), p = vec2 η η}
  have hD_eq : D = {p : R2 | p 0 = p 1 ∧ p 0 ∈ Set.Icc 0 (Real.sqrt 2)} := by
    ext p; constructor
    · rintro ⟨η, hη, rfl⟩; rw [Set.mem_ofPred_eq, vec2_zero, vec2_one]; exact ⟨rfl, hη⟩
    · rintro ⟨heq, hmem⟩; refine ⟨p 0, hmem, ?_⟩; rw [r2_ext_iff]; simp [heq]
  have hD_closed : IsClosed D := by
    rw [hD_eq]
    exact (isClosed_eq (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0))
  have hvec : Measurable (fun η : ℝ ↦ vec2 η η) :=
    (Continuous.vec2_mk continuous_id continuous_id).measurable
  refine Set.Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed hD_closed ?_
    change nuGGRaw Dᶜ = 0
    rw [nuGGRaw, Measure.map_apply hvec hD_closed.measurableSet.compl, smul_apply,
      smul_eq_mul, Measure.restrict_apply (hD_closed.measurableSet.compl.preimage hvec)]
    have hdisj : (fun η : ℝ ↦ vec2 η η) ⁻¹' Dᶜ ∩ Set.Icc (0 : ℝ) (Real.sqrt 2) = ∅ := by
      ext η
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2⟩; exact h1 ⟨η, h2, rfl⟩
    rw [hdisj, measure_empty, mul_zero]
  · rintro _ ⟨η, hη, rfl⟩
    rw [Measure.mem_support_iff_forall]; intro U hU; change 0 < nuGGRaw U
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    let δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    have hsub_ball : (fun t : ℝ ↦ vec2 t t) ⁻¹' Metric.ball (vec2 η η) r ∩
          Set.Icc 0 (Real.sqrt 2) ⊇
        Set.Ioo (max 0 (η - δ)) (min (Real.sqrt 2) (η + δ)) := by
      intro t ht; rw [Set.mem_Ioo] at ht
      refine ⟨?_, ⟨le_of_lt ((le_max_left _ _).trans_lt ht.1),
        le_of_lt (ht.2.trans_le (min_le_left _ _))⟩⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, vec2_sub, norm_vec2]
      have hdt : |t - η| < δ := abs_lt.mpr
        ⟨by linarith [(le_max_right 0 (η - δ)).trans_lt ht.1],
         by linarith [ht.2.trans_le (min_le_right (Real.sqrt 2) (η + δ))]⟩
      have h1 : (t - η) ^ 2 < δ ^ 2 := by
        rw [← sq_abs (t - η)]; exact pow_lt_pow_left₀ hdt (abs_nonneg _) two_ne_zero
      exact (Real.sqrt_lt' hr).mpr (by dsimp [δ] at h1; nlinarith)
    have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioo (max 0 (η - δ)) (min (Real.sqrt 2) (η + δ))) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
      exact max_lt (lt_min (Real.sqrt_pos.mpr two_pos) (by linarith [hη.1, hδ]))
        (lt_min (by linarith [hη.2, hδ]) (by linarith [hδ]))
    have hpos_ball : 0 < nuGGRaw (Metric.ball (vec2 η η) r) := by
      rw [nuGGRaw, Measure.map_apply hvec Metric.isOpen_ball.measurableSet, smul_apply, smul_eq_mul,
        Measure.restrict_apply (Metric.isOpen_ball.measurableSet.preimage hvec)]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr two_pos))).ne'
        (lt_of_lt_of_le hvol_pos (measure_mono hsub_ball)).ne'
    exact lt_of_lt_of_le hpos_ball (measure_mono hr_sub)

/-- Exact Fourier transform $\phi_{\nu^{(\mathrm{GG})}}(\boldsymbol{t}) =
\phi^{(\mathrm{GG})}(\boldsymbol{t})$ of the uniform diagonal measure. -/
theorem charFunClassical_nuGG (t : R2) : charFunClassical nuGG t = phiGG t := by
  rw [charFunClassical_def]
  change (∫ p : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪t, p⟫_ℝ)) ∂nuGGRaw) = phiGG t
  have hvec : Continuous (fun η : ℝ ↦ vec2 η η) :=
    Continuous.vec2_mk continuous_id continuous_id
  have hcont : Continuous (fun p : R2 ↦ Complex.exp (Complex.I * (2 * Real.pi * ⟪t, p⟫_ℝ))) := by
    fun_prop
  have hmeas_Icc : volume.restrict (Set.Icc (0 : ℝ) (Real.sqrt 2)) =
      volume.restrict (Set.Ioc (0 : ℝ) (Real.sqrt 2)) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [nuGGRaw, integral_map hvec.measurable.aemeasurable hcont.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    Complex.real_smul, Complex.ofReal_inv, hmeas_Icc]
  change ((Real.sqrt 2)⁻¹ : ℂ) * ∫ η : ℝ in Set.Ioc 0 (Real.sqrt 2),
      Complex.exp (Complex.I * (2 * Real.pi * ⟪t, vec2 η η⟫_ℝ)) ∂volume = phiGG t
  rw [← intervalIntegral.integral_of_le (Real.sqrt_nonneg 2) (μ := volume)]
  have hcongr : (fun η : ℝ ↦ Complex.exp (Complex.I * (2 * Real.pi * ⟪t, vec2 η η⟫_ℝ))) =
      fun η : ℝ ↦ Complex.exp (Complex.I * ((2 * Real.pi * (t 0 + t 1) : ℝ) : ℂ) * (η : ℂ)) := by
    ext η; congr 1; rw [r2_inner_eq, vec2_zero, vec2_one]; push_cast; ring
  rw [hcongr]
  by_cases ht : t 0 + t 1 = 0
  · simp [phiGG, ht, (Real.sqrt_pos.mpr two_pos).ne']
  · set c : ℂ := Complex.I * ((2 * Real.pi * (t 0 + t 1) : ℝ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) ht))
    have hd : ∀ η ∈ Set.uIcc 0 (Real.sqrt 2),
        HasDerivAt (fun x : ℝ ↦ c⁻¹ * Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (η : ℂ))) η := fun η _ ↦ by
      have hc' := ((Complex.hasDerivAt_exp (c * (η : ℂ))).comp η
        ((hasDerivAt_id' η).ofReal_comp.const_mul c)).const_mul c⁻¹
      refine hc'.congr_deriv ?_; dsimp
      rw [mul_one, mul_left_comm, inv_mul_cancel₀ hc, mul_one]
    have hint : IntervalIntegrable (fun η : ℝ ↦ Complex.exp (c * (η : ℂ))) volume 0
        (Real.sqrt 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    simp only [phiGG, ht, ↓reduceIte]
    have hmul_eq : c * ((Real.sqrt 2 : ℝ) : ℂ) =
        Complex.I * ((2 * Real.sqrt 2 * Real.pi * (t 0 + t 1) : ℝ) : ℂ) := by
      dsimp [c]; push_cast; ring
    have hpre_eq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * c⁻¹ =
        (Complex.I * ((2 * Real.sqrt 2 * Real.pi * (t 0 + t 1) : ℝ) : ℂ))⁻¹ := by
      rw [← hmul_eq]
      field_simp [hc, Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne']
    rw [mul_sub, mul_one, ← mul_assoc, hpre_eq, hmul_eq, div_eq_mul_inv]; ring

end Papers.arxiv_2603_28853
