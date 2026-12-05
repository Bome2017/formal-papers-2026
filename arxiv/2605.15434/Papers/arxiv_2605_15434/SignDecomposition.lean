module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.Preliminaries

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Combinatorial Sign Decomposition and Near-Square Difference Bounds

This module formalizes the combinatorial sign-choice reduction of $T(h, N)$ to positive additive
and difference solution counts $T_+(h, N)$ and $T_-(h, N)$, together with the near-square upper
bounds on $T_-(h, N)$ when $h = N^2 + \Delta$, for Chapman and Mudgal's paper *Counting solutions
to the quadratic determinant equation* (`arXiv:2605.15434v1`), under standard Lean axioms.

## Main declarations

- `solCount_eq_zero_of_two_mul_sq_lt`: $T(h, N) = 0$ whenever $h > 2 N^2$.
- `quadDet_zero_coord_card_le`: divisor-bound estimate $O_\varepsilon(N^{1 + \varepsilon})$ on the
  number of solutions $\mathbf{x} \in [-N, N]^4$ to $x_1 x_4 - x_2 x_3 = h$ having at least one
  zero coordinate.
- `solCount_nonzero_eq_four_add_eight_diff`: exact 16-orthant identity equating the count of
  nowhere-zero solutions in $[-N, N]^4$ for $h \ge 1$ to $4 T_+(h, N) + 8 T_-(h, N)$.
- `abs_solCount_sub_four_add_eight_diff_le`: asymptotic sign-reduction estimate
  $|T(h, N) - (4 T_+(h, N) + 8 T_-(h, N))| \ll_\varepsilon N^{1 + \varepsilon}$ for $h, N \ge 1$.
- `diffSolCount_eq_zero_of_sq_le`, `diffSolCount_near_sq_div_le`, `diffSolCount_near_sq_le`:
  vanishing of $T_-(h, N)$ for $h \ge N^2$, and near-square bounds
  $T_-(h, N) \ll_\varepsilon N^\varepsilon (1 + |h - N^2| / N)^2$ and
  $T_-(h, N) \ll_\varepsilon N^\varepsilon (1 + |h - N^2|)$ for $1 \le h \le 2 N^2$.

## Source correspondence

Corresponds to `QuadraticDeterminantPaper_arXiv.tex`
(`arXiv:2605.15434v1`):

- Section 7 (`\ref{sec7}`, `\eqref{eqn7.1}`, proof of `\ref{thm1.1}`):
  `solCount_eq_zero_of_two_mul_sq_lt`, `quadDet_zero_coord_card_le`,
  `solCount_nonzero_eq_four_add_eight_diff`, `abs_solCount_sub_four_add_eight_diff_le`.
- Section 8 (`\ref{sec8}`, proof of `\ref{thm1.3}`): `diffSolCount_eq_zero_of_sq_le`,
  `diffSolCount_near_sq_div_le`, `diffSolCount_near_sq_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_15434

/-! ### Vanishing Above $2 N^2$ and Zero-Coordinate Divisor Bound -/

section ZeroCoordinateBounds

private lemma abs_mul_le_sq_of_mem_Icc {N : ℕ} {a b : ℤ}
    (ha : a ∈ Finset.Icc (-(N : ℤ)) N) (hb : b ∈ Finset.Icc (-(N : ℤ)) N) :
    |a * b| ≤ (N : ℤ) ^ 2 := by
  rw [Finset.mem_Icc] at ha hb
  calc |a * b| = |a| * |b| := abs_mul a b
    _ ≤ (N : ℤ) * (N : ℤ) :=
      mul_le_mul (abs_le.mpr ha) (abs_le.mpr hb) (abs_nonneg b) (Int.natCast_nonneg N)
    _ = (N : ℤ) ^ 2 := (sq (N : ℤ)).symm

/-- When $h > 2 N^2$, there are no integer solutions $\mathbf{x} \in [-N, N]^4$ to
$x_1 x_4 - x_2 x_3 = h$. -/
theorem solCount_eq_zero_of_two_mul_sq_lt {h : ℤ} {N : ℕ} (hh : 2 * (N : ℤ) ^ 2 < h) :
    solCount h N = 0 := by
  rw [solCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x₁, x₂, x₃, x₄⟩ hx hdet
  simp only [Finset.mem_product] at hx
  rcases hx with ⟨hx₁, hx₂, hx₃, hx₄⟩
  rw [quadDet_def] at hdet
  have h14 := (abs_le.mp (abs_mul_le_sq_of_mem_Icc hx₁ hx₄)).2
  have h23 := (abs_le.mp (abs_mul_le_sq_of_mem_Icc hx₂ hx₃)).1
  linarith

private lemma card_pair_mul_eq_natCast_le (N : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
      (fun p ↦ p.1 * p.2 = (h : ℤ))).card ≤ 2 * h.divisors.card := by
  have hcard_cod : (h.divisors ×ˢ (Finset.univ : Finset Bool)).card = 2 * h.divisors.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  rw [← hcard_cod]
  refine Finset.card_le_card_of_injOn (fun p ↦ (p.1.natAbs, decide (0 < p.1)))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hp
    rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨Nat.mem_divisors.mpr ⟨⟨p.2.natAbs, ?_⟩, by omega⟩, Finset.mem_univ _⟩
    rw [← Int.natAbs_mul, hp.2, Int.natAbs_natCast]
  · rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    simp only [Prod.mk.injEq, decide_eq_decide] at heq
    rcases heq with ⟨habs, hpos⟩
    have hp₁_ne : p₁.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hp₁
      have h_eq := hp₁.2
      omega
    have hfst : p₁.1 = p₂.1 := by
      rcases Int.natAbs_eq_natAbs_iff.mp habs with h1 | h1
      · exact h1
      · exfalso
        by_cases hlt : 0 < p₁.1
        · have hlt2 : 0 < p₂.1 := hpos.mp hlt
          omega
        · have hlt2 : ¬ 0 < p₂.1 := fun hp2 ↦ hlt (hpos.mpr hp2)
          omega
    have hsnd : p₁.2 = p₂.2 :=
      mul_left_cancel₀ hp₁_ne (hp₁.2.trans (hfst ▸ hp₂.2.symm))
    exact Prod.ext hfst hsnd

private lemma quadDet_zero_coord_card_eq_zero_of_sq_lt {h N : ℕ} (hlt : N ^ 2 < h) :
    ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
        Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
      (fun x ↦ quadDet x = (h : ℤ) ∧
        (x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2.1 = 0 ∨ x.2.2.2 = 0))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x₁, x₂, x₃, x₄⟩ hx ⟨hdet, hzero⟩
  simp only [Finset.mem_product] at hx
  rcases hx with ⟨hx₁, hx₂, hx₃, hx₄⟩
  rw [quadDet_def] at hdet
  have h14 := (abs_le.mp (abs_mul_le_sq_of_mem_Icc hx₁ hx₄)).2
  have h23 := (abs_le.mp (abs_mul_le_sq_of_mem_Icc hx₂ hx₃)).1
  have hN2 : (N : ℤ) ^ 2 < (h : ℤ) := by exact_mod_cast hlt
  rcases hzero with rfl | rfl | rfl | rfl <;> linarith

private lemma card_zero_coord_slice_le {N h : ℕ} (p : ℤ × ℤ × ℤ × ℤ → Prop) [DecidablePred p]
    (f : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (hf : ∀ a b c d : ℤ, a ∈ Finset.Icc (-(N : ℤ)) N → b ∈ Finset.Icc (-(N : ℤ)) N →
      c ∈ Finset.Icc (-(N : ℤ)) N → d ∈ Finset.Icc (-(N : ℤ)) N →
      a * d - b * c = (h : ℤ) → p (a, b, c, d) →
      (f (a, b, c, d)).1 ∈ Finset.Icc (-(N : ℤ)) N ∧
        ((f (a, b, c, d)).2.1 ∈ Finset.Icc (-(N : ℤ)) N ∧
          (f (a, b, c, d)).2.2 ∈ Finset.Icc (-(N : ℤ)) N) ∧
        (f (a, b, c, d)).2.1 * (f (a, b, c, d)).2.2 = (h : ℤ))
    (hinj : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ,
      p (a₁, b₁, c₁, d₁) → p (a₂, b₂, c₂, d₂) →
      f (a₁, b₁, c₁, d₁) = f (a₂, b₂, c₂, d₂) →
      (a₁, b₁, c₁, d₁) = (a₂, b₂, c₂, d₂)) :
    ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
        Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
      (fun x ↦ quadDet x = (h : ℤ) ∧ p x)).card ≤
      (Finset.Icc (-(N : ℤ)) N ×ˢ
        ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
          (fun q ↦ q.1 * q.2 = (h : ℤ)))).card := by
  refine Finset.card_le_card_of_injOn f (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
  · rw [Finset.mem_coe] at hx
    rw [Finset.mem_coe]
    rcases x with ⟨a, b, c, d⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    rw [quadDet_def] at hx
    exact hf a b c d hx.1.1 hx.1.2.1 hx.1.2.2.1 hx.1.2.2.2 hx.2.1 hx.2.2
  · rw [Finset.mem_coe] at hx₁ hx₂
    rcases x₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases x₂ with ⟨a₂, b₂, c₂, d₂⟩
    simp only [Finset.mem_filter] at hx₁ hx₂
    exact hinj a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ hx₁.2.2 hx₂.2.2 heq

private lemma quadDet_zero_coord_card_nat_le {h N : ℕ} (hh : 1 ≤ h) (hN : 1 ≤ N) :
    ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
        Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
      (fun x ↦ quadDet x = (h : ℤ) ∧
        (x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2.1 = 0 ∨ x.2.2.2 = 0))).card ≤
      24 * N * h.divisors.card := by
  set I : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  set B : Finset (ℤ × ℤ × ℤ × ℤ) := I ×ˢ I ×ˢ I ×ˢ I
  set P : Finset (ℤ × ℤ) := (I ×ˢ I).filter (fun p ↦ p.1 * p.2 = (h : ℤ))
  have hI_card : I.card ≤ 3 * N := by
    simp only [I, Int.card_Icc]
    omega
  have hIP_card : (I ×ˢ P).card ≤ 6 * N * h.divisors.card := by
    rw [Finset.card_product]
    calc I.card * P.card ≤ (3 * N) * (2 * h.divisors.card) :=
        Nat.mul_le_mul hI_card (card_pair_mul_eq_natCast_le N hh)
      _ = 6 * N * h.divisors.card := by ring
  set S₁ := B.filter (fun x ↦ quadDet x = (h : ℤ) ∧ x.1 = 0)
  set S₂ := B.filter (fun x ↦ quadDet x = (h : ℤ) ∧ x.2.1 = 0)
  set S₃ := B.filter (fun x ↦ quadDet x = (h : ℤ) ∧ x.2.2.1 = 0)
  set S₄ := B.filter (fun x ↦ quadDet x = (h : ℤ) ∧ x.2.2.2 = 0)
  have hsub : B.filter (fun x ↦ quadDet x = (h : ℤ) ∧
        (x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2.1 = 0 ∨ x.2.2.2 = 0)) ⊆
      (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
    intro x hx
    simp only [S₁, S₂, S₃, S₄, Finset.mem_union, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxB, hdet, h0 | h0 | h0 | h0⟩
    · exact Or.inl (Or.inl ⟨hxB, hdet, h0⟩)
    · exact Or.inl (Or.inr ⟨hxB, hdet, h0⟩)
    · exact Or.inr (Or.inl ⟨hxB, hdet, h0⟩)
    · exact Or.inr (Or.inr ⟨hxB, hdet, h0⟩)
  have hneg_mem : ∀ {z : ℤ}, z ∈ I → -z ∈ I := fun hz ↦ by
    simp only [I, Finset.mem_Icc] at hz ⊢
    omega
  have hS₁ : S₁.card ≤ (I ×ˢ P).card :=
    card_zero_coord_slice_le (fun x ↦ x.1 = 0) (fun x ↦ (x.2.2.2, (-x.2.1, x.2.2.1)))
      (fun _a _b _c _d _ha hb hc hd hdet h0 ↦ ⟨hd, ⟨hneg_mem hb, hc⟩, by
        dsimp only at h0 ⊢; rw [← hdet, h0]; ring⟩)
      (fun a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h1 h2 heq ↦ by simp_all)
  have hS₂ : S₂.card ≤ (I ×ˢ P).card :=
    card_zero_coord_slice_le (fun x ↦ x.2.1 = 0) (fun x ↦ (x.2.2.1, (x.1, x.2.2.2)))
      (fun _a _b _c _d ha _hb hc hd hdet h0 ↦ ⟨hc, ⟨ha, hd⟩, by
        dsimp only at h0 ⊢; rw [← hdet, h0]; ring⟩)
      (fun a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h1 h2 heq ↦ by simp_all)
  have hS₃ : S₃.card ≤ (I ×ˢ P).card :=
    card_zero_coord_slice_le (fun x ↦ x.2.2.1 = 0) (fun x ↦ (x.2.1, (x.1, x.2.2.2)))
      (fun _a _b _c _d ha hb _hc hd hdet h0 ↦ ⟨hb, ⟨ha, hd⟩, by
        dsimp only at h0 ⊢; rw [← hdet, h0]; ring⟩)
      (fun a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h1 h2 heq ↦ by simp_all)
  have hS₄ : S₄.card ≤ (I ×ˢ P).card :=
    card_zero_coord_slice_le (fun x ↦ x.2.2.2 = 0) (fun x ↦ (x.1, (-x.2.1, x.2.2.1)))
      (fun _a _b _c _d ha hb hc _hd hdet h0 ↦ ⟨ha, ⟨hneg_mem hb, hc⟩, by
        dsimp only at h0 ⊢; rw [← hdet, h0]; ring⟩)
      (fun a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h1 h2 heq ↦ by simp_all)
  have hunion : ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄)).card ≤ S₁.card + S₂.card + S₃.card + S₄.card := by
    have u1 := Finset.card_union_le (S₁ ∪ S₂) (S₃ ∪ S₄)
    have u2 := Finset.card_union_le S₁ S₂
    have u3 := Finset.card_union_le S₃ S₄
    omega
  change (B.filter _).card ≤ _
  calc (B.filter _).card
      ≤ ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄)).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card + S₃.card + S₄.card := hunion
    _ ≤ (I ×ˢ P).card + (I ×ˢ P).card + (I ×ˢ P).card + (I ×ˢ P).card := by gcongr
    _ ≤ 6 * N * h.divisors.card + 6 * N * h.divisors.card +
          6 * N * h.divisors.card + 6 * N * h.divisors.card := by gcongr
    _ = 24 * N * h.divisors.card := by ring

/-- For every $\varepsilon > 0$, there exists $C > 0$ such that for all integers $h \ge 1$ and
$N \ge 1$, the number of solutions $\mathbf{x} \in [-N, N]^4$ to $x_1 x_4 - x_2 x_3 = h$ with at
least one coordinate equal to $0$ is at most $C N^{1 + \varepsilon}$. -/
theorem quadDet_zero_coord_card_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N →
        ((((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
            Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
          (fun x ↦ quadDet x = (h : ℤ) ∧
            (x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2.1 = 0 ∨ x.2.2.2 = 0))).card : ℝ)) ≤
          C * (N : ℝ) ^ (1 + ε) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hC0_pos : 0 < Nat.divisorRpowBoundConst (ε / 2) := Nat.divisorRpowBoundConst_pos hε2
  refine ⟨24 * Nat.divisorRpowBoundConst (ε / 2), by positivity, fun h N hh hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hle : h ≤ N ^ 2
  · have hcast : ((((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
          Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
        (fun x ↦ quadDet x = (h : ℤ) ∧
          (x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2.1 = 0 ∨ x.2.2.2 = 0))).card : ℝ)) ≤
        24 * (N : ℝ) * (h.divisors.card : ℝ) := by
      exact_mod_cast quadDet_zero_coord_card_nat_le hh hN
    have hdiv := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε2 h
    have hh_le : (h : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by exact_mod_cast hle
    have hrpow : (h : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ ε := by
      calc (h : ℝ) ^ (ε / 2) ≤ ((N : ℝ) ^ (2 : ℕ)) ^ (ε / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg h) hh_le hε2.le
        _ = (N : ℝ) ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
          congr 1
          ring
    calc ((((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
            Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
          (fun x ↦ quadDet x = (h : ℤ) ∧
            (x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2.1 = 0 ∨ x.2.2.2 = 0))).card : ℝ))
        ≤ 24 * (N : ℝ) * (h.divisors.card : ℝ) := hcast
      _ ≤ 24 * (N : ℝ) * (Nat.divisorRpowBoundConst (ε / 2) * (h : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ 24 * (N : ℝ) * (Nat.divisorRpowBoundConst (ε / 2) * (N : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow hC0_pos.le) (by positivity)
      _ = 24 * Nat.divisorRpowBoundConst (ε / 2) * ((N : ℝ) * (N : ℝ) ^ ε) := by ring
      _ = 24 * Nat.divisorRpowBoundConst (ε / 2) * (N : ℝ) ^ (1 + ε) := by
          rw [Real.rpow_add hN_pos, Real.rpow_one]
  · rw [quadDet_zero_coord_card_eq_zero_of_sq_lt (not_le.mp hle), Nat.cast_zero]
    positivity

end ZeroCoordinateBounds

/-! ### 16-Orthant Sign Decomposition -/

section OrthantDecomposition

private def signedCoord (b : Bool) (u : ℤ) : ℤ :=
  if b then u else -u

private lemma signedCoord_mul (b₁ b₂ : Bool) (u₁ u₂ : ℤ) :
    signedCoord b₁ u₁ * signedCoord b₂ u₂ =
      if (b₁ == b₂) then u₁ * u₂ else -(u₁ * u₂) := by
  cases b₁ <;> cases b₂ <;> simp [signedCoord]

private lemma signedCoord_mem_Icc {N : ℕ} (b : Bool) {u : ℤ} (hu : u ∈ Finset.Icc 1 (N : ℤ)) :
    signedCoord b u ∈ Finset.Icc (-(N : ℤ)) N := by
  rw [Finset.mem_Icc] at hu ⊢
  cases b <;> simp only [signedCoord, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma signedCoord_ne_zero {N : ℕ} (b : Bool) {u : ℤ} (hu : u ∈ Finset.Icc 1 (N : ℤ)) :
    signedCoord b u ≠ 0 := by
  rw [Finset.mem_Icc] at hu
  cases b <;> simp only [signedCoord, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma decide_pos_signedCoord {N : ℕ} (b : Bool) {u : ℤ} (hu : u ∈ Finset.Icc 1 (N : ℤ)) :
    decide (0 < signedCoord b u) = b := by
  rw [Finset.mem_Icc] at hu
  cases b <;> simp only [signedCoord, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff,
    decide_eq_false_iff_not] <;> omega

private lemma abs_signedCoord {N : ℕ} (b : Bool) {u : ℤ} (hu : u ∈ Finset.Icc 1 (N : ℤ)) :
    |signedCoord b u| = u := by
  rw [Finset.mem_Icc] at hu
  cases b
  · simp only [signedCoord, Bool.false_eq_true, ↓reduceIte, abs_neg]
    exact abs_of_nonneg (by omega)
  · simp only [signedCoord, ↓reduceIte]
    exact abs_of_nonneg (by omega)

private lemma abs_mem_Icc_of_ne_zero {N : ℕ} {x : ℤ}
    (hx : x ∈ Finset.Icc (-(N : ℤ)) N) (hx0 : x ≠ 0) :
    |x| ∈ Finset.Icc 1 (N : ℤ) := by
  rw [Finset.mem_Icc] at hx ⊢
  exact ⟨Int.one_le_abs hx0, abs_le.mpr hx⟩

private lemma signedCoord_decide_abs {x : ℤ} (hx0 : x ≠ 0) :
    signedCoord (decide (0 < x)) |x| = x := by
  by_cases h : 0 < x
  · simp [signedCoord, h, abs_of_pos h]
  · have hneg : x < 0 := by omega
    simp [signedCoord, h, abs_of_neg hneg]

private lemma card_signTuple_fiber (h : ℤ) (N : ℕ) (s : Bool × Bool × Bool × Bool) :
    (((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
        Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
      (fun x ↦ quadDet x = h ∧
        x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2 ≠ 0)).filter
      (fun x ↦ (decide (0 < x.1), decide (0 < x.2.1),
        decide (0 < x.2.2.1), decide (0 < x.2.2.2)) = s)).card =
      ((Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ) ×ˢ
          Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ)).filter
        (fun u ↦ (if (s.1 == s.2.2.2) then u.1 * u.2.2.2 else -(u.1 * u.2.2.2)) -
          (if (s.2.1 == s.2.2.1) then u.2.1 * u.2.2.1 else -(u.2.1 * u.2.2.1)) = h)).card := by
  rcases s with ⟨s₁, s₂, s₃, s₄⟩
  refine Finset.card_bij (fun x _ ↦ (|x.1|, |x.2.1|, |x.2.2.1|, |x.2.2.2|))
    (fun ⟨x₁, x₂, x₃, x₄⟩ hx ↦ ?_)
    (fun ⟨x₁, x₂, x₃, x₄⟩ hx ⟨y₁, y₂, y₃, y₄⟩ hy heq ↦ ?_)
    (fun ⟨u₁, u₂, u₃, u₄⟩ hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at hx ⊢
    rcases hx with ⟨⟨⟨hx₁, hx₂, hx₃, hx₄⟩, hdet, hne₁, hne₂, hne₃, hne₄⟩,
      hs₁, hs₂, hs₃, hs₄⟩
    refine ⟨⟨abs_mem_Icc_of_ne_zero hx₁ hne₁, abs_mem_Icc_of_ne_zero hx₂ hne₂,
      abs_mem_Icc_of_ne_zero hx₃ hne₃, abs_mem_Icc_of_ne_zero hx₄ hne₄⟩, ?_⟩
    rw [← signedCoord_mul, ← signedCoord_mul, ← hs₁, ← hs₂, ← hs₃, ← hs₄,
      signedCoord_decide_abs hne₁, signedCoord_decide_abs hne₂,
      signedCoord_decide_abs hne₃, signedCoord_decide_abs hne₄]
    rwa [quadDet_def] at hdet
  · simp only [Finset.mem_filter, Prod.mk.injEq] at hx hy heq
    rcases hx with ⟨⟨_, _, hnx₁, hnx₂, hnx₃, hnx₄⟩, hx₁, hx₂, hx₃, hx₄⟩
    rcases hy with ⟨⟨_, _, hny₁, hny₂, hny₃, hny₄⟩, hy₁, hy₂, hy₃, hy₄⟩
    rcases heq with ⟨ha₁, ha₂, ha₃, ha₄⟩
    have e₁ : x₁ = y₁ := by
      rw [← signedCoord_decide_abs hnx₁, ← signedCoord_decide_abs hny₁, hx₁, hy₁, ha₁]
    have e₂ : x₂ = y₂ := by
      rw [← signedCoord_decide_abs hnx₂, ← signedCoord_decide_abs hny₂, hx₂, hy₂, ha₂]
    have e₃ : x₃ = y₃ := by
      rw [← signedCoord_decide_abs hnx₃, ← signedCoord_decide_abs hny₃, hx₃, hy₃, ha₃]
    have e₄ : x₄ = y₄ := by
      rw [← signedCoord_decide_abs hnx₄, ← signedCoord_decide_abs hny₄, hx₄, hy₄, ha₄]
    subst e₁ e₂ e₃ e₄
    rfl
  · simp only [Finset.mem_filter, Finset.mem_product] at hu
    rcases hu with ⟨⟨hu₁, hu₂, hu₃, hu₄⟩, heq⟩
    refine ⟨(signedCoord s₁ u₁, signedCoord s₂ u₂, signedCoord s₃ u₃, signedCoord s₄ u₄),
      ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨?_, ?_, signedCoord_ne_zero s₁ hu₁, signedCoord_ne_zero s₂ hu₂,
        signedCoord_ne_zero s₃ hu₃, signedCoord_ne_zero s₄ hu₄⟩, ?_⟩
      · simp only [Finset.mem_product]
        exact ⟨signedCoord_mem_Icc s₁ hu₁, signedCoord_mem_Icc s₂ hu₂,
          signedCoord_mem_Icc s₃ hu₃, signedCoord_mem_Icc s₄ hu₄⟩
      · rw [quadDet_def, signedCoord_mul, signedCoord_mul]
        exact heq
      · simp only [Prod.mk.injEq]
        exact ⟨decide_pos_signedCoord s₁ hu₁, decide_pos_signedCoord s₂ hu₂,
          decide_pos_signedCoord s₃ hu₃, decide_pos_signedCoord s₄ hu₄⟩
    · simp only [Prod.mk.injEq]
      exact ⟨abs_signedCoord s₁ hu₁, abs_signedCoord s₂ hu₂,
        abs_signedCoord s₃ hu₃, abs_signedCoord s₄ hu₄⟩

private lemma card_orthant_quadDet {h : ℤ} (hh : 1 ≤ h) (N : ℕ) (e₁ e₂ : Bool) :
    ((Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ) ×ˢ
        Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ)).filter
      (fun u ↦ (if e₁ then u.1 * u.2.2.2 else -(u.1 * u.2.2.2)) -
        (if e₂ then u.2.1 * u.2.2.1 else -(u.2.1 * u.2.2.1)) = h)).card =
      if e₁ = true then
        if e₂ = true then diffSolCount h N else addSolCount h N
      else
        if e₂ = true then 0 else diffSolCount h N := by
  cases e₁ <;> cases e₂
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
    rw [diffSolCount_def]
    refine Finset.card_bij (fun u _ ↦ (u.2.1, u.1, u.2.2.2, u.2.2.1))
      (fun ⟨a, b, c, d⟩ hu ↦ ?_)
      (fun ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ heq ↦ ?_)
      (fun ⟨a, b, c, d⟩ hu ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product] at hu ⊢
      exact ⟨⟨hu.1.2.1, hu.1.1, hu.1.2.2.2, hu.1.2.2.1⟩, by linarith [hu.2]⟩
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · simp only [Finset.mem_filter, Finset.mem_product] at hu
      refine ⟨(b, a, d, c), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hu.1.2.1, hu.1.1, hu.1.2.2.2, hu.1.2.2.1⟩, by linarith [hu.2]⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b, c, d⟩ hu heq
    simp only [Finset.mem_product, Finset.mem_Icc] at hu
    rcases hu with ⟨⟨ha, _⟩, ⟨hb, _⟩, ⟨hc, _⟩, ⟨hd, _⟩⟩
    dsimp only at heq
    have had : 1 ≤ a * d := by nlinarith
    have hbc : 1 ≤ b * c := by nlinarith
    linarith
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
    rw [addSolCount_def]
  · simp only [↓reduceIte]
    rw [diffSolCount_def]

/-- For every integer $h \ge 1$ and $N \in \mathbb{N}$, partitioning the nowhere-zero solutions
$\mathbf{x} \in ([-N, N] \setminus \{0\})^4$ to $x_1 x_4 - x_2 x_3 = h$ across the $16$ sign
orthants yields exactly $4 T_+(h, N) + 8 T_-(h, N)$. -/
theorem solCount_nonzero_eq_four_add_eight_diff {h : ℤ} (hh : 1 ≤ h) (N : ℕ) :
    ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
        Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
      (fun x ↦ quadDet x = h ∧
        x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2 ≠ 0)).card =
      4 * addSolCount h N + 8 * diffSolCount h N := by
  let S := (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
      Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
    (fun x ↦ quadDet x = h ∧ x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2 ≠ 0)
  let σ : ℤ × ℤ × ℤ × ℤ → Bool × Bool × Bool × Bool :=
    fun x ↦ (decide (0 < x.1), decide (0 < x.2.1), decide (0 < x.2.2.1), decide (0 < x.2.2.2))
  have hmaps : ∀ x ∈ S, σ x ∈ (Finset.univ : Finset (Bool × Bool × Bool × Bool)) :=
    fun _ _ ↦ Finset.mem_univ _
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ s : Bool × Bool × Bool × Bool,
      (S.filter (fun x ↦ σ x = s)).card =
        if (s.1 == s.2.2.2) = true then
          if (s.2.1 == s.2.2.1) = true then diffSolCount h N else addSolCount h N
        else
          if (s.2.1 == s.2.2.1) = true then 0 else diffSolCount h N := fun s ↦
    (card_signTuple_fiber h N s).trans
      (card_orthant_quadDet hh N (s.1 == s.2.2.2) (s.2.1 == s.2.2.1))
  simp_rw [hterm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, beq_iff_eq, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  ring

/-- For every $\varepsilon > 0$, there exists $C > 0$ such that for all integers $h \ge 1$ and
$N \ge 1$, $|T(h, N) - (4 T_+(h, N) + 8 T_-(h, N))| \le C N^{1 + \varepsilon}$. -/
theorem abs_solCount_sub_four_add_eight_diff_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N →
        |(solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ))| ≤
          C * (N : ℝ) ^ (1 + ε) := by
  intro ε hε
  obtain ⟨C, hC_pos, hC⟩ := quadDet_zero_coord_card_le ε hε
  refine ⟨C, hC_pos, fun h N hh hN ↦ ?_⟩
  let B := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
      Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  let S := B.filter (fun x ↦ quadDet x = (h : ℤ))
  let Z := fun x : ℤ × ℤ × ℤ × ℤ ↦ x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2.1 = 0 ∨ x.2.2.2 = 0
  have hpart := S.card_filter_add_card_filter_not Z
  have hZ_eq : S.filter Z = B.filter (fun x ↦ quadDet x = (h : ℤ) ∧ Z x) := by
    dsimp only [S]
    rw [Finset.filter_filter]
  have hNZ_eq : S.filter (fun x ↦ ¬ Z x) =
      B.filter (fun x ↦ quadDet x = (h : ℤ) ∧
        x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2 ≠ 0) := by
    ext x
    dsimp only [S, Z]
    simp only [Finset.mem_filter]
    tauto
  have hh_int : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
  rw [hZ_eq, hNZ_eq, solCount_nonzero_eq_four_add_eight_diff hh_int N, ← solCount_def] at hpart
  have hdiff_eq : (solCount h N : ℝ) - (4 * (addSolCount h N : ℝ) + 8 * (diffSolCount h N : ℝ)) =
      ((B.filter (fun x ↦ quadDet x = (h : ℤ) ∧ Z x)).card : ℝ) := by
    have hcast : (((B.filter (fun x ↦ quadDet x = (h : ℤ) ∧ Z x)).card +
        (4 * addSolCount (h : ℤ) N + 8 * diffSolCount (h : ℤ) N) : ℕ) : ℝ) =
        (solCount (h : ℤ) N : ℝ) := by exact_mod_cast hpart
    push_cast at hcast
    linarith
  rw [hdiff_eq, abs_of_nonneg (Nat.cast_nonneg _)]
  exact hC h N hh hN

end OrthantDecomposition

/-! ### Section 8: Near-Square Difference Solution Bounds -/

section NearSquareDifferenceBounds

/-- When $h \ge N^2$, there are no positive difference-type solutions
$(a, b, x, y) \in \{1, \dots, N\}^4$ to $a y - b x = h$. -/
theorem diffSolCount_eq_zero_of_sq_le {h N : ℕ} (hh : N ^ 2 ≤ h) :
    diffSolCount (h : ℤ) N = 0 := by
  rw [diffSolCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b, c, d⟩ hx heq
  simp only [Finset.mem_product, Finset.mem_Icc] at hx
  rcases hx with ⟨⟨ha1, haN⟩, ⟨hb1, _⟩, ⟨hc1, _⟩, ⟨hd1, hdN⟩⟩
  have had : a * d ≤ (N : ℤ) ^ 2 := by nlinarith
  have hbc : 1 ≤ b * c := by nlinarith
  have hh_int : (N : ℤ) ^ 2 ≤ (h : ℤ) := by exact_mod_cast hh
  linarith

/-- For every $\varepsilon > 0$, there exists $C > 0$ such that for all integers $h \ge 1$ and
$N \ge 1$, $T_-(h, N) \le C N^\varepsilon (1 + |h - N^2| / N)^2$. -/
theorem diffSolCount_near_sq_div_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N →
        (diffSolCount (h : ℤ) N : ℝ) ≤
          C * (N : ℝ) ^ ε * (1 + |(h : ℝ) - (N : ℝ) ^ 2| / (N : ℝ)) ^ 2 := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  set C := Nat.divisorRpowBoundConst (ε / 2)
  have hC_pos : 0 < C := Nat.divisorRpowBoundConst_pos hε2
  refine ⟨C, hC_pos, fun h N hh hN ↦ ?_⟩
  by_cases hsq : N ^ 2 ≤ h
  · rw [diffSolCount_eq_zero_of_sq_le hsq, Nat.cast_zero]
    positivity
  push Not at hsq
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set k : ℕ := N ^ 2 - h
  set q : ℕ := k / N
  have hk_add : h + k = N ^ 2 := Nat.add_sub_of_le hsq.le
  have hk_real : |(h : ℝ) - (N : ℝ) ^ 2| = (k : ℝ) := by
    have h1 : (h : ℝ) + (k : ℝ) = (N : ℝ) ^ 2 := by exact_mod_cast hk_add
    rw [show (h : ℝ) - (N : ℝ) ^ 2 = -(k : ℝ) by linarith, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg k)]
  let I : Finset ℤ := Finset.Icc 1 (N : ℤ)
  let D := (I ×ˢ I ×ˢ I ×ˢ I).filter (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = (h : ℤ))
  let J : Finset ℤ := Finset.Icc ((N : ℤ) - (q : ℤ)) (N : ℤ)
  have hmaps : ∀ x ∈ D, (x.1, x.2.2.2) ∈ J ×ˢ J := by
    rintro ⟨a, b, c, d⟩ hx
    simp only [D, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨ha1, haN⟩, ⟨hb1, _⟩, ⟨hc1, _⟩, ⟨hd1, hdN⟩⟩, heq⟩
    have hbc : 1 ≤ b * c := by nlinarith
    have hk_int : (h : ℤ) + (k : ℤ) = (N : ℤ) ^ 2 := by exact_mod_cast hk_add
    have had_gt : (N : ℤ) ^ 2 - (k : ℤ) < a * d := by linarith
    have ha_low : (N : ℤ) - (q : ℤ) ≤ a := by
      have had_le : a * d ≤ a * (N : ℤ) := mul_le_mul_of_nonneg_left hdN (by omega)
      have hmul_lt : ((N : ℤ) - a) * (N : ℤ) < (k : ℤ) := by nlinarith
      set u : ℕ := ((N : ℤ) - a).toNat
      have hu_eq : (u : ℤ) = (N : ℤ) - a := Int.toNat_of_nonneg (by omega)
      have huN_le : u * N ≤ k := by
        have : (u : ℤ) * (N : ℤ) < (k : ℤ) := hu_eq ▸ hmul_lt
        exact_mod_cast this.le
      have hu_le : u ≤ q := (Nat.le_div_iff_mul_le hN).mpr huN_le
      have hu_int : (u : ℤ) ≤ (q : ℤ) := by exact_mod_cast hu_le
      omega
    have hd_low : (N : ℤ) - (q : ℤ) ≤ d := by
      have had_le : a * d ≤ d * (N : ℤ) := by nlinarith
      have hmul_lt : ((N : ℤ) - d) * (N : ℤ) < (k : ℤ) := by nlinarith
      set v : ℕ := ((N : ℤ) - d).toNat
      have hv_eq : (v : ℤ) = (N : ℤ) - d := Int.toNat_of_nonneg (by omega)
      have hvN_le : v * N ≤ k := by
        have : (v : ℤ) * (N : ℤ) < (k : ℤ) := hv_eq ▸ hmul_lt
        exact_mod_cast this.le
      have hv_le : v ≤ q := (Nat.le_div_iff_mul_le hN).mpr hvN_le
      have hv_int : (v : ℤ) ≤ (q : ℤ) := by exact_mod_cast hv_le
      omega
    simp only [J, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨ha_low, haN⟩, ⟨hd_low, hdN⟩⟩
  have hfiber_bound : ∀ p ∈ J ×ˢ J,
      ((D.filter (fun x ↦ (x.1, x.2.2.2) = p)).card : ℝ) ≤ C * (N : ℝ) ^ ε := by
    rintro ⟨a, d⟩ _
    set F := D.filter (fun x ↦ (x.1, x.2.2.2) = (a, d))
    by_cases hF : F = ∅
    · rw [hF, Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨⟨a₀, b₀, c₀, d₀⟩, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    have hx₀' := hx₀
    simp only [F, D, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Prod.mk.injEq] at hx₀'
    rcases hx₀' with ⟨⟨⟨⟨ha1, haN⟩, ⟨hb1, _⟩, ⟨hc1, _⟩, ⟨hd1, hdN⟩⟩, heq₀⟩, rfl, rfl⟩
    set m : ℕ := (a₀ * d₀ - (h : ℤ)).toNat
    have hm_pos_int : 1 ≤ a₀ * d₀ - (h : ℤ) := by nlinarith
    have hm_eq : (m : ℤ) = a₀ * d₀ - (h : ℤ) := Int.toNat_of_nonneg (by omega)
    have hm_ne : m ≠ 0 := by omega
    have hm_le_sq : m ≤ N ^ 2 := by
      have had_le : a₀ * d₀ ≤ (N : ℤ) ^ 2 := by nlinarith
      have hm_int : (m : ℤ) ≤ ((N ^ 2 : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast hm_int
    have hF_div : F.card ≤ m.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ x.2.1.toNat)
        (fun ⟨a₁, b₁, c₁, d₁⟩ hx ↦ ?_)
        (fun ⟨a₁, b₁, c₁, d₁⟩ hx₁ ⟨a₂, b₂, c₂, d₂⟩ hx₂ hbij ↦ ?_)
      · simp only [F, D, I, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨⟨_, ⟨hb₁, _⟩, ⟨hc₁, _⟩, _⟩, heq₁⟩, rfl, rfl⟩
        rw [Finset.mem_coe, Nat.mem_divisors]
        refine ⟨⟨c₁.toNat, ?_⟩, hm_ne⟩
        have hb_eq : (b₁.toNat : ℤ) = b₁ := Int.toNat_of_nonneg (by omega)
        have hc_eq : (c₁.toNat : ℤ) = c₁ := Int.toNat_of_nonneg (by omega)
        have hmul_int : ((b₁.toNat * c₁.toNat : ℕ) : ℤ) = (m : ℤ) := by
          push_cast; rw [hb_eq, hc_eq]; linarith
        exact (Int.ofNat_inj.mp hmul_int).symm
      · simp only [F, D, I, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, Prod.mk.injEq] at hx₁ hx₂
        rcases hx₁ with ⟨⟨⟨_, ⟨hb₁, _⟩, _, _⟩, heq₁⟩, rfl, rfl⟩
        rcases hx₂ with ⟨⟨⟨_, ⟨hb₂, _⟩, _, _⟩, heq₂⟩, ha_eq, hd_eq⟩
        subst ha_eq hd_eq
        dsimp only at hbij
        have hb_eq : b₁ = b₂ := by
          have h1 : (b₁.toNat : ℤ) = b₁ := Int.toNat_of_nonneg (by omega)
          have h2 : (b₂.toNat : ℤ) = b₂ := Int.toNat_of_nonneg (by omega)
          rw [← h1, ← h2, hbij]
        subst hb_eq
        have hc_eq : c₁ = c₂ := mul_left_cancel₀ (by omega : b₁ ≠ 0) (by linarith)
        subst hc_eq
        rfl
    have hm_rpow : (m : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ ε := by
      have hm_le_real : (m : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by exact_mod_cast hm_le_sq
      calc (m : ℝ) ^ (ε / 2) ≤ ((N : ℝ) ^ (2 : ℕ)) ^ (ε / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_real hε2.le
        _ = (N : ℝ) ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
          congr 1
          ring
    calc (F.card : ℝ) ≤ (m.divisors.card : ℝ) := by exact_mod_cast hF_div
      _ ≤ C * (m : ℝ) ^ (ε / 2) := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε2 m
      _ ≤ C * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hm_rpow hC_pos.le
  have hJ_card : J.card = q + 1 := by
    change (Finset.Icc ((N : ℤ) - (q : ℤ)) (N : ℤ)).card = q + 1
    have hsub_eq : (N : ℤ) + 1 - ((N : ℤ) - (q : ℤ)) = ((q + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [Int.card_Icc, hsub_eq, Int.toNat_natCast]
  have hq_le : (q : ℝ) ≤ (k : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    exact_mod_cast Nat.div_mul_le_self k N
  have hJJ_le : ((J ×ˢ J).card : ℝ) ≤ (1 + |(h : ℝ) - (N : ℝ) ^ 2| / (N : ℝ)) ^ 2 := by
    rw [Finset.card_product, hJ_card, hk_real, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← sq]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith
  have hsum_card : diffSolCount (h : ℤ) N =
      ∑ p ∈ J ×ˢ J, (D.filter (fun x ↦ (x.1, x.2.2.2) = p)).card := by
    rw [diffSolCount_def]
    exact Finset.card_eq_sum_card_fiberwise hmaps
  rw [hsum_card, Nat.cast_sum]
  calc ∑ p ∈ J ×ˢ J, ((D.filter (fun x ↦ (x.1, x.2.2.2) = p)).card : ℝ)
      ≤ ∑ _p ∈ J ×ˢ J, (C * (N : ℝ) ^ ε) := Finset.sum_le_sum hfiber_bound
    _ = ((J ×ˢ J).card : ℝ) * (C * (N : ℝ) ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + |(h : ℝ) - (N : ℝ) ^ 2| / (N : ℝ)) ^ 2 * (C * (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_right hJJ_le (by positivity)
    _ = C * (N : ℝ) ^ ε * (1 + |(h : ℝ) - (N : ℝ) ^ 2| / (N : ℝ)) ^ 2 := by ring

/-- For every $\varepsilon > 0$, there exists $C > 0$ such that for all integers $h \ge 1$ and
$N \ge 1$ satisfying $h \le 2 N^2$, $T_-(h, N) \le C N^\varepsilon (1 + |h - N^2|)$. -/
theorem diffSolCount_near_sq_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N → h ≤ 2 * N ^ 2 →
        (diffSolCount (h : ℤ) N : ℝ) ≤
          C * (N : ℝ) ^ ε * (1 + |(h : ℝ) - (N : ℝ) ^ 2|) := by
  intro ε hε
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := diffSolCount_near_sq_div_le ε hε
  refine ⟨2 * C₀, by positivity, fun h N hh hN hle ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set Δ : ℝ := |(h : ℝ) - (N : ℝ) ^ 2|
  have hΔ_nn : 0 ≤ Δ := abs_nonneg _
  have hΔ_le : Δ ≤ (N : ℝ) ^ 2 := by
    have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have hh_le : (h : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hle
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hquot_sq : (Δ / (N : ℝ)) ^ 2 ≤ Δ := by
    rw [div_pow]
    have hdiv_le : Δ / (N : ℝ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hN_pos)).mpr hΔ_le
    calc Δ ^ 2 / (N : ℝ) ^ 2 = Δ * (Δ / (N : ℝ) ^ 2) := by ring
      _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left hdiv_le hΔ_nn
      _ = Δ := mul_one Δ
  have hsq_le : (1 + Δ / (N : ℝ)) ^ 2 ≤ 2 * (1 + Δ) := by
    nlinarith [sq_nonneg (1 - Δ / (N : ℝ)), hquot_sq]
  calc (diffSolCount (h : ℤ) N : ℝ)
      ≤ C₀ * (N : ℝ) ^ ε * (1 + Δ / (N : ℝ)) ^ 2 := hC₀ h N hh hN
    _ ≤ C₀ * (N : ℝ) ^ ε * (2 * (1 + Δ)) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = 2 * C₀ * (N : ℝ) ^ ε * (1 + Δ) := by ring

end NearSquareDifferenceBounds

end Papers.arxiv_2605_15434
