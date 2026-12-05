module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38864.RigidityReduction
public import Papers.arxiv_2610_38864.Contagion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Cyclotomic All-Even Sets and Their Contagion Properties

Formalization of Sections 6.1 and 6.3 (cyclotomic part) and Figure 1 of Kalmanovich and Nivasch,
*"All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$"* (`arXiv:2610.38864v1`,
`AE_paper_v4.tex`, lines 112–158, 602–717, 794–821), verified under
standard Lean axioms on canonical `EuclideanGeometry` carriers:

* **Regular $n$-gon & cyclotomic parallelism**: `regGonPt`, `regGon`, `cycSet`, `cycSetOfBits`,
  injectivity (`regGonPt_injective`), non-collinearity of any three distinct vertices
  (`regGonPt_noncollinear_three`), the secant-parallelism equivalence
  `areParallelVec_regGonPt_sub_iff` ($p_j - p_i \parallel p_l - p_k \iff i + j = k + l$ in
  `ZMod n`), and the `Sym2 (ZMod n)` line-count characterization `isAllEven_cycSet_iff`.
* **Seoane-Sepúlveda infinite family**: `cycDiffSet`, `isAllEven_cyclotomic_diff` for
  $P_{(4m+1)(4k+3)} \setminus P_{4k+3}$ ($m \ge 1, k \ge 0$), and Seoane-Sepúlveda's $12$-point
  planar example $P_{15} \setminus P_3$ (`isAllEven_paco_15_minus_3`).
* **Repetition construction**: `repeatCyclicIndices`, `repeatBits`, and `isAllEven_repeat_cyclic`
  showing that $(4k+1)$-fold repetition preserves all-evenness for any cyclotomic all-even set.

Monotone contagion, auxiliary contagion (`IsAuxContagiousPair`, `lem_monotone_repeat_binary`), and
all 12 cyclotomic sets of Table 1 together with their $(4k+1)$-fold repetition families are proved
in `Papers.«arxiv-2610.38864».Constructions.CyclotomicTable`.
-/

public section

namespace Papers.arxiv_2610_38864

open EuclideanGeometry

/-! ### Section 6.1: Regular $n$-gon, Non-Collinearity, and Cyclotomic Parallelism -/

section CyclotomicBasics

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
private theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := by rfl

@[simp]
private theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := by rfl

/-- The $i$-th vertex $(\cos(2\pi i / n), \sin(2\pi i / n)) \in \mathbb{R}^2$ of the regular
$n$-gon $P_n$, indexed by $i \in \mathrm{ZMod}\,n$. -/
noncomputable def regGonPt (n : ℕ) (i : ZMod n) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)),
      Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ))]

/-- Definitional unfolding of `regGonPt`. -/
theorem regGonPt_def (n : ℕ) (i : ZMod n) :
    regGonPt n i =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)),
          Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ))] := by
  rfl

@[simp]
theorem regGonPt_apply_zero (n : ℕ) (i : ZMod n) :
    regGonPt n i 0 = Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) := by
  rfl

@[simp]
theorem regGonPt_apply_one (n : ℕ) (i : ZMod n) :
    regGonPt n i 1 = Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) := by
  rfl

/-- Every vertex of $P_n$ lies on the Euclidean unit circle ($\|p_i\| = 1$). -/
theorem norm_regGonPt (n : ℕ) (i : ZMod n) : ‖regGonPt n i‖ = 1 := by
  have hsq : ‖regGonPt n i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [regGonPt_apply_zero, regGonPt_apply_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq _
  nlinarith [norm_nonneg (regGonPt n i)]

/-- For $n \ge 1$, the map $i \mapsto p_i$ from $\mathrm{ZMod}\,n$ to $\mathbb{R}^2$ is
injective. -/
theorem regGonPt_injective {n : ℕ} [NeZero n] : Function.Injective (regGonPt n) := by
  intro i j hij
  have hcos : Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := congrArg (· 0) hij
  have hsin : Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) =
      Real.sin (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := congrArg (· 1) hij
  set α : ℝ := 2 * Real.pi * (i.val : ℝ) / (n : ℝ)
  set β : ℝ := 2 * Real.pi * (j.val : ℝ) / (n : ℝ)
  have hsin_diff : Real.sin ((α - β) / 2) = 0 := by
    have h1 : Real.cos α - Real.cos β =
        -2 * Real.sin ((α + β) / 2) * Real.sin ((α - β) / 2) := by
      have hc := Real.cos_sub_cos α β
      linarith
    have h2 : Real.sin α - Real.sin β =
        2 * Real.sin ((α - β) / 2) * Real.cos ((α + β) / 2) := by
      have hs := Real.sin_sub_sin α β
      linarith
    rw [hcos, sub_self] at h1
    rw [hsin, sub_self] at h2
    have hsq : Real.sin ((α - β) / 2) ^ 2 = 0 := by
      have hid := Real.sin_sq_add_cos_sq ((α + β) / 2)
      nlinarith [sq_nonneg (Real.sin ((α - β) / 2))]
    exact sq_eq_zero_iff.mp hsq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hi_lt : (i.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt i)
  have hj_lt : (j.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt j)
  have hgt : -Real.pi < (α - β) / 2 := by
    dsimp only [α, β]
    have : -Real.pi * (n : ℝ) < Real.pi * ((i.val : ℝ) - (j.val : ℝ)) := by
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) i.val]
    rw [lt_div_iff₀ two_pos]
    calc -Real.pi * 2 = (-Real.pi * (n : ℝ)) * (2 / (n : ℝ)) := by field_simp
      _ < (Real.pi * ((i.val : ℝ) - (j.val : ℝ))) * (2 / (n : ℝ)) :=
        mul_lt_mul_of_pos_right this (div_pos two_pos hn_pos)
      _ = 2 * Real.pi * (i.val : ℝ) / (n : ℝ) - 2 * Real.pi * (j.val : ℝ) / (n : ℝ) := by ring
  have hlt : (α - β) / 2 < Real.pi := by
    dsimp only [α, β]
    have : Real.pi * ((i.val : ℝ) - (j.val : ℝ)) < Real.pi * (n : ℝ) := by
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) j.val]
    rw [div_lt_iff₀ two_pos]
    calc 2 * Real.pi * (i.val : ℝ) / (n : ℝ) - 2 * Real.pi * (j.val : ℝ) / (n : ℝ)
        = (Real.pi * ((i.val : ℝ) - (j.val : ℝ))) * (2 / (n : ℝ)) := by ring
      _ < (Real.pi * (n : ℝ)) * (2 / (n : ℝ)) :=
        mul_lt_mul_of_pos_right this (div_pos two_pos hn_pos)
      _ = Real.pi * 2 := by field_simp
  have hzero : (α - β) / 2 = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt hgt hlt).mp hsin_diff
  have hval_eq : (i.val : ℝ) = (j.val : ℝ) := by
    dsimp only [α, β] at hzero
    have hmul : 2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) = 0 := by
      have : (2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ))) / (2 * (n : ℝ)) = 0 := by
        convert hzero using 1; ring
      exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
    have hsub : (i.val : ℝ) - (j.val : ℝ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    linarith
  exact ZMod.val_injective n (Nat.cast_injective hval_eq)

/-- No three distinct points on the Euclidean unit circle are collinear. -/
private theorem unit_circle_noncollinear_three {p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  rw [collinear_iff_of_mem (by simp : p ∈ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))))] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨t₁, ht₁⟩ := hv q (by simp)
  obtain ⟨t₂, ht₂⟩ := hv r (by simp)
  have ht₁_ne : t₁ ≠ 0 := by
    rintro rfl; apply hpq; simpa using ht₁.symm
  have ht₂_ne : t₂ ≠ 0 := by
    rintro rfl; apply hpr; simpa using ht₂.symm
  have ht₁₂ : t₁ ≠ t₂ := by
    rintro rfl; apply hqr; rw [ht₁, ht₂]
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → x 0 ^ 2 + x 1 ^ 2 = 1 := by
    intro x hx
    have h1 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hp2 := hnorm_sq p hp
  have hq2 := hnorm_sq q hq
  have hr2 := hnorm_sq r hr
  have hq0 : q 0 = p 0 + t₁ * v 0 := by
    have := congrArg (· 0) ht₁; simpa [add_comm] using this
  have hq1 : q 1 = p 1 + t₁ * v 1 := by
    have := congrArg (· 1) ht₁; simpa [add_comm] using this
  have hr0 : r 0 = p 0 + t₂ * v 0 := by
    have := congrArg (· 0) ht₂; simpa [add_comm] using this
  have hr1 : r 1 = p 1 + t₂ * v 1 := by
    have := congrArg (· 1) ht₂; simpa [add_comm] using this
  rw [hq0, hq1] at hq2
  rw [hr0, hr1] at hr2
  set B : ℝ := 2 * (p 0 * v 0 + p 1 * v 1)
  set C : ℝ := v 0 ^ 2 + v 1 ^ 2
  have eq1 : t₁ * (B + t₁ * C) = 0 := by nlinarith
  have eq2 : t₂ * (B + t₂ * C) = 0 := by nlinarith
  have h1' : B + t₁ * C = 0 := (mul_eq_zero.mp eq1).resolve_left ht₁_ne
  have h2' : B + t₂ * C = 0 := (mul_eq_zero.mp eq2).resolve_left ht₂_ne
  have hC : C = 0 := by
    have : (t₁ - t₂) * C = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ht₁₂)
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  apply hpq
  ext idx; fin_cases idx
  · simp [hq0, hv0]
  · simp [hq1, hv1]

/-- No three distinct vertices of the regular $n$-gon $P_n$ ($n \ge 1$) are collinear. -/
theorem regGonPt_noncollinear_three {n : ℕ} [NeZero n] {i j k : ZMod n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({regGonPt n i, regGonPt n j, regGonPt n k} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
  unit_circle_noncollinear_three (norm_regGonPt n i) (norm_regGonPt n j) (norm_regGonPt n k)
    (fun h ↦ hij (regGonPt_injective h))
    (fun h ↦ hik (regGonPt_injective h))
    (fun h ↦ hjk (regGonPt_injective h))

/-- Helper: two unit direction vectors $(-\sin \alpha_1, \cos \alpha_1)$ and
$(-\sin \alpha_2, \cos \alpha_2)$ are parallel if and only if $\sin(\alpha_2 - \alpha_1) = 0$. -/
private theorem areParallelVec_unit_perp_iff (α₁ α₂ : ℝ) :
    AreParallelVec (pt2 (-Real.sin α₁) (Real.cos α₁)) (pt2 (-Real.sin α₂) (Real.cos α₂)) ↔
      Real.sin (α₂ - α₁) = 0 := by
  rw [areParallelVec_iff]
  constructor
  · rintro ⟨c, _, hc⟩
    have h0 : -Real.sin α₁ = c * -Real.sin α₂ := congrArg (· 0) hc
    have h1 : Real.cos α₁ = c * Real.cos α₂ := congrArg (· 1) hc
    rw [Real.sin_sub]
    linear_combination Real.cos α₂ * h0 + Real.sin α₂ * h1
  · intro hsin
    have hdet : Real.sin α₂ * Real.cos α₁ - Real.cos α₂ * Real.sin α₁ = 0 := by
      rwa [← Real.sin_sub]
    set c : ℝ := Real.cos (α₂ - α₁)
    have hc_def : c = Real.cos α₂ * Real.cos α₁ + Real.sin α₂ * Real.sin α₁ := Real.cos_sub α₂ α₁
    have hc_sq : c ^ 2 = 1 := by
      have hid := Real.sin_sq_add_cos_sq (α₂ - α₁)
      nlinarith
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0] at hc_sq; norm_num at hc_sq
    refine ⟨c, hc_ne, ?_⟩
    ext idx; fin_cases idx
    · change -Real.sin α₁ = c * -Real.sin α₂
      rw [hc_def]
      linear_combination Real.cos α₂ * hdet + Real.sin α₁ * (Real.sin_sq_add_cos_sq α₂)
    · change Real.cos α₁ = c * Real.cos α₂
      rw [hc_def]
      linear_combination Real.sin α₂ * hdet - Real.cos α₁ * (Real.sin_sq_add_cos_sq α₂)

/-- **Cyclotomic parallelism identity**: for $n \ge 1$ and distinct vertex pairs $i \ne j$,
$k \ne l$ in $\mathrm{ZMod}\,n$, the secant $p_j - p_i$ is parallel to $p_l - p_k$ if and only
if $i + j = k + l$ in $\mathrm{ZMod}\,n$. -/
theorem areParallelVec_regGonPt_sub_iff {n : ℕ} [NeZero n] {i j k l : ZMod n}
    (hij : i ≠ j) (hkl : k ≠ l) :
    AreParallelVec (regGonPt n j - regGonPt n i) (regGonPt n l - regGonPt n k) ↔
      i + j = k + l := by
  have hdecomp : ∀ a b : ZMod n, a ≠ b →
      ∃ s : ℝ, s ≠ 0 ∧
        regGonPt n b - regGonPt n a =
          s • pt2 (-Real.sin (Real.pi * ((a.val : ℝ) + (b.val : ℝ)) / (n : ℝ)))
            (Real.cos (Real.pi * ((a.val : ℝ) + (b.val : ℝ)) / (n : ℝ))) := by
    intro a b hab
    set θa : ℝ := 2 * Real.pi * (a.val : ℝ) / (n : ℝ)
    set θb : ℝ := 2 * Real.pi * (b.val : ℝ) / (n : ℝ)
    set δ : ℝ := Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (n : ℝ)
    set μ : ℝ := Real.pi * ((a.val : ℝ) + (b.val : ℝ)) / (n : ℝ)
    have hθ_sum : (θb + θa) / 2 = μ := by dsimp only [θa, θb, μ]; ring
    have hθ_diff : (θb - θa) / 2 = δ := by dsimp only [θa, θb, δ]; ring
    have hsin_ne : Real.sin δ ≠ 0 := by
      intro h0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have ha_lt : (a.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt a)
      have hb_lt : (b.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt b)
      have hgt : -Real.pi < δ := by
        dsimp only [δ]
        have : -Real.pi * (n : ℝ) < Real.pi * ((b.val : ℝ) - (a.val : ℝ)) := by
          nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) b.val]
        exact (lt_div_iff₀ hn_pos).mpr this
      have hlt : δ < Real.pi := by
        dsimp only [δ]
        have : Real.pi * ((b.val : ℝ) - (a.val : ℝ)) < Real.pi * (n : ℝ) := by
          nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) a.val]
        exact (div_lt_iff₀ hn_pos).mpr this
      have hδ0 : δ = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt hgt hlt).mp h0
      have hsub : (b.val : ℝ) - (a.val : ℝ) = 0 := by
        dsimp only [δ] at hδ0
        have hmul := (div_eq_zero_iff.mp hδ0).resolve_right hn_pos.ne'
        exact (mul_eq_zero.mp hmul).resolve_left Real.pi_ne_zero
      apply hab
      exact ZMod.val_injective n (Nat.cast_injective (by linarith : (a.val : ℝ) = (b.val : ℝ)))
    refine ⟨2 * Real.sin δ, mul_ne_zero two_ne_zero hsin_ne, ?_⟩
    ext idx; fin_cases idx
    · change Real.cos θb - Real.cos θa = 2 * Real.sin δ * (-Real.sin μ)
      have hc := Real.cos_sub_cos θb θa
      rw [hθ_sum, hθ_diff] at hc
      linarith
    · change Real.sin θb - Real.sin θa = 2 * Real.sin δ * Real.cos μ
      have hs := Real.sin_sub_sin θb θa
      rw [hθ_sum, hθ_diff] at hs
      linarith
  obtain ⟨s₁, hs₁, hv₁⟩ := hdecomp i j hij
  obtain ⟨s₂, hs₂, hv₂⟩ := hdecomp k l hkl
  set α₁ : ℝ := Real.pi * ((i.val : ℝ) + (j.val : ℝ)) / (n : ℝ)
  set α₂ : ℝ := Real.pi * ((k.val : ℝ) + (l.val : ℝ)) / (n : ℝ)
  set u₁ := pt2 (-Real.sin α₁) (Real.cos α₁)
  set u₂ := pt2 (-Real.sin α₂) (Real.cos α₂)
  have hpar_unit :
      AreParallelVec (regGonPt n j - regGonPt n i) (regGonPt n l - regGonPt n k) ↔
        AreParallelVec u₁ u₂ := by
    rw [hv₁, hv₂]
    constructor
    · intro h
      have h1 : AreParallelVec u₁ (s₁ • u₁) :=
        ⟨s₁⁻¹, inv_ne_zero hs₁, by rw [smul_smul, inv_mul_cancel₀ hs₁, one_smul]⟩
      have h2 : AreParallelVec (s₂ • u₂) u₂ := ⟨s₂, hs₂, rfl⟩
      exact h1.trans (h.trans h2)
    · intro h
      have h1 : AreParallelVec (s₁ • u₁) u₁ := ⟨s₁, hs₁, rfl⟩
      have h2 : AreParallelVec u₂ (s₂ • u₂) :=
        ⟨s₂⁻¹, inv_ne_zero hs₂, by rw [smul_smul, inv_mul_cancel₀ hs₂, one_smul]⟩
      exact h1.trans (h.trans h2)
  rw [hpar_unit, areParallelVec_unit_perp_iff, Real.sin_eq_zero_iff]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · rintro ⟨m, hm⟩
    have hα : α₂ - α₁ = (m : ℝ) * Real.pi := hm.symm
    have hmul : Real.pi * (((k.val : ℝ) + (l.val : ℝ)) - ((i.val : ℝ) + (j.val : ℝ))) =
        Real.pi * ((m : ℝ) * (n : ℝ)) := by
      have hdiv :
          (Real.pi * (((k.val : ℝ) + (l.val : ℝ)) - ((i.val : ℝ) + (j.val : ℝ)))) / (n : ℝ) =
            (m : ℝ) * Real.pi := by
        calc (Real.pi * (((k.val : ℝ) + (l.val : ℝ)) - ((i.val : ℝ) + (j.val : ℝ)))) / (n : ℝ)
            = α₂ - α₁ := by dsimp only [α₁, α₂]; ring
          _ = (m : ℝ) * Real.pi := hα
      calc Real.pi * (((k.val : ℝ) + (l.val : ℝ)) - ((i.val : ℝ) + (j.val : ℝ)))
          = ((Real.pi * (((k.val : ℝ) + (l.val : ℝ)) - ((i.val : ℝ) + (j.val : ℝ)))) / (n : ℝ)) *
              (n : ℝ) := by field_simp
        _ = ((m : ℝ) * Real.pi) * (n : ℝ) := by rw [hdiv]
        _ = Real.pi * ((m : ℝ) * (n : ℝ)) := by ring
    have hint_real : ((k.val : ℝ) + (l.val : ℝ)) - ((i.val : ℝ) + (j.val : ℝ)) =
        (m : ℝ) * (n : ℝ) :=
      mul_left_cancel₀ Real.pi_ne_zero hmul
    have hint : ((k.val : ℤ) + (l.val : ℤ)) - ((i.val : ℤ) + (j.val : ℤ)) = m * (n : ℤ) := by
      exact_mod_cast hint_real
    have hdvd : (n : ℤ) ∣ ((k.val : ℤ) + (l.val : ℤ)) - ((i.val : ℤ) + (j.val : ℤ)) :=
      ⟨m, by linarith⟩
    have hcast : (((i.val : ℤ) + (j.val : ℤ) : ℤ) : ZMod n) =
        (((k.val : ℤ) + (l.val : ℤ) : ℤ) : ZMod n) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr hdvd
    push_cast at hcast
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
  · intro heq
    have hcast : (((i.val : ℤ) + (j.val : ℤ) : ℤ) : ZMod n) =
        (((k.val : ℤ) + (l.val : ℤ) : ℤ) : ZMod n) := by
      push_cast
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hcast
    refine ⟨m, ?_⟩
    have hm_real : ((k.val : ℝ) + (l.val : ℝ)) - ((i.val : ℝ) + (j.val : ℝ)) =
        (n : ℝ) * (m : ℝ) := by
      exact_mod_cast hm
    symm
    dsimp only [α₁, α₂]
    calc Real.pi * ((k.val : ℝ) + (l.val : ℝ)) / (n : ℝ) -
          Real.pi * ((i.val : ℝ) + (j.val : ℝ)) / (n : ℝ)
        = Real.pi * (((k.val : ℝ) + (l.val : ℝ)) - ((i.val : ℝ) + (j.val : ℝ))) / (n : ℝ) := by
          ring
      _ = Real.pi * ((n : ℝ) * (m : ℝ)) / (n : ℝ) := by rw [hm_real]
      _ = (m : ℝ) * Real.pi := by field_simp

/-- The regular $n$-gon $P_n = \{p_0, \ldots, p_{n-1}\} \subset \mathbb{R}^2$. -/
noncomputable def regGon (n : ℕ) [NeZero n] : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image (regGonPt n)

/-- Definitional unfolding of `regGon`. -/
theorem regGon_def (n : ℕ) [NeZero n] : regGon n = Finset.univ.image (regGonPt n) := by
  rfl

/-- The cyclotomic subset of $P_n$ corresponding to index set $S \subseteq \mathrm{ZMod}\,n$. -/
noncomputable def cycSet (n : ℕ) (S : Finset (ZMod n)) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  S.image (regGonPt n)

/-- Definitional unfolding of `cycSet`. -/
theorem cycSet_def (n : ℕ) (S : Finset (ZMod n)) : cycSet n S = S.image (regGonPt n) := by
  rfl

@[simp]
theorem regGon_eq_cycSet_univ (n : ℕ) [NeZero n] : regGon n = cycSet n Finset.univ := by
  rfl

@[simp]
theorem card_cycSet {n : ℕ} [NeZero n] (S : Finset (ZMod n)) :
    (cycSet n S).card = S.card :=
  Finset.card_image_of_injective S regGonPt_injective

@[simp]
theorem cycSet_nonempty_iff {n : ℕ} {S : Finset (ZMod n)} :
    (cycSet n S).Nonempty ↔ S.Nonempty :=
  Finset.image_nonempty

/-- Index subset of $\mathrm{ZMod}\,n$ selected by a binary word
$v : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def bitIndices {n : ℕ} (v : Fin n → Bool) : Finset (ZMod n) :=
  (Finset.univ.filter fun i : Fin n ↦ v i = true).image fun i : Fin n ↦ (i.1 : ZMod n)

/-- Definitional unfolding of `bitIndices`. -/
theorem bitIndices_def {n : ℕ} (v : Fin n → Bool) :
    bitIndices v =
      (Finset.univ.filter fun i : Fin n ↦ v i = true).image fun i : Fin n ↦ (i.1 : ZMod n) := by
  rfl

/-- Cyclotomic subset of $P_n$ encoded by a binary word $v : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
noncomputable def cycSetOfBits {n : ℕ} (v : Fin n → Bool) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  cycSet n (bitIndices v)

/-- Definitional unfolding of `cycSetOfBits`. -/
theorem cycSetOfBits_def {n : ℕ} (v : Fin n → Bool) :
    cycSetOfBits v = cycSet n (bitIndices v) := by
  rfl

/-- **Cyclotomic line-count formula**: for $n \ge 3$ and a nonempty subset
$S \subseteq \mathrm{ZMod}\,n$ of even cardinality, the cyclotomic set $A = \{p_i \mid i \in S\}$
is all-even if and only if for every $d \in \mathrm{ZMod}\,n$, the set
$\{\{i, d - i\} \mid i \in S\} \subseteq \mathrm{Sym2}(\mathrm{ZMod}\,n)$ of occupied parallel
lines in direction $d$ has even cardinality. -/
theorem isAllEven_cycSet_iff {n : ℕ} (hn : 3 ≤ n) {S : Finset (ZMod n)}
    (hEven : Even S.card) (hNe : S.Nonempty) :
    IsAllEven (cycSet n S) ↔
      ∀ d : ZMod n, Even (S.image fun i ↦ s(i, d - i)).card := by
  have : NeZero n := ⟨by omega⟩
  rw [isAllEven_finTwo_iff_isLineAllEven, isLineAllEven_iff]
  have hdir_count : ∀ (i₀ j₀ : ZMod n) (hij : i₀ ≠ j₀),
      lineProjectionCount (cycSet n S)
        (Projectivization.mk ℝ (regGonPt n j₀ - regGonPt n i₀)
          (sub_ne_zero.mpr fun h ↦ hij (regGonPt_injective h.symm))) =
        (S.image fun i ↦ s(i, (i₀ + j₀) - i)).card := by
    intro i₀ j₀ hij
    set ℓ := Projectivization.mk ℝ (regGonPt n j₀ - regGonPt n i₀)
      (sub_ne_zero.mpr fun h ↦ hij (regGonPt_injective h.symm))
    have hker : ∀ i ∈ (S : Set (ZMod n)), ∀ j ∈ (S : Set (ZMod n)),
        ℓ.submodule.mkQ (regGonPt n i) = ℓ.submodule.mkQ (regGonPt n j) ↔
          s(i, (i₀ + j₀) - i) = s(j, (i₀ + j₀) - j) := by
      intro i _ j _
      by_cases hij' : i = j
      · subst hij'; simp
      · have hpq : regGonPt n i ≠ regGonPt n j := fun h ↦ hij' (regGonPt_injective h)
        rw [mkQ_eq_iff_projectivization_mk_eq _ _ hpq ℓ,
          projectivization_mk_eq_iff_areParallelVec,
          areParallelVec_regGonPt_sub_iff hij' hij, Sym2.eq_iff]
        constructor
        · intro hsum
          right
          exact ⟨by linear_combination hsum, by linear_combination -hsum⟩
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact absurd h1 hij'
          · linear_combination h1
    have hncard := ncard_image_eq_of_kernel_eq hker
    rw [lineProjectionCount_def, cycSet_def, Finset.coe_image, ← Set.image_comp]
    change ((fun i ↦ ℓ.submodule.mkQ (regGonPt n i)) '' (S : Set (ZMod n))).ncard = _
    rw [hncard, ← Finset.coe_image, Set.ncard_coe_finset]
  constructor
  · rintro ⟨_, hAll⟩ d
    have hex_pair : ∃ i₀ j₀ : ZMod n, i₀ ≠ j₀ ∧ i₀ + j₀ = d := by
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨1, -1, ?_, by ring⟩
        intro h1
        have h2 : (2 : ZMod n) = 0 := by linear_combination h1
        have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
        have hle := Nat.le_of_dvd two_pos hdvd
        omega
      · exact ⟨0, d, fun h ↦ hd0 h.symm, zero_add d⟩
    rcases hex_pair with ⟨i₀, j₀, hij, rfl⟩
    rw [← hdir_count i₀ j₀ hij]
    exact hAll _
  · intro hSym
    refine ⟨cycSet_nonempty_iff.mpr hNe, fun ℓ ↦ ?_⟩
    by_cases hsec : ℓ ∈ secantDirections (cycSet n S)
    · rcases mem_secantDirections_iff.mp hsec with ⟨p, hp, q, hq, hpq, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨i₀, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j₀, _, rfl⟩
      have hij : i₀ ≠ j₀ := fun h ↦ hpq (congrArg (regGonPt n) h)
      rw [hdir_count i₀ j₀ hij]
      exact hSym (i₀ + j₀)
    · rw [lineProjectionCount_eq_card_of_notMem_secantDirections hsec, card_cycSet]
      exact hEven

end CyclotomicBasics

/-! ### Seoane-Sepúlveda's Family $P_{(4m+1)(4k+3)} \setminus P_{4k+3}$ (`lem_P_minus_P`) -/

section CyclotomicDiffFamily

/-- Omitted index subgroup $T = \{q \cdot i \mid 0 \le i < k\} \subseteq \mathrm{ZMod}\,(q \cdot k)$
corresponding to the inscribed regular $k$-gon $P_k \subseteq P_{q k}$. -/
def subgonIndices (q k : ℕ) : Finset (ZMod (q * k)) :=
  (Finset.range k).image fun i : ℕ ↦ ((q * i : ℕ) : ZMod (q * k))

/-- Definitional unfolding of `subgonIndices`. -/
theorem subgonIndices_def (q k : ℕ) :
    subgonIndices q k =
      (Finset.range k).image fun i : ℕ ↦ ((q * i : ℕ) : ZMod (q * k)) := by
  rfl

/-- Remaining index set $[q k] \setminus T \subseteq \mathrm{ZMod}\,(q \cdot k)$ for
$P_{q k} \setminus P_k$. -/
def cycDiffIndices (q k : ℕ) [NeZero q] [NeZero k] : Finset (ZMod (q * k)) :=
  have : NeZero (q * k) := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne k)⟩
  Finset.univ \ subgonIndices q k

/-- Definitional unfolding of `cycDiffIndices`. -/
theorem cycDiffIndices_def (q k : ℕ) [NeZero q] [NeZero k] :
    cycDiffIndices q k =
      (have : NeZero (q * k) := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne k)⟩
       Finset.univ \ subgonIndices q k) := by
  rfl

/-- The cyclotomic difference set $P_{q k} \setminus P_k \subset \mathbb{R}^2$ where $P_k$ is the
inscribed regular $k$-gon at multiples of $q$ inside $P_{q k}$. -/
noncomputable def cycDiffSet (q k : ℕ) [NeZero q] [NeZero k] :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  cycSet (q * k) (cycDiffIndices q k)

/-- Definitional unfolding of `cycDiffSet`. -/
theorem cycDiffSet_def (q k : ℕ) [NeZero q] [NeZero k] :
    cycDiffSet q k = cycSet (q * k) (cycDiffIndices q k) := by
  rfl

/-- Membership in `subgonIndices q k` is equivalent to vanishing modulo $q$. -/
theorem mem_subgonIndices_iff {q k : ℕ} [NeZero q] [NeZero k] (x : ZMod (q * k)) :
    x ∈ subgonIndices q k ↔ ZMod.castHom (dvd_mul_right q k) (ZMod q) x = 0 := by
  have : NeZero (q * k) := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne k)⟩
  rw [subgonIndices_def, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    simp only [Nat.cast_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro hx
    have hval_mod : x.val % q = 0 := by
      have hcast : ((x.val : ℕ) : ZMod q) = 0 := by
        calc ((x.val : ℕ) : ZMod q)
            = ZMod.castHom (dvd_mul_right q k) (ZMod q) ((x.val : ℕ) : ZMod (q * k)) := by simp
          _ = ZMod.castHom (dvd_mul_right q k) (ZMod q) x := by rw [ZMod.natCast_zmod_val]
          _ = 0 := hx
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff x.val q).mp hcast)
    refine ⟨x.val / q, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (NeZero.pos q)]
      exact (ZMod.val_lt x).trans_eq (mul_comm q k)
    · have hmul : q * (x.val / q) = x.val := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hval_mod)
      rw [hmul, ZMod.natCast_zmod_val]

private theorem card_subgonIndices {q k : ℕ} [NeZero q] [NeZero k] :
    (subgonIndices q k).card = k := by
  have : NeZero (q * k) := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne k)⟩
  rw [subgonIndices_def, Finset.card_image_of_injOn]
  · exact Finset.card_range k
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hij' : ((q * i : ℕ) : ZMod (q * k)) = ((q * j : ℕ) : ZMod (q * k)) := hij
    have hvi : ((q * i : ℕ) : ZMod (q * k)).val = q * i :=
      ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left hi (NeZero.pos q))
    have hvj : ((q * j : ℕ) : ZMod (q * k)).val = q * j :=
      ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left hj (NeZero.pos q))
    have heq : q * i = q * j := by rw [← hvi, hij', hvj]
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos q) heq

/-- Cardinality of $P_{q k} \setminus P_k$ is $(q - 1) k$. -/
theorem card_cycDiffSet {q k : ℕ} [NeZero q] [NeZero k] :
    (cycDiffSet q k).card = (q - 1) * k := by
  have : NeZero (q * k) := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne k)⟩
  rw [cycDiffSet_def, card_cycSet, cycDiffIndices_def,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
    card_subgonIndices]
  have hq : 1 ≤ q := NeZero.pos q
  zify [hq, Nat.le_mul_of_pos_left k hq]
  ring

/-- Helper: for odd $N$, the set of unordered pairs $\{x, d - x\}$ in $\mathrm{ZMod}\,N$ has
cardinality $(N + 1) / 2$. -/
private theorem two_mul_card_sym2_sum_odd {N : ℕ} [NeZero N] (hOdd : Odd N) (d : ZMod N) :
    2 * ((Finset.univ : Finset (ZMod N)).image fun x ↦ s(x, d - x)).card = N + 1 := by
  set U : Finset (ZMod N) := Finset.univ
  set f : ZMod N → Sym2 (ZMod N) := fun x ↦ s(x, d - x)
  have h2_unit : IsUnit ((2 : ℕ) : ZMod N) := by
    rw [ZMod.isUnit_iff_coprime]
    rcases hOdd with ⟨m, rfl⟩
    exact Nat.coprime_two_left.mpr (odd_two_mul_add_one m)
  obtain ⟨u₂, hu₂⟩ := h2_unit
  have hu₂' : (u₂ : ZMod N) = 2 := by simpa using hu₂
  let j₀ : ZMod N := ↑u₂⁻¹ * d
  have hj₀ : 2 * j₀ = d := by
    change 2 * (↑u₂⁻¹ * d) = d
    rw [← mul_assoc, ← hu₂', Units.mul_inv, one_mul]
  have hfix_iff : ∀ x : ZMod N, d - x = x ↔ x = j₀ := by
    intro x
    constructor
    · intro hx
      have h2x : 2 * x = 2 * j₀ := by linear_combination -hx - hj₀
      have hsub : (2 : ZMod N) * (x - j₀) = 0 := by linear_combination h2x
      rw [← hu₂', Units.mul_right_eq_zero] at hsub
      exact sub_eq_zero.mp hsub
    · rintro rfl; linear_combination -hj₀
  have hsum := Finset.card_eq_sum_card_image f U
  have hcard_U : U.card = N := ZMod.card N
  have hfiber_j₀ : f j₀ ∈ U.image f := Finset.mem_image_of_mem f (Finset.mem_univ j₀)
  have hcard_fib : ∀ e ∈ U.image f,
      ({x ∈ U | f x = e}.card) = if e = f j₀ then 1 else 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    have hset : {y ∈ U | f y = f x} = ({x, d - x} : Finset (ZMod N)) := by
      ext y
      simp only [U, f, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, by ring⟩
    rw [hset]
    by_cases hxj : x = j₀
    · subst hxj
      have hite : (if f j₀ = f j₀ then (1 : ℕ) else 2) = 1 := by simp
      rw [hite, (hfix_iff j₀).mpr rfl]
      simp
    · have hne_e : f x ≠ f j₀ := by
        intro heq
        dsimp only [f] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxj h1
        · exact hxj (by linear_combination -h2 - hj₀)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_e)]
      have hdx : x ≠ d - x := fun h ↦ hxj ((hfix_iff x).mp h.symm)
      exact Finset.card_pair hdx
  rw [hcard_U, Finset.sum_congr rfl hcard_fib,
    ← Finset.add_sum_erase _ _ hfiber_j₀] at hsum
  have hhead : (if f j₀ = f j₀ then (1 : ℕ) else 2) = 1 := by simp
  rw [hhead] at hsum
  have herase : ∑ e ∈ (U.image f).erase (f j₀), (if e = f j₀ then 1 else 2) =
      2 * ((U.image f).card - 1) := by
    have hcongr : ∑ e ∈ (U.image f).erase (f j₀), (if e = f j₀ then 1 else 2) =
        ∑ _e ∈ (U.image f).erase (f j₀), 2 :=
      Finset.sum_congr rfl fun e he ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase he)
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_erase_of_mem hfiber_j₀]
  rw [herase] at hsum
  have hpos : 1 ≤ (U.image f).card := Finset.card_pos.mpr ⟨f j₀, hfiber_j₀⟩
  omega

/-- **Seoane-Sepúlveda's Cyclotomic Family**: for every $m \ge 1$ and $k \ge 0$,
the cyclotomic set $P_{(4m+1)(4k+3)} \setminus P_{4k+3}$ is all-even. -/
theorem isAllEven_cyclotomic_diff (m k : ℕ) (hm : 1 ≤ m) :
    IsAllEven (cycDiffSet (4 * m + 1) (4 * k + 3)) := by
  set q := 4 * m + 1
  set r := 4 * k + 3
  set N := q * r
  have : NeZero q := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  have : NeZero N := ⟨by dsimp only [N]; positivity⟩
  have hN3 : 3 ≤ N := by
    have : 5 * 3 ≤ q * r := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hcard : (cycDiffIndices q r).card = 4 * m * (4 * k + 3) := by
    have hc := card_cycDiffSet (q := q) (k := r)
    rw [cycDiffSet_def, card_cycSet] at hc
    have hq1 : q - 1 = 4 * m := by dsimp only [q]; omega
    rw [hq1] at hc
    exact hc
  have hEven : Even (cycDiffIndices q r).card := by
    rw [hcard]
    exact ⟨2 * m * (4 * k + 3), by ring⟩
  have hNe : (cycDiffIndices q r).Nonempty := by
    rw [← Finset.card_pos, hcard]
    positivity
  rw [cycDiffSet_def, isAllEven_cycSet_iff hN3 hEven hNe]
  intro d
  set S_all : Finset (Sym2 (ZMod N)) := (Finset.univ : Finset (ZMod N)).image fun x ↦ s(x, d - x)
  set S_keep : Finset (Sym2 (ZMod N)) :=
    (cycDiffIndices q r).image fun x ↦ s(x, d - x)
  set T : Finset (ZMod N) := subgonIndices q r
  set π : ZMod N →+* ZMod q := ZMod.castHom (dvd_mul_right q r) (ZMod q)
  have hN_odd : Odd N := by
    dsimp only [N, q, r]
    exact Odd.mul ⟨2 * m, by ring⟩ ⟨2 * k + 1, by ring⟩
  have hS_all_two : 2 * S_all.card = N + 1 := two_mul_card_sym2_sum_odd hN_odd d
  have hS_all_even : Even S_all.card := by
    have hN_mod : N + 1 = 4 * (4 * m * k + 3 * m + k + 1) := by
      dsimp only [N, q, r]; ring
    rw [hN_mod] at hS_all_two
    have hcard_eq : S_all.card = 2 * (4 * m * k + 3 * m + k + 1) := by omega
    exact ⟨4 * m * k + 3 * m + k + 1, by omega⟩
  have hS_keep_eq : S_keep = {e ∈ S_all | ¬ ∀ z ∈ e, z ∈ T} := by
    ext e
    simp only [S_keep, S_all, cycDiffIndices_def, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨x, hxT, rfl⟩
      refine ⟨⟨x, rfl⟩, fun hall ↦ hxT (hall x (Sym2.mem_mk_left x (d - x)))⟩
    · rintro ⟨⟨x, rfl⟩, hnot⟩
      push Not at hnot
      rcases hnot with ⟨z, hze, hzT⟩
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact ⟨z, hzT, rfl⟩
      · refine ⟨d - x, hzT, ?_⟩
        rw [Sym2.eq_iff]
        exact Or.inr ⟨rfl, by ring⟩
  by_cases hdiv : π d = 0
  · -- Case $4m + 1 \mid \ell$: elements of $T$ pair with each other under $x \mapsto d - x$.
    let φ : ZMod r → ZMod N := fun i ↦ ((q * i.val : ℕ) : ZMod N)
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have hvi : (φ i).val = q * i.val :=
        ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt i) (NeZero.pos q))
      have hvj : (φ j).val = q * j.val :=
        ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt j) (NeZero.pos q))
      have heq_val : q * i.val = q * j.val := by rw [← hvi, hij, hvj]
      exact ZMod.val_injective r (Nat.eq_of_mul_eq_mul_left (NeZero.pos q) heq_val)
    have hT_eq : T = Finset.univ.image φ := by
      ext x
      simp only [T, subgonIndices_def, Finset.mem_image, Finset.mem_range, Finset.mem_univ,
        true_and, φ]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(i : ZMod r), by rw [ZMod.val_natCast_of_lt hi]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, ZMod.val_lt i, rfl⟩
    have hd_mem : d ∈ T := (mem_subgonIndices_iff d).mpr hdiv
    rw [hT_eq, Finset.mem_image] at hd_mem
    rcases hd_mem with ⟨d₀, _, hd₀⟩
    have hφ_add : ∀ a b : ZMod r, φ (a + b) = φ a + φ b := by
      intro a b
      dsimp only [φ]
      rw [ZMod.val_add]
      obtain ⟨c, hc⟩ : ∃ c, a.val + b.val = (a.val + b.val) % r + r * c :=
        ⟨(a.val + b.val) / r, (Nat.mod_add_div (a.val + b.val) r).symm⟩
      have hmul : q * (a.val + b.val) = q * ((a.val + b.val) % r) + N * c := by
        dsimp only [N]; linear_combination q * hc
      have hcast : ((q * (a.val + b.val) : ℕ) : ZMod N) =
          ((q * ((a.val + b.val) % r) : ℕ) : ZMod N) := by
        rw [hmul, Nat.cast_add, Nat.cast_mul ((N : ℕ)) c, ZMod.natCast_self, zero_mul, add_zero]
      rw [← hcast, left_distrib, Nat.cast_add]
    have hφ_sub : ∀ i : ZMod r, d - φ i = φ (d₀ - i) := by
      intro i
      have := hφ_add i (d₀ - i)
      rw [add_sub_cancel, hd₀] at this
      linear_combination this
    set S_sub : Finset (Sym2 (ZMod N)) := {e ∈ S_all | ∀ z ∈ e, z ∈ T}
    have hS_sub_eq : S_sub =
        ((Finset.univ : Finset (ZMod r)).image fun i ↦ s(i, d₀ - i)).image (Sym2.map φ) := by
      ext e
      simp only [S_sub, S_all, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, rfl⟩, hall⟩
        have hxT : x ∈ T := hall x (Sym2.mem_mk_left x (d - x))
        rw [hT_eq, Finset.mem_image] at hxT
        rcases hxT with ⟨i, _, rfl⟩
        exact ⟨s(i, d₀ - i), ⟨i, rfl⟩, by rw [Sym2.map_mk, hφ_sub]⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [Sym2.map_mk, ← hφ_sub]
        refine ⟨⟨φ i, rfl⟩, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · rw [hT_eq]; exact Finset.mem_image_of_mem φ (Finset.mem_univ i)
        · rw [hφ_sub, hT_eq]; exact Finset.mem_image_of_mem φ (Finset.mem_univ (d₀ - i))
    have hS_sub_card : 2 * S_sub.card = r + 1 := by
      rw [hS_sub_eq, Finset.card_image_of_injective _ (Sym2.map.injective hφ_inj)]
      exact two_mul_card_sym2_sum_odd ⟨2 * k + 1, by dsimp only [r]; ring⟩ d₀
    have hS_sub_even : Even S_sub.card := by
      refine ⟨k + 1, ?_⟩
      dsimp only [r] at hS_sub_card
      omega
    have hpart := Finset.card_filter_add_card_filter_not
      (s := S_all) (fun e : Sym2 (ZMod N) ↦ ∀ z ∈ e, z ∈ T)
    change S_sub.card + {e ∈ S_all | ¬ ∀ z ∈ e, z ∈ T}.card = S_all.card at hpart
    rw [← hS_keep_eq] at hpart
    rcases hS_all_even with ⟨c₁, hc₁⟩
    rcases hS_sub_even with ⟨c₂, hc₂⟩
    exact ⟨c₁ - c₂, by omega⟩
  · -- Case $4m + 1 \nmid \ell$: no pair $\{x, d - x\}$ is contained in $T$.
    have hno_sub : ∀ x : ZMod N, ¬ (∀ z ∈ s(x, d - x), z ∈ T) := by
      intro x hall
      have hx : π x = 0 := (mem_subgonIndices_iff x).mp (hall x (Sym2.mem_mk_left x (d - x)))
      have hdx : π (d - x) = 0 :=
        (mem_subgonIndices_iff (d - x)).mp (hall (d - x) (Sym2.mem_mk_right x (d - x)))
      rw [map_sub, hx, sub_zero] at hdx
      exact hdiv hdx
    have heq_all : S_keep = S_all := by
      rw [hS_keep_eq]
      apply Finset.filter_true_of_mem
      intro e he
      rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
      exact hno_sub x
    rwa [heq_all]

/-- **Seoane-Sepúlveda's 12-point planar example (`fig:paco-example`)**: the regular $15$-gon with
an inscribed equilateral triangle removed ($P_{15} \setminus P_3$) is all-even. -/
theorem isAllEven_paco_15_minus_3 : IsAllEven (cycDiffSet 5 3) :=
  isAllEven_cyclotomic_diff 1 0 le_rfl

/-- Binary-string representation `011110111101111` of Seoane-Sepúlveda's example
$P_{15} \setminus P_3$. -/
def paco15Bits : Fin 15 → Bool :=
  ![false, true, true, true, true, false, true, true, true, true, false, true, true, true, true]

/-- Definitional unfolding of `paco15Bits`. -/
theorem paco15Bits_def :
    paco15Bits =
      ![false, true, true, true, true, false, true, true, true, true,
        false, true, true, true, true] := by
  rfl

/-- `cycSetOfBits paco15Bits` coincides with `cycDiffSet 5 3` ($P_{15} \setminus P_3$) and is
all-even. -/
theorem cycSetOfBits_paco15Bits_eq : cycSetOfBits paco15Bits = cycDiffSet 5 3 := by
  have hbits : bitIndices paco15Bits = cycDiffIndices 5 3 := by
    ext x
    rw [bitIndices_def, cycDiffIndices_def, subgonIndices_def]
    revert x
    decide
  rw [cycSetOfBits_def, cycDiffSet_def, hbits]

theorem isAllEven_cycSetOfBits_paco15Bits : IsAllEven (cycSetOfBits paco15Bits) := by
  rw [cycSetOfBits_paco15Bits_eq]
  exact isAllEven_paco_15_minus_3

end CyclotomicDiffFamily

/-! ### Repetition Construction (`lem_repeat_binary`) -/

section RepetitionConstruction

/-- The $r$-fold cyclic repetition $\{i + j m \mid i \in S,\, 0 \le j < r\} \subseteq
\mathrm{ZMod}\,(m \cdot r)$ of an index set $S \subseteq \mathrm{ZMod}\,m$. -/
def repeatCyclicIndices (m r : ℕ) [NeZero m] [NeZero r] (S : Finset (ZMod m)) :
    Finset (ZMod (m * r)) :=
  have : NeZero (m * r) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne r)⟩
  (S ×ˢ Finset.range r).image fun ij : ZMod m × ℕ ↦
    ((ij.1.val + ij.2 * m : ℕ) : ZMod (m * r))

/-- Definitional unfolding of `repeatCyclicIndices`. -/
theorem repeatCyclicIndices_def (m r : ℕ) [NeZero m] [NeZero r] (S : Finset (ZMod m)) :
    repeatCyclicIndices m r S =
      (have : NeZero (m * r) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne r)⟩
       (S ×ˢ Finset.range r).image fun ij : ZMod m × ℕ ↦
         ((ij.1.val + ij.2 * m : ℕ) : ZMod (m * r))) := by
  rfl

/-- Membership in `repeatCyclicIndices m r S` is equivalent to projecting into $S$ modulo $m$. -/
theorem mem_repeatCyclicIndices_iff {m r : ℕ} [NeZero m] [NeZero r] {S : Finset (ZMod m)}
    (x : ZMod (m * r)) :
    x ∈ repeatCyclicIndices m r S ↔
      ZMod.castHom (dvd_mul_right m r) (ZMod m) x ∈ S := by
  have : NeZero (m * r) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne r)⟩
  rw [repeatCyclicIndices_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    rw [Finset.mem_product] at hij
    have hproj : ZMod.castHom (dvd_mul_right m r) (ZMod m)
        (((i.val + j * m : ℕ) : ZMod (m * r))) = i := by
      simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast,
        ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
    rw [hproj]
    exact hij.1
  · intro hx
    set i : ZMod m := ZMod.castHom (dvd_mul_right m r) (ZMod m) x
    have hi_val : i.val = x.val % m := by
      have hcast : (i : ZMod m) = ((x.val : ℕ) : ZMod m) := by
        dsimp only [i]
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        simp
      rw [hcast, ZMod.val_natCast]
    refine ⟨(i, x.val / m), Finset.mem_product.mpr ⟨hx, ?_⟩, ?_⟩
    · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (NeZero.pos m)]
      exact (ZMod.val_lt x).trans_eq (mul_comm m r)
    · dsimp only
      rw [hi_val, mul_comm (x.val / m) m, Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- The $r$-fold concatenation $v^r : \mathrm{Fin}\,(m \cdot r) \to \mathrm{Bool}$ of a binary
word $v : \mathrm{Fin}\,m \to \mathrm{Bool}$. -/
def repeatBits {m : ℕ} [NeZero m] (r : ℕ) (v : Fin m → Bool) :
    Fin (m * r) → Bool :=
  fun idx ↦ v ⟨idx.1 % m, Nat.mod_lt idx.1 (NeZero.pos m)⟩

/-- Definitional unfolding of `repeatBits`. -/
theorem repeatBits_def {m : ℕ} [NeZero m] (r : ℕ) (v : Fin m → Bool) :
    repeatBits r v = fun idx ↦ v ⟨idx.1 % m, Nat.mod_lt idx.1 (NeZero.pos m)⟩ := by
  rfl

/-- `bitIndices (repeatBits r v)` equals `repeatCyclicIndices m r (bitIndices v)`. -/
theorem bitIndices_repeatBits {m r : ℕ} [NeZero m] [NeZero r]
    (v : Fin m → Bool) :
    bitIndices (repeatBits r v) = repeatCyclicIndices m r (bitIndices v) := by
  have : NeZero (m * r) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne r)⟩
  ext x
  rw [mem_repeatCyclicIndices_iff]
  have hmem_bit : ∀ {N : ℕ} [NeZero N] (w : Fin N → Bool) (y : ZMod N),
      y ∈ bitIndices w ↔ w ⟨y.val, ZMod.val_lt y⟩ = true := by
    intro N _ w y
    rw [bitIndices_def, Finset.mem_image]
    constructor
    · rintro ⟨idx, hidx, rfl⟩
      rw [Finset.mem_filter] at hidx
      have hval : ((idx.1 : ℕ) : ZMod N).val = idx.1 := ZMod.val_natCast_of_lt idx.2
      have hfin : (⟨((idx.1 : ℕ) : ZMod N).val, ZMod.val_lt _⟩ : Fin N) = idx :=
        Fin.ext hval
      rw [hfin]
      exact hidx.2
    · intro hy
      exact ⟨⟨y.val, ZMod.val_lt y⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, ZMod.natCast_zmod_val y⟩
  rw [hmem_bit, hmem_bit, repeatBits_def]
  have hval_proj : (ZMod.castHom (dvd_mul_right m r) (ZMod m) x).val = x.val % m := by
    have hcast : ZMod.castHom (dvd_mul_right m r) (ZMod m) x = ((x.val : ℕ) : ZMod m) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      simp
    rw [hcast, ZMod.val_natCast]
  have hfin : (⟨x.val % m, Nat.mod_lt x.val (NeZero.pos m)⟩ : Fin m) =
      ⟨(ZMod.castHom (dvd_mul_right m r) (ZMod m) x).val, ZMod.val_lt _⟩ :=
    Fin.ext hval_proj.symm
  dsimp only
  rw [hfin]

/-- `cycSetOfBits (repeatBits r v)` equals
`cycSet (m * r) (repeatCyclicIndices m r (bitIndices v))`. -/
theorem cycSetOfBits_repeatBits {m r : ℕ} [NeZero m] [NeZero r]
    (v : Fin m → Bool) :
    cycSetOfBits (repeatBits r v) =
      cycSet (m * r) (repeatCyclicIndices m r (bitIndices v)) := by
  rw [cycSetOfBits_def, bitIndices_repeatBits]

/-- Cardinality of `repeatCyclicIndices m r S` is $r \cdot |S|$. -/
theorem card_repeatCyclicIndices {m r : ℕ} [NeZero m] [NeZero r] (S : Finset (ZMod m)) :
    (repeatCyclicIndices m r S).card = S.card * r := by
  have : NeZero (m * r) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne r)⟩
  rw [repeatCyclicIndices_def, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hij
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
  dsimp only at hij
  have hlt₁ : i₁.val + j₁ * m < m * r := by
    have := ZMod.val_lt i₁
    nlinarith [h₁.2]
  have hlt₂ : i₂.val + j₂ * m < m * r := by
    have := ZMod.val_lt i₂
    nlinarith [h₂.2]
  have heq : i₁.val + j₁ * m = i₂.val + j₂ * m := by
    have hv₁ := ZMod.val_natCast_of_lt hlt₁
    have hv₂ := ZMod.val_natCast_of_lt hlt₂
    rw [← hv₁, hij, hv₂]
  have hmod : (i₁.val + j₁ * m) % m = (i₂.val + j₂ * m) % m := congrArg (· % m) heq
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (ZMod.val_lt i₁), Nat.mod_eq_of_lt (ZMod.val_lt i₂)] at hmod
  have hi_eq : i₁ = i₂ := ZMod.val_injective m hmod
  subst hi_eq
  have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right (NeZero.pos m) (Nat.add_left_cancel heq)
  subst hj_eq
  rfl

/-- Helper: every fiber of the reduction map
$\overline{\tau} : T_\ell \to S_{\ell \bmod m}$ for $n = m (4k + 1)$ has odd cardinality
($2k + 1$ on diagonal pairs and $4k + 1$ on non-diagonal pairs). -/
private theorem odd_card_sym2_fiber_repeat {m : ℕ} [NeZero m] (k : ℕ)
    [NeZero (m * (4 * k + 1))]
    (d : ZMod (m * (4 * k + 1))) (σ : Sym2 (ZMod m))
    (hσ : σ ∈ (Finset.univ : Finset (ZMod m)).image
      fun x ↦ s(x, ZMod.castHom (dvd_mul_right m (4 * k + 1)) (ZMod m) d - x)) :
    Odd ({τ ∈ (Finset.univ : Finset (ZMod (m * (4 * k + 1)))).image (fun x ↦ s(x, d - x)) |
      Sym2.map (ZMod.castHom (dvd_mul_right m (4 * k + 1)) (ZMod m)) τ = σ}.card) := by
  have : NeZero (4 * k + 1) := ⟨by omega⟩
  let π : ZMod (m * (4 * k + 1)) →+* ZMod m := ZMod.castHom (dvd_mul_right m (4 * k + 1)) (ZMod m)
  let d' : ZMod m := π d
  let T_d : Finset (Sym2 (ZMod (m * (4 * k + 1)))) :=
    (Finset.univ : Finset (ZMod (m * (4 * k + 1)))).image fun x ↦ s(x, d - x)
  let F_σ : Finset (Sym2 (ZMod (m * (4 * k + 1)))) := {τ ∈ T_d | Sym2.map π τ = σ}
  change Odd F_σ.card
  rcases Finset.mem_image.mp hσ with ⟨x₀, _, rfl⟩
  let X_σ : Finset (ZMod (m * (4 * k + 1))) :=
    {x ∈ (Finset.univ : Finset (ZMod (m * (4 * k + 1)))) | s(π x, d' - π x) = s(x₀, d' - x₀)}
  have hπ_lift : ∀ a : ZMod m,
      ({x ∈ (Finset.univ : Finset (ZMod (m * (4 * k + 1)))) | π x = a}.card) = 4 * k + 1 := by
    intro a
    have heq : {x ∈ (Finset.univ : Finset (ZMod (m * (4 * k + 1)))) | π x = a} =
        repeatCyclicIndices m (4 * k + 1) ({a} : Finset (ZMod m)) := by
      ext x
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ x),
        mem_repeatCyclicIndices_iff, Finset.mem_singleton]
    rw [heq, card_repeatCyclicIndices, Finset.card_singleton, one_mul]
  have hsurj_F : X_σ.image (fun x ↦ s(x, d - x)) = F_σ := by
    ext τ
    simp only [X_σ, F_σ, T_d, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, ?_⟩
      rw [Sym2.map_mk, map_sub]
      exact hx
    · rintro ⟨⟨x, rfl⟩, hmap⟩
      refine ⟨x, ?_, rfl⟩
      rw [Sym2.map_mk, map_sub] at hmap
      exact hmap
  by_cases hdiag : x₀ = d' - x₀
  · have hX_eq : X_σ = {x ∈ (Finset.univ : Finset (ZMod (m * (4 * k + 1)))) | π x = x₀} := by
      ext x
      simp only [X_σ, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hdiag, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hx; rw [hx]; exact Or.inl ⟨rfl, hdiag.symm⟩
    have hX_card : X_σ.card = 4 * k + 1 := by rw [hX_eq, hπ_lift x₀]
    have hfix_unique : ∃! z : ZMod (m * (4 * k + 1)), z ∈ X_σ ∧ d - z = z := by
      have hker : π (d - 2 * ((x₀.val : ℕ) : ZMod (m * (4 * k + 1)))) = 0 := by
        rw [map_sub, map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val]
        change d' - 2 * x₀ = 0
        linear_combination -hdiag
      have hmem_sub : d - 2 * ((x₀.val : ℕ) : ZMod (m * (4 * k + 1))) ∈
          subgonIndices m (4 * k + 1) :=
        (mem_subgonIndices_iff _).mpr hker
      rw [subgonIndices_def, Finset.mem_image] at hmem_sub
      rcases hmem_sub with ⟨c, hc_lt, hc_eq⟩
      rw [Finset.mem_range] at hc_lt
      obtain ⟨u₂, hu₂⟩ : IsUnit ((2 : ℕ) : ZMod (4 * k + 1)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact Nat.coprime_two_left.mpr ⟨2 * k, by ring⟩
      have hu₂' : (u₂ : ZMod (4 * k + 1)) = 2 := by simpa using hu₂
      let j₀ : ZMod (4 * k + 1) := ↑u₂⁻¹ * (c : ZMod (4 * k + 1))
      have hj₀ : 2 * j₀ = (c : ZMod (4 * k + 1)) := by
        change 2 * (↑u₂⁻¹ * (c : ZMod (4 * k + 1))) = (c : ZMod (4 * k + 1))
        rw [← mul_assoc, ← hu₂', Units.mul_inv, one_mul]
      let z₀ : ZMod (m * (4 * k + 1)) := ((x₀.val + j₀.val * m : ℕ) : ZMod (m * (4 * k + 1)))
      have hz₀_X : z₀ ∈ X_σ := by
        rw [hX_eq, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [z₀, π]
        simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast,
          ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
      have hz₀_fix : d - z₀ = z₀ := by
        have h2j : (2 * j₀.val) % (4 * k + 1) = c := by
          have hv : (2 * j₀).val = (c : ZMod (4 * k + 1)).val := congrArg ZMod.val hj₀
          have h2eq : (2 : ZMod (4 * k + 1)) * j₀ = ((2 * j₀.val : ℕ) : ZMod (4 * k + 1)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [h2eq, ZMod.val_natCast, ZMod.val_natCast_of_lt hc_lt] at hv
          exact hv
        obtain ⟨q_div, hq_div⟩ : ∃ q_div, 2 * j₀.val = c + (4 * k + 1) * q_div :=
          ⟨(2 * j₀.val) / (4 * k + 1),
            by rw [← h2j]; exact (Nat.mod_add_div (2 * j₀.val) (4 * k + 1)).symm⟩
        have hm_mul : (2 * j₀.val) * m = m * c + (m * (4 * k + 1)) * q_div := by
          linear_combination m * hq_div
        have h2z₀ : 2 * z₀ =
            2 * ((x₀.val : ℕ) : ZMod (m * (4 * k + 1))) +
              ((m * c : ℕ) : ZMod (m * (4 * k + 1))) := by
          dsimp only [z₀]
          have hcast : (((2 * j₀.val) * m : ℕ) : ZMod (m * (4 * k + 1))) =
              ((m * c : ℕ) : ZMod (m * (4 * k + 1))) := by
            rw [hm_mul, Nat.cast_add, Nat.cast_mul (m * (4 * k + 1)) q_div, ZMod.natCast_self,
              zero_mul, add_zero]
          calc (2 : ZMod (m * (4 * k + 1))) * ((x₀.val + j₀.val * m : ℕ) : ZMod (m * (4 * k + 1)))
              = 2 * ((x₀.val : ℕ) : ZMod (m * (4 * k + 1))) +
                  (((2 * j₀.val) * m : ℕ) : ZMod (m * (4 * k + 1))) := by
                push_cast; ring
            _ = 2 * ((x₀.val : ℕ) : ZMod (m * (4 * k + 1))) +
                  ((m * c : ℕ) : ZMod (m * (4 * k + 1))) := by rw [hcast]
        rw [hc_eq] at h2z₀
        linear_combination -h2z₀
      refine ⟨z₀, ⟨hz₀_X, hz₀_fix⟩, fun z ⟨hzX, hzfix⟩ ↦ ?_⟩
      rw [hX_eq, Finset.mem_filter] at hzX
      have hdiff_ker : π (z - z₀) = 0 := by
        rw [map_sub, hzX.2]
        rw [hX_eq, Finset.mem_filter] at hz₀_X
        rw [hz₀_X.2, sub_self]
      have hmem_T : z - z₀ ∈ subgonIndices m (4 * k + 1) :=
        (mem_subgonIndices_iff _).mpr hdiff_ker
      rw [subgonIndices_def, Finset.mem_image] at hmem_T
      rcases hmem_T with ⟨t, ht_lt, ht_eq⟩
      rw [Finset.mem_range] at ht_lt
      have h2diff : (2 : ZMod (m * (4 * k + 1))) * (z - z₀) = 0 := by
        linear_combination -hzfix + hz₀_fix
      rw [← ht_eq] at h2diff
      have h2t_cast : ((m * ((2 * t) % (4 * k + 1)) : ℕ) : ZMod (m * (4 * k + 1))) = 0 := by
        obtain ⟨q_div, hq_div⟩ : ∃ q_div, 2 * t = (2 * t) % (4 * k + 1) + (4 * k + 1) * q_div :=
          ⟨(2 * t) / (4 * k + 1), (Nat.mod_add_div (2 * t) (4 * k + 1)).symm⟩
        have hm_t : m * (2 * t) = m * ((2 * t) % (4 * k + 1)) + (m * (4 * k + 1)) * q_div := by
          linear_combination m * hq_div
        have h1 : ((m * (2 * t) : ℕ) : ZMod (m * (4 * k + 1))) =
            (2 : ZMod (m * (4 * k + 1))) * ((m * t : ℕ) : ZMod (m * (4 * k + 1))) := by
          push_cast; ring
        have h2 : ((m * (2 * t) : ℕ) : ZMod (m * (4 * k + 1))) =
            ((m * ((2 * t) % (4 * k + 1)) : ℕ) : ZMod (m * (4 * k + 1))) := by
          rw [hm_t, Nat.cast_add, Nat.cast_mul (m * (4 * k + 1)) q_div, ZMod.natCast_self,
            zero_mul, add_zero]
        rw [← h2, h1, h2diff]
      have hlt_mod : m * ((2 * t) % (4 * k + 1)) < m * (4 * k + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by omega)) (NeZero.pos m)
      have hval0 : m * ((2 * t) % (4 * k + 1)) = 0 := by
        have hv := ZMod.val_natCast_of_lt hlt_mod
        rw [h2t_cast, ZMod.val_zero] at hv
        exact hv.symm
      have hmod0 : (2 * t) % (4 * k + 1) = 0 := (mul_eq_zero.mp hval0).resolve_left (NeZero.ne m)
      have h2t_zmod : (2 : ZMod (4 * k + 1)) * (t : ZMod (4 * k + 1)) = 0 := by
        have hc0 : (((2 * t : ℕ) : ZMod (4 * k + 1))) = 0 :=
          (ZMod.natCast_eq_zero_iff (2 * t) (4 * k + 1)).mpr (Nat.dvd_of_mod_eq_zero hmod0)
        simpa using hc0
      rw [← hu₂', Units.mul_right_eq_zero] at h2t_zmod
      have ht0 : t = 0 := by
        have hv := ZMod.val_natCast_of_lt ht_lt
        rw [h2t_zmod, ZMod.val_zero] at hv
        exact hv.symm
      subst ht0
      simp only [mul_zero, Nat.cast_zero] at ht_eq
      exact sub_eq_zero.mp ht_eq.symm
    obtain ⟨z₁, ⟨hz₁_X, hz₁_fix⟩, hz₁_uniq⟩ := hfix_unique
    let g : ZMod (m * (4 * k + 1)) → Sym2 (ZMod (m * (4 * k + 1))) := fun x ↦ s(x, d - x)
    have hsum := Finset.card_eq_sum_card_image g X_σ
    rw [hsurj_F, hX_card] at hsum
    have hgz₁ : g z₁ ∈ F_σ := by
      rw [← hsurj_F]
      exact Finset.mem_image_of_mem g hz₁_X
    have hfib_card : ∀ τ ∈ F_σ,
        ({x ∈ X_σ | g x = τ}.card) = if τ = g z₁ then 1 else 2 := by
      intro τ hτ
      rw [← hsurj_F] at hτ
      rcases Finset.mem_image.mp hτ with ⟨x, hxX, rfl⟩
      have hdx_X : d - x ∈ X_σ := by
        rw [hX_eq, Finset.mem_filter] at hxX ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_sub, hxX.2]
        exact hdiag.symm
      have hset : {y ∈ X_σ | g y = g x} = ({x, d - x} : Finset (ZMod (m * (4 * k + 1)))) := by
        ext y
        simp only [g, Finset.mem_filter, Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact Or.inl h1
          · exact Or.inr h1
        · rintro (rfl | rfl)
          · exact ⟨hxX, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hdx_X, Or.inr ⟨rfl, by ring⟩⟩
      rw [hset]
      by_cases hxz : x = z₁
      · subst hxz
        have hite : (if g x = g x then (1 : ℕ) else 2) = 1 := by simp
        rw [hite, hz₁_fix]
        simp
      · have hne_g : g x ≠ g z₁ := by
          intro heq
          dsimp only [g] at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hxz h1
          · exact hxz (by linear_combination -h2 + hz₁_fix)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_g)]
        have hdx : x ≠ d - x := fun h ↦ hxz (hz₁_uniq x ⟨hxX, h.symm⟩)
        exact Finset.card_pair hdx
    rw [Finset.sum_congr rfl hfib_card, ← Finset.add_sum_erase _ _ hgz₁] at hsum
    have hhead : (if g z₁ = g z₁ then (1 : ℕ) else 2) = 1 := by simp
    rw [hhead] at hsum
    have herase : ∑ τ ∈ F_σ.erase (g z₁), (if τ = g z₁ then 1 else 2) = 2 * (F_σ.card - 1) := by
      have hcongr : ∑ τ ∈ F_σ.erase (g z₁), (if τ = g z₁ then 1 else 2) =
          ∑ _τ ∈ F_σ.erase (g z₁), 2 :=
        Finset.sum_congr rfl fun τ hτ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hτ)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_erase_of_mem hgz₁]
    rw [herase] at hsum
    have hpos : 1 ≤ F_σ.card := Finset.card_pos.mpr ⟨g z₁, hgz₁⟩
    have hcard_F : F_σ.card = 2 * k + 1 := by omega
    rw [hcard_F]
    exact ⟨k, by ring⟩
  · let L : Finset (ZMod (m * (4 * k + 1))) :=
      {x ∈ (Finset.univ : Finset (ZMod (m * (4 * k + 1)))) | π x = x₀}
    have hbij : ∀ τ ∈ F_σ, ∃! x, x ∈ L ∧ s(x, d - x) = τ := by
      intro τ hτ
      rw [← hsurj_F] at hτ
      rcases Finset.mem_image.mp hτ with ⟨y, hyX, rfl⟩
      simp only [X_σ, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff] at hyX
      rcases hyX with ⟨hy1, _⟩ | ⟨hy1, _⟩
      · refine ⟨y, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩, rfl⟩, ?_⟩
        rintro z ⟨hzL, hzeq⟩
        rw [Finset.mem_filter] at hzL
        rw [Sym2.eq_iff] at hzeq
        rcases hzeq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exfalso
          apply hdiag
          calc x₀ = π z := hzL.2.symm
            _ = π (d - y) := by rw [h1]
            _ = d' - x₀ := by rw [map_sub, hy1]
      · refine ⟨d - y, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [map_sub, hy1]; ring
        · rw [Sym2.eq_iff]; exact Or.inr ⟨rfl, by ring⟩
        · rintro z ⟨hzL, hzeq⟩
          rw [Finset.mem_filter] at hzL
          rw [Sym2.eq_iff] at hzeq
          rcases hzeq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exfalso
            apply hdiag
            calc x₀ = π z := hzL.2.symm
              _ = d' - x₀ := by rw [h1, hy1]
          · exact h1
    have hF_eq : F_σ = L.image (fun x ↦ s(x, d - x)) := by
      ext τ
      rw [Finset.mem_image]
      constructor
      · intro hτ
        obtain ⟨x, ⟨hxL, rfl⟩, _⟩ := hbij τ hτ
        exact ⟨x, hxL, rfl⟩
      · rintro ⟨x, hxL, rfl⟩
        rw [← hsurj_F]
        apply Finset.mem_image_of_mem
        rw [Finset.mem_filter] at hxL ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hxL.2]
    have hinj_L : Set.InjOn (fun x : ZMod (m * (4 * k + 1)) ↦ s(x, d - x)) (L : Set _) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      have hτ : s(x, d - x) ∈ F_σ := by
        rw [hF_eq]; exact Finset.mem_image_of_mem _ hx
      obtain ⟨z, _, hz_uniq⟩ := hbij (s(x, d - x)) hτ
      have hxy' : s(y, d - y) = s(x, d - x) := hxy.symm
      exact (hz_uniq x ⟨hx, rfl⟩).trans (hz_uniq y ⟨hy, hxy'⟩).symm
    have hcard_F : F_σ.card = 4 * k + 1 := by
      rw [hF_eq, Finset.card_image_of_injOn hinj_L]
      exact hπ_lift x₀
    rw [hcard_F]
    exact ⟨2 * k, by ring⟩

/-- **Cyclotomic Repetition**: for any all-even cyclotomic set
$A = \{p_i \mid i \in S\} \subseteq P_m$, its $(4k + 1)$-fold cyclic repetition
$B \subseteq P_{m(4k+1)}$ is all-even for every $k \ge 0$. -/
theorem isAllEven_repeat_cyclic {m : ℕ} [NeZero m] {S : Finset (ZMod m)}
    (hS : IsAllEven (cycSet m S)) (k : ℕ) [NeZero (4 * k + 1)] :
    IsAllEven (cycSet (m * (4 * k + 1)) (repeatCyclicIndices m (4 * k + 1) S)) := by
  have hm : 3 ≤ m := by
    have h4 := four_le_card_of_isAllEven hS
    rw [card_cycSet] at h4
    have hle : S.card ≤ m := by simpa using S.card_le_univ
    omega
  have : NeZero (m * (4 * k + 1)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (by omega)⟩
  have hn3 : 3 ≤ m * (4 * k + 1) := by
    have : m * 1 ≤ m * (4 * k + 1) := Nat.mul_le_mul_left m (by omega)
    omega
  have hS_even : Even S.card := by
    have := isAllEven_even_card (by omega) hS
    rwa [card_cycSet] at this
  have hS_ne : S.Nonempty := cycSet_nonempty_iff.mp hS.nonempty
  have hB_even : Even (repeatCyclicIndices m (4 * k + 1) S).card := by
    rw [card_repeatCyclicIndices]
    rcases hS_even with ⟨c, hc⟩
    exact ⟨c * (4 * k + 1), by rw [hc]; ring⟩
  have hB_ne : (repeatCyclicIndices m (4 * k + 1) S).Nonempty := by
    rw [← Finset.card_pos, card_repeatCyclicIndices]
    have : 0 < S.card := Finset.card_pos.mpr hS_ne
    positivity
  have hBase := (isAllEven_cycSet_iff hm hS_even hS_ne).mp hS
  rw [isAllEven_cycSet_iff hn3 hB_even hB_ne]
  intro d
  let π : ZMod (m * (4 * k + 1)) →+* ZMod m := ZMod.castHom (dvd_mul_right m (4 * k + 1)) (ZMod m)
  let d' : ZMod m := π d
  let I_b : Finset (ZMod (m * (4 * k + 1))) := repeatCyclicIndices m (4 * k + 1) S
  let B_hit : Finset (Sym2 (ZMod (m * (4 * k + 1)))) := I_b.image fun x ↦ s(x, d - x)
  let A_hit : Finset (Sym2 (ZMod m)) := S.image fun x ↦ s(x, d' - x)
  let T_d : Finset (Sym2 (ZMod (m * (4 * k + 1)))) :=
    (Finset.univ : Finset (ZMod (m * (4 * k + 1)))).image fun x ↦ s(x, d - x)
  change Even B_hit.card
  have hpreimage_eq : ∀ σ ∈ A_hit,
      {τ ∈ B_hit | Sym2.map π τ = σ} = {τ ∈ T_d | Sym2.map π τ = σ} := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨i₀, hi₀S, rfl⟩
    ext τ
    simp only [B_hit, T_d, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, _, rfl⟩, hmap⟩
      exact ⟨⟨x, rfl⟩, hmap⟩
    · rintro ⟨⟨x, rfl⟩, hmap⟩
      refine ⟨?_, hmap⟩
      rw [Sym2.map_mk, map_sub, Sym2.eq_iff] at hmap
      rcases hmap with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨x, (mem_repeatCyclicIndices_iff x).mpr (h1 ▸ hi₀S), rfl⟩
      · refine ⟨d - x, (mem_repeatCyclicIndices_iff (d - x)).mpr ?_, ?_⟩
        · rw [map_sub]; exact h2 ▸ hi₀S
        · rw [Sym2.eq_iff]; exact Or.inr ⟨rfl, by ring⟩
  have himg_eq : B_hit.image (Sym2.map π) = A_hit := by
    ext σ
    rw [Finset.mem_image]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      rcases Finset.mem_image.mp hτ with ⟨x, hx, rfl⟩
      rw [Sym2.map_mk, map_sub]
      exact Finset.mem_image_of_mem _ ((mem_repeatCyclicIndices_iff x).mp hx)
    · intro hσ
      have hσ_univ : σ ∈ (Finset.univ : Finset (ZMod m)).image (fun x ↦ s(x, d' - x)) := by
        rcases Finset.mem_image.mp hσ with ⟨i₀, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
      obtain ⟨c, hc⟩ := odd_card_sym2_fiber_repeat k d σ hσ_univ
      have hpos : 0 < ({τ ∈ T_d | Sym2.map π τ = σ}.card) := by
        rw [hc]; omega
      rw [← hpreimage_eq σ hσ, Finset.card_pos] at hpos
      rcases hpos with ⟨τ, hτ⟩
      rw [Finset.mem_filter] at hτ
      exact ⟨τ, hτ.1, hτ.2⟩
  have hsum := Finset.card_eq_sum_card_image (Sym2.map π) B_hit
  rw [himg_eq] at hsum
  have hmod2 : ∀ σ ∈ A_hit, ({τ ∈ B_hit | Sym2.map π τ = σ}.card) % 2 = 1 := by
    intro σ hσ
    rw [hpreimage_eq σ hσ]
    have hσ_univ : σ ∈ (Finset.univ : Finset (ZMod m)).image (fun x ↦ s(x, d' - x)) := by
      rcases Finset.mem_image.mp hσ with ⟨i₀, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
    obtain ⟨c, hc⟩ := odd_card_sym2_fiber_repeat k d σ hσ_univ
    rw [hc]; omega
  have hsum_mod : B_hit.card % 2 = (∑ _σ ∈ A_hit, 1) % 2 := by
    rw [hsum, Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl hmod2
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum_mod
  obtain ⟨c, hc⟩ := hBase d'
  have hA_mod : A_hit.card % 2 = 0 := by
    rw [hc]; omega
  rw [hA_mod] at hsum_mod
  exact Nat.even_iff.mpr hsum_mod

/-- If $v : \mathrm{Fin}\,m \to \mathrm{Bool}$ encodes an all-even cyclotomic set, then
$v^{4k+1}$ encodes an all-even cyclotomic set for every $k \ge 0$. -/
theorem isAllEven_cycSetOfBits_repeatBits {m : ℕ} [NeZero m]
    (v : Fin m → Bool) (hv : IsAllEven (cycSetOfBits v)) (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) v)) := by
  have : NeZero (4 * k + 1) := ⟨by omega⟩
  rw [cycSetOfBits_repeatBits]
  rw [cycSetOfBits_def] at hv
  exact isAllEven_repeat_cyclic hv k

end RepetitionConstruction

end Papers.arxiv_2610_38864

