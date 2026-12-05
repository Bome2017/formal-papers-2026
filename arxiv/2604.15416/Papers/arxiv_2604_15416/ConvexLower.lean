module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou,
   Tong Zhang, "StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large
   Language Models", arXiv:2604.15416 (v2), https://arxiv.org/abs/2604.15416. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15416.Defs
public import PaperLib.Optimization.OnlineConvex.LinearLowerBound

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Online Convex Optimization Lower Bounds

Formalization of the online linear and convex optimization lower bounds for `arXiv:2604.15416v2`
(*StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large Language Models*),
established via `PaperLib.Optimization.OnlineConvex.LinearLowerBound`.

## Main declarations

- `boxAround`, `boxAround_def`, `mem_boxAround_iff`, `boxAround_zero_eq_boxBall`,
  `isConvexDomain_boxAround`, `isConvexDomain_boxBall`: shifted hypercube domains `x₀ + [-r, r]^d`
  and verification of Assumption 1 (`IsConvexDomain`).
- `lem_olo_lower_bound`, `lem_olo_lower_bound_deterministic`: `EuclideanSpace ℝ (Fin d)`
  instantiations of `Optimization.olo_expected_regret_lower_bound_compact` and
  `Optimization.olo_deterministic_regret_lower_bound_compact` (`lem:olo-lower-bound`).
- `thm_oco_lower_bound`, `thm_oco_lower_bound_of_isBounded`, `thm_oco_lower_bound_deterministic`:
  repaired coordinate-wise hypercube regret lower bounds (`thm:oco-lower-bound`) for causal
  algorithms without assuming coordinate decoupling.
- `thm_lower_bound`, `thm_lower_bound_of_mem`, `thm_lower_bound_deterministic`: main OCO lower
  bound (`thm:lower-bound`) for comparator and worst-case regret on `boxBall (DInf / 2)`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2604.15416v2`):
- Section 2.3 (`arxiv.tex:166-172`): `\label{thm:lower-bound}`.
- Appendix C.3 (`arxiv.tex:1353-1386`): `\label{lem:olo-lower-bound}` and
  `\label{thm:oco-lower-bound}`.

## Formalization notes

In `thm:oco-lower-bound` (`arxiv.tex:1366-1371`), the preprint states the domain hypothesis as
"contained within a hypercube of side length `D_∞`" instead of containing a translated hypercube
of side length `D_∞`, and omits the expectation around `Regret_T(x)` for randomized algorithms.
The formalizations below state the faithfully repaired theorems requiring
`boxAround x₀ (DInf / 2) ⊆ X` and expected regret for randomized causal algorithms (alongside
deterministic specializations), proved directly via joint Rademacher signs without assuming that
`play` decouples across coordinates. See `Papers/arxiv-2604.15416/README.md#formalization-notes`
for details and the counterexample reference.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2604_15416

/-! ### Shifted hypercube domain (`boxAround`) -/

section BoxAround

/-- Shifted coordinatewise `ℓ_∞` box `{x | ∀ i, |x i - x₀ i| ≤ r}` in
`EuclideanSpace ℝ (Fin d)`. -/
def boxAround {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i - x₀ i| ≤ r}

theorem boxAround_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    boxAround x₀ r = {x | ∀ i : Fin d, |x i - x₀ i| ≤ r} := by
  rfl

@[simp]
theorem mem_boxAround_iff {d : ℕ} {x₀ x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    x ∈ boxAround x₀ r ↔ ∀ i : Fin d, |x i - x₀ i| ≤ r := by
  rfl

theorem center_mem_boxAround {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    x₀ ∈ boxAround x₀ r := by
  intro i
  simpa using hr

theorem nonempty_boxAround {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (boxAround x₀ r).Nonempty :=
  ⟨x₀, center_mem_boxAround x₀ hr⟩

theorem boxAround_zero_eq_boxBall {d : ℕ} (r : ℝ) :
    boxAround (0 : EuclideanSpace ℝ (Fin d)) r = boxBall r := by
  ext x
  simp [mem_boxBall_iff]

theorem boxAround_eq_lpBall {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    boxAround x₀ r = lpBall ⊤ x₀ r := by
  ext x
  rw [mem_boxAround_iff, mem_lpBall_iff, lpNorm_top_le_iff hr]
  simp only [PiLp.sub_apply]

theorem isClosed_boxAround {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsClosed (boxAround x₀ r) := by
  have heq : boxAround x₀ r =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i - x₀ i| ≤ r} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Iic.preimage (continuous_abs.comp ((PiLp.continuous_apply 2 _ i).sub continuous_const))

theorem convex_boxAround {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Convex ℝ (boxAround x₀ r) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_boxAround_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have hlin : (a * x i + b * y i) - x₀ i = a * (x i - x₀ i) + b * (y i - x₀ i) := by
    calc (a * x i + b * y i) - x₀ i
        = (a * x i + b * y i) - (a + b) * x₀ i := by rw [hab, one_mul]
      _ = a * (x i - x₀ i) + b * (y i - x₀ i) := by ring
  rw [hlin]
  calc |a * (x i - x₀ i) + b * (y i - x₀ i)|
      ≤ |a * (x i - x₀ i)| + |b * (y i - x₀ i)| := abs_add_le _ _
    _ = a * |x i - x₀ i| + b * |y i - x₀ i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = r := by rw [← add_mul, hab, one_mul]

theorem isCompact_boxAround {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsCompact (boxAround x₀ r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rcases isEmpty_or_nonempty (Fin d) with hd | _
    · exact Set.subsingleton_of_subsingleton.isCompact
    · have hempty : boxAround x₀ r = ∅ := by
        ext x
        simp only [mem_boxAround_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
        exact ⟨Classical.arbitrary (Fin d), lt_of_lt_of_le hr (abs_nonneg _)⟩
      rw [hempty]
      exact isCompact_empty
  · rw [boxAround_eq_lpBall x₀ hr]
    exact isCompact_lpBall ⊤ x₀ r

theorem isConvexDomain_boxAround {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {DInf : ℝ} (hD : 0 ≤ DInf) :
    IsConvexDomain (boxAround x₀ (DInf / 2)) DInf := by
  rw [isConvexDomain_iff]
  refine ⟨nonempty_boxAround x₀ (by linarith), isClosed_boxAround x₀ (DInf / 2),
    convex_boxAround x₀ (DInf / 2), hD, fun x hx x' hx' ↦ ?_⟩
  rw [lpNorm_top_le_iff hD]
  intro i
  rw [PiLp.sub_apply]
  calc |x i - x' i|
      = |(x i - x₀ i) - (x' i - x₀ i)| := by ring_nf
    _ ≤ |x i - x₀ i| + |x' i - x₀ i| := abs_sub _ _
    _ ≤ DInf / 2 + DInf / 2 := add_le_add (hx i) (hx' i)
    _ = DInf := by ring

theorem isConvexDomain_boxBall {d : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf) :
    IsConvexDomain (boxBall (d := d) (DInf / 2)) DInf := by
  rw [← boxAround_zero_eq_boxBall]
  exact isConvexDomain_boxAround 0 hD

end BoxAround

/-! ### General OLO lower bound (`lem:olo-lower-bound`) -/

section OLOLowerBound

/-- **General OLO expected regret lower bound (`lem:olo-lower-bound`, randomized form).**
Instantiation of `Optimization.olo_expected_regret_lower_bound_compact` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem lem_olo_lower_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → Ω → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hplay_meas : ∀ (g : Fin T → EuclideanSpace ℝ (Fin d)), (∀ t, ‖g t‖ ≤ L) → ∀ t : Fin T,
      AEStronglyMeasurable (fun ω ↦ play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) P)
    (hplay_mem : ∀ (g : Fin T → EuclideanSpace ℝ (Fin d)), (∀ t, ‖g t‖ ≤ L) →
      ∀ (t : Fin T) (ω : Ω), play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) ∈ X) :
    ∃ (g : Fin T → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)),
      (∀ t, ‖g t‖ ≤ L) ∧ xStar ∈ X ∧
        L * Metric.diam X * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∫ ω, ∑ t : Fin T,
            ⟪g t, play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) - xStar⟫_ℝ ∂P :=
  Optimization.olo_expected_regret_lower_bound_compact P hX_ne hX_comp hL play
    hplay_meas hplay_mem

/-- **Deterministic OLO lower bound (`lem:olo-lower-bound`, deterministic form).**
Instantiation of `Optimization.olo_deterministic_regret_lower_bound_compact` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem lem_olo_lower_bound_deterministic
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    ∃ (g : Fin T → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)),
      (∀ t, ‖g t‖ ≤ L) ∧ xStar ∈ X ∧
        L * Metric.diam X * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∑ t : Fin T, ⟪g t, play t (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) - xStar⟫_ℝ :=
  Optimization.olo_deterministic_regret_lower_bound_compact hX_ne hX_comp hL play

end OLOLowerBound

/-! ### Coordinate-wise hypercube lower bound (`thm:oco-lower-bound`, repaired) -/

section OCOLowerBound

private noncomputable def flipAllAt {d T : ℕ} (t : Fin T) :
    (Fin d → Fin T → ℤˣ) ≃ (Fin d → Fin T → ℤˣ) where
  toFun ε i := Function.update (ε i) t (-ε i t)
  invFun ε i := Function.update (ε i) t (-ε i t)
  left_inv ε := by
    ext i s
    by_cases hs : s = t <;> simp [hs]
  right_inv ε := by
    ext i s
    by_cases hs : s = t <;> simp [hs]

private lemma flipAllAt_apply_self {d T : ℕ} (t : Fin T) (ε : Fin d → Fin T → ℤˣ) (i : Fin d) :
    flipAllAt t ε i t = -ε i t := by
  change Function.update (ε i) t (-ε i t) t = -ε i t
  simp

private lemma flipAllAt_apply_ne {d T : ℕ} {t s : Fin T} (hst : s ≠ t)
    (ε : Fin d → Fin T → ℤˣ) (i : Fin d) :
    flipAllAt t ε i s = ε i s := by
  change Function.update (ε i) t (-ε i t) s = ε i s
  simp [hst]

private noncomputable def coordSplitEquiv {d T : ℕ} (i : Fin d) :
    (Fin d → Fin T → ℤˣ) ≃ (Fin T → ℤˣ) × ({j : Fin d // j ≠ i} → Fin T → ℤˣ) where
  toFun ε := (ε i, fun j ↦ ε j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv ε := by
    ext j t
    by_cases h : j = i <;> simp [h]
  right_inv p :=
    Prod.ext (funext fun t ↦ by simp) (funext fun j ↦ funext fun t ↦ by simp [j.2])

private lemma expect_rademacher_coord_abs_sum (d T : ℕ) (i : Fin d) :
    (𝔼 ε : Fin d → Fin T → ℤˣ, |∑ t : Fin T, (ε i t : ℝ)|) =
      𝔼 η : Fin T → ℤˣ, |∑ t : Fin T, (η t : ℝ)| := by
  have heqv := Fintype.expect_equiv (coordSplitEquiv (T := T) i).symm
    (fun p ↦ |∑ t : Fin T, (p.1 t : ℝ)|)
    (fun ε ↦ |∑ t : Fin T, (ε i t : ℝ)|)
    fun p ↦ by simp [coordSplitEquiv]
  rw [← heqv]
  change (𝔼 p ∈ (Finset.univ : Finset ((Fin T → ℤˣ) × ({j : Fin d // j ≠ i} → Fin T → ℤˣ))),
    |∑ t : Fin T, (p.1 t : ℝ)|) = _
  rw [← Finset.univ_product_univ, Finset.expect_product]
  have hne : (Finset.univ : Finset ({j : Fin d // j ≠ i} → Fin T → ℤˣ)).Nonempty :=
    ⟨fun _ _ ↦ 1, Finset.mem_univ _⟩
  simp_rw [Finset.expect_const hne]

/-- **Repaired coordinate-wise OCO lower bound (`thm:oco-lower-bound`, integrable form).**
For any domain `X` containing a translated hypercube `boxAround x₀ (DInf / 2)` of side length
`DInf ≥ 0`, any probability space `(Ω, P)`, coordinate bounds `0 ≤ L i`, and any causal
randomized algorithm `play` whose iterates are `P`-integrable on `L`-bounded gradient histories,
there exist deterministic vectors `g` with `|g t i| ≤ L i` and a comparator
`xStar ∈ boxAround x₀ (DInf / 2) ⊆ X` achieving expected regret at least
`DInf * (∑ i, L i) * √(2 * T) / 4`. -/
theorem thm_oco_lower_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} {DInf : ℝ}
    (hD : 0 ≤ DInf) (hX : boxAround x₀ (DInf / 2) ⊆ X)
    {T : ℕ} {L : Fin d → ℝ} (hL : ∀ i : Fin d, 0 ≤ L i)
    (play : (t : Fin T) → Ω → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hplay_int : ∀ (g : Fin T → EuclideanSpace ℝ (Fin d)), (∀ t i, |g t i| ≤ L i) →
      ∀ t : Fin T, Integrable (fun ω ↦ play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) P) :
    ∃ (g : Fin T → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)),
      (∀ t i, |g t i| ≤ L i) ∧ xStar ∈ boxAround x₀ (DInf / 2) ∧ xStar ∈ X ∧
        DInf * (∑ i : Fin d, L i) * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∫ ω, ∑ t : Fin T,
            ⟪g t, play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) - xStar⟫_ℝ ∂P := by
  let gOf : (Fin d → Fin T → ℤˣ) → Fin T → EuclideanSpace ℝ (Fin d) :=
    fun ε t ↦ WithLp.toLp 2 fun i ↦ (ε i t : ℝ) * L i
  have hgOf (ε : Fin d → Fin T → ℤˣ) (t : Fin T) (i : Fin d) : |gOf ε t i| ≤ L i := by
    change |(ε i t : ℝ) * L i| ≤ L i
    have hε : |(ε i t : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ε i t) with h | h <;> simp [h]
    rw [abs_mul, hε, one_mul, abs_of_nonneg (hL i)]
  let xStarOf : (Fin d → Fin T → ℤˣ) → EuclideanSpace ℝ (Fin d) :=
    fun ε ↦ WithLp.toLp 2 fun i ↦
      if 0 ≤ ∑ t : Fin T, (ε i t : ℝ) then x₀ i - DInf / 2 else x₀ i + DInf / 2
  have hxStar_mem (ε : Fin d → Fin T → ℤˣ) : xStarOf ε ∈ boxAround x₀ (DInf / 2) := by
    intro i
    change |xStarOf ε i - x₀ i| ≤ DInf / 2
    dsimp [xStarOf]
    split_ifs <;> simp [abs_of_nonneg (by linarith : 0 ≤ DInf / 2)]
  let xPlay : (Fin d → Fin T → ℤˣ) → (t : Fin T) → Ω → EuclideanSpace ℝ (Fin d) :=
    fun ε t ω ↦ play t ω (fun j ↦ gOf ε ⟨j.1, lt_trans j.2 t.2⟩)
  have hxPlay_int (ε : Fin d → Fin T → ℤˣ) (t : Fin T) : Integrable (xPlay ε t) P :=
    hplay_int (gOf ε) (hgOf ε) t
  have hterm_int (ε : Fin d → Fin T → ℤˣ) (x : EuclideanSpace ℝ (Fin d)) (t : Fin T) :
      Integrable (fun ω ↦ ⟪gOf ε t, xPlay ε t ω - x⟫_ℝ) P := by
    have h1 : Integrable (fun ω ↦ ⟪gOf ε t, xPlay ε t ω⟫_ℝ) P :=
      (innerSL ℝ (gOf ε t)).integrable_comp (hxPlay_int ε t)
    have h2 : Integrable (fun _ : Ω ↦ ⟪gOf ε t, x⟫_ℝ) P := integrable_const _
    have heq : (fun ω ↦ ⟪gOf ε t, xPlay ε t ω - x⟫_ℝ) =
        (fun ω ↦ ⟪gOf ε t, xPlay ε t ω⟫_ℝ) - (fun _ ↦ ⟪gOf ε t, x⟫_ℝ) := by
      ext ω
      simp [inner_sub_right]
    rw [heq]
    exact h1.sub h2
  let regInt : (Fin d → Fin T → ℤˣ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ε x ↦ ∫ ω, ∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - x⟫_ℝ ∂P
  have hreg_star (ε : Fin d → Fin T → ℤˣ) :
      regInt ε (xStarOf ε) =
        regInt ε x₀ + ∑ i : Fin d, (DInf / 2) * L i * |∑ t : Fin T, (ε i t : ℝ)| := by
    have hconst :
        (∑ t : Fin T, ⟪gOf ε t, x₀ - xStarOf ε⟫_ℝ) =
          ∑ i : Fin d, (DInf / 2) * L i * |∑ t : Fin T, (ε i t : ℝ)| := by
      calc (∑ t : Fin T, ⟪gOf ε t, x₀ - xStarOf ε⟫_ℝ)
          = ∑ t : Fin T, ∑ i : Fin d, (gOf ε t i) * (x₀ i - xStarOf ε i) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [PiLp.inner_apply]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.inner_apply, PiLp.sub_apply, mul_comm]
        _ = ∑ i : Fin d, ∑ t : Fin T, (gOf ε t i) * (x₀ i - xStarOf ε i) := Finset.sum_comm
        _ = ∑ i : Fin d, (∑ t : Fin T, (ε i t : ℝ)) * L i * (x₀ i - xStarOf ε i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hcoord (t : Fin T) : gOf ε t i = (ε i t : ℝ) * L i := rfl
              simp_rw [hcoord, ← Finset.sum_mul]
        _ = ∑ i : Fin d, (DInf / 2) * L i * |∑ t : Fin T, (ε i t : ℝ)| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp [xStarOf]
              split_ifs with hsum
              · rw [abs_of_nonneg hsum]; ring
              · rw [abs_of_neg (lt_of_not_ge hsum)]; ring
    have hpt (ω : Ω) :
        (∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - xStarOf ε⟫_ℝ) =
          (∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - x₀⟫_ℝ) +
            ∑ i : Fin d, (DInf / 2) * L i * |∑ t : Fin T, (ε i t : ℝ)| := by
      have hdiff (t : Fin T) :
          ⟪gOf ε t, xPlay ε t ω - xStarOf ε⟫_ℝ =
            ⟪gOf ε t, xPlay ε t ω - x₀⟫_ℝ + ⟪gOf ε t, x₀ - xStarOf ε⟫_ℝ := by
        have hvec : xPlay ε t ω - xStarOf ε = (xPlay ε t ω - x₀) + (x₀ - xStarOf ε) := by abel
        rw [hvec, inner_add_right]
      simp_rw [hdiff, Finset.sum_add_distrib, hconst]
    have hsum_int : Integrable (fun ω ↦ ∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - x₀⟫_ℝ) P :=
      integrable_finsetSum Finset.univ fun t _ ↦ hterm_int ε x₀ t
    dsimp [regInt]
    simp_rw [hpt]
    rw [integral_add hsum_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hexp_zero : (𝔼 ε : Fin d → Fin T → ℤˣ, regInt ε x₀) = 0 := by
    have hsplit (ε : Fin d → Fin T → ℤˣ) :
        regInt ε x₀ = ∑ t : Fin T, ∫ ω, ⟪gOf ε t, xPlay ε t ω - x₀⟫_ℝ ∂P := by
      dsimp [regInt]
      exact integral_finsetSum Finset.univ fun t _ ↦ hterm_int ε x₀ t
    simp_rw [hsplit]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hsym (ε : Fin d → Fin T → ℤˣ) :
        ∫ ω, ⟪gOf (flipAllAt t ε) t, xPlay (flipAllAt t ε) t ω - x₀⟫_ℝ ∂P =
          - ∫ ω, ⟪gOf ε t, xPlay ε t ω - x₀⟫_ℝ ∂P := by
      have hplay_eq (ω : Ω) : xPlay (flipAllAt t ε) t ω = xPlay ε t ω := by
        dsimp [xPlay]
        congr 1
        ext j i
        have hne : (⟨j.1, lt_trans j.2 t.2⟩ : Fin T) ≠ t := Fin.ne_of_lt j.2
        change (flipAllAt t ε i ⟨j.1, lt_trans j.2 t.2⟩ : ℝ) * L i =
          (ε i ⟨j.1, lt_trans j.2 t.2⟩ : ℝ) * L i
        rw [flipAllAt_apply_ne hne]
      have hg_neg : gOf (flipAllAt t ε) t = -gOf ε t := by
        ext i
        change (flipAllAt t ε i t : ℝ) * L i = -((ε i t : ℝ) * L i)
        rw [flipAllAt_apply_self, Units.val_neg, Int.cast_neg, neg_mul]
      simp_rw [hplay_eq, hg_neg, inner_neg_left, integral_neg]
    have heqv := Fintype.expect_equiv (flipAllAt (d := d) t)
      (fun ε ↦ - ∫ ω, ⟪gOf ε t, xPlay ε t ω - x₀⟫_ℝ ∂P)
      (fun ε ↦ ∫ ω, ⟪gOf ε t, xPlay ε t ω - x₀⟫_ℝ ∂P)
      fun ε ↦ (hsym ε).symm
    rw [Finset.expect_neg_distrib] at heqv
    linarith
  have hexp_lb :
      DInf * (∑ i : Fin d, L i) * Real.sqrt (2 * (T : ℝ)) / 4 ≤
        𝔼 ε : Fin d → Fin T → ℤˣ, regInt ε (xStarOf ε) := by
    simp_rw [hreg_star, Finset.expect_add_distrib, hexp_zero, zero_add]
    rw [Finset.expect_sum_comm]
    have hlhs :
        DInf * (∑ i : Fin d, L i) * Real.sqrt (2 * (T : ℝ)) / 4 =
          ∑ i : Fin d, ((DInf / 2) * L i) * (Real.sqrt (2 * (T : ℝ)) / 2) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hlhs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.mul_expect, expect_rademacher_coord_abs_sum]
    exact mul_le_mul_of_nonneg_left
      (Optimization.sqrt_div_sqrt_two_le_expect_rademacher_abs_sum T)
      (mul_nonneg (by linarith) (hL i))
  have hne : (Finset.univ : Finset (Fin d → Fin T → ℤˣ)).Nonempty :=
    ⟨fun _ _ ↦ 1, Finset.mem_univ _⟩
  by_contra! hcontra
  have hlt :
      (𝔼 ε : Fin d → Fin T → ℤˣ, regInt ε (xStarOf ε)) <
        DInf * (∑ i : Fin d, L i) * Real.sqrt (2 * (T : ℝ)) / 4 := by
    have hsum_lt :
        ∑ ε : Fin d → Fin T → ℤˣ, regInt ε (xStarOf ε) <
          ∑ _ε : Fin d → Fin T → ℤˣ,
            (DInf * (∑ i : Fin d, L i) * Real.sqrt (2 * (T : ℝ)) / 4) :=
      Finset.sum_lt_sum_of_nonempty hne fun ε _ ↦
        hcontra (gOf ε) (xStarOf ε) (hgOf ε) (hxStar_mem ε) (hX (hxStar_mem ε))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin d → Fin T → ℤˣ) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ hcard_pos]
    simpa [mul_comm] using hsum_lt
  linarith

/-- **Repaired coordinate-wise OCO lower bound (`thm:oco-lower-bound`, bounded measurable form).**
Derives integrability from `AEStronglyMeasurable` iterates lying in a bounded set `X`. -/
theorem thm_oco_lower_bound_of_isBounded
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    {x₀ : EuclideanSpace ℝ (Fin d)} {DInf : ℝ}
    (hD : 0 ≤ DInf) (hX : boxAround x₀ (DInf / 2) ⊆ X)
    {T : ℕ} {L : Fin d → ℝ} (hL : ∀ i : Fin d, 0 ≤ L i)
    (play : (t : Fin T) → Ω → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hplay_meas : ∀ (g : Fin T → EuclideanSpace ℝ (Fin d)), (∀ t i, |g t i| ≤ L i) →
      ∀ t : Fin T,
        AEStronglyMeasurable (fun ω ↦ play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) P)
    (hplay_mem : ∀ (g : Fin T → EuclideanSpace ℝ (Fin d)), (∀ t i, |g t i| ≤ L i) →
      ∀ (t : Fin T) (ω : Ω), play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) ∈ X) :
    ∃ (g : Fin T → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)),
      (∀ t i, |g t i| ≤ L i) ∧ xStar ∈ boxAround x₀ (DInf / 2) ∧ xStar ∈ X ∧
        DInf * (∑ i : Fin d, L i) * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∫ ω, ∑ t : Fin T,
            ⟪g t, play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) - xStar⟫_ℝ ∂P := by
  obtain ⟨R, hXR⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine thm_oco_lower_bound P hD hX hL play fun g hg t ↦ ?_
  refine ⟨hplay_meas g hg t, HasFiniteIntegral.of_bounded (C := R) ?_⟩
  exact ae_of_all P fun ω ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hXR (hplay_mem g hg t ω)

/-- **Deterministic repaired coordinate-wise OCO lower bound (`thm:oco-lower-bound`).**
Specialization of `thm_oco_lower_bound` to `Ω = Unit` and `P = Measure.dirac ()`. -/
theorem thm_oco_lower_bound_deterministic
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} {DInf : ℝ}
    (hD : 0 ≤ DInf) (hX : boxAround x₀ (DInf / 2) ⊆ X)
    {T : ℕ} {L : Fin d → ℝ} (hL : ∀ i : Fin d, 0 ≤ L i)
    (play : (t : Fin T) → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    ∃ (g : Fin T → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)),
      (∀ t i, |g t i| ≤ L i) ∧ xStar ∈ boxAround x₀ (DInf / 2) ∧ xStar ∈ X ∧
        DInf * (∑ i : Fin d, L i) * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∑ t : Fin T, ⟪g t, play t (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) - xStar⟫_ℝ := by
  let P : Measure Unit := Measure.dirac ()
  let rplay : (t : Fin T) → Unit → (Fin t → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun t _ hist ↦ play t hist
  have hint (g : Fin T → EuclideanSpace ℝ (Fin d)) (_ : ∀ t i, |g t i| ≤ L i) (t : Fin T) :
      Integrable (fun _ : Unit ↦ play t (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) P :=
    integrable_const _
  obtain ⟨g, xStar, hg, hbox, hx, hreg⟩ := thm_oco_lower_bound P hD hX hL rplay hint
  refine ⟨g, xStar, hg, hbox, hx, ?_⟩
  simpa [rplay, P, integral_dirac] using hreg

end OCOLowerBound

/-! ### Main OCO lower bound (`thm:lower-bound`) -/

section MainLowerBound

private lemma convexOn_univ_inner {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
  exact le_rfl

private lemma isSubgradientAt_inner {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) :
    IsSubgradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z⟫_ℝ) x v := by
  rw [isSubgradientAt_iff]
  intro y
  rw [inner_sub_right]
  linarith

private lemma hasCoordGradHistBound_const {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Fin T → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : ∀ i : Fin d, 0 ≤ L i) (hg : ∀ t i, |g t i| ≤ L i) :
    HasCoordGradHistBound P (fun t _ ↦ g t) L := by
  rw [hasCoordGradHistBound_def]
  refine ⟨hL, fun _ ↦ aestronglyMeasurable_const, fun i ↦ ⟨integrable_const _, ?_⟩⟩
  rw [integral_const, probReal_univ, one_smul]
  have hnorm_le : coordHistNorm g i ≤ L i := (coordHistNorm_le_iff (hL i)).2 fun t ↦ hg t i
  exact pow_le_pow_left₀ (coordHistNorm_nonneg g i) hnorm_le 2

private lemma sqrt_two_mul_div_four (T : ℕ) :
    Real.sqrt (2 * (T : ℝ)) / 4 = Real.sqrt ((T : ℝ) / 8) := by
  have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show (T : ℝ) / 8 = (2 * (T : ℝ)) / 16 by ring, Real.sqrt_div (by positivity), hsqrt16]

private lemma sSup_const_add_image {E : Type*} {X : Set E} (hX_ne : X.Nonempty)
    {b : E → ℝ} (hb : ∃ M : ℝ, ∀ x ∈ X, b x ≤ M) (a : ℝ) :
    sSup ((fun x ↦ a + b x) '' X) = a + sSup (b '' X) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hb_bdd : BddAbove (b '' X) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩
  have hab_bdd : BddAbove ((fun x ↦ a + b x) '' X) :=
    ⟨a + M, by rintro _ ⟨x, hx, rfl⟩; exact add_le_add le_rfl (hM x hx)⟩
  have hb_ne : (b '' X).Nonempty := ⟨b x₀, x₀, hx₀, rfl⟩
  have hab_ne : ((fun x ↦ a + b x) '' X).Nonempty := ⟨a + b x₀, x₀, hx₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hab_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add le_rfl (le_csSup hb_bdd ⟨x, hx, rfl⟩)
  · have hle : sSup (b '' X) ≤ sSup ((fun x ↦ a + b x) '' X) - a := by
      refine csSup_le hb_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx_le : a + b x ≤ sSup ((fun x ↦ a + b x) '' X) := le_csSup hab_bdd ⟨x, hx, rfl⟩
      linarith
    linarith

private lemma integrable_sSup_mem_const_add {E : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Set E} (hX_ne : X.Nonempty)
    {b : E → ℝ} (hb : ∃ M : ℝ, ∀ x ∈ X, b x ≤ M) {A : Ω → ℝ} (hA : Integrable A P) :
    Integrable (fun ω ↦ sSup ((fun x ↦ A ω + b x) '' X)) P := by
  simp_rw [sSup_const_add_image hX_ne hb]
  exact hA.add (integrable_const (sSup (b '' X)))

/-- **Main OCO lower bound (`thm:lower-bound`, randomized integrable form).**
For any `0 ≤ DInf`, `0 ≤ L i`, and `T : ℕ`, there exists a closed convex domain `X`
(`boxBall (DInf / 2)`) satisfying `IsConvexDomain X DInf` such that for any causal randomized
algorithm `play` with `P`-integrable iterates, there exist linear convex losses `f_t` with
coordinate subgradient bound `HasCoordGradHistBound P (fun t _ ↦ g t) L` and a comparator
`xStar ∈ X` incurring both comparator and worst-case expected regret at least
`DInf * (∑ i, L i) * √(T / 8)`. -/
theorem thm_lower_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {T : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf) {L : Fin d → ℝ} (hL : ∀ i : Fin d, 0 ≤ L i) :
    ∃ X : Set (EuclideanSpace ℝ (Fin d)),
      IsConvexDomain X DInf ∧
        ∀ (play : (t : Fin T) → Ω → (Fin t → EuclideanSpace ℝ (Fin d)) →
            EuclideanSpace ℝ (Fin d)),
          (∀ (g : Fin T → EuclideanSpace ℝ (Fin d)), (∀ t i, |g t i| ≤ L i) → ∀ t : Fin T,
            Integrable (fun ω ↦ play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) P) →
          ∃ (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
            (g : Fin T → EuclideanSpace ℝ (Fin d))
            (xStar : EuclideanSpace ℝ (Fin d)),
            (∀ t, ConvexOn ℝ Set.univ (f t)) ∧
            (∀ t x, IsSubgradientAt (f t) x (g t)) ∧
            HasCoordGradHistBound P (fun t _ ↦ g t) L ∧
            xStar ∈ X ∧
            DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
              ∫ ω, ∑ t : Fin T,
                (f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t xStar) ∂P ∧
            DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
              ∫ ω, sSup ((fun x ↦ ∑ t : Fin T,
                (f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t x)) '' X) ∂P := by
  refine ⟨boxBall (d := d) (DInf / 2), isConvexDomain_boxBall hD, fun play hplay_int ↦ ?_⟩
  have hsub : boxAround (0 : EuclideanSpace ℝ (Fin d)) (DInf / 2) ⊆ boxBall (DInf / 2) := by
    rw [boxAround_zero_eq_boxBall]
  obtain ⟨g, xStar, hg, _, hx, hreg⟩ := thm_oco_lower_bound P hD hsub hL play hplay_int
  let f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ ⟪g t, x⟫_ℝ
  have hf_eq (x y : EuclideanSpace ℝ (Fin d)) (t : Fin T) : f t y - f t x = ⟪g t, y - x⟫_ℝ := by
    simp only [f, inner_sub_right]
  have hsqrt : DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) =
      DInf * (∑ i : Fin d, L i) * Real.sqrt (2 * (T : ℝ)) / 4 := by
    rw [← sqrt_two_mul_div_four T]
    ring
  have hreg_f : DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
      ∫ ω, ∑ t : Fin T,
        (f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t xStar) ∂P := by
    rw [hsqrt]
    refine hreg.trans_eq (integral_congr_ae (ae_of_all P fun ω ↦ Finset.sum_congr rfl fun t _ ↦ ?_))
    exact (hf_eq xStar _ t).symm
  let A : Ω → ℝ := fun ω ↦ ∑ t : Fin T, f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩))
  let b : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ - ∑ t : Fin T, f t x
  have hA_int : Integrable A P := by
    refine integrable_finsetSum Finset.univ fun t _ ↦ ?_
    exact (innerSL ℝ (g t)).integrable_comp (hplay_int g hg t)
  have hb_bdd : ∃ M : ℝ, ∀ x ∈ boxBall (d := d) (DInf / 2), b x ≤ M := by
    refine ⟨∑ t : Fin T, (Convex.lpNorm 1 (g t) * (DInf / 2)), fun x hx ↦ ?_⟩
    rw [mem_boxBall_iff] at hx
    have hnorm_x : Convex.lpNorm ⊤ x ≤ DInf / 2 := (lpNorm_top_le_iff (by linarith)).2 hx
    calc b x = ∑ t : Fin T, (-⟪g t, x⟫_ℝ) := by simp [b, f, Finset.sum_neg_distrib]
      _ ≤ ∑ t : Fin T, |⟪g t, x⟫_ℝ| := Finset.sum_le_sum fun t _ ↦ neg_le_abs _
      _ ≤ ∑ t : Fin T, Convex.lpNorm 1 (g t) * Convex.lpNorm ⊤ x :=
          Finset.sum_le_sum fun t _ ↦
            Convex.abs_inner_le_lpNorm_mul (p := 1) (q := ⊤) (g t) x
      _ ≤ ∑ t : Fin T, Convex.lpNorm 1 (g t) * (DInf / 2) :=
          Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left hnorm_x (Convex.lpNorm_nonneg 1 (g t))
  have hsum_split (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
      (∑ t : Fin T, (f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t x)) =
        A ω + b x := by
    simp [A, b, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hsup_int : Integrable (fun ω ↦ sSup ((fun x ↦ ∑ t : Fin T,
      (f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t x)) ''
        boxBall (d := d) (DInf / 2))) P := by
    simp_rw [hsum_split]
    exact integrable_sSup_mem_const_add P (nonempty_boxBall (by linarith)) hb_bdd hA_int
  have hstar_int : Integrable (fun ω ↦ ∑ t : Fin T,
      (f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t xStar)) P := by
    simp_rw [hsum_split]
    exact hA_int.add (integrable_const (b xStar))
  have hmono :
      (∫ ω, ∑ t : Fin T,
          (f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t xStar) ∂P) ≤
        ∫ ω, sSup ((fun x ↦ ∑ t : Fin T,
          (f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t x)) ''
            boxBall (d := d) (DInf / 2)) ∂P := by
    refine integral_mono hstar_int hsup_int fun ω ↦ ?_
    simp_rw [hsum_split]
    obtain ⟨M, hM⟩ := hb_bdd
    have hbdd_im : BddAbove ((fun x ↦ A ω + b x) '' boxBall (d := d) (DInf / 2)) :=
      ⟨A ω + M, by rintro _ ⟨x, hx, rfl⟩; exact add_le_add le_rfl (hM x hx)⟩
    exact le_csSup hbdd_im ⟨xStar, hx, rfl⟩
  exact ⟨f, g, xStar, fun t ↦ convexOn_univ_inner (g t), fun t x ↦ isSubgradientAt_inner (g t) x,
    hasCoordGradHistBound_const P hL hg, hx, hreg_f, hreg_f.trans hmono⟩

/-- **Main OCO lower bound (`thm:lower-bound`, bounded measurable iterates form).**
Derives integrability from `AEStronglyMeasurable` iterates lying in `X = boxBall (DInf / 2)`. -/
theorem thm_lower_bound_of_mem
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {T : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf) {L : Fin d → ℝ} (hL : ∀ i : Fin d, 0 ≤ L i) :
    ∃ X : Set (EuclideanSpace ℝ (Fin d)),
      IsConvexDomain X DInf ∧
        ∀ (play : (t : Fin T) → Ω → (Fin t → EuclideanSpace ℝ (Fin d)) →
            EuclideanSpace ℝ (Fin d)),
          (∀ (g : Fin T → EuclideanSpace ℝ (Fin d)), (∀ t i, |g t i| ≤ L i) → ∀ t : Fin T,
            AEStronglyMeasurable (fun ω ↦ play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) P) →
          (∀ (g : Fin T → EuclideanSpace ℝ (Fin d)), (∀ t i, |g t i| ≤ L i) →
            ∀ (t : Fin T) (ω : Ω), play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩) ∈ X) →
          ∃ (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
            (g : Fin T → EuclideanSpace ℝ (Fin d))
            (xStar : EuclideanSpace ℝ (Fin d)),
            (∀ t, ConvexOn ℝ Set.univ (f t)) ∧
            (∀ t x, IsSubgradientAt (f t) x (g t)) ∧
            HasCoordGradHistBound P (fun t _ ↦ g t) L ∧
            xStar ∈ X ∧
            DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
              ∫ ω, ∑ t : Fin T,
                (f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t xStar) ∂P ∧
            DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
              ∫ ω, sSup ((fun x ↦ ∑ t : Fin T,
                (f t (play t ω (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t x)) '' X) ∂P := by
  obtain ⟨X, hX_dom, hbound⟩ := thm_lower_bound P hD hL
  obtain ⟨R, hXR⟩ := hX_dom.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨X, hX_dom, fun play hmeas hmem ↦ hbound play fun g hg t ↦ ?_⟩
  refine ⟨hmeas g hg t, HasFiniteIntegral.of_bounded (C := R) ?_⟩
  exact ae_of_all P fun ω ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hXR (hmem g hg t ω)

/-- **Deterministic main OCO lower bound (`thm:lower-bound`, deterministic form).**
Specialization of `thm_lower_bound` to `Ω = Unit` and `P = Measure.dirac ()`. -/
theorem thm_lower_bound_deterministic
    {d T : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf) {L : Fin d → ℝ} (hL : ∀ i : Fin d, 0 ≤ L i) :
    ∃ X : Set (EuclideanSpace ℝ (Fin d)),
      IsConvexDomain X DInf ∧
        ∀ (play : (t : Fin T) → (Fin t → EuclideanSpace ℝ (Fin d)) →
            EuclideanSpace ℝ (Fin d)),
          ∃ (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
            (g : Fin T → EuclideanSpace ℝ (Fin d))
            (xStar : EuclideanSpace ℝ (Fin d)),
            (∀ t, ConvexOn ℝ Set.univ (f t)) ∧
            (∀ t x, IsSubgradientAt (f t) x (g t)) ∧
            (∀ t i, |g t i| ≤ L i) ∧
            xStar ∈ X ∧
            DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
              ∑ t : Fin T, (f t (play t (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t xStar) ∧
            DInf * (∑ i : Fin d, L i) * Real.sqrt ((T : ℝ) / 8) ≤
              sSup ((fun x ↦ ∑ t : Fin T,
                (f t (play t (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) - f t x)) '' X) := by
  let P : Measure Unit := Measure.dirac ()
  obtain ⟨X, hX_dom, hbound⟩ := thm_lower_bound P hD hL
  refine ⟨X, hX_dom, fun play ↦ ?_⟩
  let rplay : (t : Fin T) → Unit → (Fin t → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun t _ hist ↦ play t hist
  have hint (g : Fin T → EuclideanSpace ℝ (Fin d)) (_ : ∀ t i, |g t i| ≤ L i) (t : Fin T) :
      Integrable (fun _ : Unit ↦ play t (fun j ↦ g ⟨j.1, lt_trans j.2 t.2⟩)) P :=
    integrable_const _
  obtain ⟨f, g, xStar, hf_conv, hf_sub, hg_bound, hx, hreg_star, hreg_sup⟩ := hbound rplay hint
  have hg_le (t : Fin T) (i : Fin d) : |g t i| ≤ L i := by
    have hsq := hg_bound.integral_coordHistNorm_sq_le i
    rw [integral_const, probReal_univ, one_smul] at hsq
    have hle : coordHistNorm g i ≤ L i :=
      (abs_le_of_sq_le_sq' hsq (hL i)).2
    exact (abs_apply_le_coordHistNorm g t i).trans hle
  refine ⟨f, g, xStar, hf_conv, hf_sub, hg_le, hx, ?_, ?_⟩
  · simpa [rplay, P, integral_dirac] using hreg_star
  · simpa [rplay, P, integral_dirac] using hreg_sup

end MainLowerBound

end Papers.arxiv_2604_15416

end
