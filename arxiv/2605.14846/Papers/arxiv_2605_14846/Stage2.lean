module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxiao Chen, Mark Cannon, "Successive
   convex optimization for transformer encoder model predictive control", arXiv:2605.14846,
   https://arxiv.org/abs/2605.14846v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14846.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Self-Attention Stage 2: Log-Sum-Exp Tangent Bounds, Softmax Convexification, and Theorem 2

Formalizes Section 5.2 of Chen and Cannon: convexity and tangent inequality of the log-sum-exp
functional, the convex upper bound `R̄` on softmax, Lemma 1 giving
the concave lower bound `R̲`, Theorem 2 establishing convexity,
sufficiency, and necessity at the linearization point, and an unconditional quadratic gap estimate
`R̄ - R̲ ≤ ((1/2) ‖p - pᵏ‖²) exp((1/2) ‖p - pᵏ‖²)`.

## Main declarations

- `Papers.arxiv_2605_14846.logSumExp_tangent_le`,
  `Papers.arxiv_2605_14846.log_softmax_le_tangent`: Jacobian lower bound on `logSumExp` and
  linear upper bound on `log (softmax)`.
- `Papers.arxiv_2605_14846.stage2RUpper`, `Papers.arxiv_2605_14846.softmax_le_stage2RUpper`,
  `Papers.arxiv_2605_14846.convexOn_univ_stage2RUpper`,
  `Papers.arxiv_2605_14846.stage2RUpper_self`: convex upper bound on softmax.
- `Papers.arxiv_2605_14846.stage2RLower`, `Papers.arxiv_2605_14846.stage2RLower_le_softmax`,
  `Papers.arxiv_2605_14846.concaveOn_univ_stage2RLower`,
  `Papers.arxiv_2605_14846.stage2RLower_self`: Lemma 1 concave lower bound on softmax.
- `Papers.arxiv_2605_14846.stage2ConstraintSet`,
  `Papers.arxiv_2605_14846.convex_stage2ConstraintSet`,
  `Papers.arxiv_2605_14846.stage2_constraints_sufficient`,
  `Papers.arxiv_2605_14846.stage2_constraints_iff_at_center`: Theorem 2 convex box bounds on
  softmax.
- `Papers.arxiv_2605_14846.logSumExp_sub_tangent_le`,
  `Papers.arxiv_2605_14846.stage2RUpper_sub_stage2RLower`,
  `Papers.arxiv_2605_14846.stage2RUpper_sub_stage2RLower_le`: exact gap identity and quadratic
  bound.
- `Papers.arxiv_2605_14846.stage2MatRLower`, `Papers.arxiv_2605_14846.stage2MatRUpper`:
  matrix-valued row-wise softmax bounds.

## Source correspondence

- `\label{fun:RPi}`, `\label{eq:softmax_upperbnd}` (`root.tex` lines 471–508):
  `stage2RUpper`, `softmax_le_stage2RUpper`, `convexOn_univ_stage2RUpper`.
- Lemma 1 (`\label{lem:softmax_symmetry}`, `root.tex` lines 512–535): `stage2RLower`,
  `stage2RLower_le_softmax`, `concaveOn_univ_stage2RLower`.
- Theorem 2 (`\label{eq:softmax_bnds}`, `root.tex` lines 554–585): `stage2ConstraintSet`,
  `convex_stage2ConstraintSet`, `stage2_constraints_sufficient`,
  `stage2_constraints_iff_at_center`.

## Formalization Notes

None (in `arXiv:2605.14846v2`, `\label{eq:softmax_lowerbnd}` uses the corrected summation index
`j ≠ i`, and Section 5.2 specifies `R = softmax(P / √d_k)` with `Pₙ` denoting the `n`-th row of
`P / √d_k`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14846

open Finset Matrix

/-! ### Log-sum-exp tangent inequalities and quadratic smoothness -/

section LogSumExpTangent

variable {ι : Type*}

/-- Tangent lower bound for `Finset.logSumExp` at `pᵏ` on any nonempty `s : Finset ι`:
`s.logSumExp pᵏ + ∑ j ∈ s, s.softmax pᵏ j * (p j - pᵏ j) ≤ s.logSumExp p`. -/
theorem logSumExp_tangent_le {s : Finset ι} (hs : s.Nonempty) (pk p : ι → ℝ) :
    s.logSumExp pk + ∑ j ∈ s, s.softmax pk j * (p j - pk j) ≤ s.logSumExp p := by
  have hgibbs := Finset.sum_mul_sub_sum_mul_log_le_logSumExp
    (Finset.isSimplexWeightOn_softmax hs pk) p
  have hlog : ∀ j ∈ s, s.softmax pk j * Real.log (s.softmax pk j) =
      s.softmax pk j * pk j - s.softmax pk j * s.logSumExp pk := by
    intro j _
    rw [Finset.log_softmax hs pk j, mul_sub]
  calc
    s.logSumExp pk + ∑ j ∈ s, s.softmax pk j * (p j - pk j)
      = (∑ j ∈ s, s.softmax pk j) * s.logSumExp pk +
          (∑ j ∈ s, s.softmax pk j * p j - ∑ j ∈ s, s.softmax pk j * pk j) := by
        rw [Finset.sum_softmax hs pk, one_mul]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = ∑ j ∈ s, s.softmax pk j * p j -
          ∑ j ∈ s, (s.softmax pk j * pk j - s.softmax pk j * s.logSumExp pk) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
    _ = ∑ j ∈ s, s.softmax pk j * p j -
          ∑ j ∈ s, s.softmax pk j * Real.log (s.softmax pk j) := by
        congr 1
        exact Finset.sum_congr rfl fun j hj ↦ (hlog j hj).symm
    _ ≤ s.logSumExp p := hgibbs

/-- Linearized log-softmax upper bound (`root.tex` lines 491–494):
`Real.log (s.softmax p i) ≤ p i - s.logSumExp pᵏ - ∑ j ∈ s, s.softmax pᵏ j * (p j - pᵏ j)`. -/
theorem log_softmax_le_tangent {s : Finset ι} (hs : s.Nonempty) (pk p : ι → ℝ) (i : ι) :
    Real.log (s.softmax p i) ≤
      p i - s.logSumExp pk - ∑ j ∈ s, s.softmax pk j * (p j - pk j) := by
  rw [Finset.log_softmax hs p i]
  linarith [logSumExp_tangent_le hs pk p]

/-- Linearization of `s.logSumExp` at `pᵏ` evaluated at `p`. -/
noncomputable def logSumExpLin (s : Finset ι) (pk p : ι → ℝ) : ℝ :=
  s.logSumExp pk + ∑ j ∈ s, s.softmax pk j * (p j - pk j)

/-- Definitional unfolding of `logSumExpLin`. -/
theorem logSumExpLin_def (s : Finset ι) (pk p : ι → ℝ) :
    logSumExpLin s pk p = s.logSumExp pk + ∑ j ∈ s, s.softmax pk j * (p j - pk j) :=
  rfl

/-- Exact first and second derivatives of `t ↦ s.logSumExp (fun j ↦ pᵏ j + t * (p j - pᵏ j))`
yield the global quadratic upper bound
`s.logSumExp p - logSumExpLin s pᵏ p ≤ (1/2) * ∑ j ∈ s, (p j - pᵏ j) ^ 2`. -/
theorem logSumExp_sub_tangent_le {s : Finset ι} (hs : s.Nonempty) (pk p : ι → ℝ) :
    s.logSumExp p - logSumExpLin s pk p ≤ (1 / 2 : ℝ) * ∑ j ∈ s, (p j - pk j) ^ 2 := by
  let h : ι → ℝ := fun j ↦ p j - pk j
  let g : ℝ → ℝ := fun t ↦ s.logSumExp (fun j ↦ pk j + t * h j)
  let g' : ℝ → ℝ := fun t ↦ ∑ j ∈ s, s.softmax (fun l ↦ pk l + t * h l) j * h j
  let M : ℝ := ∑ j ∈ s, h j ^ 2
  have hsum_pos : ∀ t : ℝ, 0 < ∑ j ∈ s, Real.exp (pk j + t * h j) := fun t ↦
    Finset.sum_exp_pos hs _
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hterm : ∀ j ∈ s,
        HasDerivAt (fun τ : ℝ ↦ Real.exp (pk j + τ * h j))
          (Real.exp (pk j + t * h j) * h j) t := by
      intro j _
      have hlin : HasDerivAt (fun τ : ℝ ↦ pk j + τ * h j) (h j) t := by
        simpa using (hasDerivAt_const t (pk j)).fun_add ((hasDerivAt_id t).mul_const (h j))
      simpa using hlin.exp
    have hsum_deriv :
        HasDerivAt (fun τ : ℝ ↦ ∑ j ∈ s, Real.exp (pk j + τ * h j))
          (∑ j ∈ s, Real.exp (pk j + t * h j) * h j) t :=
      HasDerivAt.fun_sum hterm
    have hlog := hsum_deriv.log (hsum_pos t).ne'
    change HasDerivAt (fun τ : ℝ ↦ Real.log (∑ j ∈ s, Real.exp (pk j + τ * h j))) (g' t) t
    convert hlog using 1
    simp only [g', Finset.softmax_apply]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hg'_deriv : ∀ t : ℝ,
      HasDerivAt g'
        (∑ j ∈ s, s.softmax (fun l ↦ pk l + t * h l) j * h j ^ 2 - (g' t) ^ 2) t := by
    intro t
    let Z : ℝ → ℝ := fun τ ↦ ∑ l ∈ s, Real.exp (pk l + τ * h l)
    let Z' : ℝ → ℝ := fun τ ↦ ∑ l ∈ s, Real.exp (pk l + τ * h l) * h l
    have hZ : HasDerivAt Z (Z' t) t := by
      refine HasDerivAt.fun_sum fun l _ ↦ ?_
      have hlin : HasDerivAt (fun τ : ℝ ↦ pk l + τ * h l) (h l) t := by
        simpa using (hasDerivAt_const t (pk l)).fun_add ((hasDerivAt_id t).mul_const (h l))
      simpa using hlin.exp
    have hterm : ∀ j ∈ s,
        HasDerivAt (fun τ : ℝ ↦ s.softmax (fun l ↦ pk l + τ * h l) j * h j)
          ((Real.exp (pk j + t * h j) * h j * Z t -
              Real.exp (pk j + t * h j) * Z' t) / (Z t) ^ 2 * h j) t := by
      intro j _
      have hnum : HasDerivAt (fun τ : ℝ ↦ Real.exp (pk j + τ * h j))
          (Real.exp (pk j + t * h j) * h j) t := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ pk j + τ * h j) (h j) t := by
          simpa using (hasDerivAt_const t (pk j)).fun_add ((hasDerivAt_id t).mul_const (h j))
        simpa using hlin.exp
      exact (hnum.div hZ (hsum_pos t).ne').mul_const (h j)
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    have hZ_ne : Z t ≠ 0 := (hsum_pos t).ne'
    have hZt_g' : Z' t / Z t = g' t := by
      simp only [Z', Z, g', Finset.softmax_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [sq, ← hZt_g']
    simp only [Finset.softmax_apply, Z, Z']
    nth_rw 1 [Finset.sum_div]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hZ_ne' : ∑ l ∈ s, Real.exp (pk l + t * h l) ≠ 0 := hZ_ne
    field_simp [hZ_ne']
  have hg'_le : ∀ t ∈ Set.Ici (0 : ℝ), g' t - g' 0 ≤ M * t := by
    intro t ht
    let ψ : ℝ → ℝ := fun τ ↦ g' τ - g' 0 - M * τ
    have hψ_diff : ∀ τ ∈ Set.Icc 0 t,
        HasDerivAt ψ (∑ j ∈ s, s.softmax (fun l ↦ pk l + τ * h l) j * h j ^ 2 - (g' τ) ^ 2 - M)
          τ := by
      intro τ _
      simpa using ((hg'_deriv τ).sub_const (g' 0)).fun_sub ((hasDerivAt_id τ).const_mul M)
    have hψ_nonpos : ∀ τ ∈ Set.Icc 0 t,
        ∑ j ∈ s, s.softmax (fun l ↦ pk l + τ * h l) j * h j ^ 2 - (g' τ) ^ 2 - M ≤ 0 := by
      intro τ _
      have hterm_le : ∀ j ∈ s,
          s.softmax (fun l ↦ pk l + τ * h l) j * h j ^ 2 ≤ h j ^ 2 := fun j hj ↦
        mul_le_of_le_one_left (sq_nonneg _) (Finset.softmax_le_one _ hj)
      have hsum_le : ∑ j ∈ s, s.softmax (fun l ↦ pk l + τ * h l) j * h j ^ 2 ≤ M :=
        Finset.sum_le_sum hterm_le
      linarith [sq_nonneg (g' τ)]
    have hψ_anti : ψ t ≤ ψ 0 :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun τ hτ ↦ (hψ_diff τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hψ_diff τ (interior_subset hτ)).hasDerivWithinAt)
        (fun τ hτ ↦ hψ_nonpos τ (interior_subset hτ))
        (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    dsimp only [ψ] at hψ_anti
    linarith
  let φ : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t - (1 / 2 : ℝ) * M * t ^ 2
  have hφ_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (g' t - g' 0 - M * t) t := by
    intro t _
    have hpow : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * M * τ ^ 2) (M * t) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * M))
      convert hp using 1
      ring
    simpa only [mul_one, id_eq] using
      (((hg_deriv t).sub_const (g 0)).fun_sub ((hasDerivAt_id t).const_mul (g' 0))).fun_sub hpow
  have hφ_anti : φ 1 ≤ φ 0 :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hφ_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_diff t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonpos.mpr (hg'_le t (interior_subset ht).1))
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hg0 : g 0 = s.logSumExp pk := by simp [g]
  have hg1 : g 1 = s.logSumExp p := by
    simp only [g, one_mul, h]
    congr 1
    ext j
    ring
  have hg'0 : g' 0 = ∑ j ∈ s, s.softmax pk j * (p j - pk j) := by
    simp [g', h]
  dsimp only [φ] at hφ_anti
  have hlin1 : g 1 - g 0 - g' 0 * 1 ≤ (1 / 2 : ℝ) * M * 1 ^ 2 := by linarith
  rw [hg1, hg0, hg'0] at hlin1
  dsimp only [logSumExpLin, M, h]
  linarith

end LogSumExpTangent

/-! ### Stage-2 convex upper and concave lower bounds on softmax (Lemma 1 & Theorem 2) -/

section Stage2Bounds

variable {m : ℕ}

/-- Linearized log-sum-exp functional `LSE(pᵏ) + ⟪softmax(pᵏ), p - pᵏ⟫` on `Fin m → ℝ`. -/
noncomputable def lseTangent (pk p : Fin m → ℝ) : ℝ :=
  logSumExpLin (Finset.univ : Finset (Fin m)) pk p

/-- Definitional unfolding of `lseTangent`. -/
theorem lseTangent_def (pk p : Fin m → ℝ) :
    lseTangent pk p = logSumExpLin (Finset.univ : Finset (Fin m)) pk p :=
  rfl

/-- Affine map `p ↦ p i - lseTangent pᵏ p` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def stage2UpperExpAffine (pk : Fin m → ℝ) (i : Fin m) :
    Vec m →ᵃ[ℝ] ℝ where
  toFun p := p i - lseTangent pk p
  linear :=
    { toFun := fun p ↦ p i - ∑ j : Fin m, Finset.univ.softmax pk j * p j
      map_add' := fun a b ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r a ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : ∑ j : Fin m, Finset.univ.softmax pk j * (r * a j) =
            r * ∑ j : Fin m, Finset.univ.softmax pk j * a j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hmul]
        ring }
  map_vadd' p a := by
    simp only [vadd_eq_add, lseTangent, logSumExpLin, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.add_apply]
    have hs :
        ∑ j : Fin m, Finset.univ.softmax pk j * (a j + p j - pk j) =
          (∑ j : Fin m, Finset.univ.softmax pk j * a j) +
            ∑ j : Fin m, Finset.univ.softmax pk j * (p j - pk j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hs]
    ring

/-- Convex upper bound `R̄_{n,i}(Pₙ)` on softmax from eq. `\label{eq:softmax_upperbnd}`. -/
noncomputable def stage2RUpper (pk p : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.exp (p i - lseTangent pk p)

/-- Concave lower bound `R̲_{n,i}(Pₙ)` on softmax from Lemma 1,
using the corrected summation index `j ≠ i` (`Finset.univ.erase i`). -/
noncomputable def stage2RLower (pk p : Fin m → ℝ) (i : Fin m) : ℝ :=
  1 - ∑ j ∈ Finset.univ.erase i, Real.exp (p j - lseTangent pk p)

/-- Definitional unfolding of `stage2RLower`. -/
theorem stage2RLower_def (pk p : Fin m → ℝ) (i : Fin m) :
    stage2RLower pk p i = 1 - ∑ j ∈ Finset.univ.erase i, Real.exp (p j - lseTangent pk p) :=
  rfl

/-- Softmax is upper-bounded by `stage2RUpper` everywhere. -/
theorem softmax_le_stage2RUpper (pk p : Fin m → ℝ) (i : Fin m) :
    (Finset.univ : Finset (Fin m)).softmax p i ≤ stage2RUpper pk p i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i⟩
  have htan := logSumExp_tangent_le hne pk p
  rw [Finset.softmax_apply, ← Finset.exp_logSumExp hne p, ← Real.exp_sub, stage2RUpper]
  exact Real.exp_le_exp.mpr (sub_le_sub_left htan (p i))

/-- Convexity of `p ↦ stage2RUpper pᵏ p i` on `Vec m`. -/
theorem convexOn_univ_stage2RUpper (pk : Fin m → ℝ) (i : Fin m) :
    ConvexOn ℝ Set.univ (fun p : Vec m ↦ stage2RUpper pk p i) :=
  convexOn_exp.comp_affineMap (stage2UpperExpAffine pk i)

/-- Tightness of `stage2RUpper` at the linearization point `p = pᵏ`. -/
@[simp]
theorem stage2RUpper_self (pk : Fin m → ℝ) (i : Fin m) :
    stage2RUpper pk pk i = (Finset.univ : Finset (Fin m)).softmax pk i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i⟩
  simp [stage2RUpper, lseTangent, logSumExpLin, Finset.softmax_apply, Finset.exp_logSumExp hne pk,
    Real.exp_sub]

/-- **Lemma 1**: `stage2RLower` lower-bounds `softmax p i`
everywhere on `Fin m → ℝ`. -/
theorem stage2RLower_le_softmax (pk p : Fin m → ℝ) (i : Fin m) :
    stage2RLower pk p i ≤ (Finset.univ : Finset (Fin m)).softmax p i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i⟩
  have hsum : (Finset.univ : Finset (Fin m)).softmax p i +
      ∑ j ∈ Finset.univ.erase i, (Finset.univ : Finset (Fin m)).softmax p j = 1 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ Finset.univ.softmax p j) (Finset.mem_univ i)).trans
      (Finset.sum_softmax hne p)
  have hle : ∑ j ∈ Finset.univ.erase i, (Finset.univ : Finset (Fin m)).softmax p j ≤
      ∑ j ∈ Finset.univ.erase i, Real.exp (p j - lseTangent pk p) :=
    Finset.sum_le_sum fun j _ ↦ softmax_le_stage2RUpper pk p j
  rw [stage2RLower]
  linarith

private lemma convexOn_univ_sum {E α : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset α) (f : α → E → ℝ) (hf : ∀ j ∈ s, ConvexOn ℝ Set.univ (f j)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) convex_univ
  | @insert a t ha ih =>
    have hf_a : ConvexOn ℝ Set.univ (f a) := hf a (Finset.mem_insert_self a t)
    have hf_t : ConvexOn ℝ Set.univ (fun x ↦ ∑ j ∈ t, f j x) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x : E ↦ ∑ j ∈ insert a t, f j x) = fun x ↦ f a x + ∑ j ∈ t, f j x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact hf_a.add hf_t

/-- **Lemma 1**: `p ↦ stage2RLower pᵏ p i` is globally concave
on `Vec m`. -/
theorem concaveOn_univ_stage2RLower (pk : Fin m → ℝ) (i : Fin m) :
    ConcaveOn ℝ Set.univ (fun p : Vec m ↦ stage2RLower pk p i) := by
  have hsum_cvx :
      ConvexOn ℝ Set.univ (fun p : Vec m ↦ ∑ j ∈ Finset.univ.erase i, stage2RUpper pk p j) :=
    convexOn_univ_sum (Finset.univ.erase i) (fun j (p : Vec m) ↦ stage2RUpper pk p j)
      fun j _ ↦ convexOn_univ_stage2RUpper pk j
  have heq : (fun p : Vec m ↦ stage2RLower pk p i) =
      fun p : Vec m ↦ (1 : ℝ) + (- ∑ j ∈ Finset.univ.erase i, stage2RUpper pk p j) := by
    ext p
    simp [stage2RLower, stage2RUpper, sub_eq_add_neg]
  rw [heq]
  exact (concaveOn_const (1 : ℝ) convex_univ).add hsum_cvx.neg

/-- Tightness of `stage2RLower` at the linearization point `p = pᵏ`. -/
@[simp]
theorem stage2RLower_self (pk : Fin m → ℝ) (i : Fin m) :
    stage2RLower pk pk i = (Finset.univ : Finset (Fin m)).softmax pk i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i⟩
  have hsum : (Finset.univ : Finset (Fin m)).softmax pk i +
      ∑ j ∈ Finset.univ.erase i, (Finset.univ : Finset (Fin m)).softmax pk j = 1 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ Finset.univ.softmax pk j) (Finset.mem_univ i)).trans
      (Finset.sum_softmax hne pk)
  have hterm : ∑ j ∈ Finset.univ.erase i, Real.exp (pk j - lseTangent pk pk) =
      ∑ j ∈ Finset.univ.erase i, (Finset.univ : Finset (Fin m)).softmax pk j :=
    Finset.sum_congr rfl fun j _ ↦ stage2RUpper_self pk j
  rw [stage2RLower, hterm]
  linarith

/-- Convex feasible set `{p ∈ Vec m | rLow ≤ stage2RLower pᵏ p i ∧ stage2RUpper pᵏ p i ≤ rUp}`
from Theorem 2. -/
def stage2ConstraintSet (pk : Fin m → ℝ) (i : Fin m) (rLow rUp : ℝ) : Set (Vec m) :=
  {p : Vec m | rLow ≤ stage2RLower pk p i ∧ stage2RUpper pk p i ≤ rUp}

/-- **Theorem 2**: `stage2ConstraintSet` is convex in `Vec m`. -/
theorem convex_stage2ConstraintSet (pk : Fin m → ℝ) (i : Fin m) (rLow rUp : ℝ) :
    Convex ℝ (stage2ConstraintSet pk i rLow rUp) := by
  have hset : stage2ConstraintSet pk i rLow rUp =
      {p : Vec m | p ∈ Set.univ ∧ rLow ≤ stage2RLower pk p i} ∩
        {p : Vec m | p ∈ Set.univ ∧ stage2RUpper pk p i ≤ rUp} := by
    ext p
    simp [stage2ConstraintSet]
  rw [hset]
  exact ((concaveOn_univ_stage2RLower pk i).convex_ge rLow).inter
    ((convexOn_univ_stage2RUpper pk i).convex_le rUp)

/-- **Theorem 2**: the convex bounds
`rLow ≤ R̲(p) ∧ R̄(p) ≤ rUp` are sufficient for `rLow ≤ softmax(p)ᵢ ≤ rUp`. -/
theorem stage2_constraints_sufficient {pk : Fin m → ℝ} {i : Fin m} {rLow rUp : ℝ} {p : Fin m → ℝ}
    (hlow : rLow ≤ stage2RLower pk p i) (hup : stage2RUpper pk p i ≤ rUp) :
    rLow ≤ (Finset.univ : Finset (Fin m)).softmax p i ∧
      (Finset.univ : Finset (Fin m)).softmax p i ≤ rUp :=
  ⟨hlow.trans (stage2RLower_le_softmax pk p i), (softmax_le_stage2RUpper pk p i).trans hup⟩

/-- **Theorem 2**: at the linearization point `pᵏ`, the convex
constraints are equivalent to (and necessary for) `rLow ≤ softmax(pᵏ)ᵢ ≤ rUp`. -/
theorem stage2_constraints_iff_at_center (pk : Fin m → ℝ) (i : Fin m) (rLow rUp : ℝ) :
    rLow ≤ (Finset.univ : Finset (Fin m)).softmax pk i ∧
      (Finset.univ : Finset (Fin m)).softmax pk i ≤ rUp ↔
        rLow ≤ stage2RLower pk pk i ∧ stage2RUpper pk pk i ≤ rUp := by
  rw [stage2RLower_self, stage2RUpper_self]

/-- Exact gap identity for Stage 2:
`R̄ᵢ(p) - R̲ᵢ(p) = exp(LSE(p) - LSE_lin(p; pᵏ)) - 1` (independent of `i`). -/
theorem stage2RUpper_sub_stage2RLower (pk p : Fin m → ℝ) (i : Fin m) :
    stage2RUpper pk p i - stage2RLower pk p i =
      Real.exp ((Finset.univ : Finset (Fin m)).logSumExp p - lseTangent pk p) - 1 := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i⟩
  let Δ : ℝ := (Finset.univ : Finset (Fin m)).logSumExp p - lseTangent pk p
  have hexp : ∀ j : Fin m,
      Real.exp (p j - lseTangent pk p) =
        (Finset.univ : Finset (Fin m)).softmax p j * Real.exp Δ := by
    intro j
    rw [Finset.softmax_apply, ← Finset.exp_logSumExp hne p, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    simp only [Δ]
    ring
  have hsum :
      stage2RUpper pk p i + ∑ j ∈ Finset.univ.erase i, Real.exp (p j - lseTangent pk p) =
        Real.exp Δ := by
    rw [stage2RUpper, hexp i]
    have hsplit : ∑ j ∈ Finset.univ.erase i, Real.exp (p j - lseTangent pk p) =
        (∑ j ∈ Finset.univ.erase i, (Finset.univ : Finset (Fin m)).softmax p j) * Real.exp Δ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ hexp j
    rw [hsplit, ← add_mul,
      Finset.add_sum_erase Finset.univ (fun j ↦ Finset.univ.softmax p j) (Finset.mem_univ i),
      Finset.sum_softmax hne p, one_mul]
  rw [stage2RLower]
  linarith

/-- Unconditional quadratic upper bound on the Stage-2 gap `R̄ᵢ(p) - R̲ᵢ(p)`:
`R̄ᵢ(p) - R̲ᵢ(p) ≤ ((1/2) ‖p - pᵏ‖²) exp((1/2) ‖p - pᵏ‖²)`. -/
theorem stage2RUpper_sub_stage2RLower_le (pk p : Vec m) (i : Fin m) :
    stage2RUpper pk p i - stage2RLower pk p i ≤
      ((1 / 2 : ℝ) * ‖p - pk‖ ^ 2) * Real.exp ((1 / 2 : ℝ) * ‖p - pk‖ ^ 2) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i⟩
  let Δ : ℝ := (Finset.univ : Finset (Fin m)).logSumExp p - lseTangent pk p
  have hΔ_nonneg : 0 ≤ Δ := sub_nonneg.mpr (logSumExp_tangent_le hne pk p)
  have hΔ_le : Δ ≤ (1 / 2 : ℝ) * ‖p - pk‖ ^ 2 := by
    have hq := logSumExp_sub_tangent_le hne pk p
    have hnorm : ∑ j : Fin m, (p j - pk j) ^ 2 = ‖p - pk‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm] at hq
    exact hq
  have hexp_sub : Real.exp Δ - 1 ≤ Δ * Real.exp Δ := by
    have h := Real.add_one_le_exp (-Δ)
    rw [Real.exp_neg] at h
    have hpos : 0 < Real.exp Δ := Real.exp_pos Δ
    have h1 := mul_le_mul_of_nonneg_right h hpos.le
    rw [add_mul, one_mul, inv_mul_cancel₀ hpos.ne'] at h1
    linarith
  rw [stage2RUpper_sub_stage2RLower]
  exact hexp_sub.trans (mul_le_mul hΔ_le (Real.exp_le_exp.mpr hΔ_le) (Real.exp_nonneg _)
    (by positivity))

end Stage2Bounds

/-! ### Matrix-valued Stage-2 softmax bounds -/

section Stage2Matrix

/-- Matrix entrywise Stage-2 concave lower bound `R̲(P)` at linearization matrix `Pᵏ`. -/
noncomputable def stage2MatRLower {n : ℕ} (Pk P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ stage2RLower (Pk i) (P i) j

/-- Matrix entrywise Stage-2 convex upper bound `R̄(P)` at linearization matrix `Pᵏ`. -/
noncomputable def stage2MatRUpper {n : ℕ} (Pk P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ stage2RUpper (Pk i) (P i) j

theorem stage2MatRLower_le_rowSoftmax {n : ℕ} (Pk P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    stage2MatRLower Pk P i j ≤ rowSoftmax P i j :=
  stage2RLower_le_softmax (Pk i) (P i) j

theorem rowSoftmax_le_stage2MatRUpper {n : ℕ} (Pk P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rowSoftmax P i j ≤ stage2MatRUpper Pk P i j :=
  softmax_le_stage2RUpper (Pk i) (P i) j

@[simp]
theorem stage2MatRLower_self {n : ℕ} (Pk : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    stage2MatRLower Pk Pk i j = rowSoftmax Pk i j :=
  stage2RLower_self (Pk i) j

@[simp]
theorem stage2MatRUpper_self {n : ℕ} (Pk : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    stage2MatRUpper Pk Pk i j = rowSoftmax Pk i j :=
  stage2RUpper_self (Pk i) j

/-- Row-wise concavity of `P ↦ stage2MatRLower Pᵏ (vecToMat P) i j` on `MatVec n n`. -/
theorem concaveOn_univ_stage2MatRLower {n : ℕ} (Pk : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ConcaveOn ℝ Set.univ (fun P : MatVec n n ↦ stage2MatRLower Pk (vecToMat P) i j) := by
  let rowL : MatVec n n →ₗ[ℝ] Vec n :=
    { toFun := fun P ↦ matRow (vecToMat P) i
      map_add' := fun A B ↦ rfl
      map_smul' := fun r A ↦ rfl }
  have heq : (fun P : MatVec n n ↦ stage2MatRLower Pk (vecToMat P) i j) =
      fun P ↦ stage2RLower (Pk i) (rowL P) j := rfl
  rw [heq]
  exact (concaveOn_univ_stage2RLower (Pk i) j).comp_linearMap rowL

/-- Row-wise convexity of `P ↦ stage2MatRUpper Pᵏ (vecToMat P) i j` on `MatVec n n`. -/
theorem convexOn_univ_stage2MatRUpper {n : ℕ} (Pk : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ConvexOn ℝ Set.univ (fun P : MatVec n n ↦ stage2MatRUpper Pk (vecToMat P) i j) := by
  let rowL : MatVec n n →ₗ[ℝ] Vec n :=
    { toFun := fun P ↦ matRow (vecToMat P) i
      map_add' := fun A B ↦ rfl
      map_smul' := fun r A ↦ rfl }
  have heq : (fun P : MatVec n n ↦ stage2MatRUpper Pk (vecToMat P) i j) =
      fun P ↦ stage2RUpper (Pk i) (rowL P) j := rfl
  rw [heq]
  exact (convexOn_univ_stage2RUpper (Pk i) j).comp_linearMap rowL

end Stage2Matrix

end Papers.arxiv_2605_14846
