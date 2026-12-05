module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2604_20287.Interpolation

/-!
# Domain Splitting and Dyadic Square Partition

This module formalizes the geometric domain decomposition of Scardia and Tolotti
(`arXiv:2604.20287`, Section 2.1 and Section 2.3): the four vertical strips
`\Sigma_{-\theta}, \Sigma_1, \Sigma_2, \Sigma_\theta`, the dyadic periodicity parameters
`r_{\bar n_i}` and adjusted core radii `r_{0,i} \in [\lambda\varepsilon, 2\lambda\varepsilon)`
(ensuring integer dyadic depths `\bar n_i \in \mathbb{N}`), the translated squares `Q_i^k`,
the dyadic triangles `\Delta_i^{a,n}, \Delta_i^{b,n}`, trapezoids `T_i^a, T_i^b`, and
half-square complements `Q_1^l, Q_2^r`, as well as exact covering and area bounds.

## Main declarations

* `rTarget`, `dyadicDepth`, `adjCoreRadius`, `dyadicRadius`: target strip half-widths and
  integer dyadic discretization parameters.
* `stripOuterLeft`, `stripInnerLeft`, `stripInnerRight`, `stripOuterRight`: four vertical
  strips partitioning `\Omega = [-L, L] \times [-2L, 0]`.
* `stripCount`, `transVec`, `centeredSquare`, `translatedSquare`: covering of `\Sigma_i` by
  translated squares `Q_i^k`.
* `coreSquare`, `coreBoundary`, `halfSquareComp`, `trapA`, `trapB`, `triA`, `triB`: partition
  components of `Q_i` and exact covering theorem `square_partition_eq`.
* `literalHalfSquareLeft`, `literal_partition_missing_point`: counterexample showing why
  `[-r_{\bar n_1}, 0]^2 \setminus D_0` must be read as
  `([-r_{\bar n_1}, 0] \times [-r_{\bar n_1}, r_{\bar n_1}]) \setminus D_0`.
* `volume_triUnion_le`, `volume_thickening_coreBoundary_le`: Lebesgue measure upper bounds.

## Source correspondence

* `main.tex`, Section 2.1 (Eqs. (5)--(9), Figure 2), Section 2.3 (Eq. (14), Footnote 3),
  and Section 2.4 (Eqs. (18), (22)).
* Note on Section 2.1 (unnumbered display following Eqs. (8)--(9)): the half-square
  complements `Q_1^l` and `Q_2^r` are written `[-r_{\bar n_1}, 0]^2 \setminus D_0` and
  `[0, r_{\bar n_2}]^2 \setminus D_0` in the source text rather than
  `([-r_{\bar n_1}, 0] \times [-r_{\bar n_1}, r_{\bar n_1}]) \setminus D_0` and
  `([0, r_{\bar n_2}] \times [-r_{\bar n_2}, r_{\bar n_2}]) \setminus D_0`; see
  `literal_partition_missing_point` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2604_20287

open MeasureTheory Set
open scoped ENNReal

/-- Target strip half-width `r_{\bar n_i}` from rank-one compatibility along
`\Sigma_1 \cap \Sigma_2`:
`r_{\bar n_1} = -(\tau\varepsilon / 4) \sin(\varphi - \eta) / (\sin\theta \sin\eta)` and
`r_{\bar n_2} = (\tau\varepsilon / 4) \sin(\varphi - \eta) / (\sin\theta \sin\varphi)`. -/
noncomputable def rTarget (τ eps θ φ η : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then
    -(τ * eps / 4) * (Real.sin (φ - η) / (Real.sin θ * Real.sin η))
  else
    (τ * eps / 4) * (Real.sin (φ - η) / (Real.sin θ * Real.sin φ))

@[simp]
theorem rTarget_zero (τ eps θ φ η : ℝ) :
    rTarget τ eps θ φ η 0 =
      -(τ * eps / 4) * (Real.sin (φ - η) / (Real.sin θ * Real.sin η)) := rfl

@[simp]
theorem rTarget_one (τ eps θ φ η : ℝ) :
    rTarget τ eps θ φ η 1 =
      (τ * eps / 4) * (Real.sin (φ - η) / (Real.sin θ * Real.sin φ)) := rfl

/-- Positivity of `rTarget` under the orientation sign conditions `\sin\theta > 0`,
`\sin(\varphi - \eta) > 0`, `\sin\varphi > 0`, and `\sin\eta < 0`. -/
theorem rTarget_pos {τ eps θ φ η : ℝ} (hτ : 0 < τ) (heps : 0 < eps)
    (hsinθ : 0 < Real.sin θ) (hsin_diff : 0 < Real.sin (φ - η))
    (hsinφ : 0 < Real.sin φ) (hsinη : Real.sin η < 0) (i : Fin 2) :
    0 < rTarget τ eps θ φ η i := by
  fin_cases i
  · simp only
    have hden : Real.sin θ * Real.sin η < 0 := mul_neg_of_pos_of_neg hsinθ hsinη
    have hfrac : Real.sin (φ - η) / (Real.sin θ * Real.sin η) < 0 :=
      div_neg_of_pos_of_neg hsin_diff hden
    have hpre : -(τ * eps / 4) < 0 := by linarith [mul_pos hτ heps]
    exact mul_pos_of_neg_of_neg hpre hfrac
  · simp only
    have hden : 0 < Real.sin θ * Real.sin φ := mul_pos hsinθ hsinφ
    have hfrac : 0 < Real.sin (φ - η) / (Real.sin θ * Real.sin φ) := div_pos hsin_diff hden
    have hpre : 0 < τ * eps / 4 := by linarith [mul_pos hτ heps]
    exact mul_pos hpre hfrac

/-- Integer dyadic depth `\bar n(r) = \lfloor \log_2(r / (\lambda\varepsilon)) \rfloor`
for an arbitrary target half-width `r > 0`. -/
noncomputable def dyadicDepthOf (r lam eps : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (r / (lam * eps)))

/-- Adjusted inner core half-side `r_0(r) = r / 2^{\bar n(r)}` for a target half-width `r`. -/
noncomputable def adjCoreRadiusOf (r lam eps : ℝ) : ℝ :=
  r / (2 : ℝ) ^ (dyadicDepthOf r lam eps)

/-- Integer dyadic depth `\bar n_i = \lfloor \log_2(r_{\bar n_i} / (\lambda\varepsilon)) \rfloor`
ensuring `\bar n_i \in \mathbb{N}` with adjusted core radius
`r_{0,i} \in [\lambda\varepsilon, 2\lambda\varepsilon)`. -/
noncomputable def dyadicDepth (τ lam eps θ φ η : ℝ) (i : Fin 2) : ℕ :=
  dyadicDepthOf (rTarget τ eps θ φ η i) lam eps

/-- Adjusted inner core half-side `r_{0,i} = r_{\bar n_i} / 2^{\bar n_i}`. -/
noncomputable def adjCoreRadius (τ lam eps θ φ η : ℝ) (i : Fin 2) : ℝ :=
  adjCoreRadiusOf (rTarget τ eps θ φ η i) lam eps

theorem dyadicDepth_def (τ lam eps θ φ η : ℝ) (i : Fin 2) :
    dyadicDepth τ lam eps θ φ η i = dyadicDepthOf (rTarget τ eps θ φ η i) lam eps := rfl

theorem adjCoreRadius_def (τ lam eps θ φ η : ℝ) (i : Fin 2) :
    adjCoreRadius τ lam eps θ φ η i = adjCoreRadiusOf (rTarget τ eps θ φ η i) lam eps := rfl

/-- Dyadic radius `r_n = 2^n r_0`. -/
def dyadicRadius (r₀ : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * r₀

@[simp]
theorem dyadicRadius_zero (r₀ : ℝ) : dyadicRadius r₀ 0 = r₀ := by
  simp [dyadicRadius]

theorem dyadicRadius_succ (r₀ : ℝ) (n : ℕ) :
    dyadicRadius r₀ (n + 1) = 2 * dyadicRadius r₀ n := by
  simp only [dyadicRadius, pow_succ']
  ring

theorem dyadicRadius_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) : 0 < dyadicRadius r₀ n := by
  unfold dyadicRadius
  positivity

theorem dyadicRadius_mono {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {m n : ℕ} (hmn : m ≤ n) :
    dyadicRadius r₀ m ≤ dyadicRadius r₀ n := by
  unfold dyadicRadius
  gcongr
  norm_num

/-- Evaluating `dyadicRadius` at `dyadicDepthOf` recovers `r` exactly. -/
theorem dyadicRadius_adjCoreRadiusOf_depth (r lam eps : ℝ) :
    dyadicRadius (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps) = r := by
  unfold dyadicRadius adjCoreRadiusOf
  have hpow : (2 : ℝ) ^ (dyadicDepthOf r lam eps) ≠ 0 := pow_ne_zero _ two_ne_zero
  exact mul_div_cancel₀ _ hpow

/-- Evaluating `dyadicRadius` at `dyadicDepth` recovers the exact target half-width `rTarget`. -/
theorem dyadicRadius_adjCoreRadius_depth (τ lam eps θ φ η : ℝ) (i : Fin 2) :
    dyadicRadius (adjCoreRadius τ lam eps θ φ η i) (dyadicDepth τ lam eps θ φ η i) =
      rTarget τ eps θ φ η i :=
  dyadicRadius_adjCoreRadiusOf_depth _ _ _

/-- Upper bound `\bar n(r) \le \log_2(r / (\lambda\varepsilon))` when `\lambda\varepsilon \le r`. -/
theorem dyadicDepthOf_le_logb {r lam eps : ℝ}
    (hle : lam * eps ≤ r) (hcore : 0 < lam * eps) :
    ((dyadicDepthOf r lam eps : ℕ) : ℝ) ≤ Real.logb 2 (r / (lam * eps)) := by
  have hq : 1 ≤ r / (lam * eps) := (one_le_div hcore).mpr hle
  have hlog : 0 ≤ Real.logb 2 (r / (lam * eps)) := Real.logb_nonneg one_lt_two hq
  exact Nat.floor_le hlog

/-- Upper bound `\bar n_i \le \log_2(r_{\bar n_i} / (\lambda\varepsilon))` when
`\lambda\varepsilon \le r_{\bar n_i}`. -/
theorem dyadicDepth_le_logb {τ lam eps θ φ η : ℝ} {i : Fin 2}
    (hle : lam * eps ≤ rTarget τ eps θ φ η i) (hcore : 0 < lam * eps) :
    ((dyadicDepth τ lam eps θ φ η i : ℕ) : ℝ) ≤
      Real.logb 2 (rTarget τ eps θ φ η i / (lam * eps)) :=
  dyadicDepthOf_le_logb hle hcore

/-- The adjusted core radius satisfies `\lambda\varepsilon \le r_0(r) < 2\lambda\varepsilon`
whenever `\lambda\varepsilon \le r`. -/
theorem adjCoreRadiusOf_mem_Ico {r lam eps : ℝ}
    (hle : lam * eps ≤ r) (hcore : 0 < lam * eps) :
    lam * eps ≤ adjCoreRadiusOf r lam eps ∧ adjCoreRadiusOf r lam eps < 2 * lam * eps := by
  set q := r / (lam * eps)
  set n := dyadicDepthOf r lam eps
  have hq1 : 1 ≤ q := (one_le_div hcore).mpr hle
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hn_le : (n : ℝ) ≤ Real.logb 2 q := dyadicDepthOf_le_logb hle hcore
  have hn_gt : Real.logb 2 q < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow1 : (2 : ℝ) ^ n ≤ q := by
    calc
      (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 q := Real.rpow_le_rpow_of_exponent_le one_le_two hn_le
      _ = q := Real.rpow_logb zero_lt_two (by norm_num) hqpos
  have hpow2 : q < 2 * (2 : ℝ) ^ n := by
    calc
      q = (2 : ℝ) ^ Real.logb 2 q := (Real.rpow_logb zero_lt_two (by norm_num) hqpos).symm
      _ < (2 : ℝ) ^ ((n : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hn_gt
      _ = 2 * (2 : ℝ) ^ n := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_natCast, mul_comm]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  refine ⟨?_, ?_⟩
  · unfold adjCoreRadiusOf
    rw [le_div_iff₀ h2n_pos]
    calc
      lam * eps * (2 : ℝ) ^ n ≤ lam * eps * q := by gcongr
      _ = r := mul_div_cancel₀ _ (ne_of_gt hcore)
  · unfold adjCoreRadiusOf
    rw [div_lt_iff₀ h2n_pos]
    calc
      r = lam * eps * q := (mul_div_cancel₀ _ (ne_of_gt hcore)).symm
      _ < lam * eps * (2 * (2 : ℝ) ^ n) := by gcongr
      _ = 2 * lam * eps * (2 : ℝ) ^ n := by ring

/-- The adjusted core radius satisfies `\lambda\varepsilon \le r_{0,i} < 2\lambda\varepsilon`
whenever `\lambda\varepsilon \le r_{\bar n_i}`. -/
theorem adjCoreRadius_mem_Ico {τ lam eps θ φ η : ℝ} {i : Fin 2}
    (hle : lam * eps ≤ rTarget τ eps θ φ η i) (hcore : 0 < lam * eps) :
    lam * eps ≤ adjCoreRadius τ lam eps θ φ η i ∧
      adjCoreRadius τ lam eps θ φ η i < 2 * lam * eps :=
  adjCoreRadiusOf_mem_Ico hle hcore

/-- When `2\lambda\varepsilon \le r`, the integer dyadic depth satisfies `\bar n(r) \ge 1`. -/
theorem one_le_dyadicDepthOf {r lam eps : ℝ}
    (hle : 2 * lam * eps ≤ r) (hcore : 0 < lam * eps) :
    1 ≤ dyadicDepthOf r lam eps := by
  have hq : 2 ≤ r / (lam * eps) := by
    rw [le_div_iff₀ hcore]
    linarith
  have hlog : ((1 : ℕ) : ℝ) ≤ Real.logb 2 (r / (lam * eps)) := by
    calc
      ((1 : ℕ) : ℝ) = Real.logb 2 2 := by simp
      _ ≤ Real.logb 2 (r / (lam * eps)) :=
        Real.logb_le_logb_of_le one_lt_two zero_lt_two hq
  exact Nat.le_floor hlog

/-- When `2\lambda\varepsilon \le r_{\bar n_i}`, the integer dyadic depth satisfies
`\bar n_i \ge 1`. -/
theorem one_le_dyadicDepth {τ lam eps θ φ η : ℝ} {i : Fin 2}
    (hle : 2 * lam * eps ≤ rTarget τ eps θ φ η i) (hcore : 0 < lam * eps) :
    1 ≤ dyadicDepth τ lam eps θ φ η i :=
  one_le_dyadicDepthOf hle hcore

/-- Outer left strip `\Sigma_{-\theta} = [-L, -2\ell_1] \times [-2L, 0]`. -/
def stripOuterLeft (L ℓ₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (-L) (-2 * ℓ₁) ∧ x 1 ∈ Icc (-2 * L) 0}

/-- Inner left dislocation strip `\Sigma_1 = [-2\ell_1, 0] \times [-2L, 0]`. -/
def stripInnerLeft (L ℓ₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (-2 * ℓ₁) 0 ∧ x 1 ∈ Icc (-2 * L) 0}

/-- Inner right dislocation strip `\Sigma_2 = [0, 2\ell_2] \times [-2L, 0]`. -/
def stripInnerRight (L ℓ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc 0 (2 * ℓ₂) ∧ x 1 ∈ Icc (-2 * L) 0}

/-- Outer right strip `\Sigma_\theta = [2\ell_2, L] \times [-2L, 0]`. -/
def stripOuterRight (L ℓ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (2 * ℓ₂) L ∧ x 1 ∈ Icc (-2 * L) 0}

/-- Exact vertical-strip decomposition `\Omega = \Sigma_{-\theta} \cup \Sigma_1 \cup \Sigma_2
\cup \Sigma_\theta`. -/
theorem crystalDomain_eq_union_strips {L ℓ₁ ℓ₂ : ℝ} (h₁ : 0 ≤ ℓ₁) (h₂ : 0 ≤ ℓ₂)
    (hL₁ : 2 * ℓ₁ ≤ L) (hL₂ : 2 * ℓ₂ ≤ L) :
    crystalDomain L =
      stripOuterLeft L ℓ₁ ∪ stripInnerLeft L ℓ₁ ∪
        stripInnerRight L ℓ₂ ∪ stripOuterRight L ℓ₂ := by
  ext x
  simp only [mem_crystalDomain_iff, stripOuterLeft, stripInnerLeft, stripInnerRight,
    stripOuterRight, mem_union, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hx0a, hx0b, hx1a, hx1b⟩
    by_cases hA : x 0 ≤ -2 * ℓ₁
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hx0a, hA⟩, hx1a, hx1b⟩))
    · by_cases hB : x 0 ≤ 0
      · exact Or.inl (Or.inl (Or.inr ⟨⟨by linarith, hB⟩, hx1a, hx1b⟩))
      · by_cases hC : x 0 ≤ 2 * ℓ₂
        · exact Or.inl (Or.inr ⟨⟨by linarith, hC⟩, hx1a, hx1b⟩)
        · exact Or.inr ⟨⟨by linarith, hx0b⟩, hx1a, hx1b⟩
  · rintro (((⟨⟨h0a, h0b⟩, h1⟩ | ⟨⟨h0a, h0b⟩, h1⟩) | ⟨⟨h0a, h0b⟩, h1⟩) | ⟨⟨h0a, h0b⟩, h1⟩) <;>
      exact ⟨by linarith, by linarith, h1.1, h1.2⟩

/-- Number of dyadic squares `N_i = \lceil L / \ell_i \rceil` in strip `\Sigma_i`. -/
noncomputable def stripCount (L ℓ : ℝ) : ℕ :=
  Nat.ceil (L / ℓ)

/-- Zero-indexed translation vector `t_{i,k} = (-1)^i \ell_i e_1 - (2k+1)\ell_i e_2`
(corresponding to `k+1` in 1-indexed notation). -/
noncomputable def transVec (i : Fin 2) (ℓ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkVec (-sideSign i * ℓ) (-(2 * (k : ℝ) + 1) * ℓ)

@[simp]
theorem transVec_apply_zero (i : Fin 2) (ℓ : ℝ) (k : ℕ) :
    transVec i ℓ k 0 = -sideSign i * ℓ := rfl

@[simp]
theorem transVec_apply_one (i : Fin 2) (ℓ : ℝ) (k : ℕ) :
    transVec i ℓ k 1 = -(2 * (k : ℝ) + 1) * ℓ := rfl

/-- Centered square `Q_i = [-\ell, \ell]^2`. -/
def centeredSquare (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (-ℓ) ℓ ∧ x 1 ∈ Icc (-ℓ) ℓ}

/-- Translated square `Q_i^k = Q_i + t_{i,k}`. -/
noncomputable def translatedSquare (i : Fin 2) (ℓ : ℝ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x - transVec i ℓ k ∈ centeredSquare ℓ}

/-- The translated squares `Q_1^k` (`0 \le k < N_1`) cover `\Sigma_1`. -/
theorem stripInnerLeft_subset_iUnion_translatedSquare {L ℓ₁ : ℝ} (hL : 0 < L) (hℓ₁ : 0 < ℓ₁) :
    stripInnerLeft L ℓ₁ ⊆ ⋃ k ∈ Finset.range (stripCount L ℓ₁), translatedSquare 0 ℓ₁ k := by
  intro x hx
  rcases hx with ⟨⟨hx0a, hx0b⟩, hx1a, hx1b⟩
  simp only [Finset.mem_range, mem_iUnion, exists_prop, translatedSquare, centeredSquare,
    mem_ofPred_eq, PiLp.sub_apply, transVec_apply_zero, transVec_apply_one, sideSign_zero, mem_Icc]
  have hN_pos : 1 ≤ stripCount L ℓ₁ := Nat.ceil_pos.mpr (div_pos hL hℓ₁)
  set k₀ := Nat.floor (-x 1 / (2 * ℓ₁))
  set k := min k₀ (stripCount L ℓ₁ - 1)
  have hk₀_nonneg : 0 ≤ -x 1 / (2 * ℓ₁) := div_nonneg (by linarith) (by positivity)
  have hk₀_le : (k₀ : ℝ) ≤ -x 1 / (2 * ℓ₁) := Nat.floor_le hk₀_nonneg
  have hk₀_gt : -x 1 / (2 * ℓ₁) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN : L / ℓ₁ ≤ (stripCount L ℓ₁ : ℝ) := Nat.le_ceil _
  have h2N : L ≤ (stripCount L ℓ₁ : ℝ) * ℓ₁ := (div_le_iff₀ hℓ₁).mp hN
  have hk_lt_N : k < stripCount L ℓ₁ := lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have hk_le_k₀ : (k : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr (Nat.min_le_left _ _)
  have h1_le : (k : ℝ) * (2 * ℓ₁) ≤ -x 1 := by
    calc
      (k : ℝ) * (2 * ℓ₁) ≤ (k₀ : ℝ) * (2 * ℓ₁) := by gcongr
      _ ≤ -x 1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ℓ₁)).mp hk₀_le
  have h1_gt : -x 1 ≤ ((k : ℝ) + 1) * (2 * ℓ₁) := by
    rcases le_total k₀ (stripCount L ℓ₁ - 1) with hle | hge
    · have hk_eq : (k : ℝ) = (k₀ : ℝ) := by simp [k, Nat.min_eq_left hle]
      have h1 : -x 1 < ((k₀ : ℝ) + 1) * (2 * ℓ₁) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ℓ₁)).mp hk₀_gt
      rw [hk_eq]; exact le_of_lt h1
    · have hk_eq : k = stripCount L ℓ₁ - 1 := Nat.min_eq_right hge
      have hk1 : ((k : ℝ) + 1) = (stripCount L ℓ₁ : ℝ) := by
        rw [hk_eq, ← Nat.cast_add_one, Nat.sub_add_cancel hN_pos]
      rw [hk1]
      linarith [show (stripCount L ℓ₁ : ℝ) * (2 * ℓ₁) = 2 * ((stripCount L ℓ₁ : ℝ) * ℓ₁) by ring]
  refine ⟨k, hk_lt_N, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The translated squares `Q_2^k` (`0 \le k < N_2`) cover `\Sigma_2`. -/
theorem stripInnerRight_subset_iUnion_translatedSquare {L ℓ₂ : ℝ} (hL : 0 < L) (hℓ₂ : 0 < ℓ₂) :
    stripInnerRight L ℓ₂ ⊆ ⋃ k ∈ Finset.range (stripCount L ℓ₂), translatedSquare 1 ℓ₂ k := by
  intro x hx
  rcases hx with ⟨⟨hx0a, hx0b⟩, hx1a, hx1b⟩
  simp only [Finset.mem_range, mem_iUnion, exists_prop, translatedSquare, centeredSquare,
    mem_ofPred_eq, PiLp.sub_apply, transVec_apply_zero, transVec_apply_one, sideSign_one, mem_Icc]
  have hN_pos : 1 ≤ stripCount L ℓ₂ := Nat.ceil_pos.mpr (div_pos hL hℓ₂)
  set k₀ := Nat.floor (-x 1 / (2 * ℓ₂))
  set k := min k₀ (stripCount L ℓ₂ - 1)
  have hk₀_nonneg : 0 ≤ -x 1 / (2 * ℓ₂) := div_nonneg (by linarith) (by positivity)
  have hk₀_le : (k₀ : ℝ) ≤ -x 1 / (2 * ℓ₂) := Nat.floor_le hk₀_nonneg
  have hk₀_gt : -x 1 / (2 * ℓ₂) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN : L / ℓ₂ ≤ (stripCount L ℓ₂ : ℝ) := Nat.le_ceil _
  have h2N : L ≤ (stripCount L ℓ₂ : ℝ) * ℓ₂ := (div_le_iff₀ hℓ₂).mp hN
  have hk_lt_N : k < stripCount L ℓ₂ := lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have hk_le_k₀ : (k : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr (Nat.min_le_left _ _)
  have h1_le : (k : ℝ) * (2 * ℓ₂) ≤ -x 1 := by
    calc
      (k : ℝ) * (2 * ℓ₂) ≤ (k₀ : ℝ) * (2 * ℓ₂) := by gcongr
      _ ≤ -x 1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ℓ₂)).mp hk₀_le
  have h1_gt : -x 1 ≤ ((k : ℝ) + 1) * (2 * ℓ₂) := by
    rcases le_total k₀ (stripCount L ℓ₂ - 1) with hle | hge
    · have hk_eq : (k : ℝ) = (k₀ : ℝ) := by simp [k, Nat.min_eq_left hle]
      have h1 : -x 1 < ((k₀ : ℝ) + 1) * (2 * ℓ₂) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ℓ₂)).mp hk₀_gt
      rw [hk_eq]; exact le_of_lt h1
    · have hk_eq : k = stripCount L ℓ₂ - 1 := Nat.min_eq_right hge
      have hk1 : ((k : ℝ) + 1) = (stripCount L ℓ₂ : ℝ) := by
        rw [hk_eq, ← Nat.cast_add_one, Nat.sub_add_cancel hN_pos]
      rw [hk1]
      linarith [show (stripCount L ℓ₂ : ℝ) * (2 * ℓ₂) = 2 * ((stripCount L ℓ₂ : ℝ) * ℓ₂) by ring]
  refine ⟨k, hk_lt_N, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Inner core square `D_0 = [-r_0, r_0]^2`. -/
def coreSquare (r₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (-r₀) r₀ ∧ x 1 ∈ Icc (-r₀) r₀}

/-- Boundary `\partial D_0` of the inner core square. -/
def coreBoundary (r₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ coreSquare r₀ ∧ (|x 0| = r₀ ∨ |x 1| = r₀)}

theorem isCompact_coreSquare (r₀ : ℝ) : IsCompact (coreSquare r₀) := by
  have heq : coreSquare r₀ =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' Set.pi univ (fun _ : Fin 2 ↦ Icc (-r₀) r₀) := by
    ext x
    simp only [coreSquare, mem_image, mem_pi, mem_univ, forall_true_left, Fin.forall_fin_two,
      mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨![x 0, x 1], ⟨h0, h1⟩, ?_⟩
      ext <;> rfl
    · rintro ⟨y, ⟨h0, h1⟩, rfl⟩
      exact ⟨h0, h1⟩
  rw [heq]
  have hcont : Continuous (WithLp.equiv 2 (Fin 2 → ℝ)).symm := by
    have heq2 : (WithLp.equiv 2 (Fin 2 → ℝ)).symm =
        fun y : Fin 2 → ℝ ↦ y 0 • e₁ + y 1 • e₂ := by
      funext y; ext <;> simp
    rw [heq2]
    exact ((continuous_apply 0).smul continuous_const).add
      ((continuous_apply 1).smul continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image hcont

theorem isClosed_coreSquare (r₀ : ℝ) : IsClosed (coreSquare r₀) :=
  (isCompact_coreSquare r₀).isClosed

theorem isClosed_coreBoundary (r₀ : ℝ) : IsClosed (coreBoundary r₀) := by
  have heq : coreBoundary r₀ =
      coreSquare r₀ ∩ ({x | |x 0| = r₀} ∪ {x | |x 1| = r₀}) := by
    ext x; simp only [coreBoundary, mem_inter_iff, mem_union, mem_ofPred_eq]
  rw [heq]
  refine (isClosed_coreSquare r₀).inter (IsClosed.union ?_ ?_)
  · exact isClosed_eq (continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous))
      continuous_const
  · exact isClosed_eq (continuous_abs.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous))
      continuous_const

/-- Outer half-square complement `Q_1^l` (`i = 0`) or `Q_2^r` (`i = 1`):
`([-\ell, 0] \times [-\ell, \ell]) \setminus D_0` for `i = 0` and
`([0, \ell] \times [-\ell, \ell]) \setminus D_0` for `i = 1`. -/
def halfSquareComp (i : Fin 2) (r₀ ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -sideSign i * x 0 ∈ Icc 0 ℓ ∧ x 1 ∈ Icc (-ℓ) ℓ} \ coreSquare r₀

/-- Literal set `[-r_{\bar n_1}, 0]^2 \setminus D_0` written in the unnumbered display following
Eqs. (8)--(9) of the source preprint, recorded in `README.md#formalization-notes`. -/
def literalHalfSquareLeft (r₀ ℓ₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (-ℓ₁) 0 ∧ x 1 ∈ Icc (-ℓ₁) 0} \ coreSquare r₀

/-- Upper transition trapezoid `T_i^a`. -/
def trapA (i : Fin 2) (r₀ ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ sideSign i * x 0 ∧ sideSign i * x 0 ≤ x 1 ∧ r₀ ≤ x 1 ∧ x 1 ≤ ℓ}

/-- Lower transition trapezoid `T_i^b`. -/
def trapB (i : Fin 2) (r₀ ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ sideSign i * x 0 ∧ sideSign i * x 0 ≤ -x 1 ∧ r₀ ≤ -x 1 ∧ -x 1 ≤ ℓ}

/-- Upper dyadic triangle `\Delta_i^{a,n}` for `n \ge 1`. -/
def triA (i : Fin 2) (r₀ : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | dyadicRadius r₀ (n - 1) ≤ sideSign i * x 0 ∧
    x 1 ≤ sideSign i * x 0 ∧
    3 * sideSign i * x 0 - 4 * dyadicRadius r₀ (n - 1) ≤ x 1}

/-- Lower dyadic triangle `\Delta_i^{b,n}` for `n \ge 1`. -/
def triB (i : Fin 2) (r₀ : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | sideSign i * x 0 ≤ dyadicRadius r₀ n ∧
    -sideSign i * x 0 ≤ x 1 ∧
    x 1 ≤ 3 * sideSign i * x 0 - 4 * dyadicRadius r₀ (n - 1)}

/-- The union `\Delta_i^{a,n} \cup \Delta_i^{b,n}` equals the wedge
`\{r_{n-1} \le (-1)^{i+1} x_0 \le r_n,\ |x_1| \le (-1)^{i+1} x_0\}`. -/
theorem triA_union_triB_eq (i : Fin 2) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {n : ℕ} (hn : 1 ≤ n) :
    triA i r₀ n ∪ triB i r₀ n =
      {x | dyadicRadius r₀ (n - 1) ≤ sideSign i * x 0 ∧
        sideSign i * x 0 ≤ dyadicRadius r₀ n ∧
        -sideSign i * x 0 ≤ x 1 ∧ x 1 ≤ sideSign i * x 0} := by
  have hr_rel : dyadicRadius r₀ n = 2 * dyadicRadius r₀ (n - 1) := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hn_eq, dyadicRadius_succ]
  have hr_nonneg : 0 ≤ dyadicRadius r₀ (n - 1) := by
    unfold dyadicRadius; positivity
  ext x
  simp only [triA, triB, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨h1, ?_, by linarith, h2⟩
      linarith
    · refine ⟨?_, h1, h2, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hdiag : 3 * sideSign i * x 0 - 4 * dyadicRadius r₀ (n - 1) ≤ x 1
    · exact Or.inl ⟨h1, h4, hdiag⟩
    · exact Or.inr ⟨h2, h3, le_of_not_ge hdiag⟩

/-- Telescoping union of `\Delta_i^{a,n} \cup \Delta_i^{b,n}` over `n = 1, \dots, \bar n`. -/
theorem iUnion_triA_union_triB_eq (i : Fin 2) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {nBar : ℕ} (hnBar : 1 ≤ nBar) :
    (⋃ n ∈ Finset.Icc 1 nBar, (triA i r₀ n ∪ triB i r₀ n)) =
      {x | r₀ ≤ sideSign i * x 0 ∧ sideSign i * x 0 ≤ dyadicRadius r₀ nBar ∧
        -sideSign i * x 0 ≤ x 1 ∧ x 1 ≤ sideSign i * x 0} := by
  ext x
  simp only [Finset.mem_Icc, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨n, ⟨hn1, hnnBar⟩, hx⟩
    rw [triA_union_triB_eq i hr₀ hn1] at hx
    rcases hx with ⟨h1, h2, h3, h4⟩
    have hlow : r₀ ≤ dyadicRadius r₀ (n - 1) := by
      simpa using dyadicRadius_mono hr₀ (Nat.zero_le (n - 1))
    have hhigh : dyadicRadius r₀ n ≤ dyadicRadius r₀ nBar := dyadicRadius_mono hr₀ hnnBar
    exact ⟨le_trans hlow h1, le_trans h2 hhigh, h3, h4⟩
  · rintro ⟨hlow, hhigh, h3, h4⟩
    induction nBar, hnBar using Nat.le_induction with
    | base =>
      refine ⟨1, ⟨le_rfl, le_rfl⟩, ?_⟩
      rw [triA_union_triB_eq i hr₀ le_rfl]
      refine ⟨?_, hhigh, ?_, h4⟩ <;> simp at * <;> linarith
    | succ m hm ih =>
      by_cases hmid : sideSign i * x 0 ≤ dyadicRadius r₀ m
      · rcases ih hmid with ⟨n, ⟨hn1, hnm⟩, hxn⟩
        exact ⟨n, ⟨hn1, Nat.le_succ_of_le hnm⟩, hxn⟩
      · refine ⟨m + 1, ⟨Nat.le_add_left 1 m, le_rfl⟩, ?_⟩
        rw [triA_union_triB_eq i hr₀ (Nat.le_add_left 1 m)]
        refine ⟨le_of_not_ge hmid, hhigh, h3, h4⟩

/-- Exact partition identity for `Q_i = [-\ell_i, \ell_i]^2` (`\ell_i = 2^{\bar n_i} r_0`). -/
theorem square_partition_eq (i : Fin 2) {r₀ : ℝ} (hr₀ : 0 < r₀) {nBar : ℕ} (hnBar : 1 ≤ nBar) :
    let ℓ := dyadicRadius r₀ nBar
    coreSquare r₀ ∪ halfSquareComp i r₀ ℓ ∪ trapA i r₀ ℓ ∪ trapB i r₀ ℓ ∪
        (⋃ n ∈ Finset.Icc 1 nBar, (triA i r₀ n ∪ triB i r₀ n)) =
      centeredSquare ℓ := by
  intro ℓ
  have hℓ_ge : r₀ ≤ ℓ := by
    simpa [ℓ] using dyadicRadius_mono (le_of_lt hr₀) (Nat.zero_le nBar)
  rw [iUnion_triA_union_triB_eq i (le_of_lt hr₀) hnBar]
  ext x
  simp only [coreSquare, halfSquareComp, trapA, trapB, centeredSquare, mem_union, mem_sdiff,
    mem_ofPred_eq, mem_Icc]
  have hs_cases : sideSign i = 1 ∨ sideSign i = -1 := sideSign_eq_one_or_neg_one i
  constructor
  · rintro (((((⟨h0, h1⟩ | ⟨⟨h0, h1⟩, _⟩) | ⟨_, _, h1a, h1b⟩) | ⟨_, _, h1a, h1b⟩) |
      ⟨h0a, h0b, h1a, h1b⟩)) <;>
    rcases hs_cases with hs | hs <;> simp only [hs, one_mul, neg_one_mul, neg_neg] at * <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
    by_cases hD0 : x 0 ∈ Icc (-r₀) r₀ ∧ x 1 ∈ Icc (-r₀) r₀
    · exact Or.inl (Or.inl (Or.inl (Or.inl hD0)))
    · have hD0' : (x 0 < -r₀ ∨ r₀ < x 0) ∨ (x 1 < -r₀ ∨ r₀ < x 1) := by
        simp only [mem_Icc, not_and_or, not_le] at hD0
        exact hD0
      rcases hs_cases with hs | hs
      · by_cases hx0_neg : x 0 ≤ 0
        · exact Or.inl (Or.inl (Or.inl (Or.inr
            ⟨⟨⟨by simp [hs]; linarith, by simp [hs]; linarith⟩, ⟨hx1a, hx1b⟩⟩, hD0⟩)))
        · push Not at hx0_neg
          by_cases htop : x 0 ≤ x 1
          · refine Or.inl (Or.inl (Or.inr ⟨by simp [hs]; linarith, by simp [hs]; linarith,
              ?_, hx1b⟩))
            rcases hD0' with (h | h) | (h | h) <;> linarith
          · push Not at htop
            by_cases hbot : x 0 ≤ -x 1
            · refine Or.inl (Or.inr ⟨by simp [hs]; linarith, by simp [hs]; linarith,
                ?_, by linarith⟩)
              rcases hD0' with (h | h) | (h | h) <;> linarith
            · push Not at hbot
              refine Or.inr ⟨?_, by simp [hs]; linarith, by simp [hs]; linarith,
                by simp [hs]; linarith⟩
              simp only [hs, one_mul]
              rcases hD0' with (h | h) | (h | h) <;> linarith
      · by_cases hx0_pos : 0 ≤ x 0
        · exact Or.inl (Or.inl (Or.inl (Or.inr
            ⟨⟨⟨by simp [hs]; linarith, by simp [hs]; linarith⟩, ⟨hx1a, hx1b⟩⟩, hD0⟩)))
        · push Not at hx0_pos
          by_cases htop : -x 0 ≤ x 1
          · refine Or.inl (Or.inl (Or.inr ⟨by simp [hs]; linarith, by simp [hs]; linarith,
              ?_, hx1b⟩))
            rcases hD0' with (h | h) | (h | h) <;> linarith
          · push Not at htop
            by_cases hbot : -x 0 ≤ -x 1
            · refine Or.inl (Or.inr ⟨by simp [hs]; linarith, by simp [hs]; linarith,
                ?_, by linarith⟩)
              rcases hD0' with (h | h) | (h | h) <;> linarith
            · push Not at hbot
              refine Or.inr ⟨?_, by simp [hs]; linarith, by simp [hs]; linarith,
                by simp [hs]; linarith⟩
              simp only [hs, neg_one_mul]
              rcases hD0' with (h | h) | (h | h) <;> linarith

/-- Counterexample for the literal formula `[-r_{\bar n_1}, 0]^2 \setminus D_0` in Eq. (6):
the upper-left point `(-3 r_{\bar n_1}/4, 3 r_{\bar n_1}/4)` belongs to `Q_1` but is omitted by
`D_0 \cup ([-r_{\bar n_1}, 0]^2 \setminus D_0) \cup T_1^a \cup T_1^b \cup
\bigcup_{n=1}^{\bar n_1} (\Delta_1^{a,n} \cup \Delta_1^{b,n})`. -/
theorem literal_partition_missing_point {r₀ : ℝ} (hr₀ : 0 < r₀) {nBar : ℕ} (hnBar : 1 ≤ nBar) :
    let ℓ := dyadicRadius r₀ nBar
    let p := mkVec (-3 * ℓ / 4) (3 * ℓ / 4)
    p ∈ centeredSquare ℓ ∧
      p ∉ coreSquare r₀ ∪ literalHalfSquareLeft r₀ ℓ ∪ trapA 0 r₀ ℓ ∪ trapB 0 r₀ ℓ ∪
        (⋃ n ∈ Finset.Icc 1 nBar, (triA 0 r₀ n ∪ triB 0 r₀ n)) := by
  intro ℓ p
  have h2r : 2 * r₀ ≤ ℓ := by
    calc
      2 * r₀ = dyadicRadius r₀ 1 := by simp [dyadicRadius]
      _ ≤ dyadicRadius r₀ nBar := dyadicRadius_mono (le_of_lt hr₀) hnBar
  have hℓpos : 0 < ℓ := by linarith
  rw [iUnion_triA_union_triB_eq 0 (le_of_lt hr₀) hnBar]
  refine ⟨?_, ?_⟩
  · simp only [centeredSquare, p, mem_ofPred_eq, mkVec_apply_zero, mkVec_apply_one, mem_Icc]
    constructor <;> constructor <;> linarith
  · simp only [coreSquare, literalHalfSquareLeft, trapA, trapB, p, mem_union, mem_sdiff,
      mem_ofPred_eq, mkVec_apply_zero, mkVec_apply_one, sideSign_zero, one_mul, mem_Icc]
    push Not
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rintro ⟨h1a, _⟩; exfalso; linarith
    · intro ⟨_, h2⟩; linarith
    · intro h1; exfalso; linarith
    · intro h1; exfalso; linarith
    · intro h1; exfalso; linarith

private lemma volume_real_rectBox_le {s : Set (EuclideanSpace ℝ (Fin 2))}
    {a₀ b₀ a₁ b₁ C : ℝ} (ha : a₀ ≤ b₀) (hb : a₁ ≤ b₁)
    (hsub : s ⊆ {x | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁})
    (harea : (b₀ - a₀) * (b₁ - a₁) ≤ C) :
    volume.real s ≤ C := by
  let box : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁}
  have hbox_eq : box = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Icc ![a₀, a₁] ![b₀, b₁] := by
    ext x
    simp only [box, mem_ofPred_eq, mem_preimage, Pi.le_def, mem_Icc, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    tauto
  have hvol_box : volume box = ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
    rw [hbox_eq,
      (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi, Fin.prod_univ_two,
      ENNReal.ofReal_mul (sub_nonneg.mpr ha)]
    simp
  have hle_enn : volume s ≤ ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) :=
    (measure_mono hsub).trans (le_of_eq hvol_box)
  have hnonneg : 0 ≤ (b₀ - a₀) * (b₁ - a₁) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have hreal : volume.real s ≤ (b₀ - a₀) * (b₁ - a₁) := by
    unfold Measure.real
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans
      (le_of_eq (ENNReal.toReal_ofReal hnonneg))
  exact hreal.trans harea

/-- Dyadic wedge `\Delta_i^{a,n} \cup \Delta_i^{b,n}` has area
`\mathcal{L}^2(\Delta_i^{a,n} \cup \Delta_i^{b,n}) \le 2 r_n (r_n - r_{n-1}) \le r_n^2`. -/
theorem volume_triUnion_le (i : Fin 2) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {n : ℕ} (hn : 1 ≤ n) :
    volume.real (triA i r₀ n ∪ triB i r₀ n) ≤ (dyadicRadius r₀ n) ^ 2 := by
  have hr_rel : dyadicRadius r₀ n = 2 * dyadicRadius r₀ (n - 1) := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hn_eq, dyadicRadius_succ]
  have hr_nonneg : 0 ≤ dyadicRadius r₀ (n - 1) := by
    unfold dyadicRadius; positivity
  set rPrev := dyadicRadius r₀ (n - 1)
  set rCurr := dyadicRadius r₀ n
  fin_cases i
  · refine volume_real_rectBox_le (a₀ := rPrev) (b₀ := rCurr) (a₁ := -rCurr) (b₁ := rCurr)
      (by linarith) (by linarith) ?_ (by nlinarith)
    rw [triA_union_triB_eq _ hr₀ hn]
    intro x ⟨h1, h2, h3, h4⟩
    simp only [Fin.zero_eta, sideSign_zero, one_mul, neg_mul] at h1 h2 h3 h4
    exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
  · refine volume_real_rectBox_le (a₀ := -rCurr) (b₀ := -rPrev) (a₁ := -rCurr) (b₁ := rCurr)
      (by linarith) (by linarith) ?_ (by nlinarith)
    rw [triA_union_triB_eq _ hr₀ hn]
    intro x ⟨h1, h2, h3, h4⟩
    simp only [Fin.mk_one, sideSign_one, neg_mul, one_mul, neg_neg] at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Core neighborhood area bound `\mathcal{L}^2(B_{\lambda\varepsilon}(\partial D_0 + t)) \le
36 \lambda^2 \varepsilon^2` when `r_0 < 2\lambda\varepsilon`. -/
theorem volume_thickening_coreBoundary_le {r₀ lam eps : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 2 * lam * eps)
    (t : EuclideanSpace ℝ (Fin 2)) :
    volume.real (Metric.thickening (lam * eps) ((· + t) '' coreBoundary r₀)) ≤
      36 * lam ^ 2 * eps ^ 2 := by
  let R := 3 * lam * eps
  refine volume_real_rectBox_le (a₀ := t 0 - R) (b₀ := t 0 + R) (a₁ := t 1 - R) (b₁ := t 1 + R)
    (by simp only [R]; linarith) (by simp only [R]; linarith) ?_
    (by simp only [R]; nlinarith)
  intro x hx
  rw [Metric.mem_thickening_iff] at hx
  rcases hx with ⟨y, ⟨z, hz, rfl⟩, hdist⟩
  rcases hz with ⟨⟨hz0, hz1⟩, _⟩
  rw [mem_Icc] at hz0 hz1
  have h0 : |x 0 - (z 0 + t 0)| ≤ dist x (z + t) := by
    have hcomp : ‖(x - (z + t)) 0‖ ≤ ‖x - (z + t)‖ := PiLp.norm_apply_le (x - (z + t)) (0 : Fin 2)
    simpa [dist_eq_norm, Real.norm_eq_abs] using hcomp
  have h1 : |x 1 - (z 1 + t 1)| ≤ dist x (z + t) := by
    have hcomp : ‖(x - (z + t)) 1‖ ≤ ‖x - (z + t)‖ := PiLp.norm_apply_le (x - (z + t)) (1 : Fin 2)
    simpa [dist_eq_norm, Real.norm_eq_abs] using hcomp
  rw [abs_le] at h0 h1
  simp only [R, mem_ofPred_eq, mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem mem_coreSquare_iff {r₀ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coreSquare r₀ ↔ -r₀ ≤ x 0 ∧ x 0 ≤ r₀ ∧ -r₀ ≤ x 1 ∧ x 1 ≤ r₀ := by
  simp [coreSquare, and_assoc]

theorem mem_coreBoundary_iff {r₀ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coreBoundary r₀ ↔ x ∈ coreSquare r₀ ∧ (|x 0| = r₀ ∨ |x 1| = r₀) :=
  Iff.rfl

theorem mem_centeredSquare_iff {ℓ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ centeredSquare ℓ ↔ -ℓ ≤ x 0 ∧ x 0 ≤ ℓ ∧ -ℓ ≤ x 1 ∧ x 1 ≤ ℓ := by
  simp [centeredSquare, and_assoc]

theorem mem_translatedSquare_iff {i : Fin 2} {ℓ : ℝ} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ translatedSquare i ℓ k ↔ x - transVec i ℓ k ∈ centeredSquare ℓ :=
  Iff.rfl

theorem mem_halfSquareComp_iff {i : Fin 2} {r₀ ℓ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ halfSquareComp i r₀ ℓ ↔
      (0 ≤ -sideSign i * x 0 ∧ -sideSign i * x 0 ≤ ℓ ∧ -ℓ ≤ x 1 ∧ x 1 ≤ ℓ) ∧
        x ∉ coreSquare r₀ := by
  simp [halfSquareComp, and_assoc]

theorem mem_trapA_iff {i : Fin 2} {r₀ ℓ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ trapA i r₀ ℓ ↔
      0 ≤ sideSign i * x 0 ∧ sideSign i * x 0 ≤ x 1 ∧ r₀ ≤ x 1 ∧ x 1 ≤ ℓ :=
  Iff.rfl

theorem mem_trapB_iff {i : Fin 2} {r₀ ℓ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ trapB i r₀ ℓ ↔
      0 ≤ sideSign i * x 0 ∧ sideSign i * x 0 ≤ -x 1 ∧ r₀ ≤ -x 1 ∧ -x 1 ≤ ℓ :=
  Iff.rfl

theorem mem_triA_iff {i : Fin 2} {r₀ : ℝ} {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ triA i r₀ n ↔
      dyadicRadius r₀ (n - 1) ≤ sideSign i * x 0 ∧
        x 1 ≤ sideSign i * x 0 ∧
        3 * sideSign i * x 0 - 4 * dyadicRadius r₀ (n - 1) ≤ x 1 :=
  Iff.rfl

theorem mem_triB_iff {i : Fin 2} {r₀ : ℝ} {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ triB i r₀ n ↔
      sideSign i * x 0 ≤ dyadicRadius r₀ n ∧
        -sideSign i * x 0 ≤ x 1 ∧
        x 1 ≤ 3 * sideSign i * x 0 - 4 * dyadicRadius r₀ (n - 1) :=
  Iff.rfl

theorem mem_stripOuterLeft_iff {L ℓ₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stripOuterLeft L ℓ₁ ↔ -L ≤ x 0 ∧ x 0 ≤ -2 * ℓ₁ ∧ -2 * L ≤ x 1 ∧ x 1 ≤ 0 := by
  simp [stripOuterLeft, and_assoc]

theorem mem_stripInnerLeft_iff {L ℓ₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stripInnerLeft L ℓ₁ ↔ -2 * ℓ₁ ≤ x 0 ∧ x 0 ≤ 0 ∧ -2 * L ≤ x 1 ∧ x 1 ≤ 0 := by
  simp [stripInnerLeft, and_assoc]

theorem mem_stripInnerRight_iff {L ℓ₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stripInnerRight L ℓ₂ ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 * ℓ₂ ∧ -2 * L ≤ x 1 ∧ x 1 ≤ 0 := by
  simp [stripInnerRight, and_assoc]

theorem mem_stripOuterRight_iff {L ℓ₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stripOuterRight L ℓ₂ ↔ 2 * ℓ₂ ≤ x 0 ∧ x 0 ≤ L ∧ -2 * L ≤ x 1 ∧ x 1 ≤ 0 := by
  simp [stripOuterRight, and_assoc]

/-- The half-plane region `triA` coincides with the convex hull of its three vertices
`((-1)^{i+1} r_{n-1}, -r_{n-1})`, `((-1)^{i+1} r_n, r_n)`, `((-1)^{i+1} r_{n-1}, r_{n-1})`. -/
theorem triA_eq_convexHull (i : Fin 2) {r₀ : ℝ} (hr₀ : 0 < r₀) {n : ℕ} (hn : 1 ≤ n) :
    let rPrev := dyadicRadius r₀ (n - 1)
    let rCurr := dyadicRadius r₀ n
    triA i r₀ n = convexHull ℝ
      {mkVec (sideSign i * rPrev) (-rPrev),
       mkVec (sideSign i * rCurr) rCurr,
       mkVec (sideSign i * rPrev) rPrev} := by
  intro rPrev rCurr
  have hrPrev_pos : 0 < rPrev := dyadicRadius_pos hr₀ (n - 1)
  have hr_rel : rCurr = 2 * rPrev := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    change dyadicRadius r₀ n = 2 * dyadicRadius r₀ (n - 1)
    conv_lhs => rw [hn_eq, dyadicRadius_succ]
  set p₁ := mkVec (sideSign i * rPrev) (-rPrev)
  set p₂ := mkVec (sideSign i * rCurr) rCurr
  set p₃ := mkVec (sideSign i * rPrev) rPrev
  apply le_antisymm
  · intro x hx
    rw [mem_triA_iff] at hx
    rcases hx with ⟨h1, h2, h3⟩
    let w₁ := (sideSign i * x 0 - x 1) / (2 * rPrev)
    let w₂ := (sideSign i * x 0 - rPrev) / rPrev
    let w₃ := (x 1 - (3 * sideSign i * x 0 - 4 * rPrev)) / (2 * rPrev)
    have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) (by positivity)
    have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) (le_of_lt hrPrev_pos)
    have hw₃ : 0 ≤ w₃ := div_nonneg (by linarith) (by positivity)
    have hsum : w₁ + w₂ + w₃ = 1 := by
      dsimp only [w₁, w₂, w₃]
      field_simp [ne_of_gt hrPrev_pos]
      ring
    have hx_eq : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = x := by
      rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
        ext <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, p₁, p₂, p₃, mkVec_apply_zero,
            mkVec_apply_one, smul_eq_mul, w₁, w₂, w₃, hr_rel, hs]
          field_simp [ne_of_gt hrPrev_pos]
          ring
    have hconv := convex_convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))
    have hp₁ : p₁ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by simp)
    have hp₂ : p₂ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by simp)
    have hp₃ : p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by simp)
    rw [← hx_eq]
    by_cases hw12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hw₃1 : w₃ = 1 := by linarith
      simpa [hw₁0, hw₂0, hw₃1] using hp₃
    · have hw12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw12)
      have h12 : (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂ ∈
          convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
        hconv hp₁ hp₂ (div_nonneg hw₁ (le_of_lt hw12_pos)) (div_nonneg hw₂ (le_of_lt hw12_pos))
          (by field_simp [hw12])
      have h123 := hconv h12 hp₃ (le_of_lt hw12_pos) hw₃ hsum
      have heq : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) + w₃ • p₃ =
          w₁ • p₁ + w₂ • p₂ + w₃ • p₃ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12, mul_div_cancel₀ _ hw12]
      rwa [heq] at h123
  · refine convexHull_min ?_ ?_
    · rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
        rintro x (rfl | rfl | rfl) <;>
        · rw [mem_triA_iff]
          simp only [p₁, p₂, p₃, mkVec_apply_zero, mkVec_apply_one, hs]
          exact ⟨by linarith, by linarith, by linarith⟩
    · intro x hx y hy a b ha hb hab
      rw [mem_triA_iff] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [hx.1, hy.1]
      · nlinarith [hx.2.1, hy.2.1]
      · nlinarith [hx.2.2, hy.2.2]

/-- The half-plane region `triB` coincides with the convex hull of its three vertices
`((-1)^{i+1} r_n, r_n)`, `((-1)^{i+1} r_n, -r_n)`, `((-1)^{i+1} r_{n-1}, -r_{n-1})`. -/
theorem triB_eq_convexHull (i : Fin 2) {r₀ : ℝ} (hr₀ : 0 < r₀) {n : ℕ} (hn : 1 ≤ n) :
    let rPrev := dyadicRadius r₀ (n - 1)
    let rCurr := dyadicRadius r₀ n
    triB i r₀ n = convexHull ℝ
      {mkVec (sideSign i * rCurr) rCurr,
       mkVec (sideSign i * rCurr) (-rCurr),
       mkVec (sideSign i * rPrev) (-rPrev)} := by
  intro rPrev rCurr
  have hrPrev_pos : 0 < rPrev := dyadicRadius_pos hr₀ (n - 1)
  have hr_rel : rCurr = 2 * rPrev := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    change dyadicRadius r₀ n = 2 * dyadicRadius r₀ (n - 1)
    conv_lhs => rw [hn_eq, dyadicRadius_succ]
  set p₁ := mkVec (sideSign i * rCurr) rCurr
  set p₂ := mkVec (sideSign i * rCurr) (-rCurr)
  set p₃ := mkVec (sideSign i * rPrev) (-rPrev)
  apply le_antisymm
  · intro x hx
    rw [mem_triB_iff] at hx
    rcases hx with ⟨h1, h2, h3⟩
    let w₁ := (sideSign i * x 0 + x 1) / (4 * rPrev)
    let w₂ := (3 * sideSign i * x 0 - 4 * rPrev - x 1) / (4 * rPrev)
    let w₃ := (rCurr - sideSign i * x 0) / rPrev
    have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) (by positivity)
    have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) (by positivity)
    have hw₃ : 0 ≤ w₃ := div_nonneg (by linarith) (le_of_lt hrPrev_pos)
    have hsum : w₁ + w₂ + w₃ = 1 := by
      dsimp only [w₁, w₂, w₃]
      rw [hr_rel]
      field_simp [ne_of_gt hrPrev_pos]
      ring
    have hx_eq : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = x := by
      rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
        ext <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, p₁, p₂, p₃, mkVec_apply_zero,
            mkVec_apply_one, smul_eq_mul, w₁, w₂, w₃, hr_rel, hs]
          field_simp [ne_of_gt hrPrev_pos]
          ring
    have hconv := convex_convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))
    have hp₁ : p₁ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by simp)
    have hp₂ : p₂ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by simp)
    have hp₃ : p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by simp)
    rw [← hx_eq]
    by_cases hw12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hw₃1 : w₃ = 1 := by linarith
      simpa [hw₁0, hw₂0, hw₃1] using hp₃
    · have hw12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw12)
      have h12 : (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂ ∈
          convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
        hconv hp₁ hp₂ (div_nonneg hw₁ (le_of_lt hw12_pos)) (div_nonneg hw₂ (le_of_lt hw12_pos))
          (by field_simp [hw12])
      have h123 := hconv h12 hp₃ (le_of_lt hw12_pos) hw₃ hsum
      have heq : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) + w₃ • p₃ =
          w₁ • p₁ + w₂ • p₂ + w₃ • p₃ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12, mul_div_cancel₀ _ hw12]
      rwa [heq] at h123
  · refine convexHull_min ?_ ?_
    · rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
        rintro x (rfl | rfl | rfl) <;>
        · rw [mem_triB_iff]
          simp only [p₁, p₂, p₃, mkVec_apply_zero, mkVec_apply_one, hs]
          exact ⟨by linarith, by linarith, by linarith⟩
    · intro x hx y hy a b ha hb hab
      rw [mem_triB_iff] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [hx.1, hy.1]
      · nlinarith [hx.2.1, hy.2.1]
      · nlinarith [hx.2.2, hy.2.2]

end Papers.arxiv_2604_20287
