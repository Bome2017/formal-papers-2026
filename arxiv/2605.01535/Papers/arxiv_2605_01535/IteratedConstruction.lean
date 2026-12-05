module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quasiregular.VitaliPacking
public import Papers.arxiv_2605_01535.RadialInversion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Iterated Annular Radial-Inversion Approximations and $W^{1,p}$ Limit

This module formalizes the inductive piecewise annular radial-inversion sequence $\{F_k\}_{k \ge 0}$
and its $W^{1,p}(\Omega)$ and uniform limits used in Section 2 of Stanislav Hencl and Yi Ru-Ya
Zhang, *Bounded Continuous weak quasiregular mappings that fail to be quasiregular*
(`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`, lines 369–466 and 520–523):

1. **Inductive piecewise radial-inversion sequence**
   (`Papers.«arxiv-2605.01535».iteratedApprox`,
   `Papers.«arxiv-2605.01535».iteratedPointwiseLimit`,
   `Papers.«arxiv-2605.01535».iteratedDerivField`,
   `Papers.«arxiv-2605.01535».iteratedUniformLimit`):
   starting from $F_0(x) = x$, at stage $k + 1$ we replace $F_k$ on each ball
   $B_{k, j} = B(c_{k, j}, r_{k, j})$ of the exact packing $\mathcal{F}_k$ of $U_k$ by
   `annularStepMap (c k j) (r k j) (F_k (c k j)) (a ^ (-k * α)) α a`.
2. **Global Lipschitz regularity, affine core action, and annular stabilization**
   (`Papers.«arxiv-2605.01535».lipschitzWith_iteratedApprox`,
   `Papers.«arxiv-2605.01535».iteratedApprox_eq_radialInversion_of_mem_annulus`):
   each $F_k$ is globally Lipschitz on $E$, affine with derivative $a^{-k\alpha}\mathrm{Id}$ on
   every inner ball $B(c_{k-1, j}, a r_{k-1, j})$ of $U_k$, and stabilizes at stage $k + 1$ on
   every annulus $B(c_{k, j}, r_{k, j}) \setminus \overline{B}(c_{k, j}, a r_{k, j})$.
3. **Uniform convergence under summable radial scales**
   (`Papers.«arxiv-2605.01535».tendstoUniformly_iteratedApprox`,
   `Papers.«arxiv-2605.01535».iteratedUniformLimit_eq_iteratedPointwiseLimit_on_annulus`):
   when $\sum_{k=0}^\infty a^{-(k+1)\alpha} \delta_k < \infty$, $\{F_k\}$ converges uniformly on
   $E$ to a bounded continuous perturbation of the identity agreeing a.e. on $\Omega$ with
   `iteratedPointwiseLimit`.

## Main declarations

* `Papers.«arxiv-2605.01535».iteratedApprox`,
  `Papers.«arxiv-2605.01535».iteratedPointwiseLimit`,
  `Papers.«arxiv-2605.01535».iteratedDerivField`,
  `Papers.«arxiv-2605.01535».iteratedUniformLimit`.
* `Papers.«arxiv-2605.01535».iteratedApprox_eq_radialInversion_of_mem_annulus`,
  `Papers.«arxiv-2605.01535».lipschitzWith_iteratedApprox`.
* `Papers.«arxiv-2605.01535».tendstoUniformly_iteratedApprox`,
  `Papers.«arxiv-2605.01535».iteratedUniformLimit_eq_iteratedPointwiseLimit_on_annulus`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 369–417 (`\eqref{finite sum}`): `iteratedApprox`, `lipschitzWith_iteratedApprox`.
  * Lines 420–443 (`\eqref{image}`, `\eqref{zero null set}`, `\eqref{easy}`):
    `norm_iteratedApprox_succ_sub_le`, `tendstoUniformly_iteratedApprox`,
    `iteratedApprox_eq_radialInversion_of_mem_annulus`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section IteratedApproxDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Inductive piecewise radial-inversion sequence** $F_k$ (`arXiv:2605.01535`, Section 2):
$F_0(x) = x$, and on each ball $B(c_{k, j}, r_{k, j})$ of level $k$, $F_{k+1}$ applies
`annularStepMap (c k j) (r k j) (F_k (c k j)) (a ^ (-k * α)) α a`. -/
def iteratedApprox (c : ℕ → ℕ → E) (r : ℕ → ℕ → ℝ) (a α : ℝ) : ℕ → E → E
  | 0, x => x
  | k + 1, x => by
      classical
      exact if h : ∃ j, x ∈ ball (c k j) (r k j) then
        let j := Classical.choose h
        annularStepMap (c k j) (r k j)
          (iteratedApprox c r a α k (c k j)) (a ^ (-(k : ℝ) * α)) α a x
      else
        iteratedApprox c r a α k x

@[simp]
theorem iteratedApprox_zero (c : ℕ → ℕ → E) (r : ℕ → ℕ → ℝ) (a α : ℝ) (x : E) :
    iteratedApprox c r a α 0 x = x := rfl

theorem iteratedApprox_succ_of_mem_ball {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ} {k : ℕ}
    (hdisj : Pairwise (Function.onFun Disjoint fun j ↦ ball (c k j) (r k j)))
    (a α : ℝ) {j : ℕ} {x : E} (hx : x ∈ ball (c k j) (r k j)) :
    iteratedApprox c r a α (k + 1) x =
      annularStepMap (c k j) (r k j)
        (iteratedApprox c r a α k (c k j)) (a ^ (-(k : ℝ) * α)) α a x := by
  have hex : ∃ j', x ∈ ball (c k j') (r k j') := ⟨j, hx⟩
  simp only [iteratedApprox, dite_eq_left hex]
  have hcho : Classical.choose hex = j := by
    by_contra hne
    exact disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) hx
  rw [hcho]

theorem iteratedApprox_succ_of_not_mem_iUnion (c : ℕ → ℕ → E) (r : ℕ → ℕ → ℝ)
    (a α : ℝ) (k : ℕ) {x : E} (hx : x ∉ ⋃ j, ball (c k j) (r k j)) :
    iteratedApprox c r a α (k + 1) x = iteratedApprox c r a α k x := by
  have hnot : ¬∃ j, x ∈ ball (c k j) (r k j) := fun ⟨j, hj⟩ ↦ hx (mem_iUnion.2 ⟨j, hj⟩)
  simp only [iteratedApprox, dite_eq_right hnot]

/-- **Pointwise annular limit** of `iteratedApprox c r a α`: takes the stabilized value
`radialInversion (c k j) (r k j) (F_k (c k j)) (a ^ (-k * α)) α x` on every open annulus
`ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)`, and `x` outside the union of annuli. -/
def iteratedPointwiseLimit (c : ℕ → ℕ → E) (r : ℕ → ℕ → ℝ) (a α : ℝ) (x : E) : E := by
  classical
  exact if h : ∃ p : ℕ × ℕ,
      x ∈ ball (c p.1 p.2) (r p.1 p.2) \ closedBall (c p.1 p.2) (a * r p.1 p.2) then
    let p := Classical.choose h
    radialInversion (c p.1 p.2) (r p.1 p.2)
      (iteratedApprox c r a α p.1 (c p.1 p.2)) (a ^ (-(p.1 : ℝ) * α)) α x
  else
    x

/-- **Piecewise annular derivative field** $G$ of `iteratedPointwiseLimit`: equals
`radialInversionDeriv (c k j) (r k j) (a ^ (-k * α)) α x` on each open annulus
`ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)`, and `0` elsewhere. -/
def iteratedDerivField (c : ℕ → ℕ → E) (r : ℕ → ℕ → ℝ) (a α : ℝ) (x : E) : E →L[ℝ] E := by
  classical
  exact if h : ∃ p : ℕ × ℕ,
      x ∈ ball (c p.1 p.2) (r p.1 p.2) \ closedBall (c p.1 p.2) (a * r p.1 p.2) then
    let p := Classical.choose h
    radialInversionDeriv (c p.1 p.2) (r p.1 p.2) (a ^ (-(p.1 : ℝ) * α)) α x
  else
    0

/-- **Uniform limit** of `iteratedApprox c r a α k` as `k → ∞`. -/
def iteratedUniformLimit (c : ℕ → ℕ → E) (r : ℕ → ℕ → ℝ) (a α : ℝ) (x : E) : E :=
  limUnder atTop (fun k ↦ iteratedApprox c r a α k x)

end IteratedApproxDefs

section IteratedApproxStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_segment_norm_eq' {y x₁ x₂ : E} {c : ℝ}
    (h1 : ‖x₁ - y‖ ≤ c) (h2 : c ≤ ‖x₂ - y‖) :
    ∃ s ∈ Icc (0 : ℝ) 1, ‖((1 - s) • x₁ + s • x₂) - y‖ = c := by
  let φ : ℝ → ℝ := fun s ↦ ‖((1 - s) • x₁ + s • x₂) - y‖
  have hcont : Continuous φ := by fun_prop
  exact intermediate_value_Icc zero_le_one hcont.continuousOn
    ⟨by simpa [φ] using h1, by simpa [φ] using h2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma segment_norm_add' {x₁ x₂ : E} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖x₁ - ((1 - s) • x₁ + s • x₂)‖ + ‖((1 - s) • x₁ + s • x₂) - x₂‖ = ‖x₁ - x₂‖ := by
  have heq1 : x₁ - ((1 - s) • x₁ + s • x₂) = s • (x₁ - x₂) := by module
  have heq2 : ((1 - s) • x₁ + s • x₂) - x₂ = (1 - s) • (x₁ - x₂) := by module
  rw [heq1, heq2, norm_smul, norm_smul, Real.norm_of_nonneg hs0,
    Real.norm_of_nonneg (sub_nonneg.2 hs1), ← add_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In a real normed space, if two open balls `ball y₁ r₁` and `ball y₂ r₂` (`0 < r₁`)
are disjoint, then `closedBall y₁ r₁` is disjoint from `ball y₂ r₂`. -/
private lemma disjoint_closedBall_ball_of_disjoint_ball {y₁ y₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hdisj : Disjoint (ball y₁ r₁) (ball y₂ r₂)) :
    Disjoint (closedBall y₁ r₁) (ball y₂ r₂) := by
  refine disjoint_left.2 fun m hm1 hm2 ↦ ?_
  rw [mem_closedBall, dist_eq_norm] at hm1
  rw [mem_ball, dist_eq_norm] at hm2
  set d := r₂ - ‖m - y₂‖
  have hd : 0 < d := sub_pos.2 hm2
  set ε := min (1 / 2 : ℝ) (d / (2 * (r₁ + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hd (by linarith))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let m' : E := (1 - ε) • m + ε • y₁
  have hm'_1 : m' ∈ ball y₁ r₁ := by
    rw [mem_ball, dist_eq_norm]
    have hsub : m' - y₁ = (1 - ε) • (m - y₁) := by dsimp [m']; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (1 - ε) * ‖m - y₁‖ ≤ (1 - ε) * r₁ :=
          mul_le_mul_of_nonneg_left hm1 (by linarith)
      _ < 1 * r₁ := mul_lt_mul_of_pos_right (by linarith) hr₁
      _ = r₁ := one_mul r₁
  have hm'_2 : m' ∈ ball y₂ r₂ := by
    rw [mem_ball, dist_eq_norm]
    have hsub : m' - y₂ = (m - y₂) + ε • (y₁ - m) := by dsimp [m']; module
    have hnorm_ym : ‖y₁ - m‖ ≤ r₁ := by simpa [norm_sub_rev] using hm1
    have hε_bd : ε * r₁ < d / 2 := by
      have hε_le : ε ≤ d / (2 * (r₁ + 1)) := min_le_right _ _
      calc ε * r₁ ≤ (d / (2 * (r₁ + 1))) * r₁ :=
            mul_le_mul_of_nonneg_right hε_le hr₁.le
        _ < (d / (2 * (r₁ + 1))) * (r₁ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hd (by linarith))
        _ = d / 2 := by field_simp [show r₁ + 1 ≠ 0 by linarith]
    calc ‖m' - y₂‖ = ‖(m - y₂) + ε • (y₁ - m)‖ := by rw [hsub]
      _ ≤ ‖m - y₂‖ + ‖ε • (y₁ - m)‖ := norm_add_le _ _
      _ = ‖m - y₂‖ + ε * ‖y₁ - m‖ := by
          rw [norm_smul, Real.norm_of_nonneg hε0.le]
      _ ≤ ‖m - y₂‖ + ε * r₁ :=
          add_le_add_right (mul_le_mul_of_nonneg_left hnorm_ym hε0.le) _
      _ < ‖m - y₂‖ + d / 2 := by linarith
      _ < r₂ := by dsimp [d]; linarith
  exact disjoint_left.mp hdisj hm'_1 hm'_2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Connected open ball `ball y₀ r₀ ⊆ ⋃ j, ball (c j) ρ_j` with pairwise disjoint balls must lie
inside a single ball `ball (c j₀) ρ_{j₀}`. -/
private lemma ball_subset_single_ball_of_subset_iUnion {c : ℕ → E} {ρ : ℕ → ℝ}
    (hdisj : Pairwise (Function.onFun Disjoint fun j ↦ ball (c j) (ρ j)))
    {y₀ : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : ball y₀ r₀ ⊆ ⋃ j, ball (c j) (ρ j)) :
    ∃ j₀ : ℕ, ball y₀ r₀ ⊆ ball (c j₀) (ρ j₀) := by
  have hy₀_mem : y₀ ∈ ⋃ j, ball (c j) (ρ j) := hsub (mem_ball_self hr₀)
  rcases mem_iUnion.1 hy₀_mem with ⟨j₀, hj₀⟩
  refine ⟨j₀, fun x hx ↦ ?_⟩
  have hconn : IsConnected (ball y₀ r₀) :=
    (convex_ball y₀ r₀).isConnected (nonempty_ball.2 hr₀)
  have hopen1 : IsOpen (ball (c j₀) (ρ j₀)) := isOpen_ball
  have hopen2 : IsOpen (⋃ j ∈ ({j₀}ᶜ : Set ℕ), ball (c j) (ρ j)) :=
    isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hcov : ball y₀ r₀ ⊆
      ball (c j₀) (ρ j₀) ∪ ⋃ j ∈ ({j₀}ᶜ : Set ℕ), ball (c j) (ρ j) := by
    intro z hz
    rcases mem_iUnion.1 (hsub hz) with ⟨j, hj⟩
    by_cases hjj : j = j₀
    · exact Or.inl (hjj ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hjj, hj⟩)
  have hdisj12 : Disjoint (ball (c j₀) (ρ j₀))
      (⋃ j ∈ ({j₀}ᶜ : Set ℕ), ball (c j) (ρ j)) := by
    rw [disjoint_iUnion₂_right]
    intro j hj
    exact hdisj (Ne.symm hj)
  rcases hconn.2.subset_or_subset hopen1 hopen2 hdisj12 hcov with h1 | h2
  · exact h1 hx
  · exfalso
    have hy₀_2 := h2 (mem_ball_self hr₀)
    exact disjoint_left.mp hdisj12 hj₀ hy₀_2

/-- **Stabilization on level-`k` annuli** (eq. (2.4) / `\eqref{easy}`): for every `k`, `j`, and
`x ∈ ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)`, `F_l(x)` is constant for all
`l ≥ k + 1` and equals `radialInversion (c k j) (r k j) (F_k (c k j)) (a ^ (-k * α)) α x`. -/
theorem iteratedApprox_eq_radialInversion_of_mem_annulus {a : ℝ} (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    (α : ℝ) {k j : ℕ} {x : E}
    (hx : x ∈ ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))
    {l : ℕ} (hl : k + 1 ≤ l) :
    iteratedApprox c r a α l x =
      radialInversion (c k j) (r k j)
        (iteratedApprox c r a α k (c k j)) (a ^ (-(k : ℝ) * α)) α x := by
  have hanti : Antitone U := antitone_iteratedPacking ha1.le hUsucc hpack
  have hx_not_Uk1 : x ∉ U (k + 1) := by
    rw [hUsucc k]
    intro hmem
    rcases mem_iUnion.1 hmem with ⟨j', hxj'⟩
    by_cases hjj : j' = j
    · subst hjj
      exact hx.2 (ball_subset_closedBall hxj')
    · have hxj'_big : x ∈ ball (c k j') (r k j') :=
        ball_subset_ball (by nlinarith [(hpack k).radius_pos j']) hxj'
      exact disjoint_left.mp ((hpack k).pairwise_disjoint hjj) hxj'_big hx.1
  have hbase : iteratedApprox c r a α (k + 1) x =
      radialInversion (c k j) (r k j)
        (iteratedApprox c r a α k (c k j)) (a ^ (-(k : ℝ) * α)) α x := by
    rw [iteratedApprox_succ_of_mem_ball (hpack k).pairwise_disjoint a α hx.1]
    have hlo : a * r k j ≤ ‖x - c k j‖ := by
      have hnot := hx.2
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      exact hnot.le
    have hhi : ‖x - c k j‖ < r k j := by simpa [mem_ball, dist_eq_norm] using hx.1
    exact annularStepMap_of_annulus _ _ _ hlo hhi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    rw [← Nat.add_assoc]
    have hx_not_ball : x ∉ ⋃ j', ball (c (k + 1 + m) j') (r (k + 1 + m) j') := by
      intro hmem
      have hx_in_U : x ∈ U (k + 1 + m) := (hpack (k + 1 + m)).iUnion_ball_subset hmem
      exact hx_not_Uk1 (hanti (Nat.le_add_right (k + 1) m) hx_in_U)
    rw [iteratedApprox_succ_of_not_mem_iUnion c r a α (k + 1 + m) hx_not_ball]
    exact ih (Nat.le_add_right (k + 1) m)

/-- `iteratedPointwiseLimit` evaluates to `radialInversion` on every level-`k` annulus. -/
theorem iteratedPointwiseLimit_eq_radialInversion_of_mem_annulus {a : ℝ} (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    (α : ℝ) {k j : ℕ} {x : E}
    (hx : x ∈ ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) :
    iteratedPointwiseLimit c r a α x =
      radialInversion (c k j) (r k j)
        (iteratedApprox c r a α k (c k j)) (a ^ (-(k : ℝ) * α)) α x := by
  have hex : ∃ p : ℕ × ℕ,
      x ∈ ball (c p.1 p.2) (r p.1 p.2) \ closedBall (c p.1 p.2) (a * r p.1 p.2) :=
    ⟨(k, j), hx⟩
  simp only [iteratedPointwiseLimit, dite_eq_left hex]
  have hcho : Classical.choose hex = (k, j) := by
    by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_iteratedPacking_annuli ha1 hUsucc hpack hne)
      (Classical.choose_spec hex) hx
  rw [hcho]

/-- `iteratedDerivField` evaluates to `radialInversionDeriv` on every level-`k` annulus. -/
theorem iteratedDerivField_eq_radialInversionDeriv_of_mem_annulus {a : ℝ} (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    (α : ℝ) {k j : ℕ} {x : E}
    (hx : x ∈ ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) :
    iteratedDerivField c r a α x =
      radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x := by
  have hex : ∃ p : ℕ × ℕ,
      x ∈ ball (c p.1 p.2) (r p.1 p.2) \ closedBall (c p.1 p.2) (a * r p.1 p.2) :=
    ⟨(k, j), hx⟩
  simp only [iteratedDerivField, dite_eq_left hex]
  have hcho : Classical.choose hex = (k, j) := by
    by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_iteratedPacking_annuli ha1 hUsucc hpack hne)
      (Classical.choose_spec hex) hx
  rw [hcho]

/-- **Affine action of `iteratedApprox c r a α (k + 1)` on inner balls**. -/
theorem iteratedApprox_eq_affine_on_inner_ball {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    (α : ℝ) (k j : ℕ) {x : E} (hx : x ∈ ball (c k j) (a * r k j)) :
    iteratedApprox c r a α (k + 1) x =
      iteratedApprox c r a α k (c k j) +
        (a ^ (-((k + 1 : ℕ) : ℝ) * α)) • (x - c k j) := by
  have hxj : x ∈ ball (c k j) (r k j) :=
    ball_subset_ball (by nlinarith [(hpack k).radius_pos j]) hx
  rw [iteratedApprox_succ_of_mem_ball (hpack k).pairwise_disjoint a α hxj,
    annularStepMap_of_norm_sub_lt ha1.le ((hpack k).radius_pos j) _ _ _
      (by simpa [mem_ball, dist_eq_norm] using hx)]
  congr 2
  rw [← Real.rpow_add ha]
  congr 1
  push_cast
  ring

/-- **Joint global Lipschitz regularity and closed-ball affine agreement** for `iteratedApprox`:
for every `k : ℕ`, `iteratedApprox c r a α k` is globally Lipschitz on `E`, and on every closed ball
`closedBall (c k j) (r k j)` it equals `x ↦ F_k(c k j) + a ^ (-k * α) • (x - c k j)`. -/
theorem lipschitzWith_and_affine_closedBall_iteratedApprox {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 ≤ α) (k : ℕ) :
    (∃ M : ℝ≥0, LipschitzWith M (iteratedApprox c r a α k)) ∧
      (∀ j : ℕ, ∀ x ∈ closedBall (c k j) (r k j),
        iteratedApprox c r a α k x =
          iteratedApprox c r a α k (c k j) + (a ^ (-(k : ℝ) * α)) • (x - c k j)) := by
  induction k with
  | zero =>
    refine ⟨⟨1, LipschitzWith.id⟩, fun j x _ ↦ ?_⟩
    simp [iteratedApprox]
  | succ k ih =>
    rcases ih with ⟨⟨M_k, hlip_k⟩, haff_k⟩
    set t_k : ℝ := a ^ (-(k : ℝ) * α)
    have ht_k : 0 ≤ t_k := Real.rpow_nonneg ha.le _
    set L_k : ℝ := t_k * a ^ (-α) * (1 + α * a⁻¹)
    have hL_k : 0 ≤ L_k := by positivity
    let M_next : ℝ≥0 := max M_k ⟨L_k, hL_k⟩
    have hM_k_le : (M_k : ℝ) ≤ (M_next : ℝ) := by exact_mod_cast le_max_left M_k ⟨L_k, hL_k⟩
    have hL_k_le : L_k ≤ (M_next : ℝ) := by exact_mod_cast le_max_right M_k ⟨L_k, hL_k⟩
    have hsame_ball : ∀ {j : ℕ} {u v : E},
        u ∈ ball (c k j) (r k j) → v ∈ ball (c k j) (r k j) →
        ‖iteratedApprox c r a α (k + 1) u - iteratedApprox c r a α (k + 1) v‖ ≤
          (M_next : ℝ) * ‖u - v‖ := by
      intro j u v hu hv
      rw [iteratedApprox_succ_of_mem_ball (hpack k).pairwise_disjoint a α hu,
        iteratedApprox_succ_of_mem_ball (hpack k).pairwise_disjoint a α hv]
      have hl0 := (lipschitzWith_annularStepMap (y := c k j) ((hpack k).radius_pos j)
        ha ha1.le (iteratedApprox c r a α k (c k j)) ht_k hα).dist_le_mul u v
      rw [dist_eq_norm, dist_eq_norm] at hl0
      exact hl0.trans (mul_le_mul_of_nonneg_right hL_k_le (norm_nonneg _))
    have hboth_out : ∀ {u v : E},
        u ∉ ⋃ j, ball (c k j) (r k j) → v ∉ ⋃ j, ball (c k j) (r k j) →
        ‖iteratedApprox c r a α (k + 1) u - iteratedApprox c r a α (k + 1) v‖ ≤
          (M_next : ℝ) * ‖u - v‖ := by
      intro u v hu hv
      rw [iteratedApprox_succ_of_not_mem_iUnion c r a α k hu,
        iteratedApprox_succ_of_not_mem_iUnion c r a α k hv]
      have hl0 := hlip_k.dist_le_mul u v
      rw [dist_eq_norm, dist_eq_norm] at hl0
      exact hl0.trans (mul_le_mul_of_nonneg_right hM_k_le (norm_nonneg _))
    have hcross_out : ∀ {j : ℕ} {u v : E},
        u ∈ ball (c k j) (r k j) → v ∉ ⋃ j', ball (c k j') (r k j') →
        ‖iteratedApprox c r a α (k + 1) u - iteratedApprox c r a α (k + 1) v‖ ≤
          (M_next : ℝ) * ‖u - v‖ := by
      intro j u v hu hv
      have hu_lt : ‖u - c k j‖ ≤ r k j := by
        have h := mem_ball.1 hu; rw [dist_eq_norm] at h; exact h.le
      have hv_ge : r k j ≤ ‖v - c k j‖ := by
        by_contra hlt
        rw [not_le] at hlt
        exact hv (mem_iUnion.2 ⟨j, by simpa [mem_ball, dist_eq_norm] using hlt⟩)
      obtain ⟨s, ⟨hs0, hs1⟩, hsm⟩ := exists_segment_norm_eq' hu_lt hv_ge
      set m := (1 - s) • u + s • v
      have hm_cb : m ∈ closedBall (c k j) (r k j) := by
        rw [mem_closedBall, dist_eq_norm]; exact le_of_eq hsm
      have hm_not_union : m ∉ ⋃ j', ball (c k j') (r k j') := by
        intro hmem
        rcases mem_iUnion.1 hmem with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj
          have h := mem_ball.1 hj'; rw [dist_eq_norm] at h; linarith
        · exact disjoint_left.mp
            (disjoint_closedBall_ball_of_disjoint_ball ((hpack k).radius_pos j)
              ((hpack k).pairwise_disjoint (Ne.symm hjj))) hm_cb hj'
      have hm_step_eq :
          annularStepMap (c k j) (r k j) (iteratedApprox c r a α k (c k j)) t_k α a m =
            iteratedApprox c r a α (k + 1) m := by
        rw [iteratedApprox_succ_of_not_mem_iUnion c r a α k hm_not_union,
          annularStepMap_of_norm_sub_ge _ _ _ _ (le_of_eq hsm.symm),
          haff_k j m hm_cb]
      have hl_um : ‖iteratedApprox c r a α (k + 1) u - iteratedApprox c r a α (k + 1) m‖ ≤
          (M_next : ℝ) * ‖u - m‖ := by
        rw [iteratedApprox_succ_of_mem_ball (hpack k).pairwise_disjoint a α hu, ← hm_step_eq]
        have hl0 := (lipschitzWith_annularStepMap (y := c k j) ((hpack k).radius_pos j)
          ha ha1.le (iteratedApprox c r a α k (c k j)) ht_k hα).dist_le_mul u m
        rw [dist_eq_norm, dist_eq_norm] at hl0
        exact hl0.trans (mul_le_mul_of_nonneg_right hL_k_le (norm_nonneg _))
      have hl_mv : ‖iteratedApprox c r a α (k + 1) m - iteratedApprox c r a α (k + 1) v‖ ≤
          (M_next : ℝ) * ‖m - v‖ :=
        hboth_out hm_not_union hv
      calc ‖iteratedApprox c r a α (k + 1) u - iteratedApprox c r a α (k + 1) v‖
          ≤ ‖iteratedApprox c r a α (k + 1) u - iteratedApprox c r a α (k + 1) m‖ +
              ‖iteratedApprox c r a α (k + 1) m - iteratedApprox c r a α (k + 1) v‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (M_next : ℝ) * ‖u - m‖ + (M_next : ℝ) * ‖m - v‖ := add_le_add hl_um hl_mv
        _ = (M_next : ℝ) * (‖u - m‖ + ‖m - v‖) := (mul_add _ _ _).symm
        _ = (M_next : ℝ) * ‖u - v‖ := by rw [segment_norm_add' hs0 hs1]
    have hlip_next : LipschitzWith M_next (iteratedApprox c r a α (k + 1)) := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      by_cases hu : ∃ j, u ∈ ball (c k j) (r k j)
      · rcases hu with ⟨j₁, hj₁⟩
        by_cases hv : ∃ j, v ∈ ball (c k j) (r k j)
        · rcases hv with ⟨j₂, hj₂⟩
          by_cases hjj : j₁ = j₂
          · exact hsame_ball hj₁ (hjj ▸ hj₂)
          · have hu_lt : ‖u - c k j₁‖ ≤ r k j₁ := by
              have h := mem_ball.1 hj₁; rw [dist_eq_norm] at h; exact h.le
            have hv_ge : r k j₁ ≤ ‖v - c k j₁‖ := by
              by_contra hlt
              rw [not_le] at hlt
              have hv_in : v ∈ ball (c k j₁) (r k j₁) := by
                rw [mem_ball, dist_eq_norm]; exact hlt
              exact disjoint_left.mp ((hpack k).pairwise_disjoint hjj) hv_in hj₂
            obtain ⟨s, ⟨hs0, hs1⟩, hsm⟩ := exists_segment_norm_eq' hu_lt hv_ge
            set m := (1 - s) • u + s • v
            have hm_cb : m ∈ closedBall (c k j₁) (r k j₁) := by
              rw [mem_closedBall, dist_eq_norm]; exact le_of_eq hsm
            have hm_not_union : m ∉ ⋃ j', ball (c k j') (r k j') := by
              intro hmem
              rcases mem_iUnion.1 hmem with ⟨j', hj'⟩
              by_cases hjj' : j' = j₁
              · subst hjj'
                have h := mem_ball.1 hj'; rw [dist_eq_norm] at h; linarith
              · exact disjoint_left.mp
                  (disjoint_closedBall_ball_of_disjoint_ball ((hpack k).radius_pos j₁)
                    ((hpack k).pairwise_disjoint (Ne.symm hjj'))) hm_cb hj'
            calc ‖iteratedApprox c r a α (k + 1) u - iteratedApprox c r a α (k + 1) v‖
                ≤ ‖iteratedApprox c r a α (k + 1) u - iteratedApprox c r a α (k + 1) m‖ +
                    ‖iteratedApprox c r a α (k + 1) m - iteratedApprox c r a α (k + 1) v‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ (M_next : ℝ) * ‖u - m‖ + (M_next : ℝ) * ‖m - v‖ :=
                  add_le_add (hcross_out hj₁ hm_not_union)
                    (by simpa only [norm_sub_rev] using hcross_out hj₂ hm_not_union)
              _ = (M_next : ℝ) * (‖u - m‖ + ‖m - v‖) := (mul_add _ _ _).symm
              _ = (M_next : ℝ) * ‖u - v‖ := by rw [segment_norm_add' hs0 hs1]
        · exact hcross_out hj₁ (fun hmem ↦ hv (mem_iUnion.1 hmem))
      · by_cases hv : ∃ j, v ∈ ball (c k j) (r k j)
        · rcases hv with ⟨j₂, hj₂⟩
          simpa only [norm_sub_rev] using
            hcross_out hj₂ (fun hmem ↦ hu (mem_iUnion.1 hmem))
        · exact hboth_out (fun hmem ↦ hu (mem_iUnion.1 hmem))
            (fun hmem ↦ hv (mem_iUnion.1 hmem))
    refine ⟨⟨M_next, hlip_next⟩, fun j x hx ↦ ?_⟩
    have hsub : ball (c (k + 1) j) (r (k + 1) j) ⊆ ⋃ j', ball (c k j') (a * r k j') := by
      rw [← hUsucc k]
      exact (hpack (k + 1)).ball_subset j
    obtain ⟨j₀, hj₀⟩ := ball_subset_single_ball_of_subset_iUnion
      ((hpack k).pairwise_disjoint_scaled_ball ha1.le) ((hpack (k + 1)).radius_pos j) hsub
    have hne : a * r k j₀ ≠ 0 := mul_ne_zero ha.ne' ((hpack k).radius_pos j₀).ne'
    have hcl_sub : closedBall (c (k + 1) j) (r (k + 1) j) ⊆
        closedBall (c k j₀) (a * r k j₀) := by
      rw [← closure_ball (c (k + 1) j) ((hpack (k + 1)).radius_pos j).ne',
        ← closure_ball (c k j₀) hne]
      exact closure_mono hj₀
    have heq_cl : EqOn (iteratedApprox c r a α (k + 1))
        (fun w ↦ iteratedApprox c r a α k (c k j₀) +
          (a ^ (-((k + 1 : ℕ) : ℝ) * α)) • (w - c k j₀))
        (closedBall (c k j₀) (a * r k j₀)) := by
      rw [← closure_ball (c k j₀) hne]
      exact EqOn.closure
        (fun w hw ↦ iteratedApprox_eq_affine_on_inner_ball ha ha1 hpack α k j₀ hw)
        hlip_next.continuous (by fun_prop)
    have hx_eq := heq_cl (hcl_sub hx)
    have hc_eq := heq_cl (hcl_sub (mem_closedBall_self ((hpack (k + 1)).radius_pos j).le))
    rw [hx_eq, hc_eq]
    module

/-- Global Lipschitz continuity of `iteratedApprox c r a α k`. -/
theorem lipschitzWith_iteratedApprox {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 ≤ α) (k : ℕ) :
    ∃ M : ℝ≥0, LipschitzWith M (iteratedApprox c r a α k) :=
  (lipschitzWith_and_affine_closedBall_iteratedApprox ha ha1 hUsucc hpack hα k).1

/-- Single-step displacement bound (`arXiv:2605.01535`, eq. (2.2) / `\eqref{image}`):
for all `x : E`, `‖F_{k+1}(x) - F_k(x)‖ ≤ 2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k`. -/
theorem norm_iteratedApprox_succ_sub_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 ≤ α) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hr_le : ∀ k j, r k j ≤ δ k) (k : ℕ) (x : E) :
    ‖iteratedApprox c r a α (k + 1) x - iteratedApprox c r a α k x‖ ≤
      2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k := by
  by_cases hx : ∃ j, x ∈ ball (c k j) (r k j)
  · rcases hx with ⟨j, hj⟩
    have haff := (lipschitzWith_and_affine_closedBall_iteratedApprox ha ha1 hUsucc hpack hα k).2
      j x (ball_subset_closedBall hj)
    rw [iteratedApprox_succ_of_mem_ball (hpack k).pairwise_disjoint a α hj, haff]
    set t_k : ℝ := a ^ (-(k : ℝ) * α)
    have ht_k : 0 ≤ t_k := Real.rpow_nonneg ha.le _
    have hnorm_xy : ‖x - c k j‖ ≤ r k j := by
      have h := mem_ball.1 hj; rw [dist_eq_norm] at h; exact h.le
    have h1 := norm_annularStepMap_sub_le ((hpack k).radius_pos j) ha ha1.le
      (iteratedApprox c r a α k (c k j)) ht_k hα hnorm_xy
    have h2 : ‖t_k • (x - c k j)‖ ≤ t_k * r k j * a ^ (-α) := by
      rw [norm_smul, Real.norm_of_nonneg ht_k]
      have hpow1 : 1 ≤ a ^ (-α) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha ha1.le (by linarith)
      calc t_k * ‖x - c k j‖ ≤ t_k * r k j := mul_le_mul_of_nonneg_left hnorm_xy ht_k
        _ = t_k * r k j * 1 := (mul_one _).symm
        _ ≤ t_k * r k j * a ^ (-α) :=
            mul_le_mul_of_nonneg_left hpow1 (mul_nonneg ht_k ((hpack k).radius_pos j).le)
    have hsplit : t_k * a ^ (-α) = a ^ (-((k + 1 : ℕ) : ℝ) * α) := by
      dsimp [t_k]
      rw [← Real.rpow_add ha]
      congr 1
      push_cast
      ring
    calc ‖annularStepMap (c k j) (r k j) (iteratedApprox c r a α k (c k j)) t_k α a x -
            (iteratedApprox c r a α k (c k j) + t_k • (x - c k j))‖
        = ‖(annularStepMap (c k j) (r k j) (iteratedApprox c r a α k (c k j)) t_k α a x -
              iteratedApprox c r a α k (c k j)) - t_k • (x - c k j)‖ := by
          congr 1; module
      _ ≤ ‖annularStepMap (c k j) (r k j) (iteratedApprox c r a α k (c k j)) t_k α a x -
              iteratedApprox c r a α k (c k j)‖ + ‖t_k • (x - c k j)‖ := norm_sub_le _ _
      _ ≤ t_k * r k j * a ^ (-α) + t_k * r k j * a ^ (-α) := add_le_add h1 h2
      _ = 2 * (t_k * a ^ (-α)) * r k j := by ring
      _ = 2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * r k j := by rw [hsplit]
      _ ≤ 2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k :=
          mul_le_mul_of_nonneg_left (hr_le k j) (by positivity)
  · rw [iteratedApprox_succ_of_not_mem_iUnion c r a α k (fun hmem ↦ hx (mem_iUnion.1 hmem)),
      sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg ha.le _)) (hδ k)

/-- **Uniform convergence under summable radial scales** (eq. (2.1) / `\eqref{finite sum}`):
when `∑ k, a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k` is summable, `iteratedApprox c r a α k`
converges uniformly on `E` to `iteratedUniformLimit c r a α`, which is globally continuous and
boundedly displaced from the identity. -/
theorem tendstoUniformly_iteratedApprox {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 ≤ α) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hr_le : ∀ k j, r k j ≤ δ k)
    (hsum : Summable (fun k : ℕ ↦ a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k)) :
    TendstoUniformly (iteratedApprox c r a α) (iteratedUniformLimit c r a α) atTop ∧
      Continuous (iteratedUniformLimit c r a α) ∧
      ∀ x : E, ‖iteratedUniformLimit c r a α x - x‖ ≤
        ∑' k : ℕ, (2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k) := by
  let b : ℕ → ℝ := fun k ↦ 2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦
    mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg ha.le _)) (hδ k)
  have hb_sum : Summable b := by
    simpa only [b, mul_assoc] using hsum.mul_left 2
  have hstep : ∀ k x, ‖iteratedApprox c r a α (k + 1) x - iteratedApprox c r a α k x‖ ≤ b k :=
    fun k x ↦ norm_iteratedApprox_succ_sub_le ha ha1 hUsucc hpack hα hδ hr_le k x
  have hdiff_range : ∀ {N M : ℕ}, N ≤ M → ∀ x : E,
      ‖iteratedApprox c r a α M x - iteratedApprox c r a α N x‖ ≤
        ∑ i ∈ Finset.Ico N M, b i := by
    intro N M hNM x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      calc ‖iteratedApprox c r a α (N + d + 1) x - iteratedApprox c r a α N x‖
          ≤ ‖iteratedApprox c r a α (N + d + 1) x - iteratedApprox c r a α (N + d) x‖ +
              ‖iteratedApprox c r a α (N + d) x - iteratedApprox c r a α N x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ b (N + d) + ∑ i ∈ Finset.Ico N (N + d), b i :=
            add_le_add (hstep (N + d) x) (ih (Nat.le_add_right N d))
        _ = ∑ i ∈ Finset.Ico N (N + d + 1), b i := by
            rw [Finset.sum_Ico_succ_top (Nat.le_add_right N d), add_comm]
  have hcauchy : UniformCauchySeqOn (iteratedApprox c r a α) atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hb_sum.hasSum.tendsto_sum_nat.cauchySeq ε hε
    refine ⟨N, fun m hm n hn x _ ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, norm_sub_rev]
    have hsum_ico : ∑ i ∈ Finset.Ico m n, b i =
        dist (∑ i ∈ Finset.range n, b i) (∑ i ∈ Finset.range m, b i) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ hb_nn _)),
        Finset.sum_Ico_eq_sub _ hmn]
    exact (hdiff_range hmn x).trans_lt (hsum_ico ▸ hN n hn m hm)
  have hpt_cauchy : ∀ x : E, CauchySeq (fun k ↦ iteratedApprox c r a α k x) := fun x ↦
    hcauchy.cauchySeq (mem_univ x)
  have htend_pt : ∀ x : E,
      Tendsto (fun k ↦ iteratedApprox c r a α k x) atTop
        (𝓝 (iteratedUniformLimit c r a α x)) := fun x ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hpt_cauchy x))
  have hunif : TendstoUniformly (iteratedApprox c r a α) (iteratedUniformLimit c r a α) atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact hcauchy.tendstoUniformlyOn_of_tendsto fun x _ ↦ htend_pt x
  have hcont : Continuous (iteratedUniformLimit c r a α) :=
    hunif.continuous (Frequently.of_forall fun k ↦
      (lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα k).choose_spec.continuous)
  have hbound : ∀ x : E, ‖iteratedUniformLimit c r a α x - x‖ ≤ ∑' k : ℕ, b k := by
    intro x
    have hk_le : ∀ k : ℕ, ‖iteratedApprox c r a α k x - x‖ ≤ ∑ i ∈ Finset.range k, b i := by
      intro k
      rw [Finset.range_eq_Ico]
      exact hdiff_range (Nat.zero_le k) x
    have hlim_norm : Tendsto (fun k ↦ ‖iteratedApprox c r a α k x - x‖) atTop
        (𝓝 ‖iteratedUniformLimit c r a α x - x‖) :=
      ((htend_pt x).sub tendsto_const_nhds).norm
    have hlim_sum : Tendsto (fun k ↦ ∑ i ∈ Finset.range k, b i) atTop (𝓝 (∑' k : ℕ, b k)) :=
      hb_sum.hasSum.tendsto_sum_nat
    exact le_of_tendsto_of_tendsto' hlim_norm hlim_sum hk_le
  exact ⟨hunif, hcont, hbound⟩

/-- Under uniform convergence, `iteratedUniformLimit` agrees with `iteratedPointwiseLimit` on
every annulus `ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)`, hence almost everywhere
on `Ω`. -/
theorem iteratedUniformLimit_eq_iteratedPointwiseLimit_on_annulus {a : ℝ} (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    (α : ℝ)
    (hunif : TendstoUniformly (iteratedApprox c r a α) (iteratedUniformLimit c r a α) atTop)
    {k j : ℕ} {x : E}
    (hx : x ∈ ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) :
    iteratedUniformLimit c r a α x = iteratedPointwiseLimit c r a α x := by
  have htend : Tendsto (fun l ↦ iteratedApprox c r a α l x) atTop
      (𝓝 (iteratedUniformLimit c r a α x)) := hunif.tendsto_at x
  have hev : ∀ᶠ l in atTop, iteratedApprox c r a α l x =
      iteratedPointwiseLimit c r a α x := by
    filter_upwards [eventually_ge_atTop (k + 1)] with l hl
    rw [iteratedApprox_eq_radialInversion_of_mem_annulus ha1 hUsucc hpack α hx hl,
      iteratedPointwiseLimit_eq_radialInversion_of_mem_annulus ha1 hUsucc hpack α hx]
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

end IteratedApproxStructure

end Papers.arxiv_2605_01535
