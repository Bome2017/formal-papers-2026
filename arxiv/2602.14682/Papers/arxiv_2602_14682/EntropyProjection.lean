module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Farnia, Mohammad Jalali, Azim
   Ospanov, "Exposing Diversity Bias in Deep Generative Models: Statistical Origins and
   Correction of Diversity Error", arXiv:2602.14682 (v1), https://arxiv.org/abs/2602.14682v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy Superlevel Sets and the Projection Principle

Formalizes Section 7 and Appendix A.3 of Farnia, Jalali, and Ospanov (`arXiv:2602.14682v1`),
establishing:
1. Convexity of entropy superlevel sets $\mathcal{C}_\rho = \{Q \in \mathcal{P} : H(Q) \ge \rho\}$
   for concave entropy functionals $H$ on a convex domain $\mathcal{P}$.
2. The Pythagorean inequality for metric projections in Hilbert/inner-product spaces and the
   Hilbertian distance contraction $\mathrm{dist}(P_0, Q^\star) \le \mathrm{dist}(P_0, Q_\theta)$.
3. The three-point identity and Pythagorean inequality for Bregman divergences, first-order
   optimality on convex sets, nonnegativity of Bregman divergences of differentiable convex
   functions, and the Bregman I-projection contraction
   $D_\Phi(P_0, Q^\star) \le D_\Phi(P_0, Q_\theta)$.
4. Specialization of the Bregman I-projection contraction to forward Kullback–Leibler divergence
   on the positive probability simplex via negative Shannon entropy $\Phi(p) = \sum_i p_i \log p_i$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2602_14682

public section

noncomputable section

open scoped BigOperators Topology
open Filter InnerProductSpace Set

/-! ### Entropy Superlevel Sets -/

section EntropySuperlevel

variable {E : Type*}

/-- The entropy superlevel set $\mathcal{C}_\rho = \{Q \in \mathcal{P} : H(Q) \ge \rho\}$ of a
functional $H : E \to \mathbb{R}$ over a domain $\mathcal{P} \subseteq E$ at threshold $\rho$. -/
def entropySuperlevelSet (P : Set E) (H : E → ℝ) (ρ : ℝ) : Set E :=
  {Q ∈ P | ρ ≤ H Q}

/-- Definitional unfolding of `entropySuperlevelSet`. -/
lemma entropySuperlevelSet_def (P : Set E) (H : E → ℝ) (ρ : ℝ) :
    entropySuperlevelSet P H ρ = {Q ∈ P | ρ ≤ H Q} := by rfl

/-- Membership characterization for `entropySuperlevelSet`. -/
@[simp] theorem mem_entropySuperlevelSet_iff {P : Set E} {H : E → ℝ} {ρ : ℝ} {Q : E} :
    Q ∈ entropySuperlevelSet P H ρ ↔ Q ∈ P ∧ ρ ≤ H Q := by rfl

/-- **Convexity of entropy superlevel sets**: if $\mathcal{P}$ is convex and $H$ is concave on
$\mathcal{P}$, then $\mathcal{C}_\rho = \{Q \in \mathcal{P} : H(Q) \ge \rho\}$ is convex for every
$\rho \in \mathbb{R}$. -/
theorem superlevel_convex [AddCommMonoid E] [Module ℝ E]
    {P : Set E} {H : E → ℝ} (hP : Convex ℝ P) (hH : ConcaveOn ℝ P H) (ρ : ℝ) :
    Convex ℝ (entropySuperlevelSet P H ρ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_entropySuperlevelSet_iff] at hx hy ⊢
  refine ⟨hP hx.1 hy.1 ha hb hab, ?_⟩
  have hconc := hH.2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at hconc
  have haρ : a * ρ ≤ a * H x := mul_le_mul_of_nonneg_left hx.2 ha
  have hbρ : b * ρ ≤ b * H y := mul_le_mul_of_nonneg_left hy.2 hb
  have hρ : ρ = a * ρ + b * ρ := by
    calc ρ = (a + b) * ρ := by rw [hab, one_mul]
      _ = a * ρ + b * ρ := add_mul a b ρ
  linarith

end EntropySuperlevel

/-! ### Hilbertian Distances and Metric Projection Contraction -/

section HilbertProjection

variable {E H : Type*}

/-- A discrepancy $\mathrm{dist} : E \times E \to \mathbb{R}$ is *Hilbertian* on $\mathcal{P}$ if
there exists an affine embedding $\mu : E \to \mathcal{H}$ on $\mathcal{P}$ into a real inner
product space $\mathcal{H}$ such that $\mathrm{dist}(x, y) = \|\mu(x) - \mu(y)\|$ for all
$x, y \in \mathcal{P}$. -/
def IsHilbertianDist [AddCommMonoid E] [Module ℝ E]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Set E) (dist : E → E → ℝ) (μ : E → H) : Prop :=
  (∀ x ∈ P, ∀ y ∈ P, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    μ (a • x + b • y) = a • μ x + b • μ y) ∧
  (∀ x ∈ P, ∀ y ∈ P, dist x y = ‖μ x - μ y‖)

/-- Definitional unfolding of `IsHilbertianDist`. -/
lemma isHilbertianDist_def [AddCommMonoid E] [Module ℝ E]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Set E) (dist : E → E → ℝ) (μ : E → H) :
    IsHilbertianDist P dist μ ↔
      (∀ x ∈ P, ∀ y ∈ P, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        μ (a • x + b • y) = a • μ x + b • μ y) ∧
      (∀ x ∈ P, ∀ y ∈ P, dist x y = ‖μ x - μ y‖) := by rfl

/-- The image of a convex subset $C \subseteq \mathcal{P}$ under a Hilbertian feature map $\mu$
is convex. -/
theorem IsHilbertianDist.convex_image [AddCommMonoid E] [Module ℝ E]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P C : Set E} {dist : E → E → ℝ} {μ : E → H}
    (hdist : IsHilbertianDist P dist μ) (hC : Convex ℝ C) (hCP : C ⊆ P) :
    Convex ℝ (μ '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hC hx hy ha hb hab, ?_⟩
  exact hdist.1 x (hCP hx) y (hCP hy) a b ha hb hab

/-- A point $x^\star \in C$ is a metric projection of $x$ onto $C$ if $x^\star$ minimizes
$\|x - y\|$ over $y \in C$. -/
def IsMetricProjection [SeminormedAddCommGroup H]
    (C : Set H) (x xStar : H) : Prop :=
  xStar ∈ C ∧ ∀ y ∈ C, ‖x - xStar‖ ≤ ‖x - y‖

/-- Definitional unfolding of `IsMetricProjection`. -/
lemma isMetricProjection_def [SeminormedAddCommGroup H]
    (C : Set H) (x xStar : H) :
    IsMetricProjection C x xStar ↔ xStar ∈ C ∧ ∀ y ∈ C, ‖x - xStar‖ ≤ ‖x - y‖ := by rfl

private lemma inner_le_zero_of_isMetricProjection
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC : Convex ℝ C) {x xStar y : H}
    (hproj : IsMetricProjection C x xStar) (hy : y ∈ C) :
    ⟪x - xStar, y - xStar⟫_ℝ ≤ 0 := by
  by_contra hlt
  push Not at hlt
  set c : ℝ := ⟪x - xStar, y - xStar⟫_ℝ
  set d : ℝ := ‖y - xStar‖ ^ 2 + 1
  have hd_pos : 0 < d := by positivity
  set t : ℝ := min 1 (c / d)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hlt hd_pos)
  have ht_le_one : t ≤ 1 := min_le_left 1 (c / d)
  have ht_le_div : t ≤ c / d := min_le_right 1 (c / d)
  have hz_mem : (1 - t) • xStar + t • y ∈ C :=
    hC hproj.1 hy (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
  have hnorm_le : ‖x - xStar‖ ^ 2 ≤ ‖x - ((1 - t) • xStar + t • y)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hproj.2 _ hz_mem) 2
  have hvec : x - ((1 - t) • xStar + t • y) = (x - xStar) - t • (y - xStar) := by
    module
  have hexpand : ‖(x - xStar) - t • (y - xStar)‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * t * c + t ^ 2 * ‖y - xStar‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp only [c]
    ring
  rw [hvec, hexpand] at hnorm_le
  have htd : t * d ≤ c := (le_div_iff₀ hd_pos).mp ht_le_div
  have hstrict : t * (t * ‖y - xStar‖ ^ 2 - 2 * c) < 0 := by
    refine mul_neg_of_pos_of_neg ht_pos ?_
    dsimp only [d] at htd
    nlinarith
  linarith

/-- **Pythagorean inequality for Hilbert projections**: if $C$ is convex and $x^\star \in C$ is a
metric projection of $x$ onto $C$, then $\|y - x^\star\|^2 + \|x - x^\star\|^2 \le \|y - x\|^2$
for all $y \in C$. -/
theorem hilbert_pythag [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC : Convex ℝ C) {x xStar y : H}
    (hproj : IsMetricProjection C x xStar) (hy : y ∈ C) :
    ‖y - xStar‖ ^ 2 + ‖x - xStar‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  have hinner : ⟪x - xStar, y - xStar⟫_ℝ ≤ 0 :=
    inner_le_zero_of_isMetricProjection hC hproj hy
  have hvec : y - x = (y - xStar) - (x - xStar) := by abel
  rw [hvec, norm_sub_sq_real (y - xStar) (x - xStar), real_inner_comm]
  linarith

/-- **Entropy projection principle, Part (i) (Hilbertian distances)**: if $\mathcal{P}$ is convex,
$H$ is concave on $\mathcal{P}$, $\mathrm{dist}$ is Hilbertian on $\mathcal{P}$,
$P_0 \in \mathcal{C}_\rho$, and $Q^\star$ minimizes $\mathrm{dist}(Q_\theta, Q)$ over
$Q \in \mathcal{C}_\rho$, then $\mathrm{dist}(P_0, Q^\star) \le \mathrm{dist}(P_0, Q_\theta)$. -/
theorem entropy_projection_hilbert [AddCommMonoid E] [Module ℝ E]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Set E} {H_ent : E → ℝ} {ρ : ℝ} {dist : E → E → ℝ} {μ : E → H}
    {P₀ Qθ QStar : E}
    (hP : Convex ℝ P) (hH : ConcaveOn ℝ P H_ent)
    (hdist : IsHilbertianDist P dist μ)
    (hPin : P₀ ∈ entropySuperlevelSet P H_ent ρ)
    (hQ : Qθ ∈ P)
    (hQStar : QStar ∈ entropySuperlevelSet P H_ent ρ)
    (hmin : ∀ Q ∈ entropySuperlevelSet P H_ent ρ, dist Qθ QStar ≤ dist Qθ Q) :
    dist P₀ QStar ≤ dist P₀ Qθ := by
  set Cρ : Set E := entropySuperlevelSet P H_ent ρ
  have hCρ_conv : Convex ℝ Cρ := superlevel_convex hP hH ρ
  have hCρ_sub : Cρ ⊆ P := fun _ hQ' ↦ hQ'.1
  have himg_conv : Convex ℝ (μ '' Cρ) := hdist.convex_image hCρ_conv hCρ_sub
  have hproj : IsMetricProjection (μ '' Cρ) (μ Qθ) (μ QStar) := by
    refine ⟨⟨QStar, hQStar, rfl⟩, ?_⟩
    rintro _ ⟨Q, hQ', rfl⟩
    rw [← hdist.2 Qθ hQ QStar hQStar.1, ← hdist.2 Qθ hQ Q hQ'.1]
    exact hmin Q hQ'
  have hpyth := hilbert_pythag himg_conv hproj ⟨P₀, hPin, rfl⟩
  have hsq : ‖μ P₀ - μ QStar‖ ^ 2 ≤ ‖μ P₀ - μ Qθ‖ ^ 2 := by
    nlinarith [sq_nonneg ‖μ Qθ - μ QStar‖]
  have hnorm : ‖μ P₀ - μ QStar‖ ≤ ‖μ P₀ - μ Qθ‖ := by
    nlinarith [norm_nonneg (μ P₀ - μ QStar), norm_nonneg (μ P₀ - μ Qθ)]
  rwa [hdist.2 P₀ hPin.1 QStar hQStar.1, hdist.2 P₀ hPin.1 Qθ hQ]

end HilbertProjection

/-! ### Bregman Divergences and I-Projection Contraction -/

section BregmanProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Bregman divergence $D_\Phi(p, q) := \Phi(p) - \Phi(q) - \langle \nabla\Phi(q), p - q\rangle$
induced by a convex potential $\Phi : \mathcal{H} \to \mathbb{R}$ with gradient field
$\nabla\Phi : \mathcal{H} \to \mathcal{H}$. -/
def bregmanDivergence (Φ : H → ℝ) (gradΦ : H → H) (p q : H) : ℝ :=
  Φ p - Φ q - ⟪gradΦ q, p - q⟫_ℝ

/-- Definitional unfolding of `bregmanDivergence`. -/
lemma bregmanDivergence_def (Φ : H → ℝ) (gradΦ : H → H) (p q : H) :
    bregmanDivergence Φ gradΦ p q = Φ p - Φ q - ⟪gradΦ q, p - q⟫_ℝ := by rfl

/-- The Bregman divergence from any point to itself vanishes. -/
@[simp] theorem bregmanDivergence_self (Φ : H → ℝ) (gradΦ : H → H) (p : H) :
    bregmanDivergence Φ gradΦ p p = 0 := by
  simp [bregmanDivergence_def]

/-- **Three-point identity for Bregman divergences**: for all $p, u, q \in \mathcal{H}$,
$D_\Phi(p, q) = D_\Phi(p, u) + D_\Phi(u, q) +
  \langle \nabla\Phi(u) - \nabla\Phi(q), p - u\rangle$. -/
theorem three_point (Φ : H → ℝ) (gradΦ : H → H) (p u q : H) :
    bregmanDivergence Φ gradΦ p q =
      bregmanDivergence Φ gradΦ p u + bregmanDivergence Φ gradΦ u q +
        ⟪gradΦ u - gradΦ q, p - u⟫_ℝ := by
  simp only [bregmanDivergence_def, inner_sub_left, inner_sub_right]
  ring

/-- First-order optimality condition for I-projection of $q$ onto a set $C$: $u \in C$ and
$\langle \nabla\Phi(u) - \nabla\Phi(q), p - u\rangle \ge 0$ for all $p \in C$. -/
def IsBregmanFirstOrderOptimal (gradΦ : H → H) (C : Set H) (u q : H) : Prop :=
  u ∈ C ∧ ∀ p ∈ C, 0 ≤ ⟪gradΦ u - gradΦ q, p - u⟫_ℝ

/-- Definitional unfolding of `IsBregmanFirstOrderOptimal`. -/
lemma isBregmanFirstOrderOptimal_def (gradΦ : H → H) (C : Set H) (u q : H) :
    IsBregmanFirstOrderOptimal gradΦ C u q ↔
      u ∈ C ∧ ∀ p ∈ C, 0 ≤ ⟪gradΦ u - gradΦ q, p - u⟫_ℝ := by rfl

private lemma hasFDerivAt_bregmanDivergence_left {Φ : H → ℝ} {gradΦ : H → H} {u q : H}
    (hdiff : HasFDerivAt Φ (innerSL ℝ (gradΦ u)) u) :
    HasFDerivAt (fun v ↦ bregmanDivergence Φ gradΦ v q)
      (innerSL ℝ (gradΦ u - gradΦ q)) u := by
  have hlin : HasFDerivAt (fun v ↦ ⟪gradΦ q, v - q⟫_ℝ) (innerSL ℝ (gradΦ q)) u := by
    simpa [Function.comp_def] using
      (innerSL ℝ (gradΦ q)).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const q)
  have hsub := (hdiff.sub_const (Φ q)).sub hlin
  have hfn : (fun v ↦ Φ v - Φ q) - (fun v ↦ ⟪gradΦ q, v - q⟫_ℝ) =
      fun v ↦ bregmanDivergence Φ gradΦ v q := by
    ext v
    simp [bregmanDivergence_def]
  have hder : innerSL ℝ (gradΦ u) - innerSL ℝ (gradΦ q) =
      innerSL ℝ (gradΦ u - gradΦ q) := by
    ext w
    simp
  rwa [hfn, hder] at hsub

/-- Any minimizer $u \in C$ of $v \mapsto D_\Phi(v, q)$ over a convex set $C$ at which $\Phi$ is
Fréchet differentiable with gradient $\nabla\Phi(u)$ satisfies the first-order variational
inequality $\langle \nabla\Phi(u) - \nabla\Phi(q), p - u\rangle \ge 0$ for all $p \in C$. -/
theorem isBregmanFirstOrderOptimal_of_isMinOn {Φ : H → ℝ} {gradΦ : H → H}
    {C : Set H} {u q : H} (hC : Convex ℝ C) (hu : u ∈ C)
    (hmin : ∀ v ∈ C, bregmanDivergence Φ gradΦ u q ≤ bregmanDivergence Φ gradΦ v q)
    (hdiff : HasFDerivAt Φ (innerSL ℝ (gradΦ u)) u) :
    IsBregmanFirstOrderOptimal gradΦ C u q := by
  refine ⟨hu, fun p hp ↦ ?_⟩
  let g : H → ℝ := fun v ↦ bregmanDivergence Φ gradΦ v q
  let γ : ℝ → H := fun t ↦ u + t • (p - u)
  have hγ_deriv : HasDerivAt γ (p - u) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (p - u)).const_add u
  have hdiff0 : HasFDerivAt g (innerSL ℝ (gradΦ u - gradΦ q)) (γ 0) := by
    simpa [g, γ] using hasFDerivAt_bregmanDivergence_left (q := q) hdiff
  have hgγ : HasDerivAt (g ∘ γ) ⟪gradΦ u - gradΦ q, p - u⟫_ℝ 0 :=
    hdiff0.comp_hasDerivAt 0 hγ_deriv
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono (0 : ℝ) fun (_ : ℝ) (ht : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • ((g ∘ γ) t - (g ∘ γ) 0))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradΦ u - gradΦ q, p - u⟫_ℝ) := by
    simpa [zero_add] using hgγ.tendsto_slope_zero.mono_left hmono
  refine ge_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht_mem ↦ ?_)
  have hcomb : (1 - t) • u + t • p = γ t := by
    dsimp only [γ]
    module
  have hγt : γ t ∈ C := hcomb ▸ hC hu hp (sub_nonneg.mpr ht_mem.2.le) ht_mem.1.le
    (sub_add_cancel 1 t)
  have hle : (g ∘ γ) 0 ≤ (g ∘ γ) t := by
    simpa [g, γ] using hmin (γ t) hγt
  exact smul_nonneg (inv_nonneg.mpr ht_mem.1.le) (sub_nonneg.mpr hle)

/-- **Bregman Pythagorean inequality for I-projections**: if $u$ satisfies the first-order
optimality condition for I-projection of $q$ onto $C$, then
$D_\Phi(p, u) + D_\Phi(u, q) \le D_\Phi(p, q)$ for all $p \in C$. -/
theorem bregman_pythag {Φ : H → ℝ} {gradΦ : H → H} {C : Set H} {u q p : H}
    (hopt : IsBregmanFirstOrderOptimal gradΦ C u q) (hp : p ∈ C) :
    bregmanDivergence Φ gradΦ p u + bregmanDivergence Φ gradΦ u q ≤
      bregmanDivergence Φ gradΦ p q := by
  have htp := three_point Φ gradΦ p u q
  have hinner := hopt.2 p hp
  linarith

/-- A convex function $\Phi$ on a convex set $\Omega$ has nonnegative Bregman divergence
$D_\Phi(p, q) \ge 0$ for all $p, q \in \Omega$ where $\Phi$ is differentiable with gradient
$\nabla\Phi(q)$. -/
theorem bregmanDivergence_nonneg_of_convexOn {Ω : Set H} {Φ : H → ℝ} {gradΦ : H → H}
    (hΩ : Convex ℝ Ω) (hΦ : ConvexOn ℝ Ω Φ) {p q : H}
    (hp : p ∈ Ω) (hq : q ∈ Ω)
    (hdiff : HasFDerivAt Φ (innerSL ℝ (gradΦ q)) q) :
    0 ≤ bregmanDivergence Φ gradΦ p q := by
  let S : Set ℝ := {t : ℝ | q + t • (p - q) ∈ Ω}
  let φ : ℝ → ℝ := fun t ↦ Φ (q + t • (p - q))
  have h0S : (0 : ℝ) ∈ S := by simp [S, hq]
  have h1S : (1 : ℝ) ∈ S := by simp [S, hp]
  have hcomb : ∀ t₁ t₂ a b : ℝ, a + b = 1 →
      q + (a • t₁ + b • t₂) • (p - q) =
        a • (q + t₁ • (p - q)) + b • (q + t₂ • (p - q)) := fun t₁ t₂ a b hab ↦ by
    simp only [smul_eq_mul]
    calc q + (a * t₁ + b * t₂) • (p - q)
        = (a + b) • q + (a * t₁ + b * t₂) • (p - q) := by rw [hab, one_smul]
      _ = a • (q + t₁ • (p - q)) + b • (q + t₂ • (p - q)) := by module
  have hφ_conv : ConvexOn ℝ S φ := by
    refine ⟨fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    · simp only [S, mem_ofPred_eq, hcomb t₁ t₂ a b hab]
      exact hΩ ht₁ ht₂ ha hb hab
    · dsimp only [φ]
      rw [hcomb t₁ t₂ a b hab]
      exact hΦ.2 ht₁ ht₂ ha hb hab
  have hγ_deriv : HasDerivAt (fun t : ℝ ↦ q + t • (p - q)) (p - q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p - q)).const_add q
  have hdiff0 : HasFDerivAt Φ (innerSL ℝ (gradΦ q)) (q + (0 : ℝ) • (p - q)) := by
    simpa using hdiff
  have hφ_deriv : HasDerivAt φ ⟪gradΦ q, p - q⟫_ℝ 0 := by
    convert hdiff0.comp_hasDerivAt 0 hγ_deriv using 1
    · rfl
    · rfl
  have hsl := hφ_conv.le_slope_of_hasDerivAt h0S h1S zero_lt_one hφ_deriv
  rw [slope_def_field] at hsl
  have hq1 : q + (1 : ℝ) • (p - q) = p := by module
  have hq0 : q + (0 : ℝ) • (p - q) = q := by simp
  dsimp only [φ] at hsl
  rw [hq1, hq0, sub_zero, div_one] at hsl
  rw [bregmanDivergence_def]
  linarith

/-- **Entropy projection principle, Part (ii) (Bregman divergences)**: if $\Phi$ is convex on
$\Omega \supseteq \mathcal{P}$, $\mathcal{P}$ is convex, $H$ is concave on $\mathcal{P}$,
$P_0 \in \mathcal{C}_\rho$, and $Q^\star \in \mathcal{C}_\rho$ is an I-projection minimizing
$D_\Phi(Q, Q_\theta)$ over $Q \in \mathcal{C}_\rho$, then
$D_\Phi(P_0, Q^\star) \le D_\Phi(P_0, Q_\theta)$. -/
theorem entropy_projection_bregman {Ω P : Set H} {Φ : H → ℝ} {gradΦ : H → H}
    {H_ent : H → ℝ} {ρ : ℝ} {P₀ Qθ QStar : H}
    (hΩ : Convex ℝ Ω) (hΦ : ConvexOn ℝ Ω Φ) (hsub : P ⊆ Ω)
    (hP : Convex ℝ P) (hH : ConcaveOn ℝ P H_ent)
    (hPin : P₀ ∈ entropySuperlevelSet P H_ent ρ)
    (hQ : Qθ ∈ P)
    (hQStar : QStar ∈ entropySuperlevelSet P H_ent ρ)
    (hmin : ∀ Q ∈ entropySuperlevelSet P H_ent ρ,
      bregmanDivergence Φ gradΦ QStar Qθ ≤ bregmanDivergence Φ gradΦ Q Qθ)
    (hdiffStar : HasFDerivAt Φ (innerSL ℝ (gradΦ QStar)) QStar)
    (hdiffQ : HasFDerivAt Φ (innerSL ℝ (gradΦ Qθ)) Qθ) :
    bregmanDivergence Φ gradΦ P₀ QStar ≤ bregmanDivergence Φ gradΦ P₀ Qθ := by
  have hCρ_conv := superlevel_convex hP hH ρ
  have hopt := isBregmanFirstOrderOptimal_of_isMinOn hCρ_conv hQStar hmin hdiffStar
  have hpyth := bregman_pythag (Φ := Φ) (q := Qθ) hopt hPin
  have hnonneg := bregmanDivergence_nonneg_of_convexOn hΩ hΦ (hsub hQStar.1) (hsub hQ) hdiffQ
  linarith

end BregmanProjection

/-! ### Kullback–Leibler Divergence Specialization on the Probability Simplex -/

section KLSpecialization

/-- Negative discrete Shannon entropy $\Phi(p) = \sum_{i=1}^n p_i \log p_i$ on
$\mathbb{R}^n$. -/
def negShannonEntropyVec {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, p i * Real.log (p i)

/-- Definitional unfolding of `negShannonEntropyVec`. -/
lemma negShannonEntropyVec_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    negShannonEntropyVec p = ∑ i : Fin n, p i * Real.log (p i) := by rfl

/-- Gradient $(\nabla \Phi(q))_i = \log q_i + 1$ of negative discrete Shannon entropy on the
positive orthant. -/
def negShannonEntropyGrad {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.log (q i) + 1)

/-- Definitional unfolding of `negShannonEntropyGrad`. -/
lemma negShannonEntropyGrad_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    negShannonEntropyGrad q = WithLp.toLp 2 (fun i ↦ Real.log (q i) + 1) := by rfl

/-- Coordinate evaluation of `negShannonEntropyGrad`. -/
@[simp] theorem negShannonEntropyGrad_apply {n : ℕ}
    (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    negShannonEntropyGrad q i = Real.log (q i) + 1 := by rfl

/-- On positive probability simplex vectors, the discrete forward Kullback–Leibler divergence
$D_{\mathrm{KL}}(p \Vert q) = \sum_i p_i \log(p_i / q_i)$ coincides with the Bregman divergence
generated by negative Shannon entropy $\Phi(p) = \sum_i p_i \log p_i$. -/
theorem discreteKLDiv_eq_bregmanDivergence {n : ℕ} {p q : EuclideanSpace ℝ (Fin n)}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i, q i = 1) :
    InformationTheory.discreteKLDiv (fun i ↦ p i) (fun i ↦ q i) =
      bregmanDivergence negShannonEntropyVec negShannonEntropyGrad p q := by
  rw [InformationTheory.discreteKLDiv_eq_sum, bregmanDivergence_def,
    negShannonEntropyVec_def, negShannonEntropyVec_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, negShannonEntropyGrad_apply]
  have hlog_div : ∀ i : Fin n, p i * Real.log (p i / q i) =
      p i * Real.log (p i) - p i * Real.log (q i) := fun i ↦ by
    rw [Real.log_div (hp_pos i).ne' (hq_pos i).ne']
    ring
  simp_rw [hlog_div, Finset.sum_sub_distrib]
  have hlin : ∑ i : Fin n, (p i - q i) * (Real.log (q i) + 1) =
      (∑ i : Fin n, p i * Real.log (q i) - ∑ i : Fin n, q i * Real.log (q i)) +
        (∑ i : Fin n, p i - ∑ i : Fin n, q i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hlin, hp_sum, hq_sum]
  ring

/-- Fréchet differentiability of negative discrete Shannon entropy on the positive orthant
$\{q \in \mathbb{R}^n : \forall i,\, q_i > 0\}$ with gradient
$(\nabla\Phi(q))_i = \log q_i + 1$. -/
theorem hasFDerivAt_negShannonEntropyVec {n : ℕ} {q : EuclideanSpace ℝ (Fin n)}
    (hq_pos : ∀ i, 0 < q i) :
    HasFDerivAt negShannonEntropyVec (innerSL ℝ (negShannonEntropyGrad q)) q := by
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) ↦ p i * Real.log (p i))
        ((Real.log (q i) + 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i) q := fun i _ ↦ by
    have h1 := Real.hasDerivAt_mul_log (hq_pos i).ne'
    have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) ↦ p i)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i) q :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    simpa [Function.comp_def] using h1.comp_hasFDerivAt q h2
  have hsum := HasFDerivAt.sum hcoord
  convert hsum using 1
  · ext p
    simp [negShannonEntropyVec_def]
  · ext v
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, negShannonEntropyGrad_apply,
      mul_comm]

/-- Convexity of negative discrete Shannon entropy $\Phi(p) = \sum_i p_i \log p_i$ on the
nonnegative orthant $\{p \in \mathbb{R}^n : \forall i,\, p_i \ge 0\}$. -/
theorem convexOn_negShannonEntropyVec (n : ℕ) :
    ConvexOn ℝ {p : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ p i} negShannonEntropyVec := by
  have hconv_set : Convex ℝ {p : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ p i} := by
    intro x hx y hy a b ha hb hab i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hsum : ∀ s : Finset (Fin n),
      ConvexOn ℝ {p : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ p i}
        (fun p : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, p i * Real.log (p i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using convexOn_const (0 : ℝ) hconv_set
    | @insert a s ha ih =>
      have hterm : ConvexOn ℝ {p : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ p i}
          (fun p : EuclideanSpace ℝ (Fin n) ↦ p a * Real.log (p a)) := by
        refine ⟨hconv_set, fun x hx y hy a' b' ha' hb' hab' ↦ ?_⟩
        simpa using Real.convexOn_mul_log.2 (hx a) (hy a) ha' hb' hab'
      refine ⟨hconv_set, fun x hx y hy a' b' ha' hb' hab' ↦ ?_⟩
      simp only [Finset.sum_insert ha, smul_eq_mul, mul_add]
      have h1 := hterm.2 hx hy ha' hb' hab'
      have h2 := ih.2 hx hy ha' hb' hab'
      simp only [smul_eq_mul] at h1 h2
      linarith [h1, h2]
  convert hsum Finset.univ using 1
  ext p
  simp [negShannonEntropyVec_def]

/-- **KL I-projection contraction onto entropy superlevel sets**: on the open probability
simplex $\Delta_n^+ = \{p \in \mathbb{R}^n : (\forall i,\, p_i > 0) \wedge \sum_i p_i = 1\}$, if
$H$ is concave, $P_0 \in \mathcal{C}_\rho$, and $Q^\star \in \mathcal{C}_\rho$ minimizes
$D_{\mathrm{KL}}(Q \Vert Q_\theta)$ over $Q \in \mathcal{C}_\rho$, then
$D_{\mathrm{KL}}(P_0 \Vert Q^\star) \le D_{\mathrm{KL}}(P_0 \Vert Q_\theta)$. -/
theorem kl_entropy_projection_contraction {n : ℕ}
    {H_ent : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ}
    {P₀ Qθ QStar : EuclideanSpace ℝ (Fin n)}
    (hH : ConcaveOn ℝ {p : EuclideanSpace ℝ (Fin n) | (∀ i, 0 < p i) ∧ ∑ i, p i = 1} H_ent)
    (hPin : P₀ ∈ entropySuperlevelSet
      {p : EuclideanSpace ℝ (Fin n) | (∀ i, 0 < p i) ∧ ∑ i, p i = 1} H_ent ρ)
    (hQ : (∀ i, 0 < Qθ i) ∧ ∑ i, Qθ i = 1)
    (hQStar : QStar ∈ entropySuperlevelSet
      {p : EuclideanSpace ℝ (Fin n) | (∀ i, 0 < p i) ∧ ∑ i, p i = 1} H_ent ρ)
    (hmin : ∀ Q ∈ entropySuperlevelSet
      {p : EuclideanSpace ℝ (Fin n) | (∀ i, 0 < p i) ∧ ∑ i, p i = 1} H_ent ρ,
      InformationTheory.discreteKLDiv (fun i ↦ QStar i) (fun i ↦ Qθ i) ≤
        InformationTheory.discreteKLDiv (fun i ↦ Q i) (fun i ↦ Qθ i)) :
    InformationTheory.discreteKLDiv (fun i ↦ P₀ i) (fun i ↦ QStar i) ≤
      InformationTheory.discreteKLDiv (fun i ↦ P₀ i) (fun i ↦ Qθ i) := by
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := {p | ∀ i, 0 < p i}
  let P : Set (EuclideanSpace ℝ (Fin n)) := {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}
  have hΩ_conv : Convex ℝ Ω := fun x hx y hy a b ha hb hab i ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)
  have hP_conv : Convex ℝ P := by
    refine fun x hx y hy a b ha hb hab ↦ ⟨hΩ_conv hx.1 hy.1 ha hb hab, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2]
    linarith
  have hsub : P ⊆ Ω := fun _ hp ↦ hp.1
  have hΦ_conv : ConvexOn ℝ Ω negShannonEntropyVec :=
    (convexOn_negShannonEntropyVec n).subset (fun _ hp i ↦ (hp i).le) hΩ_conv
  have hmin_breg : ∀ Q ∈ entropySuperlevelSet P H_ent ρ,
      bregmanDivergence negShannonEntropyVec negShannonEntropyGrad QStar Qθ ≤
        bregmanDivergence negShannonEntropyVec negShannonEntropyGrad Q Qθ := fun Q hQ' ↦ by
    rw [← discreteKLDiv_eq_bregmanDivergence hQStar.1.1 hQStar.1.2 hQ.1 hQ.2,
      ← discreteKLDiv_eq_bregmanDivergence hQ'.1.1 hQ'.1.2 hQ.1 hQ.2]
    exact hmin Q hQ'
  have hbreg := entropy_projection_bregman hΩ_conv hΦ_conv hsub hP_conv hH hPin hQ hQStar
    hmin_breg (hasFDerivAt_negShannonEntropyVec hQStar.1.1)
    (hasFDerivAt_negShannonEntropyVec hQ.1)
  rwa [discreteKLDiv_eq_bregmanDivergence hPin.1.1 hPin.1.2 hQStar.1.1 hQStar.1.2,
    discreteKLDiv_eq_bregmanDivergence hPin.1.1 hPin.1.2 hQ.1 hQ.2]

end KLSpecialization

end

end

end Papers.arxiv_2602_14682
