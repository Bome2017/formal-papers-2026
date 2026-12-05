module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Dixit, Pankaj Gautam, Sorin-Mihai
   Grad, "Inertial parameterized Douglas-Rachford for generalized DC programming problems",
   arXiv:2610.11440, https://arxiv.org/abs/2610.11440. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Generalized DC Stationarity Sets, Proximal Fixed Points, and Quadratic Regularization

Stationarity set $\Omega_{\mathrm{GDCP}}$, proximal envelope sets $\Gamma_\beta(w)$ and
$\Gamma_\beta$, proximal fixed-point characterizations, and quadratic strong-convexity shift
invariance for $\min_{x \in H} \{\varphi(x) + g(x) - h(x)\}$ on a real Hilbert space $H$.

## Main declarations

- GDCP stationarity and proximal fixed-point sets:
  `Papers.arxiv_2610_11440.omegaGDCP`, `Papers.arxiv_2610_11440.omegaGDCP_def`,
  `Papers.arxiv_2610_11440.mem_omegaGDCP_iff`,
  `Papers.arxiv_2610_11440.mem_omegaGDCP_iff_exists_mem_subdifferential_coe`,
  `Papers.arxiv_2610_11440.gammaSetAt`, `Papers.arxiv_2610_11440.gammaSetAt_def`,
  `Papers.arxiv_2610_11440.mem_gammaSetAt_iff`,
  `Papers.arxiv_2610_11440.gammaSet`, `Papers.arxiv_2610_11440.gammaSet_def`,
  `Papers.arxiv_2610_11440.mem_gammaSet_iff`, `Papers.arxiv_2610_11440.gammaSet_eq_biUnion`,
  `Papers.arxiv_2610_11440.mem_gammaSetAt_iff_mem_subdifferential`,
  `Papers.arxiv_2610_11440.mem_omegaGDCP_iff_exists_proximalOp`,
  `Papers.arxiv_2610_11440.gammaSetAt_nonempty`, `Papers.arxiv_2610_11440.gammaSet_nonempty`.
- Quadratic shift invariance and strong-convexity uniqueness:
  `Papers.arxiv_2610_11440.add_sub_coe_eq_quad_shift`,
  `Papers.arxiv_2610_11440.isStronglyConvexWith_add_half_norm_sq`,
  `Papers.arxiv_2610_11440.strongConvexOn_add_mul_norm_sq`,
  `Papers.arxiv_2610_11440.mem_subdifferential_add_half_norm_sq_iff`,
  `Papers.arxiv_2610_11440.gradient_add_mul_norm_sq`,
  `Papers.arxiv_2610_11440.omegaGDCP_quad_shift_eq`,
  `Papers.arxiv_2610_11440.subsingleton_omegaGDCP`,
  `Papers.arxiv_2610_11440.existsUnique_mem_omegaGDCP`,
  `Papers.arxiv_2610_11440.gammaSet_eq_gammaSetAt_of_mem_omegaGDCP`.

## Source correspondence

Read against `sn-article.tex` (`arXiv:2610.11440`),
Sections `\label{section1}` and `\label{section2}`:
- `\label{1.1}`, `\label{en1.3}`: `omegaGDCP`, `omegaGDCP_def`, `mem_omegaGDCP_iff`,
  `mem_omegaGDCP_iff_exists_mem_subdifferential_coe`.
- `\label{eq5}`: `gammaSetAt`, `gammaSetAt_def`, `mem_gammaSetAt_iff`, `gammaSet`, `gammaSet_def`,
  `mem_gammaSet_iff`, `gammaSet_eq_biUnion`, `mem_gammaSetAt_iff_mem_subdifferential`,
  `mem_omegaGDCP_iff_exists_proximalOp`, `gammaSetAt_nonempty`, `gammaSet_nonempty`.
- `\label{re1}`: `add_sub_coe_eq_quad_shift`, `isStronglyConvexWith_add_half_norm_sq`,
  `strongConvexOn_add_mul_norm_sq`, `mem_subdifferential_add_half_norm_sq_iff`,
  `gradient_add_mul_norm_sq`, `omegaGDCP_quad_shift_eq`, `subsingleton_omegaGDCP`,
  `existsUnique_mem_omegaGDCP`, `gammaSet_eq_gammaSetAt_of_mem_omegaGDCP`.
-/

@[expose] public section

namespace Papers.arxiv_2610_11440

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### GDCP stationarity set, proximal characterization, and auxiliary fixed-point sets -/

section GDCPSetsAndProximal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Stationarity set `Ω_GDCP` of the generalized DC problem `min_x {φ(x) + g(x) - h(x)}`, consisting
of all `w : H` satisfying `0 ∈ ∂φ(w) + ∂g(w) - ∇h(w)`. -/
def omegaGDCP (φ g : H → EReal) (h : H → ℝ) : Set H :=
  {w : H | ∃ u ∈ TauCeti.subdifferential (innerₗ H) φ w,
    ∃ v ∈ TauCeti.subdifferential (innerₗ H) g w, u + v - gradient h w = 0}

/-- Definitional unfolding of `omegaGDCP`. -/
theorem omegaGDCP_def (φ g : H → EReal) (h : H → ℝ) :
    omegaGDCP φ g h =
      {w : H | ∃ u ∈ TauCeti.subdifferential (innerₗ H) φ w,
        ∃ v ∈ TauCeti.subdifferential (innerₗ H) g w, u + v - gradient h w = 0} := rfl

@[simp, grind =]
theorem mem_omegaGDCP_iff {φ g : H → EReal} {h : H → ℝ} {w : H} :
    w ∈ omegaGDCP φ g h ↔
      ∃ u ∈ TauCeti.subdifferential (innerₗ H) φ w,
        ∃ v ∈ TauCeti.subdifferential (innerₗ H) g w, u + v - gradient h w = 0 := Iff.rfl

/-- For a globally convex differentiable function `h : H → ℝ`, `w ∈ omegaGDCP φ g h` is equivalent
to the three-subdifferential stationarity condition `0 ∈ ∂φ(w) + ∂g(w) - ∂h(w)`. -/
theorem mem_omegaGDCP_iff_exists_mem_subdifferential_coe {φ g : H → EReal} {h : H → ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : Differentiable ℝ h) {w : H} :
    w ∈ omegaGDCP φ g h ↔
      ∃ u ∈ TauCeti.subdifferential (innerₗ H) φ w,
        ∃ v ∈ TauCeti.subdifferential (innerₗ H) g w,
          ∃ s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) w,
            u + v - s = 0 := by
  have hsub : ∀ s : H, s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) w ↔
      s = gradient h w := fun s ↦
    TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hh_conv
      (hasGradientAt_iff_hasFDerivAt.mp (hh_diff w).hasGradientAt)
  simp [mem_omegaGDCP_iff, hsub]

/-- Fiber auxiliary set `Γ_β(w)` of Douglas–Rachford envelope points `x : H` mapped to `w` by both
proximal steps at step size `β`. -/
def gammaSetAt (φ g : H → EReal) (h : H → ℝ) (β : ℝ) (w : H) : Set H :=
  {x : H | w = VariationalAnalysis.proximalOp φ (Real.toNNReal β) x ∧
    w = VariationalAnalysis.proximalOp g (Real.toNNReal β) ((2 : ℝ) • w - x + β • gradient h w)}

/-- Definitional unfolding of `gammaSetAt`. -/
theorem gammaSetAt_def (φ g : H → EReal) (h : H → ℝ) (β : ℝ) (w : H) :
    gammaSetAt φ g h β w =
      {x : H | w = VariationalAnalysis.proximalOp φ (Real.toNNReal β) x ∧
        w = VariationalAnalysis.proximalOp g (Real.toNNReal β)
          ((2 : ℝ) • w - x + β • gradient h w)} := rfl

@[simp, grind =]
theorem mem_gammaSetAt_iff {φ g : H → EReal} {h : H → ℝ} {β : ℝ} {w x : H} :
    x ∈ gammaSetAt φ g h β w ↔
      w = VariationalAnalysis.proximalOp φ (Real.toNNReal β) x ∧
        w = VariationalAnalysis.proximalOp g (Real.toNNReal β)
          ((2 : ℝ) • w - x + β • gradient h w) := Iff.rfl

/-- Total auxiliary fixed-point set `Γ_β = ⋃_{w ∈ Ω_GDCP} Γ_β(w)` for Douglas–Rachford DC
splitting at step size `β`. -/
def gammaSet (φ g : H → EReal) (h : H → ℝ) (β : ℝ) : Set H :=
  {x : H | ∃ w ∈ omegaGDCP φ g h,
    w = VariationalAnalysis.proximalOp φ (Real.toNNReal β) x ∧
      w = VariationalAnalysis.proximalOp g (Real.toNNReal β) ((2 : ℝ) • w - x + β • gradient h w)}

/-- Definitional unfolding of `gammaSet`. -/
theorem gammaSet_def (φ g : H → EReal) (h : H → ℝ) (β : ℝ) :
    gammaSet φ g h β =
      {x : H | ∃ w ∈ omegaGDCP φ g h,
        w = VariationalAnalysis.proximalOp φ (Real.toNNReal β) x ∧
          w = VariationalAnalysis.proximalOp g (Real.toNNReal β)
            ((2 : ℝ) • w - x + β • gradient h w)} := rfl

@[simp, grind =]
theorem mem_gammaSet_iff {φ g : H → EReal} {h : H → ℝ} {β : ℝ} {x : H} :
    x ∈ gammaSet φ g h β ↔
      ∃ w ∈ omegaGDCP φ g h,
        w = VariationalAnalysis.proximalOp φ (Real.toNNReal β) x ∧
          w = VariationalAnalysis.proximalOp g (Real.toNNReal β)
            ((2 : ℝ) • w - x + β • gradient h w) := Iff.rfl

/-- Indexed-union decomposition `Γ_β = ⋃_{w ∈ Ω_GDCP} Γ_β(w)`. -/
theorem gammaSet_eq_biUnion (φ g : H → EReal) (h : H → ℝ) (β : ℝ) :
    gammaSet φ g h β = ⋃ w ∈ omegaGDCP φ g h, gammaSetAt φ g h β w := by
  ext x; simp

/-- Subdifferential characterization of membership in `gammaSetAt φ g h β w` for proper, convex,
lower-semicontinuous `φ, g` and `0 < β`. -/
theorem mem_gammaSetAt_iff_mem_subdifferential {φ g : H → EReal} {h : H → ℝ} {β : ℝ}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hβ : 0 < β) {w x : H} :
    x ∈ gammaSetAt φ g h β w ↔
      β⁻¹ • (x - w) ∈ TauCeti.subdifferential (innerₗ H) φ w ∧
        (gradient h w + β⁻¹ • (w - x)) ∈ TauCeti.subdifferential (innerₗ H) g w := by
  have hτ : 0 < Real.toNNReal β := Real.toNNReal_pos.mpr hβ
  have hcoe : (Real.toNNReal β : ℝ) = β := Real.coe_toNNReal β hβ.le
  rw [mem_gammaSetAt_iff,
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ hφ_conv hφ_lsc hτ,
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hg hg_conv hg_lsc hτ, hcoe]
  have harg : β⁻¹ • (((2 : ℝ) • w - x + β • gradient h w) - w) =
      gradient h w + β⁻¹ • (w - x) := by
    rw [show ((2 : ℝ) • w - x + β • gradient h w) - w = β • gradient h w + (w - x) by module,
      smul_add, inv_smul_smul₀ hβ.ne']
  rw [harg]

/-- Proximal fixed-point characterization of GDCP stationary points: for proper, convex,
lower-semicontinuous `φ, g` and `0 < β`, `w ∈ omegaGDCP φ g h` if and only if there exists `x : H`
such that `w = prox_{β φ}(x)` and `w = prox_{β g}(2w - x + β ∇h(w))`. -/
theorem mem_omegaGDCP_iff_exists_proximalOp {φ g : H → EReal} {h : H → ℝ} {β : ℝ}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hβ : 0 < β) {w : H} :
    w ∈ omegaGDCP φ g h ↔
      ∃ x : H, w = VariationalAnalysis.proximalOp φ (Real.toNNReal β) x ∧
        w = VariationalAnalysis.proximalOp g (Real.toNNReal β)
          ((2 : ℝ) • w - x + β • gradient h w) := by
  simp_rw [← mem_gammaSetAt_iff,
    mem_gammaSetAt_iff_mem_subdifferential hφ hφ_conv hφ_lsc hg hg_conv hg_lsc hβ]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    refine ⟨w + β • u, ?_, ?_⟩
    · simpa [add_sub_cancel_left, inv_smul_smul₀ hβ.ne'] using hu
    · have hv_eq : gradient h w + β⁻¹ • (w - (w + β • u)) = v := by
        rw [show w - (w + β • u) = -(β • u) by abel, smul_neg, inv_smul_smul₀ hβ.ne']
        exact eq_of_sub_eq_zero
          (by rw [show gradient h w + -u - v = -(u + v - gradient h w) by abel, huv, neg_zero])
      rwa [hv_eq]
  · rintro ⟨x, hφw, hgw⟩
    refine ⟨β⁻¹ • (x - w), hφw, gradient h w + β⁻¹ • (w - x), hgw, ?_⟩
    rw [show w - x = -(x - w) by abel, smul_neg]
    abel

/-- For proper, convex, lower-semicontinuous `φ, g` and `0 < β`, `gammaSetAt φ g h β w` is nonempty
whenever `w ∈ omegaGDCP φ g h`. -/
theorem gammaSetAt_nonempty {φ g : H → EReal} {h : H → ℝ} {β : ℝ}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hβ : 0 < β) {w : H} (hw : w ∈ omegaGDCP φ g h) :
    (gammaSetAt φ g h β w).Nonempty :=
  (mem_omegaGDCP_iff_exists_proximalOp hφ hφ_conv hφ_lsc hg hg_conv hg_lsc hβ).mp hw

/-- For proper, convex, lower-semicontinuous `φ, g` and `0 < β`, `gammaSet φ g h β` is nonempty
whenever `omegaGDCP φ g h` is nonempty. -/
theorem gammaSet_nonempty {φ g : H → EReal} {h : H → ℝ} {β : ℝ}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hβ : 0 < β) (hΩ : (omegaGDCP φ g h).Nonempty) :
    (gammaSet φ g h β).Nonempty := by
  obtain ⟨w, hw⟩ := hΩ
  obtain ⟨x, hx⟩ := gammaSetAt_nonempty hφ hφ_conv hφ_lsc hg hg_conv hg_lsc hβ hw
  exact ⟨x, w, hw, hx.1, hx.2⟩

end GDCPSetsAndProximal

/-! ### Quadratic strong-convexity shift and uniqueness of stationary points -/

section QuadraticShiftObjective

variable {H : Type*} [NormedAddCommGroup H]

/-- Pointwise extended-real identity decomposing `φ(x) + g(x) - h(x)` into quadratically shifted
components `(φ(x) + (ρ / 2) ‖x‖^2) + (g(x) + (ρ / 2) ‖x‖^2) - (h(x) + ρ ‖x‖^2)` when `φ` and `g`
never take `⊥`. -/
theorem add_sub_coe_eq_quad_shift {φ g : H → EReal}
    (hφ : ∀ z, φ z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (h : H → ℝ) (ρ : ℝ) (x : H) :
    φ x + g x - (h x : EReal) =
      (φ x + (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) +
        (g x + (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) -
        ((h x + ρ * ‖x‖ ^ 2 : ℝ) : EReal) := by
  induction hφx : φ x with
  | bot => exact absurd hφx (hφ x)
  | top =>
    have hgx_ne_bot : g x ≠ ⊥ := hg x
    have hg_shift_ne_bot : g x + (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := fun hbot ↦
      (EReal.add_eq_bot_iff.mp hbot).elim hgx_ne_bot (EReal.coe_ne_bot _)
    rw [EReal.top_add_of_ne_bot hgx_ne_bot, EReal.top_sub_coe, EReal.top_add_coe,
      EReal.top_add_of_ne_bot hg_shift_ne_bot, EReal.top_sub_coe]
  | coe a =>
    induction hgx : g x with
    | bot => exact absurd hgx (hg x)
    | top =>
      rw [EReal.coe_add_top, EReal.top_sub_coe, ← EReal.coe_add, EReal.top_add_coe,
        EReal.coe_add_top, EReal.top_sub_coe]
    | coe b =>
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring

end QuadraticShiftObjective

section QuadraticShiftConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Adding `(ρ / 2) ‖x‖^2` to an extended-real function `φ` with convex real epigraph yields a
`ρ`-strongly convex function. -/
theorem isStronglyConvexWith_add_half_norm_sq {φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (ρ : ℝ) :
    VariationalAnalysis.IsStronglyConvexWith ρ
      (fun x ↦ φ x + (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff]
  convert hconv using 1
  ext ⟨x, r⟩
  change (φ x + (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) - (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) ≤ r ↔
    φ x ≤ r
  rw [EReal.add_sub_cancel_right]

/-- Adding `ρ ‖x‖^2` to a globally convex real-valued function `h : H → ℝ` yields a
`(2 * ρ)`-strongly convex function on `Set.univ`. -/
theorem strongConvexOn_add_mul_norm_sq {h : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (ρ : ℝ) :
    StrongConvexOn Set.univ (2 * ρ) (fun x ↦ h x + ρ * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  convert hconv using 1
  ext x
  ring

/-- Subdifferential shift rule under adding `(ρ / 2) ‖x‖^2` (`0 ≤ ρ`) to a convex extended-real
function `φ` never taking `⊥`: `u ∈ ∂(φ + (ρ / 2) ‖·‖^2)(w)` if and only if `u - ρ • w ∈ ∂φ(w)`. -/
theorem mem_subdifferential_add_half_norm_sq_iff {φ : H → EReal}
    (hφ : ∀ z, φ z ≠ ⊥) (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    {ρ : ℝ} (hρ : 0 ≤ ρ) {w u : H} :
    u ∈ TauCeti.subdifferential (innerₗ H)
        (fun x ↦ φ x + (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) w ↔
      u - ρ • w ∈ TauCeti.subdifferential (innerₗ H) φ w := by
  let φ_shift : H → EReal := fun x ↦ φ x + (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hbot_shift : ∀ z, φ_shift z ≠ ⊥ := fun z hbot ↦
    (EReal.add_eq_bot_iff.mp hbot).elim (hφ z) (EReal.coe_ne_bot _)
  have htop_iff : ∀ z, φ_shift z ≠ ⊤ ↔ φ z ≠ ⊤ := fun z ↦ by
    rcases eq_or_ne (φ z) ⊤ with hz | hz
    · dsimp only [φ_shift]; rw [hz, EReal.top_add_coe]
    · dsimp only [φ_shift]
      conv_lhs => rw [← EReal.coe_toReal hz (hφ z), ← EReal.coe_add]
      exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_ne_top _⟩
  have htoReal_shift : ∀ {z}, φ z ≠ ⊤ → (φ_shift z).toReal = (φ z).toReal + (ρ / 2) * ‖z‖ ^ 2 := by
    intro z hz
    dsimp only [φ_shift]
    conv_lhs => rw [← EReal.coe_toReal hz (hφ z), ← EReal.coe_add]
    exact EReal.toReal_coe _
  constructor
  · intro hu
    have hw_shift_top : φ_shift w ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu
    have hw_top : φ w ≠ ⊤ := (htop_iff w).mp hw_shift_top
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hφ hw_top).mpr
      fun z hz ↦ ?_
    rw [innerₗ_apply_apply]
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (φ w).toReal + ⟪z - w, u - ρ • w⟫_ℝ ≤
          (φ z).toReal + t * ((ρ / 2) * ‖z - w‖ ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      set z_t : H := (1 - t) • w + t • z
      have hcomb := TauCeti.le_coe_of_convex_epigraph hφ_conv hw_top hz
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hzt_top : φ z_t ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
      have hzt_le : (φ z_t).toReal ≤ (1 - t) * (φ w).toReal + t * (φ z).toReal := by
        rw [← EReal.coe_toReal hzt_top (hφ z_t), EReal.coe_le_coe_iff] at hcomb
        exact hcomb
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu
        ((htop_iff z_t).mpr hzt_top)
      rw [htoReal_shift hw_top, htoReal_shift hzt_top, innerₗ_apply_apply,
        show z_t - w = t • (z - w) by dsimp only [z_t]; module, real_inner_smul_left] at hsub
      have hnorm : ‖z_t‖ ^ 2 = ‖w‖ ^ 2 + 2 * t * ⟪z - w, w⟫_ℝ + t ^ 2 * ‖z - w‖ ^ 2 := by
        rw [show z_t = w + t • (z - w) by dsimp only [z_t]; module,
          norm_add_sq_real, real_inner_smul_right, real_inner_comm w (z - w),
          norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow]
        ring
      rw [hnorm] at hsub
      have hmul : t * ((φ w).toReal + ⟪z - w, u - ρ • w⟫_ℝ) ≤
          t * ((φ z).toReal + t * ((ρ / 2) * ‖z - w‖ ^ 2)) := by
        rw [inner_sub_right, real_inner_smul_right]
        linarith
      exact le_of_mul_le_mul_left hmul ht.1
    have hlim : Tendsto (fun t : ℝ ↦ (φ z).toReal + t * ((ρ / 2) * ‖z - w‖ ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 ((φ z).toReal + 0 * ((ρ / 2) * ‖z - w‖ ^ 2))) :=
      (by fun_prop : Continuous _).continuousWithinAt
    simpa using ge_of_tendsto hlim hev
  · intro hu
    have hw_top : φ w ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu
    have hw_shift_top : φ_shift w ≠ ⊤ := (htop_iff w).mpr hw_top
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
      hbot_shift hw_shift_top).mpr fun z hz_shift ↦ ?_
    have hz : φ z ≠ ⊤ := (htop_iff z).mp hz_shift
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu hz
    rw [innerₗ_apply_apply, inner_sub_right, real_inner_smul_right] at hsub
    rw [htoReal_shift hw_top, htoReal_shift hz, innerₗ_apply_apply]
    have hnorm : ‖z‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪z - w, w⟫_ℝ + ‖z - w‖ ^ 2 := by
      simpa only [add_sub_cancel, real_inner_comm w (z - w)] using norm_add_sq_real w (z - w)
    have hnorm_ρ :
        (ρ / 2) * ‖z‖ ^ 2 = (ρ / 2) * ‖w‖ ^ 2 + ρ * ⟪z - w, w⟫_ℝ + (ρ / 2) * ‖z - w‖ ^ 2 := by
      linear_combination (ρ / 2) * hnorm
    have hquad_nonneg : 0 ≤ (ρ / 2) * ‖z - w‖ ^ 2 :=
      mul_nonneg (div_nonneg hρ zero_le_two) (sq_nonneg _)
    linarith

end QuadraticShiftConvexity

section QuadraticShiftHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Gradient of the quadratically shifted smooth component `x ↦ h x + ρ * ‖x‖ ^ 2` when `h` is
differentiable at `w`. -/
theorem gradient_add_mul_norm_sq {h : H → ℝ} {w : H} (hh : DifferentiableAt ℝ h w) (ρ : ℝ) :
    gradient (fun x ↦ h x + ρ * ‖x‖ ^ 2) w = gradient h w + (2 * ρ) • w := by
  have hd_h : HasFDerivAt h (innerSL ℝ (gradient h w)) w :=
    hasGradientAt_iff_hasFDerivAt.mp hh.hasGradientAt
  have hd_q : HasFDerivAt (fun x : H ↦ ρ * ‖x‖ ^ 2) (innerSL ℝ ((2 * ρ) • w)) w := by
    refine (((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_mul ρ).congr_fderiv ?_
    ext v
    simp [nsmul_eq_mul]
    ring
  have hd_sum : HasGradientAt (fun x ↦ h x + ρ * ‖x‖ ^ 2) (gradient h w + (2 * ρ) • w) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hd_h.add hd_q).congr_fderiv (by ext v; simp)
  exact hd_sum.gradient

/-- Invariance of the GDCP stationarity set `omegaGDCP` under simultaneous quadratic regularization
`φ ↦ φ + (ρ / 2) ‖·‖^2`, `g ↦ g + (ρ / 2) ‖·‖^2`, `h ↦ h + ρ ‖·‖^2` (`0 ≤ ρ`) for convex `φ, g`
never taking `⊥` and differentiable `h`. -/
theorem omegaGDCP_quad_shift_eq {φ g : H → EReal} {h : H → ℝ}
    (hφ : ∀ z, φ z ≠ ⊥) (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hg : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hh : Differentiable ℝ h) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    omegaGDCP (fun x ↦ φ x + (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal))
      (fun x ↦ g x + (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal))
      (fun x ↦ h x + ρ * ‖x‖ ^ 2) =
      omegaGDCP φ g h := by
  ext w
  simp only [mem_omegaGDCP_iff, gradient_add_mul_norm_sq (hh w) ρ,
    mem_subdifferential_add_half_norm_sq_iff hφ hφ_conv hρ,
    mem_subdifferential_add_half_norm_sq_iff hg hg_conv hρ]
  constructor
  · rintro ⟨u', hu', v', hv', heq⟩
    refine ⟨u' - ρ • w, hu', v' - ρ • w, hv', ?_⟩
    rw [← heq]
    module
  · rintro ⟨u, hu, v, hv, heq⟩
    refine ⟨u + ρ • w, by simpa using hu, v + ρ • w, by simpa using hv, ?_⟩
    rw [show (u + ρ • w) + (v + ρ • w) - (gradient h w + (2 * ρ) • w) =
      u + v - gradient h w by module, heq]

/-- When `φ` and `g` are `ρ`-strongly convex, `h` has an `L`-Lipschitz gradient, and `L / 2 < ρ`,
`omegaGDCP φ g h` contains at most one element. -/
theorem subsingleton_omegaGDCP {φ g : H → EReal} {h : H → ℝ} {ρ L : ℝ}
    (hφ_sc : VariationalAnalysis.IsStronglyConvexWith ρ φ)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith ρ g)
    (hh_smooth : TauCeti.HasLipschitzGrad L h (gradient h))
    (hρL : L / 2 < ρ) :
    (omegaGDCP φ g h).Subsingleton := by
  rintro w₁ ⟨u₁, hu₁, v₁, hv₁, heq₁⟩ w₂ ⟨u₂, hu₂, v₂, hv₂, heq₂⟩
  have hmono_φ : ρ * ‖w₁ - w₂‖ ^ 2 ≤ ⟪w₁ - w₂, u₁ - u₂⟫_ℝ :=
    hφ_sc.isSetStronglyMonotone_subdifferential hu₁ hu₂
  have hmono_g : ρ * ‖w₁ - w₂‖ ^ 2 ≤ ⟪w₁ - w₂, v₁ - v₂⟫_ℝ :=
    hg_sc.isSetStronglyMonotone_subdifferential hv₁ hv₂
  have hsum_eq : (u₁ - u₂) + (v₁ - v₂) = gradient h w₁ - gradient h w₂ := by
    have h₁ : u₁ + v₁ = gradient h w₁ := sub_eq_zero.mp heq₁
    have h₂ : u₂ + v₂ = gradient h w₂ := sub_eq_zero.mp heq₂
    rw [show (u₁ - u₂) + (v₁ - v₂) = (u₁ + v₁) - (u₂ + v₂) by abel, h₁, h₂]
  have hcs : ⟪w₁ - w₂, gradient h w₁ - gradient h w₂⟫_ℝ ≤ L * ‖w₁ - w₂‖ ^ 2 := by
    calc ⟪w₁ - w₂, gradient h w₁ - gradient h w₂⟫_ℝ
        ≤ ‖w₁ - w₂‖ * ‖gradient h w₁ - gradient h w₂‖ := real_inner_le_norm _ _
      _ ≤ ‖w₁ - w₂‖ * (L * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left (hh_smooth.lipschitz w₁ w₂) (norm_nonneg _)
      _ = L * ‖w₁ - w₂‖ ^ 2 := by ring
  have hinner_add : ⟪w₁ - w₂, u₁ - u₂⟫_ℝ + ⟪w₁ - w₂, v₁ - v₂⟫_ℝ =
      ⟪w₁ - w₂, gradient h w₁ - gradient h w₂⟫_ℝ := by
    rw [← inner_add_right, hsum_eq]
  have hsq_nonpos : (2 * ρ - L) * ‖w₁ - w₂‖ ^ 2 ≤ 0 := by linarith
  have hpos : 0 < 2 * ρ - L := by linarith
  have hnorm0 : ‖w₁ - w₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_nonpos hpos
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- Existence and uniqueness of a GDCP stationary point when `φ` and `g` are `ρ`-strongly convex,
`h` has an `L`-Lipschitz gradient with `L / 2 < ρ`, and `omegaGDCP φ g h` is nonempty. -/
theorem existsUnique_mem_omegaGDCP {φ g : H → EReal} {h : H → ℝ} {ρ L : ℝ}
    (hφ_sc : VariationalAnalysis.IsStronglyConvexWith ρ φ)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith ρ g)
    (hh_smooth : TauCeti.HasLipschitzGrad L h (gradient h))
    (hρL : L / 2 < ρ) (hΩ : (omegaGDCP φ g h).Nonempty) :
    ∃! w, w ∈ omegaGDCP φ g h := by
  obtain ⟨w, hw⟩ := hΩ
  exact ⟨w, hw, fun y hy ↦ subsingleton_omegaGDCP hφ_sc hg_sc hh_smooth hρL hy hw⟩

/-- Collapse of the total fixed-point set `gammaSet φ g h β` to the single fiber
`gammaSetAt φ g h β w` when `φ, g` are `ρ`-strongly convex, `h` is `L`-smooth with `L / 2 < ρ`, and
`w ∈ omegaGDCP φ g h`. -/
theorem gammaSet_eq_gammaSetAt_of_mem_omegaGDCP {φ g : H → EReal} {h : H → ℝ} {ρ L β : ℝ}
    (hφ_sc : VariationalAnalysis.IsStronglyConvexWith ρ φ)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith ρ g)
    (hh_smooth : TauCeti.HasLipschitzGrad L h (gradient h))
    (hρL : L / 2 < ρ) {w : H} (hw : w ∈ omegaGDCP φ g h) :
    gammaSet φ g h β = gammaSetAt φ g h β w := by
  have hsing : omegaGDCP φ g h = {w} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨hw, fun z hz ↦ subsingleton_omegaGDCP hφ_sc hg_sc hh_smooth hρL hz hw⟩
  rw [gammaSet_eq_biUnion, hsing, biUnion_singleton]

end QuadraticShiftHilbert

end Papers.arxiv_2610_11440
