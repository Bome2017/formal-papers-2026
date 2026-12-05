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

public import Papers.arxiv_2610_11440.GDCPSetup
public import Papers.arxiv_2610_11440.Preliminaries

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Inertial Parameterized Douglas–Rachford Algorithm for Generalized DC Programming

Stationarity inclusion $\Omega_{\mathrm{PDRDC}}$, proximal fixed-point characterization, auxiliary
fixed-point sets $\mathcal{Z}(x^*)$ and $\mathcal{Z}$, the inertial parameterized
Douglas–Rachford DC (PDRDC) splitting algorithm, weak/strong convergence of its iterates under
square-summable step increments, and square-summability of step increments under summable
inertial weights on a real Hilbert space $H$.

## Main declarations

- Parameterized DC stationarity and auxiliary sets:
  `Papers.arxiv_2610_11440.omegaPDRDC`, `Papers.arxiv_2610_11440.omegaPDRDC_def`,
  `Papers.arxiv_2610_11440.mem_omegaPDRDC_iff`,
  `Papers.arxiv_2610_11440.omegaPDRDC_two_eq_omegaGDCP`,
  `Papers.arxiv_2610_11440.mem_omegaPDRDC_iff_exists_proximalOp`,
  `Papers.arxiv_2610_11440.pdrdcZSetAt`, `Papers.arxiv_2610_11440.pdrdcZSetAt_def`,
  `Papers.arxiv_2610_11440.mem_pdrdcZSetAt_iff`,
  `Papers.arxiv_2610_11440.pdrdcZSet`, `Papers.arxiv_2610_11440.pdrdcZSet_def`,
  `Papers.arxiv_2610_11440.mem_pdrdcZSet_iff`,
  `Papers.arxiv_2610_11440.pdrdcZSet_eq_biUnion`,
  `Papers.arxiv_2610_11440.mem_pdrdcZSetAt_iff_mem_subdifferential`,
  `Papers.arxiv_2610_11440.pdrdcZSetAt_nonempty`,
  `Papers.arxiv_2610_11440.pdrdcZSet_nonempty`.
- Inertial parameterized Douglas–Rachford DC (PDRDC) sequence and recurrence:
  `Papers.arxiv_2610_11440.IsPDRDCSeq`, `Papers.arxiv_2610_11440.isPDRDCSeq_def`,
  `Papers.arxiv_2610_11440.isPDRDCSeq_iff`,
  `Papers.arxiv_2610_11440.pdrdcSeq`, `Papers.arxiv_2610_11440.pdrdcX`,
  `Papers.arxiv_2610_11440.pdrdcU`, `Papers.arxiv_2610_11440.pdrdcY`,
  `Papers.arxiv_2610_11440.pdrdcZ`,
  `Papers.arxiv_2610_11440.pdrdcX_zero`, `Papers.arxiv_2610_11440.pdrdcX_one`,
  `Papers.arxiv_2610_11440.pdrdcU_apply`, `Papers.arxiv_2610_11440.pdrdcY_apply`,
  `Papers.arxiv_2610_11440.pdrdcZ_apply`, `Papers.arxiv_2610_11440.pdrdcX_add_two`,
  `Papers.arxiv_2610_11440.isPDRDCSeq_pdrdcSeq`.
- Per-step inner-product and descent estimates and convergence theorems:
  `Papers.arxiv_2610_11440.pdrdc_inner_y_sub_le`,
  `Papers.arxiv_2610_11440.pdrdc_step_norm_sub_sq_le`,
  `Papers.arxiv_2610_11440.pdrdc_convergence`,
  `Papers.arxiv_2610_11440.pdrdc_summable_norm_sub_sq`,
  `Papers.arxiv_2610_11440.pdrdc_convergence_of_summable_inertial`.

## Source correspondence

Read against `sn-article.tex` (`arXiv:2610.11440`),
Section `\label{section4}`:
- `\label{P3.2}`: `omegaPDRDC`, `omegaPDRDC_def`, `mem_omegaPDRDC_iff`.
- Remark 4 (`\label{re3}`): `omegaPDRDC_two_eq_omegaGDCP`.
- Lemma 4 (`\label{L3.3}`): `mem_omegaPDRDC_iff_exists_proximalOp`.
- Auxiliary sets $\mathcal{Z}(x^*)$ and $\mathcal{Z}$ (`sn-article.tex:688-690`):
  `pdrdcZSetAt`, `pdrdcZSetAt_def`, `mem_pdrdcZSetAt_iff`, `pdrdcZSet`, `pdrdcZSet_def`,
  `mem_pdrdcZSet_iff`, `pdrdcZSet_eq_biUnion`, `mem_pdrdcZSetAt_iff_mem_subdifferential`,
  `pdrdcZSetAt_nonempty`, `pdrdcZSet_nonempty`.
- Algorithm 2 (`\label{P4Al4.1}`): `IsPDRDCSeq`, `isPDRDCSeq_def`, `isPDRDCSeq_iff`, `pdrdcSeq`,
  `pdrdcX`, `pdrdcU`, `pdrdcY`, `pdrdcZ`, `pdrdcX_zero`, `pdrdcX_one`, `pdrdcU_apply`,
  `pdrdcY_apply`, `pdrdcZ_apply`, `pdrdcX_add_two`, `isPDRDCSeq_pdrdcSeq`.
- Lemma 5 (`\label{lem4.2}`, `\label{eq23}`): `pdrdc_inner_y_sub_le`.
- Per-step descent inequality (`\label{21}`, `\label{eq7}`): `pdrdc_step_norm_sub_sq_le`.
- Theorem 3 (`sn-article.tex:755-759`): `pdrdc_convergence`.
- Proposition 4 (`\label{pr2}`, `\label{e16.1}`): `pdrdc_summable_norm_sub_sq`,
  `pdrdc_convergence_of_summable_inertial`.
-/

@[expose] public section

namespace Papers.arxiv_2610_11440

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### Parameterized DC stationarity set and proximal fixed-point sets -/

section PDRDCSetsAndProximal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Solution set `Ω_PDRDC` of the parameterized generalized DC inclusion problem
`∇h(x*) ∈ ∂φ(x*) + ∂g(x*) + (2 - α) x*` on a real Hilbert space `H`. -/
def omegaPDRDC (α : ℝ) (φ g : H → EReal) (h : H → ℝ) : Set H :=
  {xStar : H | ∃ u ∈ TauCeti.subdifferential (innerₗ H) φ xStar,
    ∃ v ∈ TauCeti.subdifferential (innerₗ H) g xStar,
      gradient h xStar = u + v + (2 - α) • xStar}

/-- Definitional unfolding of `omegaPDRDC`. -/
theorem omegaPDRDC_def (α : ℝ) (φ g : H → EReal) (h : H → ℝ) :
    omegaPDRDC α φ g h =
      {xStar : H | ∃ u ∈ TauCeti.subdifferential (innerₗ H) φ xStar,
        ∃ v ∈ TauCeti.subdifferential (innerₗ H) g xStar,
          gradient h xStar = u + v + (2 - α) • xStar} := rfl

@[simp, grind =]
theorem mem_omegaPDRDC_iff {α : ℝ} {φ g : H → EReal} {h : H → ℝ} {xStar : H} :
    xStar ∈ omegaPDRDC α φ g h ↔
      ∃ u ∈ TauCeti.subdifferential (innerₗ H) φ xStar,
        ∃ v ∈ TauCeti.subdifferential (innerₗ H) g xStar,
          gradient h xStar = u + v + (2 - α) • xStar := Iff.rfl

/-- For `α = 2`, the parameterized inclusion set `omegaPDRDC 2 φ g h` coincides with the GDCP
stationarity set `omegaGDCP φ g h`. -/
theorem omegaPDRDC_two_eq_omegaGDCP (φ g : H → EReal) (h : H → ℝ) :
    omegaPDRDC 2 φ g h = omegaGDCP φ g h := by
  ext xStar
  simp only [mem_omegaPDRDC_iff, mem_omegaGDCP_iff, sub_self, zero_smul, add_zero]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦
    exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun heq ↦ by rw [heq, sub_self], fun hsub ↦ (sub_eq_zero.mp hsub).symm⟩

/-- Fiber auxiliary set `Z(x*)` of points `y : H` satisfying
`x* = prox_φ(y) = prox_g(α x* - y + ∇h(x*))`. -/
def pdrdcZSetAt (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (xStar : H) : Set H :=
  {y : H | xStar = VariationalAnalysis.proximalOp φ 1 y ∧
    xStar = VariationalAnalysis.proximalOp g 1 (α • xStar - y + gradient h xStar)}

/-- Definitional unfolding of `pdrdcZSetAt`. -/
theorem pdrdcZSetAt_def (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (xStar : H) :
    pdrdcZSetAt α φ g h xStar =
      {y : H | xStar = VariationalAnalysis.proximalOp φ 1 y ∧
        xStar = VariationalAnalysis.proximalOp g 1 (α • xStar - y + gradient h xStar)} := rfl

@[simp, grind =]
theorem mem_pdrdcZSetAt_iff {α : ℝ} {φ g : H → EReal} {h : H → ℝ} {xStar y : H} :
    y ∈ pdrdcZSetAt α φ g h xStar ↔
      xStar = VariationalAnalysis.proximalOp φ 1 y ∧
        xStar = VariationalAnalysis.proximalOp g 1 (α • xStar - y + gradient h xStar) := Iff.rfl

/-- Total auxiliary fixed-point set `Z = ⋃_{x* ∈ Ω_PDRDC} Z(x*)` for parameterized
Douglas–Rachford DC splitting. -/
def pdrdcZSet (α : ℝ) (φ g : H → EReal) (h : H → ℝ) : Set H :=
  {y : H | ∃ xStar ∈ omegaPDRDC α φ g h,
    xStar = VariationalAnalysis.proximalOp φ 1 y ∧
      xStar = VariationalAnalysis.proximalOp g 1 (α • xStar - y + gradient h xStar)}

/-- Definitional unfolding of `pdrdcZSet`. -/
theorem pdrdcZSet_def (α : ℝ) (φ g : H → EReal) (h : H → ℝ) :
    pdrdcZSet α φ g h =
      {y : H | ∃ xStar ∈ omegaPDRDC α φ g h,
        xStar = VariationalAnalysis.proximalOp φ 1 y ∧
          xStar = VariationalAnalysis.proximalOp g 1 (α • xStar - y + gradient h xStar)} := rfl

@[simp, grind =]
theorem mem_pdrdcZSet_iff {α : ℝ} {φ g : H → EReal} {h : H → ℝ} {y : H} :
    y ∈ pdrdcZSet α φ g h ↔
      ∃ xStar ∈ omegaPDRDC α φ g h,
        xStar = VariationalAnalysis.proximalOp φ 1 y ∧
          xStar = VariationalAnalysis.proximalOp g 1 (α • xStar - y + gradient h xStar) := Iff.rfl

/-- Indexed-union decomposition `Z = ⋃_{x* ∈ Ω_PDRDC} Z(x*)`. -/
theorem pdrdcZSet_eq_biUnion (α : ℝ) (φ g : H → EReal) (h : H → ℝ) :
    pdrdcZSet α φ g h = ⋃ xStar ∈ omegaPDRDC α φ g h, pdrdcZSetAt α φ g h xStar := by
  ext y; simp

/-- Subdifferential characterization of membership in `pdrdcZSetAt α φ g h xStar` for proper,
convex, lower-semicontinuous `φ, g`. -/
theorem mem_pdrdcZSetAt_iff_mem_subdifferential {α : ℝ} {φ g : H → EReal} {h : H → ℝ}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {xStar y : H} :
    y ∈ pdrdcZSetAt α φ g h xStar ↔
      y - xStar ∈ TauCeti.subdifferential (innerₗ H) φ xStar ∧
        gradient h xStar - y + (α - 1) • xStar ∈ TauCeti.subdifferential (innerₗ H) g xStar := by
  rw [mem_pdrdcZSetAt_iff,
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ hφ_conv hφ_lsc zero_lt_one,
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hg hg_conv hg_lsc zero_lt_one]
  have harg : (1 : ℝ) • ((α • xStar - y + gradient h xStar) - xStar) =
      gradient h xStar - y + (α - 1) • xStar := by
    rw [one_smul]
    module
  rw [NNReal.coe_one, inv_one, one_smul, harg]

/-- Proximal fixed-point characterization of `omegaPDRDC`: for proper, convex,
lower-semicontinuous `φ, g`, `x* ∈ omegaPDRDC α φ g h` if and only if there exists `y : H` such
that `x* = prox_φ(y)` and `x* = prox_g(α x* - y + ∇h(x*))`. -/
theorem mem_omegaPDRDC_iff_exists_proximalOp {α : ℝ} {φ g : H → EReal} {h : H → ℝ}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {xStar : H} :
    xStar ∈ omegaPDRDC α φ g h ↔
      ∃ y : H, xStar = VariationalAnalysis.proximalOp φ 1 y ∧
        xStar = VariationalAnalysis.proximalOp g 1 (α • xStar - y + gradient h xStar) := by
  simp_rw [← mem_pdrdcZSetAt_iff,
    mem_pdrdcZSetAt_iff_mem_subdifferential hφ hφ_conv hφ_lsc hg hg_conv hg_lsc]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    refine ⟨xStar + u, ?_, ?_⟩
    · simpa [add_sub_cancel_left] using hu
    · have hv_eq : gradient h xStar - (xStar + u) + (α - 1) • xStar = v := by
        rw [huv]
        module
      rwa [hv_eq]
  · rintro ⟨y, hφy, hgy⟩
    refine ⟨y - xStar, hφy, gradient h xStar - y + (α - 1) • xStar, hgy, ?_⟩
    module

/-- For proper, convex, lower-semicontinuous `φ, g`, `pdrdcZSetAt α φ g h xStar` is nonempty
whenever `xStar ∈ omegaPDRDC α φ g h`. -/
theorem pdrdcZSetAt_nonempty {α : ℝ} {φ g : H → EReal} {h : H → ℝ}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {xStar : H} (hx : xStar ∈ omegaPDRDC α φ g h) :
    (pdrdcZSetAt α φ g h xStar).Nonempty :=
  (mem_omegaPDRDC_iff_exists_proximalOp hφ hφ_conv hφ_lsc hg hg_conv hg_lsc).mp hx

/-- For proper, convex, lower-semicontinuous `φ, g`, `pdrdcZSet α φ g h` is nonempty whenever
`omegaPDRDC α φ g h` is nonempty. -/
theorem pdrdcZSet_nonempty {α : ℝ} {φ g : H → EReal} {h : H → ℝ}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hΩ : (omegaPDRDC α φ g h).Nonempty) :
    (pdrdcZSet α φ g h).Nonempty := by
  obtain ⟨xStar, hx⟩ := hΩ
  obtain ⟨y, hy⟩ := pdrdcZSetAt_nonempty hφ hφ_conv hφ_lsc hg hg_conv hg_lsc hx
  exact ⟨y, xStar, hx, hy.1, hy.2⟩

end PDRDCSetsAndProximal

/-! ### Inertial parameterized Douglas–Rachford DC (PDRDC) sequence -/

section PDRDCAlgorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Predicate characterizing sequences `(x, u, y, z)` generated by the inertial parameterized
Douglas–Rachford DC (PDRDC) algorithm with parameter `α : ℝ`, inertial weights `θ : ℕ → ℝ`,
and components `φ, g : H → EReal`, `h : H → ℝ`. -/
def IsPDRDCSeq (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ) (x u y z : ℕ → H) : Prop :=
  ∀ n : ℕ,
    u n = x (n + 1) + θ n • (x (n + 1) - x n) ∧
    y n = VariationalAnalysis.proximalOp φ 1 (u n) ∧
    z n = VariationalAnalysis.proximalOp g 1 (α • y n - u n + gradient h (y n)) ∧
    x (n + 2) = u n + (z n - y n)

/-- Definitional unfolding of `IsPDRDCSeq`. -/
theorem isPDRDCSeq_def (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ) (x u y z : ℕ → H) :
    IsPDRDCSeq α φ g h θ x u y z ↔
      ∀ n : ℕ,
        u n = x (n + 1) + θ n • (x (n + 1) - x n) ∧
        y n = VariationalAnalysis.proximalOp φ 1 (u n) ∧
        z n = VariationalAnalysis.proximalOp g 1 (α • y n - u n + gradient h (y n)) ∧
        x (n + 2) = u n + (z n - y n) := Iff.rfl

@[simp, grind =]
theorem isPDRDCSeq_iff {α : ℝ} {φ g : H → EReal} {h : H → ℝ} {θ : ℕ → ℝ} {x u y z : ℕ → H} :
    IsPDRDCSeq α φ g h θ x u y z ↔
      ∀ n : ℕ,
        u n = x (n + 1) + θ n • (x (n + 1) - x n) ∧
        y n = VariationalAnalysis.proximalOp φ 1 (u n) ∧
        z n = VariationalAnalysis.proximalOp g 1 (α • y n - u n + gradient h (y n)) ∧
        x (n + 2) = u n + (z n - y n) := Iff.rfl

/-- Single-step auxiliary tuple `(u_n, y_n, z_n)` for the PDRDC iteration from `(x_n, x_{n+1})`. -/
noncomputable def pdrdcStep (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ_n : ℝ)
    (x_curr x_next : H) : H × H × H :=
  let u_n := x_next + θ_n • (x_next - x_curr)
  let y_n := VariationalAnalysis.proximalOp φ 1 u_n
  let z_n := VariationalAnalysis.proximalOp g 1 (α • y_n - u_n + gradient h y_n)
  (u_n, y_n, z_n)

/-- Internal state tuple `(x_n, x_{n+1}, u_n, y_n, z_n)` of the PDRDC iteration. -/
noncomputable def pdrdcState (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ)
    (x₀ x₁ : H) : ℕ → H × H × H × H × H
  | 0 =>
      let s := pdrdcStep α φ g h (θ 0) x₀ x₁
      (x₀, x₁, s.1, s.2.1, s.2.2)
  | n + 1 =>
      let prev := pdrdcState α φ g h θ x₀ x₁ n
      let x_next := prev.2.1
      let x_next₂ := prev.2.2.1 + (prev.2.2.2.2 - prev.2.2.2.1)
      let s := pdrdcStep α φ g h (θ (n + 1)) x_next x_next₂
      (x_next, x_next₂, s.1, s.2.1, s.2.2)

/-- Constructive tuple sequence `(x n, u n, y n, z n)` generated by the inertial parameterized
Douglas–Rachford DC (PDRDC) algorithm starting from `(x₀, x₁)`. -/
noncomputable def pdrdcSeq (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ)
    (x₀ x₁ : H) (n : ℕ) : H × H × H × H :=
  let st := pdrdcState α φ g h θ x₀ x₁ n
  (st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2)

/-- Primary iterate sequence `x : ℕ → H` of the PDRDC algorithm starting from `(x₀, x₁)`. -/
noncomputable def pdrdcX (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ)
    (x₀ x₁ : H) (n : ℕ) : H :=
  (pdrdcSeq α φ g h θ x₀ x₁ n).1

/-- Inertial extrapolation sequence `u : ℕ → H` of the PDRDC algorithm starting from
`(x₀, x₁)`. -/
noncomputable def pdrdcU (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ)
    (x₀ x₁ : H) (n : ℕ) : H :=
  (pdrdcSeq α φ g h θ x₀ x₁ n).2.1

/-- First proximal sequence `y : ℕ → H` of the PDRDC algorithm starting from `(x₀, x₁)`. -/
noncomputable def pdrdcY (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ)
    (x₀ x₁ : H) (n : ℕ) : H :=
  (pdrdcSeq α φ g h θ x₀ x₁ n).2.2.1

/-- Second proximal sequence `z : ℕ → H` of the PDRDC algorithm starting from `(x₀, x₁)`. -/
noncomputable def pdrdcZ (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ)
    (x₀ x₁ : H) (n : ℕ) : H :=
  (pdrdcSeq α φ g h θ x₀ x₁ n).2.2.2

/-- Initial zeroth iterate `pdrdcX α φ g h θ x₀ x₁ 0 = x₀`. -/
@[simp]
theorem pdrdcX_zero (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ) (x₀ x₁ : H) :
    pdrdcX α φ g h θ x₀ x₁ 0 = x₀ := rfl

/-- Initial first iterate `pdrdcX α φ g h θ x₀ x₁ 1 = x₁`. -/
@[simp]
theorem pdrdcX_one (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ) (x₀ x₁ : H) :
    pdrdcX α φ g h θ x₀ x₁ 1 = x₁ := rfl

private theorem pdrdcState_snd_fst_eq (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ)
    (x₀ x₁ : H) (n : ℕ) :
    (pdrdcState α φ g h θ x₀ x₁ n).2.1 = pdrdcX α φ g h θ x₀ x₁ (n + 1) := by
  cases n <;> rfl

/-- Evaluation formula for `pdrdcU`. -/
@[simp]
theorem pdrdcU_apply (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ) (x₀ x₁ : H) (n : ℕ) :
    pdrdcU α φ g h θ x₀ x₁ n =
      pdrdcX α φ g h θ x₀ x₁ (n + 1) +
        θ n • (pdrdcX α φ g h θ x₀ x₁ (n + 1) - pdrdcX α φ g h θ x₀ x₁ n) := by
  cases n <;> rfl

/-- Evaluation formula for `pdrdcY`. -/
@[simp]
theorem pdrdcY_apply (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ) (x₀ x₁ : H) (n : ℕ) :
    pdrdcY α φ g h θ x₀ x₁ n = VariationalAnalysis.proximalOp φ 1 (pdrdcU α φ g h θ x₀ x₁ n) := by
  cases n <;> rfl

/-- Evaluation formula for `pdrdcZ`. -/
@[simp]
theorem pdrdcZ_apply (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ) (x₀ x₁ : H) (n : ℕ) :
    pdrdcZ α φ g h θ x₀ x₁ n =
      VariationalAnalysis.proximalOp g 1
        (α • pdrdcY α φ g h θ x₀ x₁ n - pdrdcU α φ g h θ x₀ x₁ n +
          gradient h (pdrdcY α φ g h θ x₀ x₁ n)) := by
  cases n <;> rfl

/-- Recurrence step for `pdrdcX` at index `n + 2`. -/
@[simp]
theorem pdrdcX_add_two (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ) (x₀ x₁ : H) (n : ℕ) :
    pdrdcX α φ g h θ x₀ x₁ (n + 2) =
      pdrdcU α φ g h θ x₀ x₁ n + (pdrdcZ α φ g h θ x₀ x₁ n - pdrdcY α φ g h θ x₀ x₁ n) := by
  cases n <;> rfl

/-- The constructively defined sequences `(pdrdcX, pdrdcU, pdrdcY, pdrdcZ)` satisfy
`IsPDRDCSeq`. -/
theorem isPDRDCSeq_pdrdcSeq (α : ℝ) (φ g : H → EReal) (h : H → ℝ) (θ : ℕ → ℝ) (x₀ x₁ : H) :
    IsPDRDCSeq α φ g h θ (pdrdcX α φ g h θ x₀ x₁) (pdrdcU α φ g h θ x₀ x₁)
      (pdrdcY α φ g h θ x₀ x₁) (pdrdcZ α φ g h θ x₀ x₁) := fun n ↦
  ⟨pdrdcU_apply α φ g h θ x₀ x₁ n, pdrdcY_apply α φ g h θ x₀ x₁ n,
    pdrdcZ_apply α φ g h θ x₀ x₁ n, pdrdcX_add_two α φ g h θ x₀ x₁ n⟩

end PDRDCAlgorithm

/-! ### Per-step inner-product and descent estimates and convergence analysis -/

section PDRDCConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong-monotonicity inner-product inequality along the first proximal iterate `y n` of the
PDRDC algorithm relative to any `w ∈ omegaPDRDC α φ g h` and `y_anchor ∈ pdrdcZSetAt α φ g h w`. -/
theorem pdrdc_inner_y_sub_le {α ρ : ℝ} {φ g : H → EReal} {h : H → ℝ} {θ : ℕ → ℝ}
    {x u y z : ℕ → H} {w y_anchor : H}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_lsc : LowerSemicontinuous φ)
    (hφ_sc : VariationalAnalysis.IsStronglyConvexWith ρ φ)
    (hρ : 0 ≤ ρ)
    (hseq : IsPDRDCSeq α φ g h θ x u y z)
    (hy_anchor : y_anchor ∈ pdrdcZSetAt α φ g h w) (n : ℕ) :
    (1 + ρ) * ‖y n - w‖ ^ 2 ≤ ⟪y n - w, u n - y_anchor⟫_ℝ := by
  have hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} := hφ_sc.convex_epigraph hρ
  have hw_sub : y_anchor - w ∈ TauCeti.subdifferential (innerₗ H) φ w := by
    have hprox := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ hφ_conv hφ_lsc
      zero_lt_one).mp (mem_pdrdcZSetAt_iff.mp hy_anchor).1
    simpa [NNReal.coe_one, inv_one, one_smul] using hprox
  have hyn_sub : u n - y n ∈ TauCeti.subdifferential (innerₗ H) φ (y n) := by
    have hprox := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ hφ_conv hφ_lsc
      zero_lt_one).mp (hseq n).2.1
    simpa [NNReal.coe_one, inv_one, one_smul] using hprox
  have hmono := hφ_sc.isSetStronglyMonotone_subdifferential hyn_sub hw_sub
  rw [show (u n - y n) - (y_anchor - w) = (u n - y_anchor) - (y n - w) by abel,
    inner_sub_right, real_inner_self_eq_norm_sq] at hmono
  linarith

/-- Per-step squared-norm descent inequality for the PDRDC algorithm relative to any
`w ∈ omegaPDRDC α φ g h` and `y_anchor ∈ pdrdcZSetAt α φ g h w`. -/
theorem pdrdc_step_norm_sub_sq_le {α ρ L : ℝ} {φ g : H → EReal} {h : H → ℝ} {θ : ℕ → ℝ}
    {x u y z : ℕ → H} {w y_anchor : H}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_lsc : LowerSemicontinuous φ)
    (hφ_sc : VariationalAnalysis.IsStronglyConvexWith ρ φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith ρ g)
    (hh_smooth : TauCeti.HasLipschitzGrad L h (gradient h))
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hα : 0 < α)
    (hseq : IsPDRDCSeq α φ g h θ x u y z)
    (hy_anchor : y_anchor ∈ pdrdcZSetAt α φ g h w) (n : ℕ) :
    ‖x (n + 2) - y_anchor‖ ^ 2 ≤
      ‖u n - y_anchor‖ ^ 2 - (2 - α + 2 * ρ - L) * (‖z n - w‖ ^ 2 + ‖y n - w‖ ^ 2) -
        (α - 1) * ‖z n - y n‖ ^ 2 := by
  have hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} := hφ_sc.convex_epigraph hρ
  have hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2} := hg_sc.convex_epigraph hρ
  let d_cross : H := α • z n - α • y n + u n - y_anchor
  have hx_comb : x (n + 2) - y_anchor =
      (1 - α⁻¹) • (u n - y_anchor) + (1 - (1 - α⁻¹)) • d_cross := by
    rw [sub_sub_cancel, (hseq n).2.2.2]
    dsimp only [d_cross]
    rw [smul_sub, smul_sub, smul_add, smul_sub, smul_smul, smul_smul]
    simp only [inv_mul_cancel₀ hα.ne', one_smul]
    module
  have hdiff_cross : (u n - y_anchor) - d_cross = -(α • (z n - y n)) := by
    dsimp only [d_cross]
    module
  have hstep1 : ‖x (n + 2) - y_anchor‖ ^ 2 =
      (1 - α⁻¹) * ‖u n - y_anchor‖ ^ 2 + α⁻¹ * ‖d_cross‖ ^ 2 - (α - 1) * ‖z n - y n‖ ^ 2 := by
    rw [hx_comb, norm_smul_add_one_sub_smul_sq, sub_sub_cancel, hdiff_cross, norm_neg,
      norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
    have hcoeff : (1 - α⁻¹) * α⁻¹ * (α ^ 2 * ‖z n - y n‖ ^ 2) = (α - 1) * ‖z n - y n‖ ^ 2 := by
      field_simp [hα.ne']
    linarith
  have hzn_sub : α • y n - u n + gradient h (y n) - z n ∈
      TauCeti.subdifferential (innerₗ H) g (z n) := by
    have hprox := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hg hg_conv hg_lsc
      zero_lt_one).mp (hseq n).2.2.1
    simpa [NNReal.coe_one, inv_one, one_smul] using hprox
  have hw_sub : gradient h w - y_anchor + (α - 1) • w ∈
      TauCeti.subdifferential (innerₗ H) g w :=
    ((mem_pdrdcZSetAt_iff_mem_subdifferential hφ hφ_conv hφ_lsc hg hg_conv hg_lsc).mp
      hy_anchor).2
  have hmono_g := hg_sc.isSetStronglyMonotone_subdifferential hzn_sub hw_sub
  let v_mid : H := α • y n + y_anchor - u n - α • w
  have hv_split : (α • y n - u n + gradient h (y n) - z n) -
      (gradient h w - y_anchor + (α - 1) • w) =
      (gradient h (y n) - gradient h w) + v_mid - (z n - w) := by
    dsimp only [v_mid]
    module
  rw [hv_split, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq] at hmono_g
  have hgrad_le : 2 * ⟪z n - w, gradient h (y n) - gradient h w⟫_ℝ ≤
      L * ‖z n - w‖ ^ 2 + L * ‖y n - w‖ ^ 2 := by
    have hcs : ⟪z n - w, gradient h (y n) - gradient h w⟫_ℝ ≤
        ‖z n - w‖ * (L * ‖y n - w‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hh_smooth.lipschitz (y n) w) (norm_nonneg _))
    have hsq : 0 ≤ L * (‖z n - w‖ - ‖y n - w‖) ^ 2 := mul_nonneg hL (sq_nonneg _)
    nlinarith
  have hpol_mid : 2 * ⟪z n - w, v_mid⟫_ℝ =
      α * ‖z n - w‖ ^ 2 + α⁻¹ * ‖v_mid‖ ^ 2 - α⁻¹ * ‖d_cross‖ ^ 2 := by
    have hsub_eq : α • (z n - w) - v_mid = d_cross := by
      dsimp only [v_mid, d_cross]
      module
    have hnorm_sub := norm_sub_sq_real (α • (z n - w)) v_mid
    rw [hsub_eq, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hα.le, mul_pow] at hnorm_sub
    have hinner_eq : 2 * ⟪z n - w, v_mid⟫_ℝ =
        α⁻¹ * (2 * (α * ⟪z n - w, v_mid⟫_ℝ)) := by
      field_simp [hα.ne']
    have hmul_sub : α⁻¹ * (2 * (α * ⟪z n - w, v_mid⟫_ℝ)) =
        α * ‖z n - w‖ ^ 2 + α⁻¹ * ‖v_mid‖ ^ 2 - α⁻¹ * ‖d_cross‖ ^ 2 := by
      have hlin : α⁻¹ * (2 * (α * ⟪z n - w, v_mid⟫_ℝ)) =
          α⁻¹ * (α ^ 2 * ‖z n - w‖ ^ 2 + ‖v_mid‖ ^ 2 - ‖d_cross‖ ^ 2) := by
        congr 1
        linarith [hnorm_sub]
      rw [hlin]
      field_simp [hα.ne']
    linarith
  have hstep2 : α⁻¹ * ‖d_cross‖ ^ 2 ≤
      (α + L - 2 - 2 * ρ) * ‖z n - w‖ ^ 2 + α⁻¹ * ‖v_mid‖ ^ 2 + L * ‖y n - w‖ ^ 2 := by
    linarith
  have hv_mid_eq : v_mid = α • (y n - w) - (u n - y_anchor) := by
    dsimp only [v_mid]
    module
  have hinner_y := pdrdc_inner_y_sub_le hφ hφ_lsc hφ_sc hρ hseq hy_anchor n
  have hvmid_norm : ‖v_mid‖ ^ 2 ≤
      α ^ 2 * ‖y n - w‖ ^ 2 + ‖u n - y_anchor‖ ^ 2 - 2 * α * (1 + ρ) * ‖y n - w‖ ^ 2 := by
    rw [hv_mid_eq, norm_sub_sq_real, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg hα.le, mul_pow]
    nlinarith [hα.le]
  have hstep3 : α⁻¹ * ‖v_mid‖ ^ 2 ≤
      α * ‖y n - w‖ ^ 2 + α⁻¹ * ‖u n - y_anchor‖ ^ 2 - 2 * (1 + ρ) * ‖y n - w‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hvmid_norm (inv_nonneg.mpr hα.le)
    have hsimp : α⁻¹ * (α ^ 2 * ‖y n - w‖ ^ 2 + ‖u n - y_anchor‖ ^ 2 -
        2 * α * (1 + ρ) * ‖y n - w‖ ^ 2) =
        α * ‖y n - w‖ ^ 2 + α⁻¹ * ‖u n - y_anchor‖ ^ 2 - 2 * (1 + ρ) * ‖y n - w‖ ^ 2 := by
      field_simp [hα.ne']
    linarith
  linarith

/-- **Convergence of the PDRDC algorithm**: under `ρ`-strong convexity of proper lsc `φ, g`,
`L`-Lipschitz gradient of `h` with `0 ≤ L` and `L / 2 < ρ`, `1 < α < 2`, nonempty
`omegaPDRDC α φ g h`, inertial weights `0 ≤ θ n ≤ θ_bar < 1`, and square-summable step
differences `∑' n, ‖x (n + 1) - x n‖ ^ 2 < ∞`, the sequences `x, u` converge weakly to a point
`x_bar ∈ pdrdcZSetAt α φ g h w_bar ⊆ pdrdcZSet α φ g h` and `y, z` converge strongly to
`w_bar ∈ omegaPDRDC α φ g h`. -/
theorem pdrdc_convergence {α ρ L : ℝ} {φ g : H → EReal} {h : H → ℝ} {θ : ℕ → ℝ}
    {x u y z : ℕ → H}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_lsc : LowerSemicontinuous φ)
    (hφ_sc : VariationalAnalysis.IsStronglyConvexWith ρ φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith ρ g)
    (hh_smooth : TauCeti.HasLipschitzGrad L h (gradient h))
    (hL : 0 ≤ L) (hρL : L / 2 < ρ)
    (hα_gt : 1 < α) (hα_lt : α < 2)
    (hΩ : (omegaPDRDC α φ g h).Nonempty)
    (hθ_nonneg : ∀ n, 0 ≤ θ n)
    (hθ_sup : ∃ θ_bar < 1, ∀ n, θ n ≤ θ_bar)
    (hseq : IsPDRDCSeq α φ g h θ x u y z)
    (hsum : Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2)) :
    ∃ x_bar ∈ pdrdcZSet α φ g h, ∃ w_bar ∈ omegaPDRDC α φ g h,
      x_bar ∈ pdrdcZSetAt α φ g h w_bar ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
      Tendsto y atTop (𝓝 w_bar) ∧
      Tendsto z atTop (𝓝 w_bar) := by
  have hρ : 0 ≤ ρ := by linarith
  have hα : 0 < α := by linarith
  have hb_pos : 0 < 2 - α + 2 * ρ - L := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} := hφ_sc.convex_epigraph hρ
  have hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2} := hg_sc.convex_epigraph hρ
  obtain ⟨θ_bar, hθ_lt, hθ_le⟩ := hθ_sup
  have hθ_le_one : ∀ n, θ n ≤ 1 := fun n ↦ (hθ_le n).trans hθ_lt.le
  have hrec_anchor : ∀ {w y_anchor : H},
      y_anchor ∈ pdrdcZSetAt α φ g h w → ∀ n : ℕ,
      ‖x (n + 2) - y_anchor‖ ^ 2 ≤
        ‖x (n + 1) - y_anchor‖ ^ 2 + θ n * (‖x (n + 1) - y_anchor‖ ^ 2 - ‖x n - y_anchor‖ ^ 2) +
          θ n * (1 + θ n) * ‖x (n + 1) - x n‖ ^ 2 -
          (2 - α + 2 * ρ - L) * (‖z n - w‖ ^ 2 + ‖y n - w‖ ^ 2) := by
    intro w y_anchor hy_anchor n
    have hdesc := pdrdc_step_norm_sub_sq_le hφ hφ_lsc hφ_sc hg hg_lsc hg_sc hh_smooth
      hL hρ hα hseq hy_anchor n
    have hinert := norm_inertial_sub_sq_eq (θ n) (x n) (x (n + 1)) y_anchor
    rw [← (hseq n).1] at hinert
    have hdrop : 0 ≤ (α - 1) * ‖z n - y n‖ ^ 2 := mul_nonneg hα1_pos.le (sq_nonneg _)
    linarith
  have htends_norm : ∀ {w y_anchor : H},
      y_anchor ∈ pdrdcZSetAt α φ g h w →
      ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - y_anchor‖) atTop (𝓝 l) := by
    intro w y_anchor hy_anchor
    let b : ℕ → ℝ := fun n ↦ θ n * (1 + θ n) * ‖x (n + 1) - x n‖ ^ 2
    have hb_nonneg : ∀ n, 0 ≤ b n := fun n ↦
      mul_nonneg (mul_nonneg (hθ_nonneg n) (by linarith [hθ_nonneg n])) (sq_nonneg _)
    have hb_sum : Summable b := by
      refine Summable.of_nonneg_of_le hb_nonneg (fun n ↦ ?_) (hsum.mul_left 2)
      have hθ_mul : θ n * (1 + θ n) ≤ 2 := by nlinarith [hθ_nonneg n, hθ_le_one n]
      exact mul_le_mul_of_nonneg_right hθ_mul (sq_nonneg _)
    obtain ⟨l_sq, hl_nonneg, hl_lim⟩ := exists_tendsto_of_inertial_rec
      (a := fun n ↦ ‖x n - y_anchor‖ ^ 2) (b := b) (θ := θ)
      (fun _ ↦ sq_nonneg _) hb_nonneg hθ_nonneg ⟨θ_bar, hθ_lt, hθ_le⟩
      (fun n ↦ by
        have hr := hrec_anchor hy_anchor n
        have hdrop : 0 ≤ (2 - α + 2 * ρ - L) * (‖z n - w‖ ^ 2 + ‖y n - w‖ ^ 2) :=
          mul_nonneg hb_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
        dsimp only [b]
        linarith)
      hb_sum
    exact ⟨Real.sqrt l_sq, (hl_lim.sqrt).congr fun n ↦ Real.sqrt_sq (norm_nonneg _)⟩
  obtain ⟨w_bar, hw_bar⟩ := hΩ
  obtain ⟨y₀, hy₀⟩ := pdrdcZSetAt_nonempty hφ hφ_conv hφ_lsc hg hg_conv hg_lsc hw_bar
  obtain ⟨l₀, hl₀⟩ := htends_norm hy₀
  have hl₀_sq : Tendsto (fun n ↦ ‖x n - y₀‖ ^ 2) atTop (𝓝 (l₀ ^ 2)) := hl₀.pow 2
  have hsum_zero : Tendsto (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hy_sq_zero : Tendsto (fun n ↦ ‖y n - w_bar‖ ^ 2) atTop (𝓝 0) := by
    let rhs : ℕ → ℝ := fun n ↦
      ((‖x (n + 1) - y₀‖ ^ 2 - ‖x (n + 2) - y₀‖ ^ 2) +
        θ n * (‖x (n + 1) - y₀‖ ^ 2 - ‖x n - y₀‖ ^ 2) +
        2 * ‖x (n + 1) - x n‖ ^ 2) / (2 - α + 2 * ρ - L)
    have hθ_diff : Tendsto (fun n ↦ θ n * (‖x (n + 1) - y₀‖ ^ 2 - ‖x n - y₀‖ ^ 2))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdiff0 : Tendsto (fun n ↦ ‖‖x (n + 1) - y₀‖ ^ 2 - ‖x n - y₀‖ ^ 2‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          (by simpa using (hl₀_sq.comp (tendsto_add_atTop_nat 1)).sub hl₀_sq)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdiff0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_nonneg n)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hθ_le_one n)
    have hrhs_lim : Tendsto rhs atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖x (n + 1) - y₀‖ ^ 2 - ‖x (n + 2) - y₀‖ ^ 2) atTop (𝓝 0) := by
        simpa using (hl₀_sq.comp (tendsto_add_atTop_nat 1)).sub
          (hl₀_sq.comp (tendsto_add_atTop_nat 2))
      have hnum : Tendsto (fun n ↦ (‖x (n + 1) - y₀‖ ^ 2 - ‖x (n + 2) - y₀‖ ^ 2) +
          θ n * (‖x (n + 1) - y₀‖ ^ 2 - ‖x n - y₀‖ ^ 2) + 2 * ‖x (n + 1) - x n‖ ^ 2)
          atTop (𝓝 0) := by
        simpa using (h1.add hθ_diff).add (hsum_zero.const_mul 2)
      simpa [rhs] using hnum.div_const (2 - α + 2 * ρ - L)
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hrhs_lim
    rw [le_div_iff₀ hb_pos]
    have hr := hrec_anchor hy₀ n
    have hθ_mul : θ n * (1 + θ n) * ‖x (n + 1) - x n‖ ^ 2 ≤ 2 * ‖x (n + 1) - x n‖ ^ 2 := by
      have h1 : θ n * (1 + θ n) ≤ 2 := by nlinarith [hθ_nonneg n, hθ_le_one n]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hzw : 0 ≤ (2 - α + 2 * ρ - L) * ‖z n - w_bar‖ ^ 2 :=
      mul_nonneg hb_pos.le (sq_nonneg _)
    linarith
  have hz_sq_zero : Tendsto (fun n ↦ ‖z n - w_bar‖ ^ 2) atTop (𝓝 0) := by
    let rhs : ℕ → ℝ := fun n ↦
      ((‖x (n + 1) - y₀‖ ^ 2 - ‖x (n + 2) - y₀‖ ^ 2) +
        θ n * (‖x (n + 1) - y₀‖ ^ 2 - ‖x n - y₀‖ ^ 2) +
        2 * ‖x (n + 1) - x n‖ ^ 2) / (2 - α + 2 * ρ - L)
    have hθ_diff : Tendsto (fun n ↦ θ n * (‖x (n + 1) - y₀‖ ^ 2 - ‖x n - y₀‖ ^ 2))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdiff0 : Tendsto (fun n ↦ ‖‖x (n + 1) - y₀‖ ^ 2 - ‖x n - y₀‖ ^ 2‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          (by simpa using (hl₀_sq.comp (tendsto_add_atTop_nat 1)).sub hl₀_sq)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdiff0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_nonneg n)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hθ_le_one n)
    have hrhs_lim : Tendsto rhs atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖x (n + 1) - y₀‖ ^ 2 - ‖x (n + 2) - y₀‖ ^ 2) atTop (𝓝 0) := by
        simpa using (hl₀_sq.comp (tendsto_add_atTop_nat 1)).sub
          (hl₀_sq.comp (tendsto_add_atTop_nat 2))
      have hnum : Tendsto (fun n ↦ (‖x (n + 1) - y₀‖ ^ 2 - ‖x (n + 2) - y₀‖ ^ 2) +
          θ n * (‖x (n + 1) - y₀‖ ^ 2 - ‖x n - y₀‖ ^ 2) + 2 * ‖x (n + 1) - x n‖ ^ 2)
          atTop (𝓝 0) := by
        simpa using (h1.add hθ_diff).add (hsum_zero.const_mul 2)
      simpa [rhs] using hnum.div_const (2 - α + 2 * ρ - L)
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hrhs_lim
    rw [le_div_iff₀ hb_pos]
    have hr := hrec_anchor hy₀ n
    have hθ_mul : θ n * (1 + θ n) * ‖x (n + 1) - x n‖ ^ 2 ≤ 2 * ‖x (n + 1) - x n‖ ^ 2 := by
      have h1 : θ n * (1 + θ n) ≤ 2 := by nlinarith [hθ_nonneg n, hθ_le_one n]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hyw : 0 ≤ (2 - α + 2 * ρ - L) * ‖y n - w_bar‖ ^ 2 :=
      mul_nonneg hb_pos.le (sq_nonneg _)
    linarith
  have hy_tendsto : Tendsto y atTop (𝓝 w_bar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hy_sq_zero.sqrt
  have hz_tendsto : Tendsto z atTop (𝓝 w_bar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hz_sq_zero.sqrt
  have hd_zero : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsum_zero.sqrt
  have hux_zero : Tendsto (fun n ↦ u n - x n) atTop (𝓝 0) :=
    tendsto_sub_zero_of_inertial (fun n ↦ (hseq n).1) (fun n ↦ ⟨hθ_nonneg n, hθ_le_one n⟩) hd_zero
  obtain ⟨x_bar, hx_bar_mem, hx_weak⟩ := exists_mem_and_tendsto_toWeakSpace_of_tendsto_norm
    (C := pdrdcZSetAt α φ g h w_bar) ⟨y₀, hy₀⟩
    (fun ζ hζ ↦ htends_norm hζ)
    (fun φ_sub hφ_sub z_lim hz_lim ↦ by
      have hu_sub : Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ_sub k)))
          atTop (𝓝 (toWeakSpace ℝ H z_lim)) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hz_lim ⊢
        intro f
        have hdiff_f : Tendsto (fun k ↦ f (u (φ_sub k) - x (φ_sub k))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, map_zero] using
            (f.continuous.tendsto 0).comp (hux_zero.comp hφ_sub.tendsto_atTop)
        simpa [map_sub] using (hz_lim f).add hdiff_f
      rw [mem_pdrdcZSetAt_iff_mem_subdifferential hφ hφ_conv hφ_lsc hg hg_conv hg_lsc]
      refine ⟨?_, ?_⟩
      · refine mem_subdifferential_of_tendsto_of_tendsto_toWeakSpace hφ hφ_lsc
          (y := fun k ↦ y (φ_sub k)) (u := fun k ↦ u (φ_sub k) - y (φ_sub k))
          (fun k ↦ ?_) (hy_tendsto.comp hφ_sub.tendsto_atTop) ?_
        · have hprox := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ hφ_conv hφ_lsc
            zero_lt_one).mp (hseq (φ_sub k)).2.1
          simpa [NNReal.coe_one, inv_one, one_smul] using hprox
        · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_sub ⊢
          intro f
          have hy_f : Tendsto (fun k ↦ f (y (φ_sub k))) atTop (𝓝 (f w_bar)) :=
            f.continuous.tendsto w_bar |>.comp (hy_tendsto.comp hφ_sub.tendsto_atTop)
          simpa [map_sub] using (hu_sub f).sub hy_f
      · refine mem_subdifferential_of_tendsto_of_tendsto_toWeakSpace hg hg_lsc
          (y := fun k ↦ z (φ_sub k))
          (u := fun k ↦ α • y (φ_sub k) - u (φ_sub k) + gradient h (y (φ_sub k)) - z (φ_sub k))
          (fun k ↦ ?_) (hz_tendsto.comp hφ_sub.tendsto_atTop) ?_
        · have hprox := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hg hg_conv hg_lsc
            zero_lt_one).mp (hseq (φ_sub k)).2.2.1
          simpa [NNReal.coe_one, inv_one, one_smul] using hprox
        · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_sub ⊢
          intro f
          have hy_f : Tendsto (fun k ↦ f (y (φ_sub k))) atTop (𝓝 (f w_bar)) :=
            f.continuous.tendsto w_bar |>.comp (hy_tendsto.comp hφ_sub.tendsto_atTop)
          have hz_f : Tendsto (fun k ↦ f (z (φ_sub k))) atTop (𝓝 (f w_bar)) :=
            f.continuous.tendsto w_bar |>.comp (hz_tendsto.comp hφ_sub.tendsto_atTop)
          have hgrad_cont : Continuous (gradient h) :=
            LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L)
              fun a b ↦ by simpa [dist_eq_norm, Real.coe_toNNReal L hL] using
                hh_smooth.lipschitz a b)
          have hgrad_f : Tendsto (fun k ↦ f (gradient h (y (φ_sub k))))
              atTop (𝓝 (f (gradient h w_bar))) :=
            (f.continuous.comp hgrad_cont).tendsto w_bar |>.comp
              (hy_tendsto.comp hφ_sub.tendsto_atTop)
          have hcomb := (((hy_f.const_mul α).sub (hu_sub f)).add hgrad_f).sub hz_f
          have hlim_eq : α * f w_bar - f z_lim + f (gradient h w_bar) - f w_bar =
              f (gradient h w_bar - z_lim + (α - 1) • w_bar) := by
            simp only [map_add, map_sub, map_smul, smul_eq_mul]
            ring
          rw [hlim_eq] at hcomb
          simpa only [map_add, map_sub, map_smul, smul_eq_mul] using hcomb)
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx_weak ⊢
    intro f
    have hdiff_f : Tendsto (fun n ↦ f (u n - x n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (f.continuous.tendsto 0).comp hux_zero
    simpa [map_sub] using (hx_weak f).add hdiff_f
  refine ⟨x_bar, ?_, w_bar, hw_bar, hx_bar_mem, hx_weak, hu_weak, hy_tendsto, hz_tendsto⟩
  rw [pdrdcZSet_eq_biUnion]
  exact mem_biUnion hw_bar hx_bar_mem

/-- **Square-summability of step differences under summable inertial weights**: if
`1 < α < 2`, `0 ≤ θ n ≤ θ_bar < 1`, and `Summable θ`, then any sequence generated by the PDRDC
algorithm satisfies `Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2)`. -/
theorem pdrdc_summable_norm_sub_sq {α ρ L : ℝ} {φ g : H → EReal} {h : H → ℝ} {θ : ℕ → ℝ}
    {x u y z : ℕ → H}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_lsc : LowerSemicontinuous φ)
    (hφ_sc : VariationalAnalysis.IsStronglyConvexWith ρ φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith ρ g)
    (hh_smooth : TauCeti.HasLipschitzGrad L h (gradient h))
    (hL : 0 ≤ L) (hρL : L / 2 < ρ)
    (hα_gt : 1 < α) (hα_lt : α < 2)
    (hΩ : (omegaPDRDC α φ g h).Nonempty)
    (hθ_nonneg : ∀ n, 0 ≤ θ n)
    (hθ_sup : ∃ θ_bar < 1, ∀ n, θ n ≤ θ_bar)
    (hθ_sum : Summable θ)
    (hseq : IsPDRDCSeq α φ g h θ x u y z) :
    Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) := by
  have hρ : 0 ≤ ρ := by linarith
  have hα : 0 < α := by linarith
  have hb_pos : 0 < 2 - α + 2 * ρ - L := by linarith
  have hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} := hφ_sc.convex_epigraph hρ
  have hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2} := hg_sc.convex_epigraph hρ
  obtain ⟨w, hw⟩ := hΩ
  obtain ⟨y_anchor, hy_anchor⟩ := pdrdcZSetAt_nonempty hφ hφ_conv hφ_lsc hg hg_conv hg_lsc hw
  refine summable_norm_sub_sq_of_inertial_descent
    (y := y) (z := z) (y_anchor := y_anchor) (a_coeff := α - 1) (K := 1)
    (fun n ↦ (hseq n).1) hθ_nonneg hθ_sup hθ_sum (by linarith)
    (fun n ↦ ?_) zero_le_one (fun n ↦ ?_)
  · have hdesc := pdrdc_step_norm_sub_sq_le hφ hφ_lsc hφ_sc hg hg_lsc hg_sc hh_smooth
      hL hρ hα hseq hy_anchor n
    have hdrop : 0 ≤ (2 - α + 2 * ρ - L) * (‖z n - w‖ ^ 2 + ‖y n - w‖ ^ 2) :=
      mul_nonneg hb_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  · rw [show x (n + 2) - u n = z n - y n by rw [(hseq n).2.2.2]; abel, one_mul]

/-- **Unconditional convergence of the PDRDC algorithm under summable inertial weights**:
combines `pdrdc_summable_norm_sub_sq` and `pdrdc_convergence` when `Summable θ`. -/
theorem pdrdc_convergence_of_summable_inertial {α ρ L : ℝ} {φ g : H → EReal} {h : H → ℝ}
    {θ : ℕ → ℝ} {x u y z : ℕ → H}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_lsc : LowerSemicontinuous φ)
    (hφ_sc : VariationalAnalysis.IsStronglyConvexWith ρ φ)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith ρ g)
    (hh_smooth : TauCeti.HasLipschitzGrad L h (gradient h))
    (hL : 0 ≤ L) (hρL : L / 2 < ρ)
    (hα_gt : 1 < α) (hα_lt : α < 2)
    (hΩ : (omegaPDRDC α φ g h).Nonempty)
    (hθ_nonneg : ∀ n, 0 ≤ θ n)
    (hθ_sup : ∃ θ_bar < 1, ∀ n, θ n ≤ θ_bar)
    (hθ_sum : Summable θ)
    (hseq : IsPDRDCSeq α φ g h θ x u y z) :
    ∃ x_bar ∈ pdrdcZSet α φ g h, ∃ w_bar ∈ omegaPDRDC α φ g h,
      x_bar ∈ pdrdcZSetAt α φ g h w_bar ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
      Tendsto y atTop (𝓝 w_bar) ∧
      Tendsto z atTop (𝓝 w_bar) :=
  pdrdc_convergence hφ hφ_lsc hφ_sc hg hg_lsc hg_sc hh_smooth hL hρL hα_gt hα_lt hΩ
    hθ_nonneg hθ_sup hseq
    (pdrdc_summable_norm_sub_sq hφ hφ_lsc hφ_sc hg hg_lsc hg_sc hh_smooth hL hρL
      hα_gt hα_lt hΩ hθ_nonneg hθ_sup hθ_sum hseq)

end PDRDCConvergence

end Papers.arxiv_2610_11440
