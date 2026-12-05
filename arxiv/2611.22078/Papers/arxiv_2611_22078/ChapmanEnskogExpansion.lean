module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingzhou Ji, Li-Shi Luo, "Residual-Driven Lattice Boltzmann Equation. Part I: Framework and
Nonlinear Solution Methods", arXiv:2611.22078 (v1), https://arxiv.org/abs/2611.22078v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2611_22078.SpacetimeCalculus

/-!
# Repaired Chapman–Enskog Identities and Steady Couette Counterexample

Formalization of the repaired Chapman–Enskog identities and the explicit steady Couette
counterexample for the omitted second-order collision term from Appendix A of Xingzhou Ji and
Li-Shi Luo, *Residual-Driven Lattice Boltzmann Equation. Part I: Framework and Nonlinear Solution
Methods* (`arXiv:2611.22078v1`).

## Main declarations

- **Repaired Chapman–Enskog identities**:
  - `Papers.arxiv_2611_22078.ce_first_form_identity`,
    `Papers.arxiv_2611_22078.ce_first_order_noneq_bound`,
    `Papers.arxiv_2611_22078.ce_final_form_identity`.
- **Steady Couette counterexample**:
  - `Papers.arxiv_2611_22078.couetteF0`, `Papers.arxiv_2611_22078.couetteF1`,
    `Papers.arxiv_2611_22078.couetteF2`, `Papers.arxiv_2611_22078.couetteF`,
    `Papers.arxiv_2611_22078.erratum1_couette_compat`,
    `Papers.arxiv_2611_22078.erratum1_couette_fixed_point`,
    `Papers.arxiv_2611_22078.erratum1_couette_f2_five`,
    `Papers.arxiv_2611_22078.erratum1_couette_ce_gap`,
    `Papers.arxiv_2611_22078.ce_first_order_noneq_bound_couette_witness`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2611.22078v1`), Appendix A:
- `\label{app:ce-expansion}` (`lines 2255–2306`): asymptotic expansion
  `\label{eq:ce-distribution}`, repaired first Chapman–Enskog identity `\label{eq:ce-first-form}`,
  leading-order non-equilibrium bound `\label{eq:ce-first-order-noneq}`, and repaired final
  Chapman–Enskog identity `\label{eq:ce-final-form}`.
- `\label{app:ce-mass}` (`lines 2308–2320`): non-equilibrium moment compatibility conditions
  `\label{eq:ce-noneq-moments}`.

## Formalization notes

- In `main.tex` (`arXiv:2611.22078v1`), equations
  `\label{eq:ce-first-form}` (line 2273) and `\label{eq:ce-final-form}` (line 2294) omit the
  `O(\delta_t)` collision contribution `-\omega \delta_t f_\alpha^{(2)}` from
  `-\frac{\omega}{\delta_t}(f_\alpha - f_\alpha^{(0)})`. On steady Couette flow (`c = 1`,
  `\omega = 1`, `u = (y, 0)`, `\hat{p} = 0`), `couetteF` is an exact steady fixed point for all
  `\delta_t` satisfying `\label{eq:ce-noneq-moments}`, yet `f_5^{(2)} = 1 / 12`, giving an
  exact discrepancy `-\delta_t / 12` (see `erratum1_couette_ce_gap`). Because
  `\sum_\alpha f_\alpha^{(2)} = 0` and `\sum_\alpha \xi_\alpha f_\alpha^{(2)} = 0` by
  `\label{eq:ce-noneq-moments}`, this omitted term vanishes identically under zeroth- and
  first-moment projection in `\label{eq:ce-mass}` and `\label{eq:ce-momentum}`.
-/

@[expose] public section

namespace Papers.arxiv_2611_22078

open scoped InnerProductSpace

/-! ### Repaired Chapman–Enskog identities -/

private lemma differentiableAt_timeSlice {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hg : ContDiff ℝ n (Function.uncurry g)) (t : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun s ↦ g s r) t :=
  (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable
    (Nat.cast_ne_zero.mpr (by omega)) t

private lemma differentiableAt_spaceSlice {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hg : ContDiff ℝ n (Function.uncurry g)) (t : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y ↦ g t y) r :=
  (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable
    (Nat.cast_ne_zero.mpr (by omega)) r

private lemma spaceDirDeriv_lincomb3 (v : EuclideanSpace ℝ (Fin 2)) (δt : ℝ)
    {g0 g1 g2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (h0 : DifferentiableAt ℝ (fun y ↦ g0 t y) r)
    (h1 : DifferentiableAt ℝ (fun y ↦ g1 t y) r)
    (h2 : DifferentiableAt ℝ (fun y ↦ g2 t y) r) :
    spaceDirDeriv v (fun s y ↦ g0 s y + δt * g1 s y + δt ^ 2 * g2 s y) t r =
      spaceDirDeriv v g0 t r + δt * spaceDirDeriv v g1 t r +
        δt ^ 2 * spaceDirDeriv v g2 t r := by
  have hfun : (fun s y ↦ g0 s y + δt * g1 s y + δt ^ 2 * g2 s y) =
      fun s y ↦ (g0 s y + δt * g1 s y) + δt ^ 2 * g2 s y := rfl
  rw [hfun, spaceDirDeriv_add v (h0.add (h1.const_mul δt)) (h2.const_mul (δt ^ 2)),
    spaceDirDeriv_add v h0 (h1.const_mul δt),
    spaceDirDeriv_const_mul v δt h1, spaceDirDeriv_const_mul v (δt ^ 2) h2]

/-- Repaired first Chapman–Enskog identity for
`f_α = f_α^{(0)} + δ_t f_α^{(1)} + δ_t² f_α^{(2)}`, explicitly retaining the `O(δ_t)` collision
term `-ω δ_t f_α^{(2)}` omitted in the source text. -/
theorem ce_first_form_identity (c δt ω : ℝ) (hδt : δt ≠ 0)
    (f0 f1 f2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf0 : ContDiff ℝ 2 (Function.uncurry f0))
    (hf1 : ContDiff ℝ 2 (Function.uncurry f1))
    (hf2 : ContDiff ℝ 2 (Function.uncurry f2))
    (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s y ↦ f0 s y + δt * f1 s y + δt ^ 2 * f2 s y
    let ξ := d2q9Xi c α
    transportOp c α f0 t r +
      δt * (transportOp c α f1 t r +
        (1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ f0) t r +
        spaceDirDeriv ξ (timeDeriv f0) t r) =
      -ω * f1 t r - ω * δt * f2 t r +
        (transportOp c α f t r +
          δt * ((1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ f) t r +
            spaceDirDeriv ξ (timeDeriv f) t r) -
          (-(ω / δt) * (f t r - f0 t r))) -
        δt ^ 2 * (transportOp c α f2 t r +
          (1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ f1) t r +
          spaceDirDeriv ξ (timeDeriv f1) t r) -
        δt ^ 3 * ((1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ f2) t r +
          spaceDirDeriv ξ (timeDeriv f2) t r) := by
  intro f ξ
  have hf0_t := differentiableAt_timeSlice (by decide) hf0 t r
  have hf1_t := differentiableAt_timeSlice (by decide) hf1 t r
  have hf2_t := differentiableAt_timeSlice (by decide) hf2 t r
  have hf0_s := differentiableAt_spaceSlice (by decide) hf0 t r
  have hf1_s := differentiableAt_spaceSlice (by decide) hf1 t r
  have hf2_s := differentiableAt_spaceSlice (by decide) hf2 t r
  have hK : transportOp c α f t r =
      transportOp c α f0 t r + δt * transportOp c α f1 t r + δt ^ 2 * transportOp c α f2 t r := by
    rw [transportOp_apply, transportOp_apply, transportOp_apply, transportOp_apply]
    have hT : timeDeriv f t r =
        timeDeriv f0 t r + δt * timeDeriv f1 t r + δt ^ 2 * timeDeriv f2 t r := by
      change timeDeriv (fun s y ↦ (f0 s y + δt * f1 s y) + δt ^ 2 * f2 s y) t r = _
      rw [timeDeriv_add (hf0_t.add (hf1_t.const_mul δt)) (hf2_t.const_mul (δt ^ 2)),
        timeDeriv_add hf0_t (hf1_t.const_mul δt),
        timeDeriv_const_mul δt hf1_t, timeDeriv_const_mul (δt ^ 2) hf2_t]
    have hS : spaceDirDeriv ξ f t r =
        spaceDirDeriv ξ f0 t r + δt * spaceDirDeriv ξ f1 t r + δt ^ 2 * spaceDirDeriv ξ f2 t r :=
      spaceDirDeriv_lincomb3 ξ δt hf0_s hf1_s hf2_s
    rw [hT, hS]
    ring
  have hDT_f : spaceDirDeriv ξ (timeDeriv f) t r =
      spaceDirDeriv ξ (timeDeriv f0) t r + δt * spaceDirDeriv ξ (timeDeriv f1) t r +
        δt ^ 2 * spaceDirDeriv ξ (timeDeriv f2) t r := by
    have hT_eq : (fun s y ↦ timeDeriv f s y) =
        fun s y ↦ timeDeriv f0 s y + δt * timeDeriv f1 s y + δt ^ 2 * timeDeriv f2 s y := by
      ext s y
      have a0 := differentiableAt_timeSlice (by decide) hf0 s y
      have a1 := differentiableAt_timeSlice (by decide) hf1 s y
      have a2 := differentiableAt_timeSlice (by decide) hf2 s y
      change timeDeriv (fun τ z ↦ (f0 τ z + δt * f1 τ z) + δt ^ 2 * f2 τ z) s y = _
      rw [timeDeriv_add (a0.add (a1.const_mul δt)) (a2.const_mul (δt ^ 2)),
        timeDeriv_add a0 (a1.const_mul δt),
        timeDeriv_const_mul δt a1, timeDeriv_const_mul (δt ^ 2) a2]
    rw [show spaceDirDeriv ξ (timeDeriv f) t r =
        spaceDirDeriv ξ (fun s y ↦ timeDeriv f0 s y + δt * timeDeriv f1 s y +
          δt ^ 2 * timeDeriv f2 s y) t r by simp [spaceDirDeriv_apply, hT_eq]]
    exact spaceDirDeriv_lincomb3 ξ δt
      (differentiableAt_spaceSlice le_rfl (contDiff_timeDeriv hf0) t r)
      (differentiableAt_spaceSlice le_rfl (contDiff_timeDeriv hf1) t r)
      (differentiableAt_spaceSlice le_rfl (contDiff_timeDeriv hf2) t r)
  have hDD_f : spaceDirDeriv ξ (spaceDirDeriv ξ f) t r =
      spaceDirDeriv ξ (spaceDirDeriv ξ f0) t r +
        δt * spaceDirDeriv ξ (spaceDirDeriv ξ f1) t r +
        δt ^ 2 * spaceDirDeriv ξ (spaceDirDeriv ξ f2) t r := by
    have hD_eq : (fun s y ↦ spaceDirDeriv ξ f s y) =
        fun s y ↦ spaceDirDeriv ξ f0 s y + δt * spaceDirDeriv ξ f1 s y +
          δt ^ 2 * spaceDirDeriv ξ f2 s y := by
      ext s y
      exact spaceDirDeriv_lincomb3 ξ δt
        (differentiableAt_spaceSlice (by decide) hf0 s y)
        (differentiableAt_spaceSlice (by decide) hf1 s y)
        (differentiableAt_spaceSlice (by decide) hf2 s y)
    rw [show spaceDirDeriv ξ (spaceDirDeriv ξ f) t r =
        spaceDirDeriv ξ (fun s y ↦ spaceDirDeriv ξ f0 s y + δt * spaceDirDeriv ξ f1 s y +
          δt ^ 2 * spaceDirDeriv ξ f2 s y) t r by simp [spaceDirDeriv_apply, hD_eq]]
    exact spaceDirDeriv_lincomb3 ξ δt
      (differentiableAt_spaceSlice le_rfl (contDiff_spaceDirDeriv ξ hf0) t r)
      (differentiableAt_spaceSlice le_rfl (contDiff_spaceDirDeriv ξ hf1) t r)
      (differentiableAt_spaceSlice le_rfl (contDiff_spaceDirDeriv ξ hf2) t r)
  have hcol : -(ω / δt) * (f t r - f0 t r) = -ω * f1 t r - ω * δt * f2 t r := by
    dsimp only [f]
    field_simp [hδt]
    ring
  rw [hK, hDT_f, hDD_f, hcol]
  ring

/-- Leading-order non-equilibrium approximation:
from the repaired first Chapman–Enskog identity,
`f_α^{(1)} = -(1 / ω) K_α f_α^{(0)} + O(|δ_t| + |δ_T|^κ + ε_NL)`. -/
theorem ce_first_order_noneq_bound (c δt : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (f0 f1 f2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2))
    {C1 C2 δT κ εNL : ℝ}
    (hres :
      let ξ := d2q9Xi c α
      |transportOp c α f0 t r +
        δt * (transportOp c α f1 t r +
          (1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ f0) t r +
          spaceDirDeriv ξ (timeDeriv f0) t r) +
        ω * f1 t r + ω * δt * f2 t r| ≤
        C1 * δt ^ 2 + C2 * |δT| ^ κ + εNL) :
    let ξ := d2q9Xi c α
    |f1 t r + (1 / ω) * transportOp c α f0 t r| ≤
      (|transportOp c α f1 t r +
          (1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ f0) t r +
          spaceDirDeriv ξ (timeDeriv f0) t r + ω * f2 t r| * |δt| +
        C1 * δt ^ 2 + C2 * |δT| ^ κ + εNL) / |ω| := by
  dsimp only at hres ⊢
  set ξ := d2q9Xi c α
  set B := transportOp c α f1 t r +
    (1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ f0) t r +
    spaceDirDeriv ξ (timeDeriv f0) t r + ω * f2 t r
  have hsplit : transportOp c α f0 t r + ω * f1 t r =
      (transportOp c α f0 t r +
        δt * (transportOp c α f1 t r +
          (1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ f0) t r +
          spaceDirDeriv ξ (timeDeriv f0) t r) +
        ω * f1 t r + ω * δt * f2 t r) - B * δt := by
    dsimp only [B]
    ring
  have htri : |transportOp c α f0 t r + ω * f1 t r| ≤
      |transportOp c α f0 t r +
        δt * (transportOp c α f1 t r +
          (1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ f0) t r +
          spaceDirDeriv ξ (timeDeriv f0) t r) +
        ω * f1 t r + ω * δt * f2 t r| + |B * δt| := by
    rw [hsplit]
    exact abs_sub _ _
  have hsum : |f1 t r + (1 / ω) * transportOp c α f0 t r| =
      |transportOp c α f0 t r + ω * f1 t r| / |ω| := by
    rw [← abs_div]
    congr 1
    field_simp [hω]
    ring
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  rw [abs_mul] at htri
  linarith

/-- Repaired final Chapman–Enskog identity on `C²` fields,
explicitly preserving `-ω δ_t f_α^{(2)}` and producing the exact viscosity coefficient
`ν / c_s²` on `((ξ_α · ∇)² + 2 (ξ_α · ∇) ∂_t) f_α^{(0)}` and `δ_t / ω` on `∂_t² f_α^{(0)}`. -/
theorem ce_final_form_identity {c δt ω : ℝ} (hc : c ≠ 0) (hω : ω ≠ 0)
    (f0 f1 f2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf0 : ContDiff ℝ 2 (Function.uncurry f0))
    (hf1 : ContDiff ℝ 1 (Function.uncurry f1))
    (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (rem : ℝ)
    (hce : transportOp c α f0 t r +
      δt * (transportOp c α f1 t r +
        (1 / 2 : ℝ) * spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) f0) t r +
        spaceDirDeriv (d2q9Xi c α) (timeDeriv f0) t r) =
      -ω * f1 t r - ω * δt * f2 t r + rem) :
    let ξ := d2q9Xi c α
    let r1 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s y ↦ f1 s y + (1 / ω) * transportOp c α f0 s y
    transportOp c α f0 t r =
      -ω * f1 t r - ω * δt * f2 t r +
        (lbeViscosity c δt ω / soundSpeed c ^ 2) *
          (spaceDirDeriv ξ (spaceDirDeriv ξ f0) t r + 2 * spaceDirDeriv ξ (timeDeriv f0) t r) +
        (δt / ω) * timeDeriv (timeDeriv f0) t r +
        (rem - δt * transportOp c α r1 t r) := by
  intro ξ r1
  have hK0_cont : ContDiff ℝ 1 (Function.uncurry (transportOp c α f0)) := by
    change ContDiff ℝ 1 (Function.uncurry (fun s y ↦ timeDeriv f0 s y + spaceDirDeriv ξ f0 s y))
    exact (contDiff_timeDeriv hf0).add (contDiff_spaceDirDeriv ξ hf0)
  have hr1_eq : transportOp c α r1 t r =
      transportOp c α f1 t r + (1 / ω) * transportOp c α (transportOp c α f0) t r := by
    have ht1 := differentiableAt_timeSlice le_rfl hf1 t r
    have htk := differentiableAt_timeSlice le_rfl hK0_cont t r
    have hs1 := differentiableAt_spaceSlice le_rfl hf1 t r
    have hsk := differentiableAt_spaceSlice le_rfl hK0_cont t r
    change transportOp c α (fun s y ↦ f1 s y + (1 / ω) * transportOp c α f0 s y) t r = _
    rw [transportOp_add c α ht1 (htk.const_mul _) hs1 (hsk.const_mul _),
      transportOp_const_mul c α (1 / ω) htk hsk]
  have hK2 := transportOp_sq_expand c α hf0 t r
  have hvisc : lbeViscosity c δt ω / soundSpeed c ^ 2 = δt * (1 / ω - 1 / 2) := by
    rw [lbeViscosity_def]
    have hcs0 : soundSpeed c ≠ 0 := fun h ↦ soundSpeed_sq_ne_zero hc (by simp [h])
    field_simp [hcs0]
  rw [hr1_eq, hK2, hvisc]
  linear_combination hce

/-! ### Erratum 1 Counterexample: Steady Couette Flow -/

/-- Steady Couette equilibrium distribution `f_α^{(0)}` with `c = 1`, `p̂ = 0`,
and `u(t, r) = (r₁, 0)`. -/
noncomputable def couetteF0 (α : Fin 9) (_ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  d2q9Equilibrium 1 0 !₂[r 1, 0] α

theorem couetteF0_def (α : Fin 9) :
    couetteF0 α = fun _ r ↦ d2q9Equilibrium 1 0 !₂[r 1, 0] α := rfl

@[simp, grind =]
theorem couetteF0_apply (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    couetteF0 α t r = d2q9Equilibrium 1 0 !₂[r 1, 0] α := rfl

/-- First-order non-equilibrium correction `f_α^{(1)} = -K_α f_α^{(0)}` for steady Couette
flow at `ω = 1`. -/
noncomputable def couetteF1 (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -transportOp 1 α (couetteF0 α) t r

theorem couetteF1_def (α : Fin 9) :
    couetteF1 α = fun t r ↦ -transportOp 1 α (couetteF0 α) t r := rfl

theorem couetteF1_apply (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    couetteF1 α t r = -transportOp 1 α (couetteF0 α) t r := rfl

/-- Second-order non-equilibrium correction
`f_α^{(2)} = (1 / 2) (ξ_α · ∇)² f_α^{(0)}` for steady Couette flow at `ω = 1`. -/
noncomputable def couetteF2 (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * spaceDirDeriv (d2q9Xi 1 α) (spaceDirDeriv (d2q9Xi 1 α) (couetteF0 α)) t r

theorem couetteF2_def (α : Fin 9) :
    couetteF2 α = fun t r ↦
      (1 / 2 : ℝ) * spaceDirDeriv (d2q9Xi 1 α) (spaceDirDeriv (d2q9Xi 1 α) (couetteF0 α)) t r :=
  rfl

theorem couetteF2_apply (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    couetteF2 α t r =
      (1 / 2 : ℝ) * spaceDirDeriv (d2q9Xi 1 α) (spaceDirDeriv (d2q9Xi 1 α) (couetteF0 α)) t r :=
  rfl

/-- Exact steady Couette distribution `f_α = f_α^{(0)} + δ_t f_α^{(1)} + δ_t² f_α^{(2)}`. -/
noncomputable def couetteF (δt : ℝ) (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  couetteF0 α t r + δt * couetteF1 α t r + δt ^ 2 * couetteF2 α t r

theorem couetteF_def (δt : ℝ) (α : Fin 9) :
    couetteF δt α = fun t r ↦
      couetteF0 α t r + δt * couetteF1 α t r + δt ^ 2 * couetteF2 α t r := rfl

@[simp, grind =]
theorem couetteF_apply (δt : ℝ) (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    couetteF δt α t r = couetteF0 α t r + δt * couetteF1 α t r + δt ^ 2 * couetteF2 α t r := rfl

private lemma couetteF0_formula (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    couetteF0 α t r =
      3 * d2q9Weight α *
        (d2q9C α 0 * r 1 + (1 / 2 : ℝ) * (3 * d2q9C α 0 ^ 2 - 1) * r 1 ^ 2) := by
  rw [couetteF0_apply, d2q9Equilibrium_apply, soundSpeed_sq]
  have h1 : ⟪d2q9Xi 1 α, !₂[r 1, 0]⟫_ℝ = d2q9C α 0 * r 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [d2q9Xi_apply]
    ring
  have h2 : ⟪!₂[r 1, 0], !₂[r 1, 0]⟫_ℝ = r 1 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [pow_two]
  rw [h1, h2]
  ring

private lemma hasFDerivAt_coord1 (r : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) r := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) =
      fun y ↦ ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), y⟫_ℝ := by
    ext y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
  rw [heq]
  exact (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).hasFDerivAt

private lemma couetteF1_formula (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    couetteF1 α t r =
      -3 * d2q9Weight α * d2q9C α 1 * (d2q9C α 0 + (3 * d2q9C α 0 ^ 2 - 1) * r 1) := by
  rw [couetteF1_apply, transportOp_apply]
  have ht0 : timeDeriv (couetteF0 α) t r = 0 := by
    rw [timeDeriv_apply]
    have hc : (fun s ↦ couetteF0 α s r) = fun _ ↦ couetteF0 α 0 r := rfl
    rw [hc, deriv_const]
  have hfd : HasFDerivAt (fun y ↦ couetteF0 α t y)
      ((3 * d2q9Weight α * (d2q9C α 0 + (3 * d2q9C α 0 ^ 2 - 1) * r 1)) •
        innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) r := by
    have heq : (fun y ↦ couetteF0 α t y) = fun y ↦
        3 * d2q9Weight α *
          (d2q9C α 0 * y 1 + (1 / 2 : ℝ) * (3 * d2q9C α 0 ^ 2 - 1) * (y 1) ^ 2) := by
      ext y
      exact couetteF0_formula α t y
    rw [heq]
    have h1 := hasFDerivAt_coord1 r
    have hsq := h1.pow 2
    have hcomb := ((h1.const_mul (d2q9C α 0)).add
      (hsq.const_mul ((1 / 2 : ℝ) * (3 * d2q9C α 0 ^ 2 - 1)))).const_mul (3 * d2q9Weight α)
    convert hcomb using 1
    ext v
    simp [innerSL_apply_apply]
    ring
  rw [ht0, zero_add, spaceDirDeriv_apply, hfd.fderiv]
  have hinner :
      innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (d2q9Xi 1 α) = d2q9C α 1 := by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [d2q9Xi_apply]
  simp only [smul_apply, smul_eq_mul, hinner]
  ring

private lemma couetteF2_formula (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    couetteF2 α t r =
      (3 / 2 : ℝ) * d2q9Weight α * d2q9C α 1 ^ 2 * (3 * d2q9C α 0 ^ 2 - 1) := by
  have hD1 : (fun y ↦ spaceDirDeriv (d2q9Xi 1 α) (couetteF0 α) t y) = fun y ↦
      3 * d2q9Weight α * d2q9C α 1 * (d2q9C α 0 + (3 * d2q9C α 0 ^ 2 - 1) * y 1) := by
    ext y
    have h1 := couetteF1_formula α t y
    rw [couetteF1_apply, transportOp_apply] at h1
    have ht0 : timeDeriv (couetteF0 α) t y = 0 := by
      rw [timeDeriv_apply]
      have hc : (fun s ↦ couetteF0 α s y) = fun _ ↦ couetteF0 α 0 y := rfl
      rw [hc, deriv_const]
    rw [ht0, zero_add] at h1
    linarith
  have hfd : HasFDerivAt (fun y ↦ spaceDirDeriv (d2q9Xi 1 α) (couetteF0 α) t y)
      ((3 * d2q9Weight α * d2q9C α 1 * (3 * d2q9C α 0 ^ 2 - 1)) •
        innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) r := by
    rw [hD1]
    have h1 := hasFDerivAt_coord1 r
    have hcomb := ((h1.const_mul (3 * d2q9C α 0 ^ 2 - 1)).const_add (d2q9C α 0)).const_mul
      (3 * d2q9Weight α * d2q9C α 1)
    convert hcomb using 1
    ext v
    simp [innerSL_apply_apply]
    ring
  rw [couetteF2_apply, spaceDirDeriv_apply, hfd.fderiv]
  have hinner :
      innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (d2q9Xi 1 α) = d2q9C α 1 := by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [d2q9Xi_apply]
  simp only [smul_apply, smul_eq_mul, hinner]
  ring

/-- The steady Couette corrections `couetteF1` and `couetteF2` satisfy the compatibility
conditions `\label{eq:ce-noneq-moments}`. -/
theorem erratum1_couette_compat (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    (∑ α : Fin 9, couetteF1 α t r = 0) ∧
      (∑ α : Fin 9, couetteF1 α t r • d2q9Xi 1 α = 0) ∧
      (∑ α : Fin 9, couetteF2 α t r = 0) ∧
      (∑ α : Fin 9, couetteF2 α t r • d2q9Xi 1 α = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [couetteF1_formula]
    rw [Fin.sum_univ_succ]
    norm_num [Fin.sum_univ_eight, d2q9Weight_zero, d2q9Weight_one, d2q9Weight_two,
      d2q9Weight_three, d2q9Weight_four, d2q9Weight_five, d2q9Weight_six, d2q9Weight_seven,
      d2q9Weight_eight, d2q9C_zero, d2q9C_one, d2q9C_two, d2q9C_three, d2q9C_four,
      d2q9C_five, d2q9C_six, d2q9C_seven, d2q9C_eight]
  · ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      d2q9Xi_apply, one_mul, PiLp.zero_apply, couetteF1_formula]
    fin_cases i
    · rw [Fin.sum_univ_succ]
      norm_num [Fin.sum_univ_eight, d2q9Weight_zero, d2q9Weight_one, d2q9Weight_two,
        d2q9Weight_three, d2q9Weight_four, d2q9Weight_five, d2q9Weight_six, d2q9Weight_seven,
        d2q9Weight_eight, d2q9C_zero, d2q9C_one, d2q9C_two, d2q9C_three, d2q9C_four,
        d2q9C_five, d2q9C_six, d2q9C_seven, d2q9C_eight]
    · rw [Fin.sum_univ_succ]
      norm_num [Fin.sum_univ_eight, d2q9Weight_zero, d2q9Weight_one, d2q9Weight_two,
        d2q9Weight_three, d2q9Weight_four, d2q9Weight_five, d2q9Weight_six, d2q9Weight_seven,
        d2q9Weight_eight, d2q9C_zero, d2q9C_one, d2q9C_two, d2q9C_three, d2q9C_four,
        d2q9C_five, d2q9C_six, d2q9C_seven, d2q9C_eight]
      ring
  · simp_rw [couetteF2_formula]
    rw [Fin.sum_univ_succ]
    norm_num [Fin.sum_univ_eight, d2q9Weight_zero, d2q9Weight_one, d2q9Weight_two,
      d2q9Weight_three, d2q9Weight_four, d2q9Weight_five, d2q9Weight_six, d2q9Weight_seven,
      d2q9Weight_eight, d2q9C_zero, d2q9C_one, d2q9C_two, d2q9C_three, d2q9C_four,
      d2q9C_five, d2q9C_six, d2q9C_seven, d2q9C_eight]
  · ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      d2q9Xi_apply, one_mul, PiLp.zero_apply, couetteF2_formula]
    fin_cases i <;> rw [Fin.sum_univ_succ] <;>
      norm_num [Fin.sum_univ_eight, d2q9Weight_zero, d2q9Weight_one, d2q9Weight_two,
        d2q9Weight_three, d2q9Weight_four, d2q9Weight_five, d2q9Weight_six, d2q9Weight_seven,
        d2q9Weight_eight, d2q9C_zero, d2q9C_one, d2q9C_two, d2q9C_three, d2q9C_four,
        d2q9C_five, d2q9C_six, d2q9C_seven, d2q9C_eight]

/-- `couetteF` is an exact steady fixed point of the D2Q9 BGK pull-collision-streaming update
for every lattice time step `δt : ℝ` at `c = 1`, `ω = 1`. -/
theorem erratum1_couette_fixed_point (δt : ℝ) (α : Fin 9) (t : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    let fEq : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun β s y ↦
      d2q9Equilibrium 1 (macroDensityPressure 1 (fun γ ↦ couetteF δt γ s y))
        (macroVelocity 1 (fun γ ↦ couetteF δt γ s y)) β
    couetteF δt α t (r - δt • d2q9Xi 1 α) +
      bgkCollisionScaled 1 (fun β ↦ couetteF δt β t (r - δt • d2q9Xi 1 α))
        (fun β ↦ fEq β t (r - δt • d2q9Xi 1 α)) α = couetteF δt α t r := by
  intro fEq
  have hmacro : ∀ y : EuclideanSpace ℝ (Fin 2), fEq α t y = couetteF0 α t y := by
    intro y
    obtain ⟨h10, h11, h20, h21⟩ := erratum1_couette_compat t y
    have hp : macroDensityPressure 1 (fun γ ↦ couetteF δt γ t y) = 0 := by
      rw [macroDensityPressure_def]
      have hsum : ∑ γ : Fin 9, couetteF δt γ t y =
          (∑ γ : Fin 9, couetteF0 γ t y) + δt * (∑ γ : Fin 9, couetteF1 γ t y) +
            δt ^ 2 * (∑ γ : Fin 9, couetteF2 γ t y) := by
        simp_rw [couetteF_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h0 : ∑ γ : Fin 9, couetteF0 γ t y = 0 := by
        simp_rw [couetteF0_apply]
        rw [d2q9Equilibrium_moment_zero one_ne_zero]
        simp
      rw [hsum, h0, h10, h20]
      ring
    have hu : macroVelocity 1 (fun γ ↦ couetteF δt γ t y) = !₂[y 1, 0] := by
      rw [macroVelocity_def]
      have hsum : ∑ γ : Fin 9, couetteF δt γ t y • d2q9Xi 1 γ =
          (∑ γ : Fin 9, couetteF0 γ t y • d2q9Xi 1 γ) +
            δt • (∑ γ : Fin 9, couetteF1 γ t y • d2q9Xi 1 γ) +
            (δt ^ 2) • (∑ γ : Fin 9, couetteF2 γ t y • d2q9Xi 1 γ) := by
        simp_rw [couetteF_apply, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      have h0 : ∑ γ : Fin 9, couetteF0 γ t y • d2q9Xi 1 γ = !₂[y 1, 0] := by
        simp_rw [couetteF0_apply]
        exact d2q9Equilibrium_moment_one one_ne_zero 0 !₂[y 1, 0]
      rw [hsum, h0, h11, h21]
      simp
    simp only [fEq, hp, hu, couetteF0_apply]
  rw [bgkCollisionScaled_apply, hmacro (r - δt • d2q9Xi 1 α)]
  have hleft : couetteF δt α t (r - δt • d2q9Xi 1 α) +
      -1 * (couetteF δt α t (r - δt • d2q9Xi 1 α) - couetteF0 α t (r - δt • d2q9Xi 1 α)) =
      couetteF0 α t (r - δt • d2q9Xi 1 α) := by ring
  rw [hleft, couetteF0_formula, couetteF_apply, couetteF0_formula, couetteF1_formula,
    couetteF2_formula]
  have hy1 : (r - δt • d2q9Xi 1 α) 1 = r 1 - δt * d2q9C α 1 := by
    simp [d2q9Xi_apply]
  rw [hy1]
  ring

/-- At `α = 5`, the steady Couette second-order coefficient equals `couetteF2 5 t r = 1 / 12`. -/
theorem erratum1_couette_f2_five (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    couetteF2 5 t r = 1 / 12 := by
  rw [couetteF2_formula, d2q9Weight_five, d2q9C_five]
  norm_num

/-- Exact discrepancy `-δt / 12` in the un-repaired Chapman–Enskog equations
`\label{eq:ce-first-form}` and `\label{eq:ce-final-form}` on steady Couette flow at `α = 5`. -/
theorem erratum1_couette_ce_gap (δt : ℝ) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    let ξ := d2q9Xi 1 5
    (transportOp 1 5 (couetteF0 5) t r +
      δt * (transportOp 1 5 (couetteF1 5) t r +
        (1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ (couetteF0 5)) t r +
        spaceDirDeriv ξ (timeDeriv (couetteF0 5)) t r) -
      (-1 * couetteF1 5 t r) = -δt / 12) ∧
    (transportOp 1 5 (couetteF0 5) t r -
      (-1 * couetteF1 5 t r +
        (lbeViscosity 1 δt 1 / soundSpeed 1 ^ 2) *
          (spaceDirDeriv ξ (spaceDirDeriv ξ (couetteF0 5)) t r +
            2 * spaceDirDeriv ξ (timeDeriv (couetteF0 5)) t r) +
        (δt / 1) * timeDeriv (timeDeriv (couetteF0 5)) t r) = -δt / 12) := by
  intro ξ
  have ht0 : timeDeriv (couetteF0 5) = fun _ _ ↦ 0 := by
    ext s y
    rw [timeDeriv_apply]
    have hc : (fun τ ↦ couetteF0 5 τ y) = fun _ ↦ couetteF0 5 0 y := rfl
    rw [hc, deriv_const]
  have hK0 : transportOp 1 5 (couetteF0 5) t r = -couetteF1 5 t r := by
    rw [couetteF1_apply]
    ring
  have hDD0 : spaceDirDeriv ξ (spaceDirDeriv ξ (couetteF0 5)) t r = 1 / 6 := by
    have h := erratum1_couette_f2_five t r
    rw [couetteF2_apply] at h
    linarith
  have hK1 : transportOp 1 5 (couetteF1 5) t r = -1 / 6 := by
    rw [transportOp_apply]
    have ht1 : timeDeriv (couetteF1 5) t r = 0 := by
      rw [timeDeriv_apply]
      have hc : (fun s ↦ couetteF1 5 s r) = fun _ ↦ couetteF1 5 0 r := by
        ext s
        simp [couetteF1_formula]
      rw [hc, deriv_const]
    have hfd : HasFDerivAt (fun y ↦ couetteF1 5 t y)
        ((-1 / 6 : ℝ) • innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) r := by
      have heq : (fun y ↦ couetteF1 5 t y) = fun y ↦ -(1 / 12 : ℝ) * (1 + 2 * y 1) := by
        ext y
        rw [couetteF1_formula, d2q9Weight_five, d2q9C_five]
        norm_num
      rw [heq]
      have h1 := hasFDerivAt_coord1 r
      have hcomb := ((h1.const_mul 2).const_add 1).const_mul (-(1 / 12 : ℝ))
      convert hcomb using 1
      ext v
      simp [innerSL_apply_apply]
      ring
    have hinner : innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ξ = 1 := by
      rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [ξ, d2q9Xi_apply, d2q9C_five]
    rw [ht1, zero_add, spaceDirDeriv_apply, hfd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    rw [show (innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))) (d2q9Xi 1 5) = 1 from hinner]
    norm_num
  have hDT0 : spaceDirDeriv ξ (timeDeriv (couetteF0 5)) t r = 0 := by
    rw [ht0, spaceDirDeriv_apply]
    simp
  have hTT0 : timeDeriv (timeDeriv (couetteF0 5)) t r = 0 := by
    rw [ht0, timeDeriv_apply]
    simp
  have hvisc : lbeViscosity 1 δt 1 / soundSpeed 1 ^ 2 = δt / 2 := by
    rw [lbeViscosity_def]
    have hcs : soundSpeed 1 ^ 2 ≠ 0 := soundSpeed_sq_ne_zero one_ne_zero
    rw [mul_assoc, mul_div_cancel_left₀ _ hcs]
    ring
  refine ⟨?_, ?_⟩
  · rw [hK0, hK1, hDD0, hDT0]
    ring
  · rw [hK0, hDD0, hDT0, hTT0, hvisc]
    ring

/-- Chaining witness for `ce_first_order_noneq_bound` on the exact steady Couette solution
`couetteF` (`c = 1`, `ω = 1`, `α = 5`): the full `O(δ_t)` Chapman–Enskog residual vanishes
identically (`C1 = C2 = ε_NL = 0`), while `couetteF2 5 t r = 1 / 12 ≠ 0` and
`couetteF1 5 t r + K_5 couetteF0 = 0`. -/
theorem ce_first_order_noneq_bound_couette_witness (δt t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    let ξ := d2q9Xi 1 5
    |couetteF1 5 t r + (1 / 1 : ℝ) * transportOp 1 5 (couetteF0 5) t r| ≤
      (|transportOp 1 5 (couetteF1 5) t r +
          (1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ (couetteF0 5)) t r +
          spaceDirDeriv ξ (timeDeriv (couetteF0 5)) t r + 1 * couetteF2 5 t r| * |δt| +
        0 * δt ^ 2 + 0 * |(0 : ℝ)| ^ (1 : ℝ) + 0) / |(1 : ℝ)| := by
  have hgap := (erratum1_couette_ce_gap δt t r).1
  have hf2 := erratum1_couette_f2_five t r
  have hres :
      let ξ := d2q9Xi 1 5
      |transportOp 1 5 (couetteF0 5) t r +
        δt * (transportOp 1 5 (couetteF1 5) t r +
          (1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ (couetteF0 5)) t r +
          spaceDirDeriv ξ (timeDeriv (couetteF0 5)) t r) +
        1 * couetteF1 5 t r + 1 * δt * couetteF2 5 t r| ≤
        0 * δt ^ 2 + 0 * |(0 : ℝ)| ^ (1 : ℝ) + 0 := by
    dsimp only
    have hzero :
        transportOp 1 5 (couetteF0 5) t r +
          δt * (transportOp 1 5 (couetteF1 5) t r +
            (1 / 2 : ℝ) *
              spaceDirDeriv (d2q9Xi 1 5) (spaceDirDeriv (d2q9Xi 1 5) (couetteF0 5)) t r +
            spaceDirDeriv (d2q9Xi 1 5) (timeDeriv (couetteF0 5)) t r) +
          1 * couetteF1 5 t r + 1 * δt * couetteF2 5 t r = 0 := by
      rw [hf2]
      linarith
    rw [hzero, abs_zero]
    norm_num
  exact ce_first_order_noneq_bound 1 δt one_ne_zero (couetteF0 5) (couetteF1 5) (couetteF2 5)
    5 t r hres

end Papers.arxiv_2611_22078
