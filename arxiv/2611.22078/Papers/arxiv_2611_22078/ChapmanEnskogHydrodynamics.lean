module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingzhou Ji, Li-Shi Luo, "Residual-Driven Lattice Boltzmann Equation. Part I: Framework and
Nonlinear Solution Methods", arXiv:2611.22078 (v1), https://arxiv.org/abs/2611.22078v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2611_22078.ChapmanEnskogExpansion

/-!
# Chapman–Enskog Hydrodynamic Equations and Modified-Equation Comparison

Formalization of the macroscopic continuity and Navier–Stokes momentum equations, low-Mach
asymptotic error bounds, and modified-equations comparison from Appendix A of Xingzhou Ji and
Li-Shi Luo, *Residual-Driven Lattice Boltzmann Equation. Part I: Framework and Nonlinear Solution
Methods* (`arXiv:2611.22078v1`).

## Main declarations

- **Continuity equation and divergence bound**:
  - `Papers.arxiv_2611_22078.ceP`, `Papers.arxiv_2611_22078.ceP_eq_moment`,
    `Papers.arxiv_2611_22078.ce_mass_identity`,
    `Papers.arxiv_2611_22078.ce_divergence_bound`.
- **Navier–Stokes momentum equation and macroscopic bounds**:
  - `Papers.arxiv_2611_22078.ceQ`, `Papers.arxiv_2611_22078.ceQ_eq_moment`,
    `Papers.arxiv_2611_22078.ce_momentum_identity`,
    `Papers.arxiv_2611_22078.ce_ns_identity`,
    `Papers.arxiv_2611_22078.ce_macroscopic_bounds`.
- **Modified-equations comparison**:
  - `Papers.arxiv_2611_22078.temporalCoeff_momentum_diff`,
    `Papers.arxiv_2611_22078.temporalCoeff_momentum_ne`,
    `Papers.arxiv_2611_22078.temporalCoeff_mass_diff`,
    `Papers.arxiv_2611_22078.temporalCoeff_mass_ne`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2611.22078v1`), Appendix A:
- `\label{app:ce-mass}` (`lines 2308–2359`): tensor divergence `\label{eq:ce-P}`, continuity
  equation `\label{eq:ce-mass}`, and low-Mach divergence bound `\label{eq:ce-divergence}`.
- `\label{app:ce-momentum}` (`lines 2361–2465`): viscous and temporal tensor `\label{eq:ce-Q}`,
  momentum equation `\label{eq:ce-momentum}`, Navier–Stokes identity `\label{eq:ce-NS}`, and
  macroscopic error bounds `\label{eq:ce-final-macroscopic}`.
- `\label{app:ce-comparison}` (`lines 2468–2529`): comparison of second-order temporal
  coefficients with the primitive LBE modified equations `\label{eq:ce-mass-lbe}` and
  `\label{eq:ce-momentum-lbe}`.
-/

@[expose] public section

namespace Papers.arxiv_2611_22078

open scoped InnerProductSpace

/-! ### Continuity and Navier–Stokes momentum equations -/

/-- Second-order tensor divergence `P` in the continuity equation. -/
noncomputable def ceP (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2,
    partialCoord i (partialCoord j (fun s y ↦ u s y i * u s y j)) t r) +
    laplacian2D pHat t r + 2 * timeDeriv (div2D u) t r

theorem ceP_def (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ceP pHat u = fun t r ↦
      (∑ i : Fin 2, ∑ j : Fin 2,
        partialCoord i (partialCoord j (fun s y ↦ u s y i * u s y j)) t r) +
        laplacian2D pHat t r + 2 * timeDeriv (div2D u) t r := rfl

theorem ceP_apply (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ceP pHat u t r =
      (∑ i : Fin 2, ∑ j : Fin 2,
        partialCoord i (partialCoord j (fun s y ↦ u s y i * u s y j)) t r) +
        laplacian2D pHat t r + 2 * timeDeriv (div2D u) t r := rfl

/-- Second-order viscous and temporal tensor `Q` in the momentum equation. -/
noncomputable def ceQ (c : ℝ) (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) : ℝ :=
  soundSpeed c ^ 2 *
      (laplacian2D (fun s y ↦ u s y k) t r + 2 * partialCoord k (div2D u) t r) +
    2 * (partialCoord k (timeDeriv pHat) t r +
      ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r)

theorem ceQ_def (c : ℝ) (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ceQ c pHat u = fun t r k ↦
      soundSpeed c ^ 2 *
          (laplacian2D (fun s y ↦ u s y k) t r + 2 * partialCoord k (div2D u) t r) +
        2 * (partialCoord k (timeDeriv pHat) t r +
          ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r) := rfl

theorem ceQ_apply (c : ℝ) (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    ceQ c pHat u t r k =
      soundSpeed c ^ 2 *
          (laplacian2D (fun s y ↦ u s y k) t r + 2 * partialCoord k (div2D u) t r) +
        2 * (partialCoord k (timeDeriv pHat) t r +
          ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r) := rfl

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

private lemma contDiff_coord {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (k : Fin 2) :
    ContDiff ℝ n (Function.uncurry (fun s y ↦ u s y k)) := by
  have heq : Function.uncurry (fun s y ↦ u s y k) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ⟪EuclideanSpace.single k (1 : ℝ), Function.uncurry u p⟫_ℝ := by
    ext ⟨s, y⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases k <;> simp
  rw [heq]
  exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp hu

private lemma contDiff_d2q9Equilibrium (c : ℝ)
    {pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    (hp : ContDiff ℝ n (Function.uncurry pHat))
    (hu : ContDiff ℝ n (Function.uncurry u)) (α : Fin 9) :
    ContDiff ℝ n (Function.uncurry (fun s y ↦ d2q9Equilibrium c (pHat s y) (u s y) α)) := by
  have heq : Function.uncurry (fun s y ↦ d2q9Equilibrium c (pHat s y) (u s y) α) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (d2q9Weight α / soundSpeed c ^ 2) *
          (Function.uncurry pHat p + ⟪d2q9Xi c α, Function.uncurry u p⟫_ℝ +
            (1 / 2 : ℝ) * (⟪d2q9Xi c α, Function.uncurry u p⟫_ℝ ^ 2 / soundSpeed c ^ 2 -
              ((Function.uncurry u p 0) ^ 2 + (Function.uncurry u p 1) ^ 2))) := by
    ext ⟨s, y⟩
    dsimp only [Function.uncurry]
    rw [d2q9Equilibrium_apply]
    congr 3
    simp_rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [heq]
  have hxiu : ContDiff ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ⟪d2q9Xi c α, Function.uncurry u p⟫_ℝ) :=
    (innerSL ℝ (d2q9Xi c α)).contDiff.comp hu
  have hu0 : ContDiff ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Function.uncurry u p 0) :=
    contDiff_coord hu 0
  have hu1 : ContDiff ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Function.uncurry u p 1) :=
    contDiff_coord hu 1
  exact contDiff_const.mul ((hp.add hxiu).add
    (contDiff_const.mul (((hxiu.pow 2).div_const _).sub ((hu0.pow 2).add (hu1.pow 2)))))

private lemma sum_pull_partialCoord {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ∀ α ∈ s, ContDiff ℝ 1 (Function.uncurry (f α)))
    (i : Fin 2) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ∑ α ∈ s, a α * partialCoord i (f α) t r =
      partialCoord i (fun τ y ↦ ∑ α ∈ s, a α * f α τ y) t r := by
  have hd : ∀ α ∈ s, DifferentiableAt ℝ (fun y ↦ a α * f α t y) r :=
    fun α hα ↦ (differentiableAt_spaceSlice le_rfl (hf α hα) t r).const_mul (a α)
  rw [partialCoord_sum i s (fun α τ y ↦ a α * f α τ y) hd]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  exact (partialCoord_const_mul i (a α) (differentiableAt_spaceSlice le_rfl (hf α hα) t r)).symm

private lemma sum_pull_partialCoord2 {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ∀ α ∈ s, ContDiff ℝ 2 (Function.uncurry (f α)))
    (i j : Fin 2) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ∑ α ∈ s, a α * partialCoord i (partialCoord j (f α)) t r =
      partialCoord i (partialCoord j (fun τ y ↦ ∑ α ∈ s, a α * f α τ y)) t r := by
  have hf1 : ∀ α ∈ s, ContDiff ℝ 1 (Function.uncurry (partialCoord j (f α))) :=
    fun α hα ↦ contDiff_partialCoord j (hf α hα)
  rw [sum_pull_partialCoord s a (fun α ↦ partialCoord j (f α)) hf1 i t r]
  have hfn : (fun τ y ↦ ∑ α ∈ s, a α * partialCoord j (f α) τ y) =
      fun τ y ↦ partialCoord j (fun σ z ↦ ∑ α ∈ s, a α * f α σ z) τ y := by
    ext τ y
    exact sum_pull_partialCoord s a f (fun α hα ↦ (hf α hα).of_le (by decide)) j τ y
  have hfn_t : (fun y ↦ ∑ α ∈ s, a α * partialCoord j (f α) t y) =
      fun y ↦ partialCoord j (fun σ z ↦ ∑ α ∈ s, a α * f α σ z) t y := congrFun hfn t
  rw [partialCoord_apply, hfn_t]
  rfl

private lemma sum_pull_timeDeriv {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ∀ α ∈ s, ContDiff ℝ 1 (Function.uncurry (f α)))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ∑ α ∈ s, a α * timeDeriv (f α) t r =
      timeDeriv (fun τ y ↦ ∑ α ∈ s, a α * f α τ y) t r := by
  have hd : ∀ α ∈ s, DifferentiableAt ℝ (fun τ ↦ a α * f α τ r) t :=
    fun α hα ↦ (differentiableAt_timeSlice le_rfl (hf α hα) t r).const_mul (a α)
  rw [timeDeriv_sum s (fun α τ y ↦ a α * f α τ y) hd]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  exact (timeDeriv_const_mul (a α) (differentiableAt_timeSlice le_rfl (hf α hα) t r)).symm

private lemma partialCoord_eval_fn (i : Fin 2) {g1 g2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} (h : ∀ y, g1 t y = g2 t y) (r : EuclideanSpace ℝ (Fin 2)) :
    partialCoord i g1 t r = partialCoord i g2 t r := by
  have hfun : (fun y ↦ g1 t y) = fun y ↦ g2 t y := funext h
  rw [partialCoord_apply, partialCoord_apply, hfun]

private lemma partialCoord2_eval_fn (i j : Fin 2) {g1 g2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : ∀ s y, g1 s y = g2 s y) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    partialCoord i (partialCoord j g1) t r = partialCoord i (partialCoord j g2) t r := by
  have hfun : (fun y ↦ partialCoord j g1 t y) = fun y ↦ partialCoord j g2 t y := by
    ext y
    exact partialCoord_eval_fn j (h t) y
  rw [partialCoord_apply, partialCoord_apply, hfun]

private lemma timeDeriv_eval_fn {g1 g2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (h : ∀ s, g1 s r = g2 s r) (t : ℝ) :
    timeDeriv g1 t r = timeDeriv g2 t r := by
  have hfun : (fun s ↦ g1 s r) = fun s ↦ g2 s r := funext h
  rw [timeDeriv_apply, timeDeriv_apply, hfun]

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  calc
    |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| := by linarith [abs_add_le (a + b) c]
    _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le a b]

private lemma d2q9Equilibrium_moment_one_coord {c : ℝ} (hc : c ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ∑ α : Fin 9, d2q9Xi c α i * d2q9Equilibrium c pHat u α = u i := by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
    (d2q9Equilibrium_moment_one hc pHat u)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at h1
  simpa only [mul_comm (d2q9Xi c _ i)] using h1

/-- Moment identity `\label{eq:ce-P}`: the zeroth moment of
`((ξ_α · ∇)² + 2 (ξ_α · ∇) ∂_t) f_α^{(0)}` equals `ceP pHat u`. -/
theorem ceP_eq_moment {c : ℝ} (hc : c ≠ 0)
    (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hp : ContDiff ℝ 2 (Function.uncurry pHat))
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    let f0 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun α s y ↦ d2q9Equilibrium c (pHat s y) (u s y) α
    (∑ α : Fin 9,
      (spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) (f0 α)) t r +
        2 * spaceDirDeriv (d2q9Xi c α) (timeDeriv (f0 α)) t r)) =
      ceP pHat u t r := by
  intro f0
  have hf0 : ∀ α : Fin 9, ContDiff ℝ 2 (Function.uncurry (f0 α)) :=
    contDiff_d2q9Equilibrium c hp hu
  have h1 : ∀ α : Fin 9,
      spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) (f0 α)) t r =
        ∑ i : Fin 2, ∑ j : Fin 2,
          d2q9Xi c α i * d2q9Xi c α j * partialCoord i (partialCoord j (f0 α)) t r :=
    fun α ↦ spaceDirDeriv_sq_eq_sum_partialCoord (d2q9Xi c α) (hf0 α) t r
  have h2 : ∀ α : Fin 9,
      2 * spaceDirDeriv (d2q9Xi c α) (timeDeriv (f0 α)) t r =
        2 * ∑ i : Fin 2, d2q9Xi c α i * timeDeriv (partialCoord i (f0 α)) t r := by
    intro α
    rw [spaceDirDeriv_eq_sum_partialCoord (d2q9Xi c α)
      (differentiableAt_spaceSlice le_rfl (contDiff_timeDeriv (hf0 α)) t r)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [timeDeriv_partialCoord_comm i (hf0 α) t r]
  simp_rw [Finset.sum_add_distrib, h1, h2]
  have hterm1 : (∑ α : Fin 9, ∑ i : Fin 2, ∑ j : Fin 2,
      d2q9Xi c α i * d2q9Xi c α j * partialCoord i (partialCoord j (f0 α)) t r) =
      (∑ i : Fin 2, ∑ j : Fin 2,
        partialCoord i (partialCoord j (fun s y ↦ u s y i * u s y j)) t r) +
        laplacian2D pHat t r := by
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin 2, (∑ α : Fin 9, ∑ j : Fin 2,
        d2q9Xi c α i * d2q9Xi c α j * partialCoord i (partialCoord j (f0 α)) t r) =
        ∑ j : Fin 2, ∑ α : Fin 9,
          d2q9Xi c α i * d2q9Xi c α j * partialCoord i (partialCoord j (f0 α)) t r :=
      fun i ↦ Finset.sum_comm
    simp_rw [hswap]
    have hij : ∀ i j : Fin 2,
        (∑ α : Fin 9, d2q9Xi c α i * d2q9Xi c α j * partialCoord i (partialCoord j (f0 α)) t r) =
          partialCoord i (partialCoord j (fun s y ↦ pHat s y * (if i = j then 1 else 0))) t r +
            partialCoord i (partialCoord j (fun s y ↦ u s y i * u s y j)) t r := by
      intro i j
      rw [sum_pull_partialCoord2 Finset.univ (fun α ↦ d2q9Xi c α i * d2q9Xi c α j) f0
        (fun α _ ↦ hf0 α) i j t r]
      rw [partialCoord2_eval_fn i j
        (fun s y ↦ d2q9Equilibrium_moment_two hc (pHat s y) (u s y) i j)]
      have hp_cd : ContDiff ℝ 2 (Function.uncurry
          (fun s y ↦ pHat s y * (if i = j then 1 else 0))) :=
        hp.mul contDiff_const
      have hu_cd : ContDiff ℝ 2 (Function.uncurry (fun s y ↦ u s y i * u s y j)) :=
        (contDiff_coord hu i).mul (contDiff_coord hu j)
      have hp_j : ∀ s y, partialCoord j (fun τ z ↦
          pHat τ z * (if i = j then 1 else 0) + u τ z i * u τ z j) s y =
          partialCoord j (fun τ z ↦ pHat τ z * (if i = j then 1 else 0)) s y +
            partialCoord j (fun τ z ↦ u τ z i * u τ z j) s y := fun s y ↦
        partialCoord_add j ((differentiableAt_spaceSlice (by decide) hp s y).mul_const _)
          ((differentiableAt_spaceSlice (by decide) (contDiff_coord hu i) s y).mul
            (differentiableAt_spaceSlice (by decide) (contDiff_coord hu j) s y))
      rw [partialCoord_eval_fn i (g2 := fun s y ↦
          partialCoord j (fun τ z ↦ pHat τ z * (if i = j then 1 else 0)) s y +
            partialCoord j (fun τ z ↦ u τ z i * u τ z j) s y) (hp_j t) r]
      exact partialCoord_add i
        (differentiableAt_spaceSlice le_rfl (contDiff_partialCoord j hp_cd) t r)
        (differentiableAt_spaceSlice le_rfl (contDiff_partialCoord j hu_cd) t r)
    simp_rw [hij, Finset.sum_add_distrib]
    have hlap : (∑ i : Fin 2, ∑ j : Fin 2,
        partialCoord i (partialCoord j (fun s y ↦ pHat s y * (if i = j then 1 else 0))) t r) =
        laplacian2D pHat t r := by
      rw [laplacian2D_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      fin_cases i <;> simp [Fin.sum_univ_two]
    rw [hlap, add_comm]
  have hterm2 : (∑ α : Fin 9, 2 * ∑ i : Fin 2,
      d2q9Xi c α i * timeDeriv (partialCoord i (f0 α)) t r) =
      2 * timeDeriv (div2D u) t r := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have ht_diff : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        DifferentiableAt ℝ (fun τ ↦ partialCoord i (fun s y ↦ u s y i) τ r) t :=
      fun i _ ↦ differentiableAt_timeSlice le_rfl
        (contDiff_partialCoord i (contDiff_coord hu i)) t r
    rw [div2D_def, timeDeriv_sum Finset.univ _ ht_diff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_pull_timeDeriv Finset.univ (fun α ↦ d2q9Xi c α i) (fun α ↦ partialCoord i (f0 α))
      (fun α _ ↦ contDiff_partialCoord i (hf0 α)) t r]
    refine timeDeriv_eval_fn (g2 := fun s y ↦ partialCoord i (fun τ z ↦ u τ z i) s y)
      (fun s ↦ ?_) t
    rw [sum_pull_partialCoord Finset.univ (fun α ↦ d2q9Xi c α i) f0
      (fun α _ ↦ (hf0 α).of_le (by decide)) i s r]
    exact partialCoord_eval_fn i (g1 := fun τ y ↦ ∑ α : Fin 9, d2q9Xi c α i * f0 α τ y)
      (g2 := fun τ y ↦ u τ y i)
      (fun y ↦ d2q9Equilibrium_moment_one_coord hc (pHat s y) (u s y) i) r
  rw [hterm1, hterm2, ceP_apply]

/-- Continuity equation, obtained by taking the zeroth moment of
`\label{eq:ce-final-form}`; the omitted `-ω δ_t f_α^{(2)}` term vanishes identically by
`\label{eq:ce-noneq-moments}`. -/
theorem ce_mass_identity {c δt ω : ℝ} (hc : c ≠ 0) (hω : ω ≠ 0)
    (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hp : ContDiff ℝ 2 (Function.uncurry pHat))
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (f1 f2 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf1 : ∀ α, ContDiff ℝ 1 (Function.uncurry (f1 α)))
    (hf1_m0 : ∀ s y, ∑ α : Fin 9, f1 α s y = 0)
    (hf2_m0 : ∀ s y, ∑ α : Fin 9, f2 α s y = 0)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (rem : Fin 9 → ℝ)
    (hce : ∀ α : Fin 9,
      let f0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s y ↦ d2q9Equilibrium c (pHat s y) (u s y) α
      transportOp c α f0 t r +
        δt * (transportOp c α (f1 α) t r +
          (1 / 2 : ℝ) * spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) f0) t r +
          spaceDirDeriv (d2q9Xi c α) (timeDeriv f0) t r) =
        -ω * f1 α t r - ω * δt * f2 α t r + rem α) :
    let f0 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun α s y ↦ d2q9Equilibrium c (pHat s y) (u s y) α
    (1 / soundSpeed c ^ 2) * timeDeriv pHat t r + div2D u t r =
      (lbeViscosity c δt ω / soundSpeed c ^ 2) * ceP pHat u t r +
        (δt / (soundSpeed c ^ 2 * ω)) * timeDeriv (timeDeriv pHat) t r +
        ∑ α : Fin 9,
          (rem α - δt * transportOp c α
            (fun s y ↦ f1 α s y + (1 / ω) * transportOp c α (f0 α) s y) t r) := by
  intro f0
  have hf0 : ∀ α : Fin 9, ContDiff ℝ 2 (Function.uncurry (f0 α)) :=
    contDiff_d2q9Equilibrium c hp hu
  have hsum : ∑ α : Fin 9, transportOp c α (f0 α) t r = _ :=
    Finset.sum_congr rfl fun α _ ↦
      ce_final_form_identity hc hω (f0 α) (f1 α) (f2 α) (hf0 α) (hf1 α) α t r (rem α) (hce α)
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hlhs_t : ∑ α : Fin 9, timeDeriv (f0 α) t r =
      (1 / soundSpeed c ^ 2) * timeDeriv pHat t r := by
    have h := sum_pull_timeDeriv Finset.univ (fun _ ↦ 1) f0
      (fun α _ ↦ (hf0 α).of_le (by decide)) t r
    simp only [one_mul] at h
    rw [h, timeDeriv_eval_fn (g2 := fun s y ↦ (1 / soundSpeed c ^ 2) * pHat s y) (fun s ↦ by
      rw [d2q9Equilibrium_moment_zero hc (pHat s r) (u s r)]
      ring) t, timeDeriv_const_mul _ (differentiableAt_timeSlice (by decide) hp t r)]
  have hlhs_s : ∑ α : Fin 9, spaceDirDeriv (d2q9Xi c α) (f0 α) t r = div2D u t r := by
    have hsd : ∀ α : Fin 9, spaceDirDeriv (d2q9Xi c α) (f0 α) t r =
        ∑ i : Fin 2, d2q9Xi c α i * partialCoord i (f0 α) t r :=
      fun α ↦ spaceDirDeriv_eq_sum_partialCoord (d2q9Xi c α)
        (differentiableAt_spaceSlice (by decide) (hf0 α) t r)
    simp_rw [hsd]
    rw [Finset.sum_comm, div2D_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_pull_partialCoord Finset.univ (fun α ↦ d2q9Xi c α i) f0
      (fun α _ ↦ (hf0 α).of_le (by decide)) i t r]
    exact partialCoord_eval_fn i (g2 := fun s y ↦ u s y i)
      (fun y ↦ d2q9Equilibrium_moment_one_coord hc (pHat t y) (u t y) i) r
  have htt : ∑ α : Fin 9, timeDeriv (timeDeriv (f0 α)) t r =
      (1 / soundSpeed c ^ 2) * timeDeriv (timeDeriv pHat) t r := by
    have h := sum_pull_timeDeriv Finset.univ (fun _ ↦ 1) (fun α ↦ timeDeriv (f0 α))
      (fun α _ ↦ contDiff_timeDeriv (hf0 α)) t r
    simp only [one_mul] at h
    rw [h, timeDeriv_eval_fn (g2 := fun s y ↦ (1 / soundSpeed c ^ 2) * timeDeriv pHat s y)
      (fun s ↦ by
        have hs := sum_pull_timeDeriv Finset.univ (fun _ ↦ 1) f0
          (fun α _ ↦ (hf0 α).of_le (by decide)) s r
        simp only [one_mul] at hs
        rw [hs, timeDeriv_eval_fn (g2 := fun τ y ↦ (1 / soundSpeed c ^ 2) * pHat τ y) (fun τ ↦ by
          rw [d2q9Equilibrium_moment_zero hc (pHat τ r) (u τ r)]
          ring) s,
          timeDeriv_const_mul _ (differentiableAt_timeSlice (by decide) hp s r)]) t,
      timeDeriv_const_mul _ (differentiableAt_timeSlice le_rfl (contDiff_timeDeriv hp) t r)]
  have hlhs : ∑ α : Fin 9, transportOp c α (f0 α) t r =
      (1 / soundSpeed c ^ 2) * timeDeriv pHat t r + div2D u t r := by
    simp_rw [transportOp_apply, Finset.sum_add_distrib, hlhs_t, hlhs_s]
  rw [hlhs, hf1_m0 t r, hf2_m0 t r, ceP_eq_moment hc pHat u hp hu t r, htt] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination hsum

/-- Low-Mach divergence bound `\label{eq:ce-divergence}`:
`|∇ · u| ≤ C * (Ma² |δ_t| + δ_t² + |δ_T|^κ + ε_NL)` under explicit low-Mach scaling bounds. -/
theorem ce_divergence_bound {c δt ω : ℝ} (hc : c ≠ 0) (hω : ω ≠ 0)
    (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (remSum : ℝ)
    (hmass : (1 / soundSpeed c ^ 2) * timeDeriv pHat t r + div2D u t r =
      (lbeViscosity c δt ω / soundSpeed c ^ 2) * ceP pHat u t r +
        (δt / (soundSpeed c ^ 2 * ω)) * timeDeriv (timeDeriv pHat) t r + remSum)
    {Ma Cp CP Cpp Crem δT κ εNL : ℝ}
    (hp_t : |timeDeriv pHat t r| ≤ Cp * Ma ^ 2 * |δt|)
    (hP : |ceP pHat u t r| ≤ CP * Ma ^ 2)
    (hp_tt : |timeDeriv (timeDeriv pHat) t r| ≤ Cpp * Ma ^ 2)
    (hrem : |remSum| ≤ Crem * (δt ^ 2 + |δT| ^ κ + εNL)) :
    |div2D u t r| ≤
      (Cp / soundSpeed c ^ 2 + |1 / ω - 1 / 2| * CP + Cpp / (soundSpeed c ^ 2 * |ω|)) *
          (Ma ^ 2 * |δt|) +
        Crem * (δt ^ 2 + |δT| ^ κ + εNL) := by
  have hdiv : div2D u t r =
      -(1 / soundSpeed c ^ 2) * timeDeriv pHat t r +
        (lbeViscosity c δt ω / soundSpeed c ^ 2) * ceP pHat u t r +
        (δt / (soundSpeed c ^ 2 * ω)) * timeDeriv (timeDeriv pHat) t r + remSum := by linarith
  have hvisc : lbeViscosity c δt ω / soundSpeed c ^ 2 = δt * (1 / ω - 1 / 2) := by
    rw [lbeViscosity_def]
    have hcs0 : soundSpeed c ≠ 0 := fun h ↦ soundSpeed_sq_ne_zero hc (by simp [h])
    field_simp [hcs0]
  have h1 : |-(1 / soundSpeed c ^ 2) * timeDeriv pHat t r| ≤
      (Cp / soundSpeed c ^ 2) * (Ma ^ 2 * |δt|) := by
    rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos (soundSpeed_sq_pos hc), one_div_mul_eq_div]
    calc |timeDeriv pHat t r| / soundSpeed c ^ 2 ≤ (Cp * Ma ^ 2 * |δt|) / soundSpeed c ^ 2 :=
          div_le_div_of_nonneg_right hp_t (soundSpeed_sq_pos hc).le
      _ = (Cp / soundSpeed c ^ 2) * (Ma ^ 2 * |δt|) := by ring
  have h2 : |(lbeViscosity c δt ω / soundSpeed c ^ 2) * ceP pHat u t r| ≤
      (|1 / ω - 1 / 2| * CP) * (Ma ^ 2 * |δt|) := by
    rw [hvisc, abs_mul, abs_mul]
    calc |δt| * |1 / ω - 1 / 2| * |ceP pHat u t r| ≤ |δt| * |1 / ω - 1 / 2| * (CP * Ma ^ 2) :=
          mul_le_mul_of_nonneg_left hP (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (|1 / ω - 1 / 2| * CP) * (Ma ^ 2 * |δt|) := by ring
  have h3 : |(δt / (soundSpeed c ^ 2 * ω)) * timeDeriv (timeDeriv pHat) t r| ≤
      (Cpp / (soundSpeed c ^ 2 * |ω|)) * (Ma ^ 2 * |δt|) := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (soundSpeed_sq_pos hc)]
    calc |δt| / (soundSpeed c ^ 2 * |ω|) * |timeDeriv (timeDeriv pHat) t r| ≤
          |δt| / (soundSpeed c ^ 2 * |ω|) * (Cpp * Ma ^ 2) :=
          mul_le_mul_of_nonneg_left hp_tt
            (div_nonneg (abs_nonneg _) (mul_pos (soundSpeed_sq_pos hc) (abs_pos.mpr hω)).le)
      _ = (Cpp / (soundSpeed c ^ 2 * |ω|)) * (Ma ^ 2 * |δt|) := by ring
  rw [hdiv]
  calc |-(1 / soundSpeed c ^ 2) * timeDeriv pHat t r +
          (lbeViscosity c δt ω / soundSpeed c ^ 2) * ceP pHat u t r +
          (δt / (soundSpeed c ^ 2 * ω)) * timeDeriv (timeDeriv pHat) t r + remSum| ≤
        |-(1 / soundSpeed c ^ 2) * timeDeriv pHat t r| +
          |(lbeViscosity c δt ω / soundSpeed c ^ 2) * ceP pHat u t r| +
          |(δt / (soundSpeed c ^ 2 * ω)) * timeDeriv (timeDeriv pHat) t r| + |remSum| :=
        abs_add4_le _ _ _ _
    _ ≤ _ := by linarith

/-- Moment identity `\label{eq:ce-Q}`: the first moment of
`((ξ_α · ∇)² + 2 (ξ_α · ∇) ∂_t) f_α^{(0)}` equals `ceQ c pHat u`. -/
theorem ceQ_eq_moment {c : ℝ} (hc : c ≠ 0)
    (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hp : ContDiff ℝ 2 (Function.uncurry pHat))
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    let f0 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun α s y ↦ d2q9Equilibrium c (pHat s y) (u s y) α
    (∑ α : Fin 9, d2q9Xi c α k *
      (spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) (f0 α)) t r +
        2 * spaceDirDeriv (d2q9Xi c α) (timeDeriv (f0 α)) t r)) =
      ceQ c pHat u t r k := by
  intro f0
  have hf0 : ∀ α : Fin 9, ContDiff ℝ 2 (Function.uncurry (f0 α)) :=
    contDiff_d2q9Equilibrium c hp hu
  have h1 : ∀ α : Fin 9,
      d2q9Xi c α k * spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) (f0 α)) t r =
        ∑ i : Fin 2, ∑ j : Fin 2,
          d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k *
            partialCoord i (partialCoord j (f0 α)) t r := by
    intro α
    rw [spaceDirDeriv_sq_eq_sum_partialCoord (d2q9Xi c α) (hf0 α) t r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∀ α : Fin 9,
      d2q9Xi c α k * (2 * spaceDirDeriv (d2q9Xi c α) (timeDeriv (f0 α)) t r) =
        2 * ∑ i : Fin 2, d2q9Xi c α i * d2q9Xi c α k * timeDeriv (partialCoord i (f0 α)) t r := by
    intro α
    rw [spaceDirDeriv_eq_sum_partialCoord (d2q9Xi c α)
      (differentiableAt_spaceSlice le_rfl (contDiff_timeDeriv (hf0 α)) t r),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [timeDeriv_partialCoord_comm i (hf0 α) t r]
    ring
  simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]
  have hterm1 : (∑ α : Fin 9, ∑ i : Fin 2, ∑ j : Fin 2,
      d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k * partialCoord i (partialCoord j (f0 α)) t r) =
      soundSpeed c ^ 2 *
        (laplacian2D (fun s y ↦ u s y k) t r + 2 * partialCoord k (div2D u) t r) := by
    have hcomm0 : (∑ α : Fin 9, ∑ i : Fin 2, ∑ j : Fin 2,
        d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k * partialCoord i (partialCoord j (f0 α)) t r) =
        ∑ i : Fin 2, ∑ α : Fin 9, ∑ j : Fin 2,
          d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k *
            partialCoord i (partialCoord j (f0 α)) t r :=
      Finset.sum_comm (s := (Finset.univ : Finset (Fin 9))) (t := (Finset.univ : Finset (Fin 2)))
        (f := fun α i ↦ ∑ j : Fin 2,
          d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k * partialCoord i (partialCoord j (f0 α)) t r)
    rw [hcomm0]
    have hswap : ∀ i : Fin 2, (∑ α : Fin 9, ∑ j : Fin 2,
        d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k * partialCoord i (partialCoord j (f0 α)) t r) =
        ∑ j : Fin 2, ∑ α : Fin 9,
          d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k *
            partialCoord i (partialCoord j (f0 α)) t r := fun i ↦ Finset.sum_comm
    simp_rw [hswap]
    have hij : ∀ i j : Fin 2,
        (∑ α : Fin 9, d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k *
            partialCoord i (partialCoord j (f0 α)) t r) =
          soundSpeed c ^ 2 *
            ((if i = j then 1 else 0) * partialCoord i (partialCoord j (fun s y ↦ u s y k)) t r +
              (if i = k then 1 else 0) * partialCoord i (partialCoord j (fun s y ↦ u s y j)) t r +
              (if j = k then 1 else 0) *
                partialCoord i (partialCoord j (fun s y ↦ u s y i)) t r) := by
      intro i j
      rw [sum_pull_partialCoord2 Finset.univ (fun α ↦ d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k)
        f0 (fun α _ ↦ hf0 α) i j t r]
      rw [partialCoord2_eval_fn i j
        (fun s y ↦ d2q9Equilibrium_moment_three hc (pHat s y) (u s y) i j k)]
      have hcd1 : ContDiff ℝ 2 (Function.uncurry
          (fun s y ↦ (if i = j then (1 : ℝ) else 0) * u s y k)) :=
        contDiff_const.mul (contDiff_coord hu k)
      have hcd2 : ContDiff ℝ 2 (Function.uncurry
          (fun s y ↦ (if i = k then (1 : ℝ) else 0) * u s y j)) :=
        contDiff_const.mul (contDiff_coord hu j)
      have hcd3 : ContDiff ℝ 2 (Function.uncurry
          (fun s y ↦ (if j = k then (1 : ℝ) else 0) * u s y i)) :=
        contDiff_const.mul (contDiff_coord hu i)
      have hcd_sum : ContDiff ℝ 2 (Function.uncurry (fun s y ↦
          (if i = j then (1 : ℝ) else 0) * u s y k +
            (if i = k then (1 : ℝ) else 0) * u s y j +
            (if j = k then (1 : ℝ) else 0) * u s y i)) := (hcd1.add hcd2).add hcd3
      have hp_j1 : ∀ s y, partialCoord j (fun τ z ↦ soundSpeed c ^ 2 *
          ((if i = j then 1 else 0) * u τ z k + (if i = k then 1 else 0) * u τ z j +
            (if j = k then 1 else 0) * u τ z i)) s y =
          soundSpeed c ^ 2 * partialCoord j (fun τ z ↦
            (if i = j then 1 else 0) * u τ z k + (if i = k then 1 else 0) * u τ z j +
              (if j = k then 1 else 0) * u τ z i) s y := fun s y ↦
        partialCoord_const_mul j _ (differentiableAt_spaceSlice (by decide) hcd_sum s y)
      rw [partialCoord_eval_fn i (g2 := fun s y ↦ soundSpeed c ^ 2 * partialCoord j (fun τ z ↦
          (if i = j then 1 else 0) * u τ z k + (if i = k then 1 else 0) * u τ z j +
            (if j = k then 1 else 0) * u τ z i) s y) (hp_j1 t) r,
        partialCoord_const_mul i _
          (differentiableAt_spaceSlice le_rfl (contDiff_partialCoord j hcd_sum) t r)]
      congr 1
      have hp_j2 : ∀ s y, partialCoord j (fun τ z ↦
          (if i = j then 1 else 0) * u τ z k + (if i = k then 1 else 0) * u τ z j +
            (if j = k then 1 else 0) * u τ z i) s y =
          ((if i = j then 1 else 0) * partialCoord j (fun τ z ↦ u τ z k) s y +
            (if i = k then 1 else 0) * partialCoord j (fun τ z ↦ u τ z j) s y) +
            (if j = k then 1 else 0) * partialCoord j (fun τ z ↦ u τ z i) s y := by
        intro s y
        have d1 := differentiableAt_spaceSlice (by decide) hcd1 s y
        have d2 := differentiableAt_spaceSlice (by decide) hcd2 s y
        have d3 := differentiableAt_spaceSlice (by decide) hcd3 s y
        rw [partialCoord_add j (d1.add d2) d3, partialCoord_add j d1 d2,
          partialCoord_const_mul j _
            (differentiableAt_spaceSlice (by decide) (contDiff_coord hu k) s y),
          partialCoord_const_mul j _
            (differentiableAt_spaceSlice (by decide) (contDiff_coord hu j) s y),
          partialCoord_const_mul j _
            (differentiableAt_spaceSlice (by decide) (contDiff_coord hu i) s y)]
      rw [partialCoord_eval_fn i (g2 := fun s y ↦
          ((if i = j then 1 else 0) * partialCoord j (fun τ z ↦ u τ z k) s y +
            (if i = k then 1 else 0) * partialCoord j (fun τ z ↦ u τ z j) s y) +
            (if j = k then 1 else 0) * partialCoord j (fun τ z ↦ u τ z i) s y) (hp_j2 t) r]
      have dk :=
        differentiableAt_spaceSlice le_rfl (contDiff_partialCoord j (contDiff_coord hu k)) t r
      have dj :=
        differentiableAt_spaceSlice le_rfl (contDiff_partialCoord j (contDiff_coord hu j)) t r
      have di :=
        differentiableAt_spaceSlice le_rfl (contDiff_partialCoord j (contDiff_coord hu i)) t r
      rw [partialCoord_add i ((dk.const_mul _).add (dj.const_mul _)) (di.const_mul _),
        partialCoord_add i (dk.const_mul _) (dj.const_mul _),
        partialCoord_const_mul i _ dk, partialCoord_const_mul i _ dj,
        partialCoord_const_mul i _ di]
    simp_rw [hij, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    have hs1 : (∑ i : Fin 2, ∑ j : Fin 2,
        (if i = j then 1 else 0) * partialCoord i (partialCoord j (fun s y ↦ u s y k)) t r) =
        laplacian2D (fun s y ↦ u s y k) t r := by
      rw [laplacian2D_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      fin_cases i <;> simp
    have hs2 : (∑ i : Fin 2, ∑ j : Fin 2,
        (if i = k then 1 else 0) * partialCoord i (partialCoord j (fun s y ↦ u s y j)) t r) =
        partialCoord k (div2D u) t r := by
      have hd : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
          DifferentiableAt ℝ (fun y ↦ partialCoord j (fun s z ↦ u s z j) t y) r :=
        fun j _ ↦ differentiableAt_spaceSlice le_rfl
          (contDiff_partialCoord j (contDiff_coord hu j)) t r
      rw [div2D_def, partialCoord_sum k Finset.univ _ hd]
      fin_cases k <;> simp
    have hs3 : (∑ i : Fin 2, ∑ j : Fin 2,
        (if j = k then 1 else 0) * partialCoord i (partialCoord j (fun s y ↦ u s y i)) t r) =
        partialCoord k (div2D u) t r := by
      have hcomm : ∀ i : Fin 2,
          partialCoord i (partialCoord k (fun s y ↦ u s y i)) t r =
            partialCoord k (partialCoord i (fun s y ↦ u s y i)) t r :=
        fun i ↦ partialCoord_comm i k (contDiff_coord hu i) t r
      have hd : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
          DifferentiableAt ℝ (fun y ↦ partialCoord i (fun s z ↦ u s z i) t y) r :=
        fun i _ ↦ differentiableAt_spaceSlice le_rfl
          (contDiff_partialCoord i (contDiff_coord hu i)) t r
      rw [div2D_def, partialCoord_sum k Finset.univ _ hd]
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, add_right_inj]
        exact hcomm 1
      · simp only [Fin.mk_one, Fin.isValue, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, add_left_inj]
        exact hcomm 0
    rw [hs1, hs2, hs3]
    ring
  have hterm2 : (∑ α : Fin 9, 2 * ∑ i : Fin 2,
      d2q9Xi c α i * d2q9Xi c α k * timeDeriv (partialCoord i (f0 α)) t r) =
      2 * (partialCoord k (timeDeriv pHat) t r +
        ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hcol : ∀ i : Fin 2,
        (∑ α : Fin 9, d2q9Xi c α i * d2q9Xi c α k * timeDeriv (partialCoord i (f0 α)) t r) =
          (if i = k then 1 else 0) * partialCoord i (timeDeriv pHat) t r +
            partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r := by
      intro i
      simp_rw [fun α ↦ timeDeriv_partialCoord_comm i (hf0 α) t r]
      rw [sum_pull_partialCoord Finset.univ (fun α ↦ d2q9Xi c α i * d2q9Xi c α k)
        (fun α ↦ timeDeriv (f0 α)) (fun α _ ↦ contDiff_timeDeriv (hf0 α)) i t r]
      have hpull_t : ∀ y, (∑ α : Fin 9, d2q9Xi c α i * d2q9Xi c α k * timeDeriv (f0 α) t y) =
          (if i = k then 1 else 0) * timeDeriv pHat t y +
            timeDeriv (fun τ z ↦ u τ z i * u τ z k) t y := by
        intro y
        rw [sum_pull_timeDeriv Finset.univ (fun α ↦ d2q9Xi c α i * d2q9Xi c α k) f0
          (fun α _ ↦ (hf0 α).of_le (by decide)) t y]
        rw [timeDeriv_eval_fn (g2 := fun τ z ↦
            pHat τ z * (if i = k then 1 else 0) + u τ z i * u τ z k)
          (fun τ ↦ d2q9Equilibrium_moment_two hc (pHat τ y) (u τ y) i k) t]
        have dp := (differentiableAt_timeSlice (by decide) hp t y).mul_const
          (if i = k then (1 : ℝ) else 0)
        have du := (differentiableAt_timeSlice (by decide) (contDiff_coord hu i) t y).mul
          (differentiableAt_timeSlice (by decide) (contDiff_coord hu k) t y)
        rw [timeDeriv_add dp du,
          timeDeriv_eval_fn (g2 := fun τ z ↦ (if i = k then 1 else 0) * pHat τ z)
            (fun τ ↦ mul_comm (pHat τ y) _) t,
          timeDeriv_const_mul _ (differentiableAt_timeSlice (by decide) hp t y)]
      rw [partialCoord_eval_fn i (g2 := fun s y ↦
          (if i = k then 1 else 0) * timeDeriv pHat s y +
            timeDeriv (fun τ z ↦ u τ z i * u τ z k) s y) hpull_t r]
      have dtp := differentiableAt_spaceSlice le_rfl (contDiff_timeDeriv hp) t r
      have dtu := differentiableAt_spaceSlice le_rfl
        (contDiff_timeDeriv (g := fun s y ↦ u s y i * u s y k)
          ((contDiff_coord hu i).mul (contDiff_coord hu k))) t r
      rw [partialCoord_add i (dtp.const_mul _) dtu, partialCoord_const_mul i _ dtp]
    simp_rw [hcol, Finset.sum_add_distrib]
    have hpk : (∑ i : Fin 2, (if i = k then 1 else 0) * partialCoord i (timeDeriv pHat) t r) =
        partialCoord k (timeDeriv pHat) t r := by fin_cases k <;> simp
    rw [hpk]
  rw [hterm1, hterm2, ceQ_apply]

/-- Momentum equation, obtained by taking the first moment of
`\label{eq:ce-final-form}`; the omitted `-ω δ_t f_α^{(2)}` term vanishes identically by
`\label{eq:ce-noneq-moments}`. -/
theorem ce_momentum_identity {c δt ω : ℝ} (hc : c ≠ 0) (hω : ω ≠ 0)
    (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hp : ContDiff ℝ 2 (Function.uncurry pHat))
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (f1 f2 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf1 : ∀ α, ContDiff ℝ 1 (Function.uncurry (f1 α)))
    (hf1_m1 : ∀ s y, ∑ α : Fin 9, f1 α s y • d2q9Xi c α = 0)
    (hf2_m1 : ∀ s y, ∑ α : Fin 9, f2 α s y • d2q9Xi c α = 0)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) (rem : Fin 9 → ℝ)
    (hce : ∀ α : Fin 9,
      let f0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s y ↦ d2q9Equilibrium c (pHat s y) (u s y) α
      transportOp c α f0 t r +
        δt * (transportOp c α (f1 α) t r +
          (1 / 2 : ℝ) * spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) f0) t r +
          spaceDirDeriv (d2q9Xi c α) (timeDeriv f0) t r) =
        -ω * f1 α t r - ω * δt * f2 α t r + rem α) :
    let f0 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun α s y ↦ d2q9Equilibrium c (pHat s y) (u s y) α
    timeDeriv (fun s y ↦ u s y k) t r +
        (∑ i : Fin 2, partialCoord i (fun s y ↦ u s y i * u s y k) t r) +
        partialCoord k pHat t r =
      (lbeViscosity c δt ω / soundSpeed c ^ 2) * ceQ c pHat u t r k +
        (δt / ω) * timeDeriv (timeDeriv (fun s y ↦ u s y k)) t r +
        ∑ α : Fin 9, d2q9Xi c α k *
          (rem α - δt * transportOp c α
            (fun s y ↦ f1 α s y + (1 / ω) * transportOp c α (f0 α) s y) t r) := by
  intro f0
  have hf0 : ∀ α : Fin 9, ContDiff ℝ 2 (Function.uncurry (f0 α)) :=
    contDiff_d2q9Equilibrium c hp hu
  have hsum : ∑ α : Fin 9, d2q9Xi c α k * transportOp c α (f0 α) t r =
      ∑ α : Fin 9, (d2q9Xi c α k * (-ω * f1 α t r - ω * δt * f2 α t r) +
        (lbeViscosity c δt ω / soundSpeed c ^ 2) *
          (d2q9Xi c α k *
            (spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) (f0 α)) t r +
              2 * spaceDirDeriv (d2q9Xi c α) (timeDeriv (f0 α)) t r)) +
        (δt / ω) * (d2q9Xi c α k * timeDeriv (timeDeriv (f0 α)) t r) +
        d2q9Xi c α k * (rem α - δt * transportOp c α
          (fun s y ↦ f1 α s y + (1 / ω) * transportOp c α (f0 α) s y) t r)) :=
    Finset.sum_congr rfl fun α _ ↦ by
      have h := ce_final_form_identity hc hω (f0 α) (f1 α) (f2 α) (hf0 α) (hf1 α) α t r
        (rem α) (hce α)
      linear_combination d2q9Xi c α k * h
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hlhs_t : ∑ α : Fin 9, d2q9Xi c α k * timeDeriv (f0 α) t r =
      timeDeriv (fun s y ↦ u s y k) t r := by
    rw [sum_pull_timeDeriv Finset.univ (fun α ↦ d2q9Xi c α k) f0
      (fun α _ ↦ (hf0 α).of_le (by decide)) t r]
    exact timeDeriv_eval_fn (fun s ↦ d2q9Equilibrium_moment_one_coord hc (pHat s r) (u s r) k) t
  have hlhs_s : ∑ α : Fin 9, d2q9Xi c α k * spaceDirDeriv (d2q9Xi c α) (f0 α) t r =
      (∑ i : Fin 2, partialCoord i (fun s y ↦ u s y i * u s y k) t r) +
        partialCoord k pHat t r := by
    have hsd : ∀ α : Fin 9, spaceDirDeriv (d2q9Xi c α) (f0 α) t r =
        ∑ i : Fin 2, d2q9Xi c α i * partialCoord i (f0 α) t r :=
      fun α ↦ spaceDirDeriv_eq_sum_partialCoord (d2q9Xi c α)
        (differentiableAt_spaceSlice (by decide) (hf0 α) t r)
    simp_rw [hsd, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hi : ∀ i : Fin 2,
        (∑ α : Fin 9, d2q9Xi c α k * (d2q9Xi c α i * partialCoord i (f0 α) t r)) =
          (if i = k then 1 else 0) * partialCoord i pHat t r +
            partialCoord i (fun s y ↦ u s y i * u s y k) t r := by
      intro i
      simp_rw [show ∀ α : Fin 9, d2q9Xi c α k * (d2q9Xi c α i * partialCoord i (f0 α) t r) =
          (d2q9Xi c α i * d2q9Xi c α k) * partialCoord i (f0 α) t r by intro α; ring]
      rw [sum_pull_partialCoord Finset.univ (fun α ↦ d2q9Xi c α i * d2q9Xi c α k) f0
        (fun α _ ↦ (hf0 α).of_le (by decide)) i t r]
      rw [partialCoord_eval_fn i (fun y ↦ by
        rw [d2q9Equilibrium_moment_two hc (pHat t y) (u t y) i k, mul_comm (pHat t y)]) r]
      have dp := (differentiableAt_spaceSlice (by decide) hp t r).const_mul
        (if i = k then (1 : ℝ) else 0)
      have du := (differentiableAt_spaceSlice (by decide) (contDiff_coord hu i) t r).mul
        (differentiableAt_spaceSlice (by decide) (contDiff_coord hu k) t r)
      rw [partialCoord_add i dp du,
        partialCoord_const_mul i _ (differentiableAt_spaceSlice (by decide) hp t r)]
    simp_rw [hi, Finset.sum_add_distrib]
    have hpk : (∑ i : Fin 2, (if i = k then 1 else 0) * partialCoord i pHat t r) =
        partialCoord k pHat t r := by fin_cases k <;> simp
    rw [hpk, add_comm]
  have htt : ∑ α : Fin 9, d2q9Xi c α k * timeDeriv (timeDeriv (f0 α)) t r =
      timeDeriv (timeDeriv (fun s y ↦ u s y k)) t r := by
    rw [sum_pull_timeDeriv Finset.univ (fun α ↦ d2q9Xi c α k) (fun α ↦ timeDeriv (f0 α))
      (fun α _ ↦ contDiff_timeDeriv (hf0 α)) t r]
    refine timeDeriv_eval_fn (fun s ↦ ?_) t
    rw [sum_pull_timeDeriv Finset.univ (fun α ↦ d2q9Xi c α k) f0
      (fun α _ ↦ (hf0 α).of_le (by decide)) s r]
    exact timeDeriv_eval_fn (fun τ ↦ d2q9Equilibrium_moment_one_coord hc (pHat τ r) (u τ r) k) s
  have h11 : ∑ α : Fin 9, d2q9Xi c α k * f1 α t r = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) (hf1_m1 t r)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h
    simpa only [mul_comm (d2q9Xi c _ k)] using h
  have h21 : ∑ α : Fin 9, d2q9Xi c α k * f2 α t r = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) (hf2_m1 t r)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h
    simpa only [mul_comm (d2q9Xi c _ k)] using h
  have hcol : ∑ α : Fin 9, d2q9Xi c α k * (-ω * f1 α t r - ω * δt * f2 α t r) = 0 := by
    simp_rw [show ∀ α, d2q9Xi c α k * (-ω * f1 α t r - ω * δt * f2 α t r) =
        (-ω) * (d2q9Xi c α k * f1 α t r) + (-ω * δt) * (d2q9Xi c α k * f2 α t r) by intro α; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, h11, h21]
    ring
  have hlhs : ∑ α : Fin 9, d2q9Xi c α k * transportOp c α (f0 α) t r =
      timeDeriv (fun s y ↦ u s y k) t r +
        (∑ i : Fin 2, partialCoord i (fun s y ↦ u s y i * u s y k) t r) +
        partialCoord k pHat t r := by
    simp_rw [transportOp_apply, mul_add, Finset.sum_add_distrib, hlhs_t, hlhs_s, add_assoc]
  rw [hlhs, hcol, ceQ_eq_moment hc pHat u hp hu t r k, htt, zero_add] at hsum
  exact hsum

/-- Navier–Stokes momentum identity, expanding `ceQ` in
`ce_momentum_identity` to isolate the viscous Laplacian `ν Δ u` and higher-order temporal
and compressible terms. -/
theorem ce_ns_identity {c δt ω : ℝ} (hc : c ≠ 0) (hω : ω ≠ 0)
    (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hp : ContDiff ℝ 2 (Function.uncurry pHat))
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (f1 f2 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf1 : ∀ α, ContDiff ℝ 1 (Function.uncurry (f1 α)))
    (hf1_m1 : ∀ s y, ∑ α : Fin 9, f1 α s y • d2q9Xi c α = 0)
    (hf2_m1 : ∀ s y, ∑ α : Fin 9, f2 α s y • d2q9Xi c α = 0)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) (rem : Fin 9 → ℝ)
    (hce : ∀ α : Fin 9,
      let f0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s y ↦ d2q9Equilibrium c (pHat s y) (u s y) α
      transportOp c α f0 t r +
        δt * (transportOp c α (f1 α) t r +
          (1 / 2 : ℝ) * spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) f0) t r +
          spaceDirDeriv (d2q9Xi c α) (timeDeriv f0) t r) =
        -ω * f1 α t r - ω * δt * f2 α t r + rem α) :
    let f0 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun α s y ↦ d2q9Equilibrium c (pHat s y) (u s y) α
    timeDeriv (fun s y ↦ u s y k) t r +
        (∑ i : Fin 2, partialCoord i (fun s y ↦ u s y i * u s y k) t r) +
        partialCoord k pHat t r - lbeViscosity c δt ω * laplacian2D (fun s y ↦ u s y k) t r =
      2 * lbeViscosity c δt ω * partialCoord k (div2D u) t r +
        (2 * lbeViscosity c δt ω / soundSpeed c ^ 2) *
          (partialCoord k (timeDeriv pHat) t r +
            ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r) +
        (δt / ω) * timeDeriv (timeDeriv (fun s y ↦ u s y k)) t r +
        ∑ α : Fin 9, d2q9Xi c α k *
          (rem α - δt * transportOp c α
            (fun s y ↦ f1 α s y + (1 / ω) * transportOp c α (f0 α) s y) t r) := by
  have hmom := ce_momentum_identity hc hω pHat u hp hu f1 f2 hf1 hf1_m1 hf2_m1 t r k rem hce
  rw [ceQ_apply] at hmom
  have hcs0 : soundSpeed c ≠ 0 := fun h ↦ soundSpeed_sq_ne_zero hc (by simp [h])
  have hmul : (lbeViscosity c δt ω / soundSpeed c ^ 2) *
      (soundSpeed c ^ 2 * (laplacian2D (fun s y ↦ u s y k) t r + 2 * partialCoord k (div2D u) t r) +
        2 * (partialCoord k (timeDeriv pHat) t r +
          ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r)) =
      lbeViscosity c δt ω * laplacian2D (fun s y ↦ u s y k) t r +
        2 * lbeViscosity c δt ω * partialCoord k (div2D u) t r +
        (2 * lbeViscosity c δt ω / soundSpeed c ^ 2) *
          (partialCoord k (timeDeriv pHat) t r +
            ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r) := by
    field_simp [hcs0]
  rw [hmul] at hmom
  linarith [hmom]

/-- Combined macroscopic Navier–Stokes error bounds (`\label{eq:ce-divergence}` and
`\label{eq:ce-final-macroscopic}`) under explicit low-Mach scaling bounds. -/
theorem ce_macroscopic_bounds {c δt ω : ℝ} (hc : c ≠ 0) (hω : ω ≠ 0)
    (pHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (remMass : ℝ) (remMom : Fin 2 → ℝ)
    (hmass : (1 / soundSpeed c ^ 2) * timeDeriv pHat t r + div2D u t r =
      (lbeViscosity c δt ω / soundSpeed c ^ 2) * ceP pHat u t r +
        (δt / (soundSpeed c ^ 2 * ω)) * timeDeriv (timeDeriv pHat) t r + remMass)
    (hns : ∀ k : Fin 2,
      timeDeriv (fun s y ↦ u s y k) t r +
          (∑ i : Fin 2, partialCoord i (fun s y ↦ u s y i * u s y k) t r) +
          partialCoord k pHat t r - lbeViscosity c δt ω * laplacian2D (fun s y ↦ u s y k) t r =
        2 * lbeViscosity c δt ω * partialCoord k (div2D u) t r +
          (2 * lbeViscosity c δt ω / soundSpeed c ^ 2) *
            (partialCoord k (timeDeriv pHat) t r +
              ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r) +
          (δt / ω) * timeDeriv (timeDeriv (fun s y ↦ u s y k)) t r + remMom k)
    {Ma Cp CP Cpp Cdiv CPi Cuu Crem δT κ εNL : ℝ}
    (hp_t : |timeDeriv pHat t r| ≤ Cp * Ma ^ 2 * |δt|)
    (hP : |ceP pHat u t r| ≤ CP * Ma ^ 2)
    (hp_tt : |timeDeriv (timeDeriv pHat) t r| ≤ Cpp * Ma ^ 2)
    (hdiv_grad : ∀ k : Fin 2, |partialCoord k (div2D u) t r| ≤ Cdiv * Ma ^ 2)
    (hPi_t : ∀ k : Fin 2, |partialCoord k (timeDeriv pHat) t r +
        ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r| ≤
      CPi * Ma ^ 2)
    (hu_tt : ∀ k : Fin 2, |timeDeriv (timeDeriv (fun s y ↦ u s y k)) t r| ≤ Cuu * Ma ^ 2)
    (hrem_mass : |remMass| ≤ Crem * (δt ^ 2 + |δT| ^ κ + εNL))
    (hrem_mom : ∀ k : Fin 2, |remMom k| ≤ Crem * (δt ^ 2 + |δT| ^ κ + εNL)) :
    (|div2D u t r| ≤
      (Cp / soundSpeed c ^ 2 + |1 / ω - 1 / 2| * CP + Cpp / (soundSpeed c ^ 2 * |ω|)) *
          (Ma ^ 2 * |δt|) +
        Crem * (δt ^ 2 + |δT| ^ κ + εNL)) ∧
    (∀ k : Fin 2,
      |timeDeriv (fun s y ↦ u s y k) t r +
          (∑ i : Fin 2, partialCoord i (fun s y ↦ u s y i * u s y k) t r) +
          partialCoord k pHat t r - lbeViscosity c δt ω * laplacian2D (fun s y ↦ u s y k) t r| ≤
        (2 * soundSpeed c ^ 2 * |1 / ω - 1 / 2| * Cdiv +
            2 * |1 / ω - 1 / 2| * CPi + Cuu / |ω|) * (Ma ^ 2 * |δt|) +
          Crem * (δt ^ 2 + |δT| ^ κ + εNL)) := by
  refine ⟨ce_divergence_bound hc hω pHat u t r remMass hmass hp_t hP hp_tt hrem_mass, fun k ↦ ?_⟩
  have hvisc : lbeViscosity c δt ω = soundSpeed c ^ 2 * δt * (1 / ω - 1 / 2) :=
    lbeViscosity_def c δt ω
  have hvisc_div : 2 * lbeViscosity c δt ω / soundSpeed c ^ 2 = 2 * δt * (1 / ω - 1 / 2) := by
    rw [hvisc]
    have hcs0 : soundSpeed c ≠ 0 := fun h ↦ soundSpeed_sq_ne_zero hc (by simp [h])
    field_simp [hcs0]
  have h1 : |2 * lbeViscosity c δt ω * partialCoord k (div2D u) t r| ≤
      (2 * soundSpeed c ^ 2 * |1 / ω - 1 / 2| * Cdiv) * (Ma ^ 2 * |δt|) := by
    rw [hvisc, show 2 * (soundSpeed c ^ 2 * δt * (1 / ω - 1 / 2)) * partialCoord k (div2D u) t r =
        (2 * soundSpeed c ^ 2 * (1 / ω - 1 / 2)) * δt * partialCoord k (div2D u) t r by ring,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (soundSpeed_sq_pos hc)]
    calc 2 * soundSpeed c ^ 2 * |1 / ω - 1 / 2| * |δt| * |partialCoord k (div2D u) t r| ≤
          2 * soundSpeed c ^ 2 * |1 / ω - 1 / 2| * |δt| * (Cdiv * Ma ^ 2) :=
          mul_le_mul_of_nonneg_left (hdiv_grad k)
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (soundSpeed_sq_pos hc).le)
              (abs_nonneg _)) (abs_nonneg _))
      _ = (2 * soundSpeed c ^ 2 * |1 / ω - 1 / 2| * Cdiv) * (Ma ^ 2 * |δt|) := by ring
  have h2 : |(2 * lbeViscosity c δt ω / soundSpeed c ^ 2) *
      (partialCoord k (timeDeriv pHat) t r +
        ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r)| ≤
      (2 * |1 / ω - 1 / 2| * CPi) * (Ma ^ 2 * |δt|) := by
    rw [hvisc_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |δt| * |1 / ω - 1 / 2| *
          |partialCoord k (timeDeriv pHat) t r +
            ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r| ≤
          2 * |δt| * |1 / ω - 1 / 2| * (CPi * Ma ^ 2) :=
          mul_le_mul_of_nonneg_left (hPi_t k)
            (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _))
      _ = (2 * |1 / ω - 1 / 2| * CPi) * (Ma ^ 2 * |δt|) := by ring
  have h3 : |(δt / ω) * timeDeriv (timeDeriv (fun s y ↦ u s y k)) t r| ≤
      (Cuu / |ω|) * (Ma ^ 2 * |δt|) := by
    rw [abs_mul, abs_div]
    calc |δt| / |ω| * |timeDeriv (timeDeriv (fun s y ↦ u s y k)) t r| ≤
          |δt| / |ω| * (Cuu * Ma ^ 2) :=
          mul_le_mul_of_nonneg_left (hu_tt k) (div_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (Cuu / |ω|) * (Ma ^ 2 * |δt|) := by ring
  rw [hns k]
  calc |2 * lbeViscosity c δt ω * partialCoord k (div2D u) t r +
          (2 * lbeViscosity c δt ω / soundSpeed c ^ 2) *
            (partialCoord k (timeDeriv pHat) t r +
              ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r) +
          (δt / ω) * timeDeriv (timeDeriv (fun s y ↦ u s y k)) t r + remMom k| ≤
        |2 * lbeViscosity c δt ω * partialCoord k (div2D u) t r| +
          |(2 * lbeViscosity c δt ω / soundSpeed c ^ 2) *
            (partialCoord k (timeDeriv pHat) t r +
              ∑ i : Fin 2, partialCoord i (timeDeriv (fun s y ↦ u s y i * u s y k)) t r)| +
          |(δt / ω) * timeDeriv (timeDeriv (fun s y ↦ u s y k)) t r| + |remMom k| :=
        abs_add4_le _ _ _ _
    _ ≤ _ := by linarith [h1, h2, h3, hrem_mom k]

/-! ### Modified-equations comparison -/

/-- Exact discrepancy `δ_t / ω - ν / c_s² = δ_t / 2` between the `∂_t² u` coefficients in
the residual-driven momentum equation and the primitive LBE modified
equation. -/
theorem temporalCoeff_momentum_diff {c : ℝ} (hc : c ≠ 0) (δt : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    δt / ω - lbeViscosity c δt ω / soundSpeed c ^ 2 = δt / 2 := by
  rw [lbeViscosity_def]
  have hcs0 : soundSpeed c ≠ 0 := fun h ↦ soundSpeed_sq_ne_zero hc (by simp [h])
  field_simp [hcs0, hω]
  ring

/-- For `δ_t ≠ 0`, `c ≠ 0`, `ω ≠ 0`, the `∂_t² u` coefficients in `\label{eq:ce-NS}` and
`\label{eq:ce-momentum-lbe}` never coincide. -/
theorem temporalCoeff_momentum_ne {c δt ω : ℝ} (hc : c ≠ 0) (hδt : δt ≠ 0) (hω : ω ≠ 0) :
    δt / ω ≠ lbeViscosity c δt ω / soundSpeed c ^ 2 := by
  intro h
  have hd := temporalCoeff_momentum_diff hc δt hω
  rw [h, sub_self] at hd
  exact hδt (by linarith)

/-- Exact discrepancy `δ_t / (c_s² ω) - ν / c_s⁴ = δ_t / (2 c_s²)` between the `∂_t² p̂`
coefficients in the residual-driven continuity equation and the primitive
LBE modified equation. -/
theorem temporalCoeff_mass_diff {c : ℝ} (hc : c ≠ 0) (δt : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    δt / (soundSpeed c ^ 2 * ω) - lbeViscosity c δt ω / soundSpeed c ^ 4 =
      δt / (2 * soundSpeed c ^ 2) := by
  rw [lbeViscosity_def]
  have hcs0 : soundSpeed c ≠ 0 := fun h ↦ soundSpeed_sq_ne_zero hc (by simp [h])
  field_simp [hcs0, hω]
  ring

/-- For `δ_t ≠ 0`, `c ≠ 0`, `ω ≠ 0`, the `∂_t² p̂` coefficients in `\label{eq:ce-mass}` and
`\label{eq:ce-mass-lbe}` never coincide. -/
theorem temporalCoeff_mass_ne {c δt ω : ℝ} (hc : c ≠ 0) (hδt : δt ≠ 0) (hω : ω ≠ 0) :
    δt / (soundSpeed c ^ 2 * ω) ≠ lbeViscosity c δt ω / soundSpeed c ^ 4 := by
  intro h
  have hd := temporalCoeff_mass_diff hc δt hω
  rw [h, sub_self] at hd
  have hden : 2 * soundSpeed c ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (soundSpeed_sq_ne_zero hc)
  exact hδt (by simpa [hden] using hd.symm)

end Papers.arxiv_2611_22078
