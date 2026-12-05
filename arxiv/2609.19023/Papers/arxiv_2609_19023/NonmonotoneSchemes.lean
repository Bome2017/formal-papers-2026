module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Pointwise
   Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes",
   arXiv:2609.19023 (v1), https://arxiv.org/abs/2609.19023. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19023.Defs
public import Papers.arxiv_2609_19023.HomogeneousODE
public import Papers.arxiv_2609_19023.MaximumPrinciples

/-!
# Large-Step Loss of Pointwise Monotonicity for Higher-Order and Auxiliary-Variable Schemes

Formalization of Sections 4.1.4, 4.2.4, 4.3, and 4.4 of Pansheng Li and Dongling Wang,
*Pointwise Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable
Schemes* (`arXiv:2609.19023`, `V8.tex`), proved under standard Lean axioms.

## Main declarations

* `discreteConvexDeriv`, `IsCSmodCNStep`, `csmodcnHomRel`, `csmodcnHomNext`,
  `csmodcn_large_step_nonmonotone`: second-order Crank--Nicolson/Adams--Bashforth convex
  splitting scheme (`CS-modCN`, Equations (4.13)–(4.19)) and Theorem 4.4 showing that for all
  sufficiently large steps $\tau$ after an exact increasing starter, $u^3 < u^2$ on
  $\overline{\Omega}$.
* `IsStabCNABStep`, `stabCNABHomNext`, `tauStarStab`, `stab_cnab_large_step_nonmonotone`:
  second-order stabilized Crank--Nicolson/Adams--Bashforth scheme (`stab-CN/AB`,
  Equations (4.26)–(4.33)) and Theorem 4.7 showing $u^2 < u^1$ whenever
  $\tau > \tau_{*,\mathrm{stab}}(u_0, \varepsilon)$.
* `ieqQ`, `ieqH`, `ieqTheta`, `IsIEQStep`, `ieqHomNext`, `tauStarIEQ`,
  `ieq_large_step_nonmonotone`: invariant energy quadratization scheme (`IEQ`,
  Equations (4.34)–(4.39)) and Theorem 4.8 showing $u^1 > 1$, $\vartheta_2 > 0$, and $u^2 < u^1$
  whenever $\tau > \tau_{*,\mathrm{IEQ}}(u_0, \varepsilon, C_{\mathrm{IEQ}})$.
* `savSField`, `savS`, `savThetaField`, `savTheta`, `IsSAVStep`, `savHomNext`, `tauStarSAV`,
  `sav_large_step_nonmonotone`: scalar auxiliary variable scheme (`SAV`,
  Equations (4.40)–(4.45)) and Theorem 4.9 showing $u^1 > 1$, $\theta_2 > 0$, and $u^2 < u^1$
  whenever $\tau > \tau_{*,\mathrm{SAV}}(u_0, \varepsilon, C_0, |\Omega|)$.
-/

namespace Papers.arxiv_2609_19023

open Filter Topology MeasureTheory TauCeti

public section

/-! ### Spatially Homogeneous Helpers -/

/-- Any constant value $u_0 \in (0, 1)$ defines an admissible initial datum in
$\mathcal{A}_\varepsilon^+$ for every $\varepsilon > 0$ and every `DomainSetting d`. -/
theorem admissiblePos_const {d : ℕ} {ε u₀ : ℝ} (hε : 0 < ε) (B : DomainSetting d)
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    AdmissiblePos ε B (fun _ : EuclidSpace d ↦ u₀) := by
  refine ⟨isBoundaryCompatible_const B u₀, fun _ _ ↦ ⟨hu₀.1, hu₀.2.le⟩, fun x _ ↦ ?_⟩
  simp only [allenCahnResidual_apply, laplacianE_const, zero_add]
  have h1 : 0 < 1 / ε ^ 2 := one_div_pos.mpr (sq_pos_of_pos hε)
  have h2 : 0 ≤ u₀ - u₀ ^ 3 := by
    rw [show u₀ - u₀ ^ 3 = u₀ * (1 - u₀) * (1 + u₀) by ring]
    have ha : 0 < u₀ := hu₀.1
    have hb : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
    have hc : 0 < 1 + u₀ := by linarith
    positivity
  exact mul_nonneg h1.le h2

/-! ### 1. Second-Order Convex Splitting Scheme (`CS-modCN`, Section 4.1.4) -/

/-- Discrete derivative of the convex quartic part $F_c(u) = \frac{1}{4} u^4$,
$DF_c(a, b) = \frac{1}{4}(a + b)(a^2 + b^2)$ (Equation (4.13)). -/
@[expose] noncomputable def discreteConvexDeriv (a b : ℝ) : ℝ :=
  (a + b) * (a ^ 2 + b ^ 2) / 4

@[simp]
theorem discreteConvexDeriv_apply (a b : ℝ) :
    discreteConvexDeriv a b = (a + b) * (a ^ 2 + b ^ 2) / 4 :=
  rfl

theorem discreteConvexDeriv_self (a : ℝ) :
    discreteConvexDeriv a a = a ^ 3 := by
  simp only [discreteConvexDeriv_apply]; ring

theorem discreteConvexDeriv_comm (a b : ℝ) :
    discreteConvexDeriv a b = discreteConvexDeriv b a := by
  simp only [discreteConvexDeriv_apply]; ring

theorem discreteConvexDeriv_sub_eq (a b : ℝ) :
    (a - b) * discreteConvexDeriv a b = (1 / 4 : ℝ) * (a ^ 4 - b ^ 4) := by
  simp only [discreteConvexDeriv_apply]; ring

/-- For every fixed second argument $b \in \mathbb{R}$, $a \mapsto DF_c(a, b)$ is strictly
increasing on $\mathbb{R}$. -/
theorem discreteConvexDeriv_strictMono_left (b : ℝ) :
    StrictMono (fun a ↦ discreteConvexDeriv a b) := by
  intro a₁ a₂ hlt
  have hdiff : discreteConvexDeriv a₂ b - discreteConvexDeriv a₁ b =
      (a₂ - a₁) * ((a₂ + a₁ + b) ^ 2 + a₂ ^ 2 + a₁ ^ 2 + b ^ 2) / 8 := by
    simp only [discreteConvexDeriv_apply]; ring
  have hpos_sq : 0 < (a₂ + a₁ + b) ^ 2 + a₂ ^ 2 + a₁ ^ 2 + b ^ 2 := by
    have h1 : 0 ≤ (a₂ + a₁ + b) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ b ^ 2 := sq_nonneg _
    have h3 : 0 < a₂ ^ 2 + a₁ ^ 2 := by
      by_cases ha : a₁ = 0
      · subst ha; positivity
      · linarith [sq_pos_of_ne_zero ha, sq_nonneg a₂]
    linarith
  have hsub : 0 < a₂ - a₁ := sub_pos.mpr hlt
  have hprod : 0 < (a₂ - a₁) * ((a₂ + a₁ + b) ^ 2 + a₂ ^ 2 + a₁ ^ 2 + b ^ 2) / 8 := by
    positivity
  linarith

/-- One step of the second-order Crank--Nicolson/Adams--Bashforth convex splitting scheme
(`CS-modCN`, Equation (4.14)). -/
@[expose] noncomputable def IsCSmodCNStep {d : ℕ} (ε τ : ℝ) (B : DomainSetting d)
    (u_prev u_curr u_next : EuclidSpace d → ℝ) : Prop :=
  IsBoundaryCompatible B u_next ∧
  ∀ x ∈ B.closedDomain,
    (u_next x - u_curr x) / τ =
      laplacianE (fun y ↦ (u_next y + u_curr y) / 2) x +
        (1 / ε ^ 2) * ((3 / 2 : ℝ) * u_curr x - (1 / 2 : ℝ) * u_prev x -
          discreteConvexDeriv (u_next x) (u_curr x))

/-- Scalar homogeneous `CS-modCN` update relation
$DF_c(v, a) + \frac{\varepsilon^2}{\tau}(v - a) = \frac{3}{2} a - \frac{1}{2} b$
(Equation (4.16)). -/
@[expose] def csmodcnHomRel (ε τ a b v : ℝ) : Prop :=
  discreteConvexDeriv v a + (ε ^ 2 / τ) * (v - a) = (3 / 2 : ℝ) * a - (1 / 2 : ℝ) * b

private theorem csmodcnHom_strictMono {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (a : ℝ) :
    StrictMono (fun v ↦ discreteConvexDeriv v a + (ε ^ 2 / τ) * (v - a)) := by
  intro v₁ v₂ hlt
  have h1 := discreteConvexDeriv_strictMono_left a hlt
  have h2 : (ε ^ 2 / τ) * (v₁ - a) < (ε ^ 2 / τ) * (v₂ - a) :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos (sq_pos_of_pos hε) hτ)
  linarith

/-- Existence and uniqueness of the scalar homogeneous `CS-modCN` update for all
$\varepsilon > 0$, $\tau > 0$, and $a, b \in \mathbb{R}$. -/
theorem exists_unique_csmodcnHomRel {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (a b : ℝ) :
    ∃! v : ℝ, csmodcnHomRel ε τ a b v := by
  let Φ : ℝ → ℝ := fun v ↦ discreteConvexDeriv v a + (ε ^ 2 / τ) * (v - a)
  let y : ℝ := (3 / 2 : ℝ) * a - (1 / 2 : ℝ) * b
  have hmono : StrictMono Φ := csmodcnHom_strictMono hε hτ a
  have hcont : Continuous Φ := by dsimp [Φ, discreteConvexDeriv]; fun_prop
  let c : ℝ := ε ^ 2 / τ
  have hc : 0 < c := div_pos (sq_pos_of_pos hε) hτ
  let M : ℝ := |y| + |a ^ 3 / 4| + 1
  let vlo : ℝ := min 0 (a - M / c)
  let vhi : ℝ := max 0 (a + M / c)
  have hvlo_le : vlo ≤ 0 := min_le_left _ _
  have hvhi_ge : 0 ≤ vhi := le_max_left _ _
  have hpoly (v : ℝ) : discreteConvexDeriv v a - a ^ 3 / 4 =
      v * ((v + a / 2) ^ 2 + (3 / 4 : ℝ) * a ^ 2) / 4 := by
    simp only [discreteConvexDeriv_apply]; ring
  have hy_lo : Φ vlo ≤ y := by
    have hq : 0 ≤ (vlo + a / 2) ^ 2 + (3 / 4 : ℝ) * a ^ 2 := by positivity
    have hnp : vlo * ((vlo + a / 2) ^ 2 + (3 / 4 : ℝ) * a ^ 2) / 4 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hvlo_le hq; linarith
    have h2 : c * (vlo - a) ≤ -M := by
      have hvlo_le_sub : vlo ≤ a - M / c := min_le_right _ _
      have hvlo_sub : vlo - a ≤ -M / c := by
        rw [neg_div]
        linarith
      calc c * (vlo - a) ≤ c * (-M / c) := mul_le_mul_of_nonneg_left hvlo_sub hc.le
        _ = -M := mul_div_cancel₀ _ hc.ne'
    have hp := hpoly vlo
    dsimp [vlo, Φ, M] at h2 hp ⊢
    linarith [le_abs_self (a ^ 3 / 4), neg_abs_le y]
  have hy_hi : y ≤ Φ vhi := by
    have hnn : 0 ≤ vhi * ((vhi + a / 2) ^ 2 + (3 / 4 : ℝ) * a ^ 2) / 4 := by
      have : 0 ≤ (vhi + a / 2) ^ 2 + (3 / 4 : ℝ) * a ^ 2 := by positivity
      positivity
    have h2 : M ≤ c * (vhi - a) := by
      have hvhi_sub : M / c ≤ vhi - a := by
        dsimp only [vhi]
        linarith [le_max_right (0 : ℝ) (a + M / c)]
      calc M = c * (M / c) := (mul_div_cancel₀ _ hc.ne').symm
        _ ≤ c * (vhi - a) := mul_le_mul_of_nonneg_left hvhi_sub hc.le
    have hp := hpoly vhi
    dsimp [vhi, Φ, M] at h2 hp ⊢
    linarith [neg_abs_le (a ^ 3 / 4), le_abs_self y]
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc (hvlo_le.trans hvhi_ge) hcont.continuousOn
    ⟨hy_lo, hy_hi⟩
  exact ⟨v, hv, fun w hw ↦ hmono.injective (hw.trans hv.symm)⟩

/-- Unique scalar homogeneous `CS-modCN` update
$v = \mathrm{csmodcnHomNext}(\varepsilon, \tau, a, b)$ solving Equation (4.16). -/
noncomputable def csmodcnHomNext (ε τ a b : ℝ) : ℝ :=
  if h : 0 < ε ∧ 0 < τ then
    Classical.choose (exists_unique_csmodcnHomRel h.1 h.2 a b).exists
  else
    0

@[simp]
theorem csmodcnHomRel_csmodcnHomNext {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (a b : ℝ) :
    csmodcnHomRel ε τ a b (csmodcnHomNext ε τ a b) := by
  unfold csmodcnHomNext
  split_ifs with h
  · exact Classical.choose_spec (exists_unique_csmodcnHomRel h.1 h.2 a b).exists
  · exact absurd ⟨hε, hτ⟩ h

theorem csmodcnHomNext_eq_of_rel {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) {a b v : ℝ}
    (hv : csmodcnHomRel ε τ a b v) :
    csmodcnHomNext ε τ a b = v :=
  (csmodcnHom_strictMono hε hτ a).injective
    ((csmodcnHomRel_csmodcnHomNext hε hτ a b).trans hv.symm)

/-- Constant states solving `csmodcnHomRel` satisfy the full spatial `CS-modCN` step
(Equation (4.14)). -/
theorem isCSmodCNStep_const {d : ℕ} {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (B : DomainSetting d)
    {a b v : ℝ} (hv : csmodcnHomRel ε τ a b v) :
    IsCSmodCNStep ε τ B (fun _ : EuclidSpace d ↦ b) (fun _ : EuclidSpace d ↦ a)
      (fun _ : EuclidSpace d ↦ v) := by
  refine ⟨isBoundaryCompatible_const B v, fun x _ ↦ ?_⟩
  rw [show (fun y : EuclidSpace d ↦ (v + a) / 2) = fun _ ↦ (v + a) / 2 from rfl,
    laplacianE_const, zero_add]
  dsimp only
  have hrel : (discreteConvexDeriv v a + (ε ^ 2 / τ) * (v - a)) * τ =
      ((3 / 2 : ℝ) * a - (1 / 2 : ℝ) * b) * τ := congrArg (· * τ) hv
  rw [add_mul, mul_right_comm (ε ^ 2 / τ), div_mul_cancel₀ _ hτ.ne'] at hrel
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  rw [one_div, inv_mul_eq_div, div_eq_div_iff hτ.ne' hε2]
  linarith

private theorem exists_csmodcn_limit_root {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ U ∈ Set.Ioo (1 : ℝ) 2, discreteConvexDeriv U 1 = (3 - u₀) / 2 := by
  have hcont : Continuous (fun v : ℝ ↦ discreteConvexDeriv v 1) := by
    dsimp [discreteConvexDeriv]; fun_prop
  have h1 : discreteConvexDeriv 1 1 < (3 - u₀) / 2 := by
    rw [discreteConvexDeriv_self]; linarith [hu₀.2]
  have h2 : (3 - u₀) / 2 < discreteConvexDeriv 2 1 := by
    have : discreteConvexDeriv 2 1 = 15 / 4 := by simp [discreteConvexDeriv]; norm_num
    linarith [hu₀.1]
  exact intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn ⟨h1, h2⟩

private theorem tendsto_csmodcnHomNext_limit {ε u₀ U : ℝ} (hε : 0 < ε)
    (hU : discreteConvexDeriv U 1 = (3 - u₀) / 2)
    {u₁ : ℝ → ℝ} (hu₁ : Tendsto u₁ atTop (nhds 1)) :
    Tendsto (fun τ ↦ csmodcnHomNext ε τ (u₁ τ) u₀) atTop (nhds U) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hmonoLim := discreteConvexDeriv_strictMono_left 1
  have hlt_lo : discreteConvexDeriv (U - δ / 2) 1 < (3 - u₀) / 2 := by
    rw [← hU]; exact hmonoLim (by linarith)
  have hlt_hi : (3 - u₀) / 2 < discreteConvexDeriv (U + δ / 2) 1 := by
    rw [← hU]; exact hmonoLim (by linarith)
  let lhs : ℝ → ℝ → ℝ := fun v τ ↦
    discreteConvexDeriv v (u₁ τ) + (ε ^ 2 / τ) * (v - u₁ τ)
  let rhs : ℝ → ℝ := fun τ ↦ (3 / 2 : ℝ) * u₁ τ - (1 / 2 : ℝ) * u₀
  have hlhs_tendsto (v : ℝ) : Tendsto (lhs v) atTop (nhds (discreteConvexDeriv v 1)) := by
    have hcont : Continuous (fun a : ℝ ↦ discreteConvexDeriv v a) := by
      dsimp [discreteConvexDeriv]; fun_prop
    have hc2 : Tendsto (fun τ ↦ (ε ^ 2 / τ) * (v - u₁ τ)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul (tendsto_const_nhds.sub hu₁)
    simpa [lhs] using ((hcont.tendsto 1).comp hu₁).add hc2
  have hrhs_tendsto : Tendsto rhs atTop (nhds ((3 - u₀) / 2)) := by
    have h1 : Tendsto rhs atTop (nhds ((3 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * u₀)) :=
      (tendsto_const_nhds.mul hu₁).sub tendsto_const_nhds
    rwa [show (3 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * u₀ = (3 - u₀) / 2 by ring] at h1
  have hev := ((hlhs_tendsto (U - δ / 2)).eventually_lt hrhs_tendsto hlt_lo).and
    ((hrhs_tendsto.eventually_lt (hlhs_tendsto (U + δ / 2)) hlt_hi).and (eventually_gt_atTop 0))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun τ hτ ↦ ?_⟩
  obtain ⟨hlo, hhi, hτpos⟩ := hN τ hτ
  have hrel : lhs (csmodcnHomNext ε τ (u₁ τ) u₀) τ = rhs τ :=
    csmodcnHomRel_csmodcnHomNext hε hτpos (u₁ τ) u₀
  have hmonoτ := csmodcnHom_strictMono hε hτpos (u₁ τ)
  have hgt : U - δ / 2 < csmodcnHomNext ε τ (u₁ τ) u₀ := by
    by_contra! hle
    have := hmonoτ.monotone hle
    dsimp only [lhs, rhs] at hlo hrel this
    linarith
  have hlt : csmodcnHomNext ε τ (u₁ τ) u₀ < U + δ / 2 := by
    by_contra! hge
    have := hmonoτ.monotone hge
    dsimp only [lhs, rhs] at hhi hrel this
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem 4.4 (`thm:CSmodCN-nonmonotone`)**: For any $\varepsilon > 0$, any periodic or
homogeneous Neumann domain $B$, and any $u_0 \in (0, 1)$, the constant datum $u^0 \equiv u_0$ is
admissible in $\mathcal{A}_\varepsilon^+$, and with the exact increasing starter
$u^1(\tau) = u(\tau)$ generated by the homogeneous Allen--Cahn flow, for all sufficiently large
time steps $\tau$, the `CS-modCN` iterates satisfy $u^3(x) < u^2(x)$ for every
$x \in \overline{\Omega}$. -/
theorem csmodcn_large_step_nonmonotone {d : ℕ} {ε u₀ : ℝ} (hε : 0 < ε) (B : DomainSetting d)
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    AdmissiblePos ε B (fun _ : EuclidSpace d ↦ u₀) ∧
    ∀ᶠ τ in atTop,
      let u₁ := exactHomogeneousSol ε u₀ τ
      let u₂ := csmodcnHomNext ε τ u₁ u₀
      let u₃ := csmodcnHomNext ε τ u₂ u₁
      IsCSmodCNStep ε τ B (fun _ ↦ u₀) (fun _ ↦ u₁) (fun _ ↦ u₂) ∧
      IsCSmodCNStep ε τ B (fun _ ↦ u₁) (fun _ ↦ u₂) (fun _ ↦ u₃) ∧
      u₃ < u₂ ∧
      ∀ x ∈ B.closedDomain, (fun _ : EuclidSpace d ↦ u₃) x < (fun _ : EuclidSpace d ↦ u₂) x := by
  refine ⟨admissiblePos_const hε B hu₀, ?_⟩
  obtain ⟨U, hUmem, hUeq⟩ := exists_csmodcn_limit_root hu₀
  have hu₁_lim := exactHomogeneousSol_tendsto_one hε hu₀.1 hu₀.2
  have hu₂_lim := tendsto_csmodcnHomNext_limit hε hUeq hu₁_lim
  let gap : ℝ → ℝ := fun τ ↦
    let u₁ := exactHomogeneousSol ε u₀ τ
    let u₂ := csmodcnHomNext ε τ u₁ u₀
    u₂ ^ 3 - ((3 / 2 : ℝ) * u₂ - (1 / 2 : ℝ) * u₁)
  have hgap_lim : Tendsto gap atTop (nhds (U ^ 3 - ((3 / 2 : ℝ) * U - (1 / 2 : ℝ) * 1))) :=
    (hu₂_lim.pow 3).sub
      ((tendsto_const_nhds.mul hu₂_lim).sub (tendsto_const_nhds.mul hu₁_lim))
  have hU_gap_pos : 0 < U ^ 3 - ((3 / 2 : ℝ) * U - (1 / 2 : ℝ) * 1) := by
    rw [show U ^ 3 - ((3 / 2 : ℝ) * U - (1 / 2 : ℝ) * 1) =
        (1 / 2 : ℝ) * (U - 1) * (2 * U ^ 2 + 2 * U - 1) by ring]
    have hU1 : 0 < U - 1 := sub_pos.mpr hUmem.1
    have hU2 : 0 < 2 * U ^ 2 + 2 * U - 1 := by nlinarith [hUmem.1]
    positivity
  filter_upwards [eventually_gt_atTop 0,
    tendsto_const_nhds.eventually_lt hgap_lim hU_gap_pos] with τ hτ hgap
  dsimp only
  set u₁ := exactHomogeneousSol ε u₀ τ
  set u₂ := csmodcnHomNext ε τ u₁ u₀
  set u₃ := csmodcnHomNext ε τ u₂ u₁
  have hlt32 : u₃ < u₂ := by
    by_contra! hge
    have hle := (csmodcnHom_strictMono hε hτ u₂).monotone hge
    have hrel3 := csmodcnHomRel_csmodcnHomNext hε hτ u₂ u₁
    have hrel2 : discreteConvexDeriv u₂ u₂ + (ε ^ 2 / τ) * (u₂ - u₂) = u₂ ^ 3 := by
      rw [discreteConvexDeriv_self, sub_self, mul_zero, add_zero]
    dsimp only [gap, csmodcnHomRel] at hgap hrel3
    linarith
  exact ⟨isCSmodCNStep_const hε hτ B (csmodcnHomRel_csmodcnHomNext hε hτ u₁ u₀),
    isCSmodCNStep_const hε hτ B (csmodcnHomRel_csmodcnHomNext hε hτ u₂ u₁),
    hlt32, fun _ _ ↦ hlt32⟩

/-! ### 2. Second-Order Stabilized CN/AB Scheme (`stab-CN/AB`, Section 4.2.4) -/

/-- One step of the second-order stabilized Crank--Nicolson/Adams--Bashforth scheme
(`stab-CN/AB`, Equation (4.26)). -/
@[expose] noncomputable def IsStabCNABStep {d : ℕ} (ε τ S : ℝ) (B : DomainSetting d)
    (u_prev u_curr u_next : EuclidSpace d → ℝ) : Prop :=
  IsBoundaryCompatible B u_next ∧
  ∀ x ∈ B.closedDomain,
    (u_next x - u_curr x) / τ =
      laplacianE (fun y ↦ (u_next y + u_curr y) / 2) x -
        (S * τ / ε ^ 2) * (u_next x - u_curr x) -
        (1 / ε ^ 2) * ((3 / 2 : ℝ) * allenCahnReaction (u_curr x) -
          (1 / 2 : ℝ) * allenCahnReaction (u_prev x))

/-- Scalar homogeneous `stab-CN/AB` update formula (Equation (4.29)). -/
@[expose] noncomputable def stabCNABHomNext (ε τ S a b : ℝ) : ℝ :=
  a - (τ / (ε ^ 2 + S * τ ^ 2)) *
    ((3 / 2 : ℝ) * allenCahnReaction a - (1 / 2 : ℝ) * allenCahnReaction b)

@[simp]
theorem stabCNABHomNext_apply (ε τ S a b : ℝ) :
    stabCNABHomNext ε τ S a b =
      a - (τ / (ε ^ 2 + S * τ ^ 2)) *
        ((3 / 2 : ℝ) * allenCahnReaction a - (1 / 2 : ℝ) * allenCahnReaction b) :=
  rfl

/-- Constant iterates updated by `stabCNABHomNext` satisfy the spatial `stab-CN/AB` step
(Equation (4.26)). -/
theorem isStabCNABStep_const {d : ℕ} {ε τ S : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hS : 0 ≤ S)
    (B : DomainSetting d) (a b : ℝ) :
    IsStabCNABStep ε τ S B (fun _ : EuclidSpace d ↦ b) (fun _ : EuclidSpace d ↦ a)
      (fun _ : EuclidSpace d ↦ stabCNABHomNext ε τ S a b) := by
  refine ⟨isBoundaryCompatible_const B _, fun x _ ↦ ?_⟩
  rw [show (fun y : EuclidSpace d ↦ (stabCNABHomNext ε τ S a b + a) / 2) =
      fun _ ↦ (stabCNABHomNext ε τ S a b + a) / 2 from rfl, laplacianE_const, zero_sub]
  have hden : ε ^ 2 + S * τ ^ 2 ≠ 0 := by positivity
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  simp only [stabCNABHomNext_apply]
  set R := (3 / 2 : ℝ) * allenCahnReaction a - (1 / 2 : ℝ) * allenCahnReaction b
  have hlhs : (a - τ / (ε ^ 2 + S * τ ^ 2) * R - a) / τ = -(R / (ε ^ 2 + S * τ ^ 2)) := by
    rw [sub_sub_cancel_left, neg_div, div_mul_eq_mul_div, div_div, mul_comm (ε ^ 2 + S * τ ^ 2) τ,
      mul_div_mul_left _ _ hτ.ne']
  rw [hlhs]
  have hrhs1 : S * τ / ε ^ 2 * (τ / (ε ^ 2 + S * τ ^ 2) * R) =
      (S * τ ^ 2 * R) / (ε ^ 2 * (ε ^ 2 + S * τ ^ 2)) := by
    field_simp [hε2, hden]
  have hrhs2 : R / ε ^ 2 = ((ε ^ 2 + S * τ ^ 2) * R) / (ε ^ 2 * (ε ^ 2 + S * τ ^ 2)) := by
    rw [mul_comm (ε ^ 2) (ε ^ 2 + S * τ ^ 2), mul_div_mul_left _ _ hden]
  have hrhs : -(S * τ / ε ^ 2 * (a - τ / (ε ^ 2 + S * τ ^ 2) * R - a)) - 1 / ε ^ 2 * R =
      (S * τ ^ 2 * R - (ε ^ 2 + S * τ ^ 2) * R) / (ε ^ 2 * (ε ^ 2 + S * τ ^ 2)) := by
    rw [sub_sub_cancel_left, mul_neg, neg_neg, one_div, inv_mul_eq_div, hrhs1, hrhs2, ← sub_div]
  rw [hrhs, ← neg_div, div_eq_div_iff hden (mul_ne_zero hε2 hden)]
  ring

/-- Explicit large-step threshold $\tau_{*,\mathrm{stab}}(u_0, \varepsilon) :=
\frac{\varepsilon^2}{2}\log\bigl(\frac{3}{u_0^3}\bigr)$ (Equation (4.32)). -/
noncomputable def tauStarStab (u₀ ε : ℝ) : ℝ :=
  (ε ^ 2 / 2) * Real.log (3 / u₀ ^ 3)

theorem tauStarStab_pos {u₀ ε : ℝ} (hε : 0 < ε) (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < tauStarStab u₀ ε := by
  have hu3 : u₀ ^ 3 < 1 := pow_lt_one₀ hu₀.1.le hu₀.2 three_ne_zero
  have hlog : 0 < Real.log (3 / u₀ ^ 3) :=
    Real.log_pos (by rw [one_lt_div (pow_pos hu₀.1 3)]; linarith)
  unfold tauStarStab; positivity

/-- **Theorem 4.7 (`thm:stab-CNAB-nonmonotone`)**: For any $\varepsilon > 0$, any stabilization
parameter $S \ge 0$, any $u_0 \in (0, 1)$, and every
$\tau > \tau_{*,\mathrm{stab}}(u_0, \varepsilon)$, the `stab-CN/AB` scheme issued from
$u^0 \equiv u_0$ and the exact starter $u^1(\tau) = u(\tau)$ produces $u^2(x) < u^1(x)$ for
every $x \in \overline{\Omega}$. -/
theorem stab_cnab_large_step_nonmonotone {d : ℕ} {ε S u₀ τ : ℝ} (hε : 0 < ε) (hS : 0 ≤ S)
    (B : DomainSetting d) (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hτ : tauStarStab u₀ ε < τ) :
    AdmissiblePos ε B (fun _ : EuclidSpace d ↦ u₀) ∧
    0 < τ ∧
    let u₁ := exactHomogeneousSol ε u₀ τ
    let u₂ := stabCNABHomNext ε τ S u₁ u₀
    IsStabCNABStep ε τ S B (fun _ ↦ u₀) (fun _ ↦ u₁) (fun _ ↦ u₂) ∧
    u₂ < u₁ ∧
    ∀ x ∈ B.closedDomain, (fun _ : EuclidSpace d ↦ u₂) x < (fun _ : EuclidSpace d ↦ u₁) x := by
  have hτpos : 0 < τ := (tauStarStab_pos hε hu₀).trans hτ
  refine ⟨admissiblePos_const hε B hu₀, hτpos, ?_⟩
  dsimp only
  set u₁ := exactHomogeneousSol ε u₀ τ
  set u₂ := stabCNABHomNext ε τ S u₁ u₀
  refine ⟨isStabCNABStep_const hε hτpos hS B u₁ u₀, ?_⟩
  let B₀ : ℝ := (1 - u₀ ^ 2) / u₀ ^ 2
  let z : ℝ := Real.exp (-2 * τ / ε ^ 2)
  have hu₀2 : u₀ ^ 2 ≠ 0 := pow_ne_zero 2 hu₀.1.ne'
  have hB₀ : 0 < B₀ := div_pos (by nlinarith [hu₀.1, hu₀.2]) (sq_pos_of_pos hu₀.1)
  have hz_pos : 0 < z := Real.exp_pos _
  have h1Bz_ge : 1 ≤ 1 + B₀ * z := by nlinarith
  have h1Bz_pos : 0 < 1 + B₀ * z := by linarith
  have hu₁_eq : u₁ = 1 / Real.sqrt (1 + B₀ * z) := by
    rw [show u₁ = exactHomogeneousSol ε u₀ τ from rfl, exactHomogeneousSol_alt_form hu₀.1 ε τ]
    congr 2
    have hzpow : u₀ ^ (-2 : ℤ) = 1 / u₀ ^ 2 := by
      rw [zpow_neg, inv_eq_one_div]
      rfl
    dsimp only [B₀]
    rw [hzpow, div_sub_one hu₀2]
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + B₀ * z) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + B₀ * z) := Real.sqrt_le_sqrt h1Bz_ge
  have hcube_ge : 1 ≤ (1 + B₀ * z) * Real.sqrt (1 + B₀ * z) := by nlinarith
  have hsq : Real.sqrt (1 + B₀ * z) ^ 2 = 1 + B₀ * z := Real.sq_sqrt h1Bz_pos.le
  have hsqrt_ne : Real.sqrt (1 + B₀ * z) ≠ 0 := (Real.sqrt_pos.mpr h1Bz_pos).ne'
  have hf₁_neg : -allenCahnReaction u₁ =
      (1 - u₀ ^ 2) * z / (u₀ ^ 2 * ((1 + B₀ * z) * Real.sqrt (1 + B₀ * z))) := by
    rw [show -allenCahnReaction u₁ = u₁ * (1 - u₁ ^ 2) by simp; ring,
      hu₁_eq, div_pow, one_pow, hsq, one_sub_div h1Bz_pos.ne', div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hsqrt_ne h1Bz_pos.ne')
        (mul_ne_zero hu₀2 (mul_ne_zero h1Bz_pos.ne' hsqrt_ne)),
      add_sub_cancel_left]
    dsimp only [B₀]
    have hcancel : (1 - u₀ ^ 2) / u₀ ^ 2 * z * (u₀ ^ 2 *
        ((1 + (1 - u₀ ^ 2) / u₀ ^ 2 * z) * Real.sqrt (1 + (1 - u₀ ^ 2) / u₀ ^ 2 * z))) =
        ((1 - u₀ ^ 2) / u₀ ^ 2 * u₀ ^ 2) * z *
          ((1 + (1 - u₀ ^ 2) / u₀ ^ 2 * z) * Real.sqrt (1 + (1 - u₀ ^ 2) / u₀ ^ 2 * z)) := by ring
    rw [one_mul, hcancel, div_mul_cancel₀ _ hu₀2]
    ring
  have hz_lt : z < u₀ ^ 3 / 3 := by
    have hexp_lt : -2 * τ / ε ^ 2 < Real.log (u₀ ^ 3 / 3) := by
      unfold tauStarStab at hτ
      rw [show Real.log (u₀ ^ 3 / 3) = -Real.log (3 / u₀ ^ 3) by rw [← Real.log_inv, inv_div],
        show -2 * τ / ε ^ 2 = -(2 * τ / ε ^ 2) by ring, neg_lt_neg_iff]
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
      have hmul : (ε ^ 2 / 2) * Real.log (3 / u₀ ^ 3) * (2 / ε ^ 2) < τ * (2 / ε ^ 2) :=
        mul_lt_mul_of_pos_right hτ (by positivity)
      have hleft : (ε ^ 2 / 2) * Real.log (3 / u₀ ^ 3) * (2 / ε ^ 2) = Real.log (3 / u₀ ^ 3) := by
        rw [mul_right_comm, div_mul_div_comm, mul_comm (ε ^ 2) 2,
          div_self (mul_ne_zero two_ne_zero hε2), one_mul]
      linarith [show τ * (2 / ε ^ 2) = 2 * τ / ε ^ 2 by ring]
    have harg_pos : 0 < u₀ ^ 3 / 3 := div_pos (pow_pos hu₀.1 3) zero_lt_three
    calc z = Real.exp (-2 * τ / ε ^ 2) := rfl
      _ < Real.exp (Real.log (u₀ ^ 3 / 3)) := Real.exp_lt_exp.mpr hexp_lt
      _ = u₀ ^ 3 / 3 := Real.exp_log harg_pos
  have h1m : 0 < 1 - u₀ ^ 2 := by nlinarith [hu₀.1, hu₀.2]
  have hratio : -allenCahnReaction u₁ < (1 / 3 : ℝ) * (-allenCahnReaction u₀) := by
    rw [hf₁_neg, show -allenCahnReaction u₀ = u₀ * (1 - u₀ ^ 2) by simp; ring]
    calc (1 - u₀ ^ 2) * z / (u₀ ^ 2 * ((1 + B₀ * z) * Real.sqrt (1 + B₀ * z)))
        ≤ (1 - u₀ ^ 2) * z / u₀ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hu₀.1)
            (by nlinarith [sq_pos_of_pos hu₀.1])
      _ < (1 - u₀ ^ 2) * (u₀ ^ 3 / 3) / u₀ ^ 2 :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hz_lt h1m) (sq_pos_of_pos hu₀.1)
      _ = (1 / 3 : ℝ) * (u₀ * (1 - u₀ ^ 2)) := by
          rw [mul_div_assoc', div_div, one_div_mul_eq_div,
            div_eq_div_iff (mul_ne_zero three_ne_zero hu₀2) three_ne_zero]
          ring
  have hcoef : 0 < τ / (ε ^ 2 + S * τ ^ 2) := div_pos hτpos (by positivity)
  have hlt21 : u₂ < u₁ := by
    dsimp only [u₂, stabCNABHomNext]
    have := mul_pos hcoef (by linarith :
      0 < (3 / 2 : ℝ) * allenCahnReaction u₁ - (1 / 2 : ℝ) * allenCahnReaction u₀)
    linarith
  exact ⟨hlt21, fun _ _ ↦ hlt21⟩

/-! ### 3. Shared Rational Threshold Helper & IEQ Scheme (`Section 4.3`) -/

private theorem rational_step_gt_one {u₀ ε C_eff τ : ℝ} (hε : 0 < ε) (hC : 0 < C_eff)
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hτpos : 0 < τ)
    (hτ : ε ^ 2 * ((1 - u₀ ^ 2) ^ 2 + 4 * C_eff) /
      (u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 + 4 * u₀ * (1 + u₀) * C_eff) < τ) :
    1 < u₀ - 2 * τ * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) * (u₀ ^ 3 - u₀) /
      (2 * ε ^ 2 * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) + τ * (u₀ ^ 3 - u₀) ^ 2) := by
  have ha : 0 < u₀ := hu₀.1
  have hb : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
  have hc : 0 < 1 + u₀ := by linarith
  let den_star := u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 + 4 * u₀ * (1 + u₀) * C_eff
  have hτ_mul : ε ^ 2 * ((1 - u₀ ^ 2) ^ 2 + 4 * C_eff) < τ * den_star :=
    (div_lt_iff₀ (by positivity)).mp hτ
  let D := 2 * ε ^ 2 * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) + τ * (u₀ ^ 3 - u₀) ^ 2
  have hD_pos : 0 < D := by positivity
  have hid : 2 * (D * (u₀ - 2 * τ * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) *
      (u₀ ^ 3 - u₀) / D - 1)) =
      (1 - u₀) * (τ * den_star - ε ^ 2 * ((1 - u₀ ^ 2) ^ 2 + 4 * C_eff)) := by
    have h1 : D * (u₀ - 2 * τ * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) * (u₀ ^ 3 - u₀) / D - 1) =
        D * (u₀ - 1) - 2 * τ * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) * (u₀ ^ 3 - u₀) := by
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hD_pos.ne', mul_one]
      ring
    rw [h1]; dsimp [D, den_star]; ring
  have hprod := mul_pos hb (sub_pos.mpr hτ_mul)
  linarith [pos_of_mul_pos_right (by linarith : 0 < D *
    (u₀ - 2 * τ * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) * (u₀ ^ 3 - u₀) / D - 1)) hD_pos.le]

/-- Auxiliary IEQ variable $Q(u) = \sqrt{F(u) + C_{\mathrm{IEQ}}}$ (Equation (4.35)). -/
noncomputable def ieqQ (C_IEQ u : ℝ) : ℝ :=
  Real.sqrt (doubleWellPotential u + C_IEQ)

@[simp]
theorem ieqQ_apply (C_IEQ u : ℝ) :
    ieqQ C_IEQ u = Real.sqrt (doubleWellPotential u + C_IEQ) := by
  unfold ieqQ; rfl

theorem ieqQ_pos {C_IEQ : ℝ} (hC : 0 < C_IEQ) (u : ℝ) : 0 < ieqQ C_IEQ u :=
  Real.sqrt_pos.mpr (by linarith [doubleWellPotential_nonneg u])

theorem ieqQ_sq {C_IEQ : ℝ} (hC : 0 < C_IEQ) (u : ℝ) :
    (ieqQ C_IEQ u) ^ 2 = doubleWellPotential u + C_IEQ :=
  Real.sq_sqrt (by linarith [doubleWellPotential_nonneg u])

/-- IEQ ratio $H(u) = f(u) / Q(u)$ (Equation (4.35)). -/
noncomputable def ieqH (C_IEQ u : ℝ) : ℝ :=
  allenCahnReaction u / ieqQ C_IEQ u

@[simp]
theorem ieqH_apply (C_IEQ u : ℝ) :
    ieqH C_IEQ u = allenCahnReaction u / ieqQ C_IEQ u := by
  unfold ieqH; rfl

/-- IEQ scaling factor $\vartheta_{n+1} = q^{n+1} / Q(u^n)$. -/
noncomputable def ieqTheta (C_IEQ u_curr q_next : ℝ) : ℝ :=
  q_next / ieqQ C_IEQ u_curr

@[simp]
theorem ieqTheta_apply (C_IEQ u_curr q_next : ℝ) :
    ieqTheta C_IEQ u_curr q_next = q_next / ieqQ C_IEQ u_curr := by
  unfold ieqTheta; rfl

/-- One step of the first-order IEQ scheme (Equation (4.34)). -/
@[expose] noncomputable def IsIEQStep {d : ℕ} (ε τ C_IEQ : ℝ) (B : DomainSetting d)
    (u_curr q_curr u_next q_next : EuclidSpace d → ℝ) : Prop :=
  IsBoundaryCompatible B u_next ∧
  (∀ x ∈ B.closedDomain,
    (u_next x - u_curr x) / τ =
      laplacianE u_next x - (1 / ε ^ 2) * q_next x * ieqH C_IEQ (u_curr x)) ∧
  (∀ x ∈ B.closedDomain,
    (q_next x - q_curr x) / τ =
      (1 / 2 : ℝ) * ieqH C_IEQ (u_curr x) * ((u_next x - u_curr x) / τ))

/-- Exact homogeneous one-step update $(u^{n+1}, q^{n+1}) = \mathrm{ieqHomNext}(\varepsilon, \tau,
C_{\mathrm{IEQ}}, u^n, q^n)$ obtained by eliminating $q^{n+1}$ in Equation (4.34). -/
noncomputable def ieqHomNext (ε τ C_IEQ u q : ℝ) : ℝ × ℝ :=
  let Q := ieqQ C_IEQ u
  let f := allenCahnReaction u
  let denom := 2 * ε ^ 2 * Q ^ 2 + τ * f ^ 2
  (u - 2 * τ * q * f * Q / denom, 2 * ε ^ 2 * q * Q ^ 2 / denom)

/-- Constant states updated by `ieqHomNext` satisfy the spatial IEQ step (Equation (4.34)). -/
theorem isIEQStep_const {d : ℕ} {ε τ C_IEQ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hC : 0 < C_IEQ)
    (B : DomainSetting d) (u q : ℝ) :
    IsIEQStep ε τ C_IEQ B (fun _ : EuclidSpace d ↦ u) (fun _ : EuclidSpace d ↦ q)
      (fun _ : EuclidSpace d ↦ (ieqHomNext ε τ C_IEQ u q).1)
      (fun _ : EuclidSpace d ↦ (ieqHomNext ε τ C_IEQ u q).2) := by
  have hQ : ieqQ C_IEQ u ≠ 0 := (ieqQ_pos hC u).ne'
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hden : 2 * ε ^ 2 * (ieqQ C_IEQ u) ^ 2 + τ * (allenCahnReaction u) ^ 2 ≠ 0 := by positivity
  refine ⟨isBoundaryCompatible_const B _, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [laplacianE_const, zero_sub]
    dsimp only [ieqHomNext, ieqH]
    set Q := ieqQ C_IEQ u
    set f := allenCahnReaction u
    set D := 2 * ε ^ 2 * Q ^ 2 + τ * f ^ 2
    have hlhs : (u - 2 * τ * q * f * Q / D - u) / τ = -(2 * q * f * Q) / D := by
      rw [sub_sub_cancel_left, neg_div, div_div, mul_comm D τ,
        show 2 * τ * q * f * Q = τ * (2 * q * f * Q) by ring, mul_div_mul_left _ _ hτ.ne', neg_div]
    have hrhs : -(1 / ε ^ 2 * (2 * ε ^ 2 * q * Q ^ 2 / D) * (f / Q)) =
        -(2 * ε ^ 2 * q * Q ^ 2 * f) / (ε ^ 2 * D * Q) := by
      rw [one_div, inv_mul_eq_div, div_div, div_mul_div_comm, mul_comm D (ε ^ 2), neg_div]
    rw [hlhs, hrhs, div_eq_div_iff hden (mul_ne_zero (mul_ne_zero hε2 hden) hQ)]
    ring
  · dsimp only [ieqHomNext, ieqH]
    set Q := ieqQ C_IEQ u
    set f := allenCahnReaction u
    set D := 2 * ε ^ 2 * Q ^ 2 + τ * f ^ 2
    rw [div_eq_iff hτ.ne', sub_sub_cancel_left, neg_div, div_div, mul_comm D τ,
      show 2 * τ * q * f * Q = τ * (2 * q * f * Q) by ring, mul_div_mul_left _ _ hτ.ne']
    have hlhs : 2 * ε ^ 2 * q * Q ^ 2 / D - q = (2 * ε ^ 2 * q * Q ^ 2 - q * D) / D := by
      conv_lhs => rhs; rw [← mul_div_cancel_right₀ q hden]
      rw [← sub_div]
    have hrhs : 1 / 2 * (f / Q) * -(2 * q * f * Q / D) * τ =
        -(f * (2 * q * f * Q) * τ) / (2 * Q * D) := by
      rw [mul_neg, neg_mul, one_div, inv_mul_eq_div, neg_div]
      congr 1
      field_simp [hQ, hden]
    rw [hlhs, hrhs, div_eq_div_iff hden (mul_ne_zero (mul_ne_zero two_ne_zero hQ) hden)]
    ring

/-- Explicit large-step threshold $\tau_{*,\mathrm{IEQ}}(u_0, \varepsilon, C_{\mathrm{IEQ}})$
(Equation (4.37)). -/
noncomputable def tauStarIEQ (u₀ ε C_IEQ : ℝ) : ℝ :=
  ε ^ 2 * ((1 - u₀ ^ 2) ^ 2 + 4 * C_IEQ) /
    (u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 + 4 * u₀ * (1 + u₀) * C_IEQ)

theorem tauStarIEQ_pos {u₀ ε C_IEQ : ℝ} (hε : 0 < ε) (hC : 0 < C_IEQ)
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < tauStarIEQ u₀ ε C_IEQ := by
  have ha : 0 < u₀ := hu₀.1
  have hb : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
  have hc : 0 < 1 + u₀ := by linarith
  exact div_pos (by positivity) (by positivity)

/-- **Theorem 4.8 (`thm:IEQ-large-step-loss`)**: For any $\varepsilon > 0$, $C_{\mathrm{IEQ}} > 0$,
$u_0 \in (0, 1)$, and every $\tau > \tau_{*,\mathrm{IEQ}}(u_0, \varepsilon, C_{\mathrm{IEQ}})$,
starting from $u^0 \equiv u_0$ and $q^0 \equiv Q(u_0)$, the IEQ scheme produces $u^1 > 1$,
$\vartheta_2 > 0$, and $u^2(x) < u^1(x)$ for every $x \in \overline{\Omega}$. -/
theorem ieq_large_step_nonmonotone {d : ℕ} {ε C_IEQ u₀ τ : ℝ} (hε : 0 < ε) (hC : 0 < C_IEQ)
    (B : DomainSetting d) (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hτ : tauStarIEQ u₀ ε C_IEQ < τ) :
    AdmissiblePos ε B (fun _ : EuclidSpace d ↦ u₀) ∧
    0 < τ ∧
    let q₀ := ieqQ C_IEQ u₀
    let u₁ := (ieqHomNext ε τ C_IEQ u₀ q₀).1
    let q₁ := (ieqHomNext ε τ C_IEQ u₀ q₀).2
    let u₂ := (ieqHomNext ε τ C_IEQ u₁ q₁).1
    let q₂ := (ieqHomNext ε τ C_IEQ u₁ q₁).2
    IsIEQStep ε τ C_IEQ B (fun _ ↦ u₀) (fun _ ↦ q₀) (fun _ ↦ u₁) (fun _ ↦ q₁) ∧
    IsIEQStep ε τ C_IEQ B (fun _ ↦ u₁) (fun _ ↦ q₁) (fun _ ↦ u₂) (fun _ ↦ q₂) ∧
    1 < u₁ ∧
    0 < ieqTheta C_IEQ u₁ q₂ ∧
    u₂ < u₁ ∧
    ∀ x ∈ B.closedDomain, (fun _ : EuclidSpace d ↦ u₂) x < (fun _ : EuclidSpace d ↦ u₁) x := by
  have hτpos : 0 < τ := (tauStarIEQ_pos hε hC hu₀).trans hτ
  refine ⟨admissiblePos_const hε B hu₀, hτpos, ?_⟩
  dsimp only
  set q₀ := ieqQ C_IEQ u₀
  set u₁ := (ieqHomNext ε τ C_IEQ u₀ q₀).1
  set q₁ := (ieqHomNext ε τ C_IEQ u₀ q₀).2
  set u₂ := (ieqHomNext ε τ C_IEQ u₁ q₁).1
  set q₂ := (ieqHomNext ε τ C_IEQ u₁ q₁).2
  have hq₀_pos : 0 < q₀ := ieqQ_pos hC u₀
  have hq₀_sq : q₀ ^ 2 = (1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_IEQ := by
    rw [show q₀ = ieqQ C_IEQ u₀ from rfl, ieqQ_sq hC, doubleWellPotential_apply]; ring
  have hu₁_eq : u₁ =
      u₀ - 2 * τ * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_IEQ) * (u₀ ^ 3 - u₀) /
        (2 * ε ^ 2 * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_IEQ) + τ * (u₀ ^ 3 - u₀) ^ 2) := by
    dsimp only [u₁, ieqHomNext]
    change u₀ - 2 * τ * q₀ * allenCahnReaction u₀ * q₀ /
        (2 * ε ^ 2 * q₀ ^ 2 + τ * allenCahnReaction u₀ ^ 2) = _
    have hnum : 2 * τ * q₀ * allenCahnReaction u₀ * q₀ = 2 * τ * q₀ ^ 2 * (u₀ ^ 3 - u₀) := by
      rw [allenCahnReaction_apply]; ring
    rw [hnum, hq₀_sq, allenCahnReaction_apply]
  have hu₁_gt : 1 < u₁ := hu₁_eq ▸ rational_step_gt_one hε hC hu₀ hτpos hτ
  have hq₁_pos : 0 < q₁ := by
    dsimp only [q₁, ieqHomNext]; exact div_pos (by positivity) (by positivity)
  have hf₁_pos : 0 < allenCahnReaction u₁ := by
    simp only [allenCahnReaction_apply]
    rw [show u₁ ^ 3 - u₁ = u₁ * (u₁ - 1) * (u₁ + 1) by ring]
    have ha : 0 < u₁ := by linarith
    have hb : 0 < u₁ - 1 := sub_pos.mpr hu₁_gt
    have hc : 0 < u₁ + 1 := by linarith
    positivity
  have hQ₁_pos : 0 < ieqQ C_IEQ u₁ := ieqQ_pos hC u₁
  let denom₁ : ℝ := 2 * ε ^ 2 * (ieqQ C_IEQ u₁) ^ 2 + τ * (allenCahnReaction u₁) ^ 2
  have hdenom₁_pos : 0 < denom₁ := by positivity
  have hq₂_pos : 0 < q₂ := by
    dsimp only [q₂, ieqHomNext]
    exact div_pos (by positivity) hdenom₁_pos
  have hlt21 : u₂ < u₁ := by
    dsimp only [u₂, ieqHomNext]
    have := div_pos (by positivity : 0 < 2 * τ * q₁ * allenCahnReaction u₁ * ieqQ C_IEQ u₁)
      hdenom₁_pos
    linarith
  exact ⟨isIEQStep_const hε hτpos hC B u₀ q₀, isIEQStep_const hε hτpos hC B u₁ q₁,
    hu₁_gt, div_pos hq₂_pos hQ₁_pos, hlt21, fun _ _ ↦ hlt21⟩

/-! ### 4. Scalar Auxiliary Variable Scheme (`SAV`, Section 4.4) -/

/-- Positivity of the real Lebesgue volume $|\Omega| = \mathrm{volume.real}(B.\mathrm{openDomain})$
for every periodic cell or smooth bounded Neumann domain $B$. -/
theorem volume_real_openDomain_pos {d : ℕ} (B : DomainSetting d) :
    0 < volume.real B.openDomain := by
  have hopen : IsOpen B.openDomain := by
    cases B with
    | periodic P =>
      have hpi : IsOpen (Set.pi Set.univ fun i : Fin d ↦ Set.Ioo (0 : ℝ) (P.period i)) :=
        isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
      have heq : P.openBox = (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
          (Set.pi Set.univ fun i : Fin d ↦ Set.Ioo (0 : ℝ) (P.period i)) := by
        ext x; simp [EuclideanSpace.equiv]
      rw [DomainSetting.openDomain_periodic, heq]
      exact hpi.preimage (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.continuous
    | neumann D => exact D.isOpen
  have hne : B.openDomain.Nonempty := by
    cases B with
    | periodic P =>
      refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ P.period i / 2), fun i ↦ ?_⟩
      change P.period i / 2 ∈ Set.Ioo (0 : ℝ) (P.period i)
      exact ⟨half_pos (P.period_pos i), half_lt_self (P.period_pos i)⟩
    | neumann D => exact D.nonempty
  have hfin : volume B.openDomain ≠ ⊤ :=
    ((measure_mono (openDomain_subset_closedDomain B)).trans_lt
      (isCompact_closedDomain B).measure_lt_top).ne
  exact ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hfin

/-- Spatially integrated SAV auxiliary variable $S(u) = \bigl(\int_\Omega \varepsilon^{-2} F(u)\,dx
+ C_0\bigr)^{1/2}$ (Equation (4.41)). -/
noncomputable def savSField {d : ℕ} (ε C_0 : ℝ) (B : DomainSetting d)
    (u : EuclidSpace d → ℝ) : ℝ :=
  Real.sqrt ((∫ x in B.openDomain, (1 / ε ^ 2) * doubleWellPotential (u x)) + C_0)

@[simp]
theorem savSField_apply {d : ℕ} (ε C_0 : ℝ) (B : DomainSetting d) (u : EuclidSpace d → ℝ) :
    savSField ε C_0 B u =
      Real.sqrt ((∫ x in B.openDomain, (1 / ε ^ 2) * doubleWellPotential (u x)) + C_0) := by
  unfold savSField; rfl

/-- Homogeneous SAV auxiliary variable $S_{\mathrm{const}}(u) = \sqrt{|\Omega| \varepsilon^{-2}
F(u) + C_0}$ for domain volume $\mathrm{vol}\Omega = |\Omega|$. -/
noncomputable def savS (ε C_0 volΩ u : ℝ) : ℝ :=
  Real.sqrt (volΩ * (1 / ε ^ 2) * doubleWellPotential u + C_0)

@[simp]
theorem savS_apply (ε C_0 volΩ u : ℝ) :
    savS ε C_0 volΩ u = Real.sqrt (volΩ * (1 / ε ^ 2) * doubleWellPotential u + C_0) := by
  unfold savS; rfl

theorem savS_pos {C_0 volΩ : ℝ} (hC : 0 < C_0) (hvol : 0 ≤ volΩ) (ε u : ℝ) :
    0 < savS ε C_0 volΩ u := by
  refine Real.sqrt_pos.mpr ?_
  have := mul_nonneg (mul_nonneg hvol (one_div_nonneg.mpr (sq_nonneg ε)))
    (doubleWellPotential_nonneg u)
  linarith

theorem savS_sq {C_0 volΩ : ℝ} (hC : 0 < C_0) (hvol : 0 ≤ volΩ) (ε u : ℝ) :
    (savS ε C_0 volΩ u) ^ 2 = volΩ * (1 / ε ^ 2) * doubleWellPotential u + C_0 := by
  refine Real.sq_sqrt ?_
  have := mul_nonneg (mul_nonneg hvol (one_div_nonneg.mpr (sq_nonneg ε)))
    (doubleWellPotential_nonneg u)
  linarith

theorem savSField_const {d : ℕ} (ε C_0 : ℝ) (B : DomainSetting d) (c : ℝ) :
    savSField ε C_0 B (fun _ : EuclidSpace d ↦ c) =
      savS ε C_0 (volume.real B.openDomain) c := by
  simp only [savSField_apply, savS_apply, setIntegral_const, smul_eq_mul, mul_assoc]

/-- Spatial SAV scaling factor $\theta_{n+1} = r^{n+1} / S_n$. -/
noncomputable def savThetaField {d : ℕ} (ε C_0 : ℝ) (B : DomainSetting d)
    (u_curr : EuclidSpace d → ℝ) (r_next : ℝ) : ℝ :=
  r_next / savSField ε C_0 B u_curr

@[simp]
theorem savThetaField_apply {d : ℕ} (ε C_0 : ℝ) (B : DomainSetting d)
    (u_curr : EuclidSpace d → ℝ) (r_next : ℝ) :
    savThetaField ε C_0 B u_curr r_next = r_next / savSField ε C_0 B u_curr := by
  unfold savThetaField; rfl

/-- Homogeneous SAV scaling factor $\theta_{n+1} = r^{n+1} / S_{\mathrm{const}}(u^n)$. -/
noncomputable def savTheta (ε C_0 volΩ u_curr r_next : ℝ) : ℝ :=
  r_next / savS ε C_0 volΩ u_curr

@[simp]
theorem savTheta_apply (ε C_0 volΩ u_curr r_next : ℝ) :
    savTheta ε C_0 volΩ u_curr r_next = r_next / savS ε C_0 volΩ u_curr := by
  unfold savTheta; rfl

/-- One step of the first-order SAV scheme (Equation (4.40)). -/
@[expose] noncomputable def IsSAVStep {d : ℕ} (ε τ C_0 : ℝ) (B : DomainSetting d)
    (u_curr : EuclidSpace d → ℝ) (r_curr : ℝ)
    (u_next : EuclidSpace d → ℝ) (r_next : ℝ) : Prop :=
  IsBoundaryCompatible B u_next ∧
  (∀ x ∈ B.closedDomain,
    (u_next x - u_curr x) / τ =
      laplacianE u_next x -
        savThetaField ε C_0 B u_curr r_next * (1 / ε ^ 2) * allenCahnReaction (u_curr x)) ∧
  (r_next - r_curr) / τ =
    (1 / (2 * savSField ε C_0 B u_curr)) *
      ∫ x in B.openDomain,
        ((1 / ε ^ 2) * allenCahnReaction (u_curr x)) * ((u_next x - u_curr x) / τ)

/-- Exact homogeneous one-step update $(u^{n+1}, r^{n+1}) = \mathrm{savHomNext}(\varepsilon, \tau,
C_0, |\Omega|, u^n, r^n)$ obtained by eliminating $r^{n+1}$ in Equation (4.40). -/
noncomputable def savHomNext (ε τ C_0 volΩ u r : ℝ) : ℝ × ℝ :=
  let S := savS ε C_0 volΩ u
  let f := allenCahnReaction u
  let denom := 2 * ε ^ 4 * S ^ 2 + τ * volΩ * f ^ 2
  (u - 2 * τ * ε ^ 2 * r * f * S / denom, 2 * ε ^ 4 * r * S ^ 2 / denom)

/-- Constant states updated by `savHomNext` with $\mathrm{vol}\Omega = |\Omega|$ satisfy the
spatial SAV step (Equation (4.40)). -/
theorem isSAVStep_const {d : ℕ} {ε τ C_0 : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hC : 0 < C_0)
    (B : DomainSetting d) (u r : ℝ) :
    let volΩ := volume.real B.openDomain
    IsSAVStep ε τ C_0 B (fun _ : EuclidSpace d ↦ u) r
      (fun _ : EuclidSpace d ↦ (savHomNext ε τ C_0 volΩ u r).1)
      (savHomNext ε τ C_0 volΩ u r).2 := by
  dsimp only
  set volΩ := volume.real B.openDomain
  have hS : savS ε C_0 volΩ u ≠ 0 := (savS_pos hC measureReal_nonneg ε u).ne'
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hden : 2 * ε ^ 4 * (savS ε C_0 volΩ u) ^ 2 +
      τ * volΩ * (allenCahnReaction u) ^ 2 ≠ 0 := by positivity
  refine ⟨isBoundaryCompatible_const B _, fun x _ ↦ ?_, ?_⟩
  · rw [laplacianE_const, zero_sub]
    simp only [savThetaField_apply, savSField_const]
    dsimp only [savHomNext, savTheta]
    set S := savS ε C_0 volΩ u
    set f := allenCahnReaction u
    set D := 2 * ε ^ 4 * S ^ 2 + τ * volΩ * f ^ 2
    have hlhs : (u - 2 * τ * ε ^ 2 * r * f * S / D - u) / τ = -(2 * ε ^ 2 * r * f * S) / D := by
      rw [sub_sub_cancel_left, neg_div, div_div, mul_comm D τ,
        show 2 * τ * ε ^ 2 * r * f * S = τ * (2 * ε ^ 2 * r * f * S) by ring,
        mul_div_mul_left _ _ hτ.ne', neg_div]
    have hrhs : -(2 * ε ^ 4 * r * S ^ 2 / D / S * (1 / ε ^ 2) * f) =
        -(2 * ε ^ 4 * r * S ^ 2 * f) / (D * S * ε ^ 2) := by
      rw [div_div, mul_one_div, div_div, div_mul_eq_mul_div, neg_div]
    rw [hlhs, hrhs, div_eq_div_iff hden (mul_ne_zero (mul_ne_zero hden hS) hε2)]
    ring
  · simp only [savSField_const, setIntegral_const, smul_eq_mul]
    change ((savHomNext ε τ C_0 volΩ u r).2 - r) / τ =
      1 / (2 * savS ε C_0 volΩ u) *
        (volΩ * (1 / ε ^ 2 * allenCahnReaction u *
          (((savHomNext ε τ C_0 volΩ u r).1 - u) / τ)))
    dsimp only [savHomNext]
    set S := savS ε C_0 volΩ u
    set f := allenCahnReaction u
    set D := 2 * ε ^ 4 * S ^ 2 + τ * volΩ * f ^ 2
    rw [div_eq_iff hτ.ne', sub_sub_cancel_left, neg_div, div_div, mul_comm D τ,
      show 2 * τ * ε ^ 2 * r * f * S = τ * (2 * ε ^ 2 * r * f * S) by ring,
      mul_div_mul_left _ _ hτ.ne']
    have hlhs : 2 * ε ^ 4 * r * S ^ 2 / D - r = (2 * ε ^ 4 * r * S ^ 2 - r * D) / D := by
      conv_lhs => rhs; rw [← mul_div_cancel_right₀ r hden]
      rw [← sub_div]
    have hrhs : 1 / (2 * S) * (volΩ * (1 / ε ^ 2 * f * -(2 * ε ^ 2 * r * f * S / D))) * τ =
        -(volΩ * f * (2 * ε ^ 2 * r * f * S) * τ) / (2 * S * ε ^ 2 * D) := by
      rw [mul_neg, mul_neg, mul_neg, neg_mul, one_div, one_div, inv_mul_eq_div, inv_mul_eq_div,
        neg_div]
      congr 1
      field_simp [hS, hε2, hden]
    rw [hlhs, hrhs, div_eq_div_iff hden (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hS) hε2)
      hden)]
    ring

/-- Explicit large-step threshold $\tau_{*,\mathrm{SAV}}(u_0, \varepsilon, C_0, |\Omega|)$
(Equation (4.44)). -/
noncomputable def tauStarSAV (u₀ ε C_0 volΩ : ℝ) : ℝ :=
  ε ^ 2 * (volΩ * (1 - u₀ ^ 2) ^ 2 + 4 * ε ^ 2 * C_0) /
    (volΩ * u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 + 4 * u₀ * (1 + u₀) * ε ^ 2 * C_0)

theorem tauStarSAV_pos {u₀ ε C_0 volΩ : ℝ} (hε : 0 < ε) (hC : 0 < C_0) (hvol : 0 < volΩ)
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < tauStarSAV u₀ ε C_0 volΩ := by
  have ha : 0 < u₀ := hu₀.1
  have hb : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
  have hc : 0 < 1 + u₀ := by linarith
  exact div_pos (by positivity) (by positivity)

/-- **Theorem 4.9 (`thm:SAV-large-step-loss`)**: For any $\varepsilon > 0$, $C_0 > 0$,
$u_0 \in (0, 1)$, and every
$\tau > \tau_{*,\mathrm{SAV}}(u_0, \varepsilon, C_0, |\Omega|)$, starting from
$u^0 \equiv u_0$ and $r^0 = S(u^0)$, the SAV scheme produces $u^1 > 1$, $\theta_2 > 0$, and
$u^2(x) < u^1(x)$ for every $x \in \overline{\Omega}$. -/
theorem sav_large_step_nonmonotone {d : ℕ} {ε C_0 u₀ τ : ℝ} (hε : 0 < ε) (hC : 0 < C_0)
    (B : DomainSetting d) (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hτ : tauStarSAV u₀ ε C_0 (volume.real B.openDomain) < τ) :
    AdmissiblePos ε B (fun _ : EuclidSpace d ↦ u₀) ∧
    0 < τ ∧
    let volΩ := volume.real B.openDomain
    let r₀ := savS ε C_0 volΩ u₀
    let u₁ := (savHomNext ε τ C_0 volΩ u₀ r₀).1
    let r₁ := (savHomNext ε τ C_0 volΩ u₀ r₀).2
    let u₂ := (savHomNext ε τ C_0 volΩ u₁ r₁).1
    let r₂ := (savHomNext ε τ C_0 volΩ u₁ r₁).2
    IsSAVStep ε τ C_0 B (fun _ ↦ u₀) r₀ (fun _ ↦ u₁) r₁ ∧
    IsSAVStep ε τ C_0 B (fun _ ↦ u₁) r₁ (fun _ ↦ u₂) r₂ ∧
    1 < u₁ ∧
    0 < savTheta ε C_0 volΩ u₁ r₂ ∧
    u₂ < u₁ ∧
    ∀ x ∈ B.closedDomain, (fun _ : EuclidSpace d ↦ u₂) x < (fun _ : EuclidSpace d ↦ u₁) x := by
  have hvol : 0 < volume.real B.openDomain := volume_real_openDomain_pos B
  have hτpos : 0 < τ := (tauStarSAV_pos hε hC hvol hu₀).trans hτ
  refine ⟨admissiblePos_const hε B hu₀, hτpos, ?_⟩
  dsimp only
  set volΩ := volume.real B.openDomain
  set r₀ := savS ε C_0 volΩ u₀
  set u₁ := (savHomNext ε τ C_0 volΩ u₀ r₀).1
  set r₁ := (savHomNext ε τ C_0 volΩ u₀ r₀).2
  set u₂ := (savHomNext ε τ C_0 volΩ u₁ r₁).1
  set r₂ := (savHomNext ε τ C_0 volΩ u₁ r₁).2
  have hr₀_pos : 0 < r₀ := savS_pos hC hvol.le ε u₀
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hr₀_sq : ε ^ 2 * r₀ ^ 2 = volΩ * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + ε ^ 2 * C_0 / volΩ) := by
    have hsq : r₀ ^ 2 = volΩ * (1 / ε ^ 2) * doubleWellPotential u₀ + C_0 := savS_sq hC hvol.le ε u₀
    rw [hsq, doubleWellPotential_apply, mul_add, ← mul_assoc, mul_left_comm (ε ^ 2) volΩ,
      mul_one_div_cancel hε2, mul_one, mul_add, mul_div_cancel₀ _ hvol.ne']
    ring
  let C_eff : ℝ := ε ^ 2 * C_0 / volΩ
  have hτ_eff : ε ^ 2 * ((1 - u₀ ^ 2) ^ 2 + 4 * C_eff) /
      (u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 + 4 * u₀ * (1 + u₀) * C_eff) < τ := by
    have heq : tauStarSAV u₀ ε C_0 volΩ =
        ε ^ 2 * ((1 - u₀ ^ 2) ^ 2 + 4 * C_eff) /
          (u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 + 4 * u₀ * (1 + u₀) * C_eff) := by
      unfold tauStarSAV; dsimp [C_eff]
      have ha : 0 < u₀ := hu₀.1
      have hb : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
      have hc : 0 < 1 + u₀ := by linarith
      have hden1 : u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 + 4 * u₀ * (1 + u₀) * (ε ^ 2 * C_0 / volΩ) ≠
          0 := by positivity
      have hden2 : volΩ * u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 +
          4 * u₀ * (1 + u₀) * ε ^ 2 * C_0 ≠ 0 := by positivity
      rw [div_eq_div_iff hden2 hden1]
      have hmul : ∀ X : ℝ, volΩ * (X / volΩ) = X := fun X ↦ mul_div_cancel₀ X hvol.ne'
      have h1 : (volΩ * u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 + 4 * u₀ * (1 + u₀) * ε ^ 2 * C_0) =
          volΩ * (u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 + 4 * u₀ * (1 + u₀) * (ε ^ 2 * C_0 / volΩ)) := by
        calc volΩ * u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 + 4 * u₀ * (1 + u₀) * ε ^ 2 * C_0
            = volΩ * (u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2) +
                4 * u₀ * (1 + u₀) * (volΩ * (ε ^ 2 * C_0 / volΩ)) := by rw [hmul]; ring
          _ = volΩ * (u₀ * (1 - u₀) * (1 - u₀ ^ 2) ^ 2 +
                4 * u₀ * (1 + u₀) * (ε ^ 2 * C_0 / volΩ)) := by ring
      have h2 : (volΩ * (1 - u₀ ^ 2) ^ 2 + 4 * ε ^ 2 * C_0) =
          volΩ * ((1 - u₀ ^ 2) ^ 2 + 4 * (ε ^ 2 * C_0 / volΩ)) := by
        calc volΩ * (1 - u₀ ^ 2) ^ 2 + 4 * ε ^ 2 * C_0
            = volΩ * (1 - u₀ ^ 2) ^ 2 + 4 * (volΩ * (ε ^ 2 * C_0 / volΩ)) := by rw [hmul]; ring
          _ = volΩ * ((1 - u₀ ^ 2) ^ 2 + 4 * (ε ^ 2 * C_0 / volΩ)) := by ring
      rw [h1, h2]; ring
    rwa [← heq]
  have hu₁_eq : u₁ =
      u₀ - 2 * τ * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) * (u₀ ^ 3 - u₀) /
        (2 * ε ^ 2 * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) + τ * (u₀ ^ 3 - u₀) ^ 2) := by
    dsimp only [u₁, savHomNext]
    have hnum : 2 * τ * ε ^ 2 * r₀ * allenCahnReaction u₀ * r₀ =
        volΩ * (2 * τ * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) * (u₀ ^ 3 - u₀)) := by
      calc 2 * τ * ε ^ 2 * r₀ * allenCahnReaction u₀ * r₀
          = 2 * τ * (ε ^ 2 * r₀ ^ 2) * (u₀ ^ 3 - u₀) := by rw [allenCahnReaction_apply]; ring
        _ = volΩ * (2 * τ * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) * (u₀ ^ 3 - u₀)) := by
          rw [hr₀_sq]; dsimp [C_eff]; ring
    have hden : 2 * ε ^ 4 * r₀ ^ 2 + τ * volΩ * (allenCahnReaction u₀) ^ 2 =
        volΩ * (2 * ε ^ 2 * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) + τ * (u₀ ^ 3 - u₀) ^ 2) := by
      calc 2 * ε ^ 4 * r₀ ^ 2 + τ * volΩ * (allenCahnReaction u₀) ^ 2
          = 2 * ε ^ 2 * (ε ^ 2 * r₀ ^ 2) + τ * volΩ * (u₀ ^ 3 - u₀) ^ 2 := by
            rw [allenCahnReaction_apply]; ring
        _ = volΩ * (2 * ε ^ 2 * ((1 / 4 : ℝ) * (1 - u₀ ^ 2) ^ 2 + C_eff) +
              τ * (u₀ ^ 3 - u₀) ^ 2) := by
            rw [hr₀_sq]; dsimp [C_eff]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hvol.ne']
  have hu₁_gt : 1 < u₁ := hu₁_eq ▸ rational_step_gt_one hε (by positivity) hu₀ hτpos hτ_eff
  have hr₁_pos : 0 < r₁ := by
    dsimp only [r₁, savHomNext]; exact div_pos (by positivity) (by positivity)
  have hf₁_pos : 0 < allenCahnReaction u₁ := by
    simp only [allenCahnReaction_apply]
    rw [show u₁ ^ 3 - u₁ = u₁ * (u₁ - 1) * (u₁ + 1) by ring]
    have ha : 0 < u₁ := by linarith
    have hb : 0 < u₁ - 1 := sub_pos.mpr hu₁_gt
    have hc : 0 < u₁ + 1 := by linarith
    positivity
  have hS₁_pos : 0 < savS ε C_0 volΩ u₁ := savS_pos hC hvol.le ε u₁
  let denom₁ : ℝ := 2 * ε ^ 4 * (savS ε C_0 volΩ u₁) ^ 2 + τ * volΩ * (allenCahnReaction u₁) ^ 2
  have hdenom₁_pos : 0 < denom₁ := by positivity
  have hr₂_pos : 0 < r₂ := by
    dsimp only [r₂, savHomNext]
    exact div_pos (by positivity) hdenom₁_pos
  have hlt21 : u₂ < u₁ := by
    dsimp only [u₂, savHomNext]
    have := div_pos
      (by positivity : 0 < 2 * τ * ε ^ 2 * r₁ * allenCahnReaction u₁ * savS ε C_0 volΩ u₁)
      hdenom₁_pos
    linarith
  exact ⟨isSAVStep_const hε hτpos hC B u₀ r₀, isSAVStep_const hε hτpos hC B u₁ r₁,
    hu₁_gt, div_pos hr₂_pos hS₁_pos, hlt21, fun _ _ ↦ hlt21⟩

end

end Papers.arxiv_2609_19023
