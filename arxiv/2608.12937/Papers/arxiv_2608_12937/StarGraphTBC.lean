module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasur Matrasulov, Jambul Yusupov, Matthias
   Ehrhardt, "Transparent Boundary Conditions for the Heat Equation on Metric Graphs",
   arXiv:2608.12937 (v1), https://arxiv.org/abs/2608.12937v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12937.HeatKernel1D
public import Papers.arxiv_2608_12937.LaplaceTBC1D

/-!
# Transparent Boundary Conditions and Diffusivity Sum Rule on a Metric Star Graph

Formalizes the extension of transparent boundary conditions (TBCs) to a three-bond metric star
graph from Section 3 of Matrasulov, Yusupov, and Ehrhardt (`arXiv:2608.12937v1`).

## Main declarations

- `starBondDomain` / `starBondInterior`: spatial domains $b_1 \sim (-\infty, 0]$ (index `0`)
  and $b_{2,3} \sim [0, +\infty)$ (indices `1`, `2`) meeting at the vertex $x = 0$.
- `StarGraphHeatEq` / `SatisfiesVertexContinuity` / `SatisfiesKirchhoffRule`: bondwise heat
  equations, vertex temperature continuity $u_1(0, t) = u_2(0, t) = u_3(0, t)$, and Kirchhoff
  flux balance $\kappa_1^2 \partial_x u_1(0, t) = \kappa_2^2 \partial_x u_2(0, t) +
  \kappa_3^2 \partial_x u_3(0, t)$.
- `SatisfiesDiffusivitySumRule`: the exact algebraic transparency condition
  $\kappa_1 = \kappa_2 + \kappa_3$ (`\eqref{sum_r}`).
- `starGraph_outgoing_laplace_unique_flux` / `starGraph_incoming_laplace_dtn`: Laplace-domain
  elimination of the outgoing branches yielding the incoming vertex DtN relation
  $\partial_x \tilde{u}_1(0, s) = -((\kappa_2 + \kappa_3)/\kappa_1^2)\sqrt{s}\,\tilde{u}_1(0, s)$.
- `starGraphIncomingTBCFlux` / `starGraph_laplace_transparency_iff` /
  `starGraph_time_tbc_transparency_iff`: equivalence between exact vertex transparency and the
  diffusivity sum rule $\kappa_1 = \kappa_2 + \kappa_3$.
- `starGraphTransparentGaussian` / `starGraphTransparentGaussian_kirchhoff_iff_sum_rule`:
  exact analytical reflectionless Gaussian profile on the three-bond star graph, proving both
  sufficiency and necessity of $\kappa_1 = \kappa_2 + \kappa_3$.

## Source correspondence

- `main.tex`, Section 3, Eqs. (`\eqref{eq:heat2}`,
  `\eqref{eq:continuity}`, `\eqref{eq:kirchhoff}`, `\eqref{eq16}`–`\eqref{eq:tbc27}`, and
  `\eqref{sum_r}`, lines 280–426).

## Formalization Notes

- Eqs. (`\eqref{eq27}`) and (`\eqref{eq:tbc27}`) (`main.tex`, lines 406 and 413) omit the minus
  sign arising from the negative exterior derivatives in Eq. (`\eqref{eq26}`) (`main.tex`,
  line 397), and line 418 consequently compares Eq. (`\eqref{eq:tbc27}`) against
  Eq. (`\eqref{eq:classicalTBC}`) rather than Eq. (`\eqref{eq:TBC}`). With the sign restored,
  the incoming vertex TBC matches Eq. (`\eqref{eq:TBC}`) iff $\kappa_1 = \kappa_2 + \kappa_3$.
-/

@[expose] public section

namespace Papers.arxiv_2608_12937

open MeasureTheory Filter Topology

/-- Spatial domain of bond $j \in \{0, 1, 2\}$ of the three-bond metric star graph:
$b_1 \sim (-\infty, 0]$ (`j = 0`) and $b_{2,3} \sim [0, +\infty)$ (`j = 1, 2`). -/
def starBondDomain (j : Fin 3) : Set ℝ :=
  if j = 0 then Set.Iic 0 else Set.Ici 0

/-- Open spatial interior of bond $j \in \{0, 1, 2\}$:
$(-\infty, 0)$ for `j = 0` and $(0, +\infty)$ for `j = 1, 2`. -/
def starBondInterior (j : Fin 3) : Set ℝ :=
  if j = 0 then Set.Iio 0 else Set.Ioi 0

/-- Bondwise heat equations (`\eqref{eq:heat2}`) on the three-bond metric star graph:
$\partial_t u_j(x, t) = \kappa_j^2 \partial_x^2 u_j(x, t)$ for $x \in \mathrm{int}(b_j)$
and $t > 0$. -/
def StarGraphHeatEq (κ : Fin 3 → ℝ) (u : Fin 3 → ℝ → ℝ → ℝ) : Prop :=
  ∀ (j : Fin 3) (x t : ℝ), x ∈ starBondInterior j → 0 < t → HasHeatDeriv1D (κ j) (u j) x t

/-- Vertex temperature continuity condition at $x = 0$ (`\eqref{eq:continuity}`):
$u_1(0, t) = u_2(0, t) = u_3(0, t)$. -/
def SatisfiesVertexContinuity (u : Fin 3 → ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  u 0 0 t = u 1 0 t ∧ u 0 0 t = u 2 0 t

/-- Kirchhoff-type flux balance rule at the central junction $x = 0$ (`\eqref{eq:kirchhoff}`):
$$\kappa_1^2 \frac{\partial u_1}{\partial x}(0, t)
= \kappa_2^2 \frac{\partial u_2}{\partial x}(0, t)
+ \kappa_3^2 \frac{\partial u_3}{\partial x}(0, t).$$ -/
def SatisfiesKirchhoffRule (κ : Fin 3 → ℝ) (ux₀ : Fin 3 → ℝ → ℝ) (t : ℝ) : Prop :=
  (κ 0) ^ 2 * ux₀ 0 t = (κ 1) ^ 2 * ux₀ 1 t + (κ 2) ^ 2 * ux₀ 2 t

theorem SatisfiesKirchhoffRule_iff (κ : Fin 3 → ℝ) (ux₀ : Fin 3 → ℝ → ℝ) (t : ℝ) :
    SatisfiesKirchhoffRule κ ux₀ t ↔
      (κ 0) ^ 2 * ux₀ 0 t = (κ 1) ^ 2 * ux₀ 1 t + (κ 2) ^ 2 * ux₀ 2 t :=
  Iff.rfl

/-- Exact diffusivity sum rule for transparent transmission across the star-graph vertex
(`\eqref{sum_r}`): $\kappa_1 = \kappa_2 + \kappa_3$ (in 0-based `Fin 3` indexing:
`κ 0 = κ 1 + κ 2`). -/
def SatisfiesDiffusivitySumRule (κ : Fin 3 → ℝ) : Prop :=
  κ 0 = κ 1 + κ 2

theorem SatisfiesDiffusivitySumRule_iff (κ : Fin 3 → ℝ) :
    SatisfiesDiffusivitySumRule κ ↔ κ 0 = κ 1 + κ 2 :=
  Iff.rfl

/-- Laplace-domain outgoing branch profile (`\eqref{eq23}` + `\eqref{eq25}`):
$\tilde{u}_j(x, s) = \tilde{u}_1(0, s) \exp(-(\sqrt{s}/\kappa_j) x)$ for $j \in \{1, 2\}$. -/
noncomputable def starOutgoingLaplaceProfile (κ : Fin 3 → ℝ) (s uHat₁₀ : ℝ)
    (j : Fin 3) (x : ℝ) : ℝ :=
  exteriorLaplaceProfile (κ j) s uHat₁₀ x

theorem starOutgoingLaplaceProfile_def (κ : Fin 3 → ℝ) (s uHat₁₀ : ℝ)
    (j : Fin 3) (x : ℝ) :
    starOutgoingLaplaceProfile κ s uHat₁₀ j x = exteriorLaplaceProfile (κ j) s uHat₁₀ x :=
  rfl

/-- Uniqueness and right-hand boundary flux (`\eqref{eq24}`, `\eqref{eq26}`) of a decaying
Laplace-domain solution on an outgoing branch $j \in \{1, 2\}$ coupled by continuity
$\tilde{u}_j(0, s) = \tilde{u}_1(0, s)$:
$$\frac{\partial \tilde{u}_j}{\partial x}(0^+, s)
= -\frac{\sqrt{s}}{\kappa_j}\,\tilde{u}_1(0, s).$$ -/
theorem starGraph_outgoing_laplace_unique_flux {κ : Fin 3 → ℝ} {s : ℝ}
    (j : Fin 3) (hκj : 0 < κ j) (hs : 0 < s)
    {uHat : Fin 3 → ℝ → ℝ → ℝ}
    (hcont : ContinuousWithinAt (fun x ↦ uHat j x s) (Set.Ici 0) 0)
    (hode : IsExteriorLaplaceODE (κ j) s (fun x ↦ uHat j x s))
    (hdecay : Tendsto (fun x ↦ uHat j x s) atTop (nhds 0))
    (hvcont : uHat j 0 s = uHat 0 0 s) :
    (∀ x : ℝ, 0 ≤ x → uHat j x s = starOutgoingLaplaceProfile κ s (uHat 0 0 s) j x) ∧
      derivWithin (fun x ↦ uHat j x s) (Set.Ici 0) 0 =
        -(Real.sqrt s / κ j) * uHat 0 0 s := by
  have huniq := exteriorLaplaceProfile_unique hκj hs hcont hode hdecay
  rw [hvcont] at huniq
  refine ⟨fun x hx ↦ huniq x hx, ?_⟩
  have hprof : HasDerivWithinAt (exteriorLaplaceProfile (κ j) s (uHat 0 0 s))
      (-(Real.sqrt s / κ j) * exteriorLaplaceProfile (κ j) s (uHat 0 0 s) 0) (Set.Ici 0) 0 :=
    (exteriorLaplaceProfile_hasDerivAt (κ j) s (uHat 0 0 s) 0).hasDerivWithinAt
  have hcongr : HasDerivWithinAt (fun x ↦ uHat j x s)
      (-(Real.sqrt s / κ j) * exteriorLaplaceProfile (κ j) s (uHat 0 0 s) 0) (Set.Ici 0) 0 :=
    hprof.congr (fun x hx ↦ huniq x hx) (huniq 0 le_rfl)
  rw [hcongr.derivWithin (uniqueDiffWithinAt_Ici 0), exteriorLaplaceProfile_zero]

/-- Laplace-domain Dirichlet-to-Neumann vertex relation on the incoming branch $b_1$
(repaired `\eqref{eq27}`): eliminating the decaying exterior solutions on $b_2$ and $b_3$
via continuity and Kirchhoff's flux rule yields
$$\frac{\partial \tilde{u}_1}{\partial x}(0, s)
= -\frac{\kappa_2 + \kappa_3}{\kappa_1^2}\sqrt{s}\,\tilde{u}_1(0, s).$$ -/
theorem starGraph_incoming_laplace_dtn {κ : Fin 3 → ℝ} {s : ℝ}
    (hκ : ∀ j : Fin 3, 0 < κ j) (hs : 0 < s)
    {uHat : Fin 3 → ℝ → ℝ → ℝ} {uHat₁X₀ : ℝ}
    (hcont₁ : ContinuousWithinAt (fun x ↦ uHat 1 x s) (Set.Ici 0) 0)
    (hcont₂ : ContinuousWithinAt (fun x ↦ uHat 2 x s) (Set.Ici 0) 0)
    (hode₁ : IsExteriorLaplaceODE (κ 1) s (fun x ↦ uHat 1 x s))
    (hode₂ : IsExteriorLaplaceODE (κ 2) s (fun x ↦ uHat 2 x s))
    (hdecay₁ : Tendsto (fun x ↦ uHat 1 x s) atTop (nhds 0))
    (hdecay₂ : Tendsto (fun x ↦ uHat 2 x s) atTop (nhds 0))
    (hvcont₁ : uHat 1 0 s = uHat 0 0 s)
    (hvcont₂ : uHat 2 0 s = uHat 0 0 s)
    (hkirch : (κ 0) ^ 2 * uHat₁X₀ =
      (κ 1) ^ 2 * derivWithin (fun x ↦ uHat 1 x s) (Set.Ici 0) 0 +
      (κ 2) ^ 2 * derivWithin (fun x ↦ uHat 2 x s) (Set.Ici 0) 0) :
    uHat₁X₀ = -((κ 1 + κ 2) / (κ 0) ^ 2) * Real.sqrt s * uHat 0 0 s := by
  have hflux₁ := (starGraph_outgoing_laplace_unique_flux 1 (hκ 1) hs hcont₁ hode₁ hdecay₁ hvcont₁).2
  have hflux₂ := (starGraph_outgoing_laplace_unique_flux 2 (hκ 2) hs hcont₂ hode₂ hdecay₂ hvcont₂).2
  rw [hflux₁, hflux₂] at hkirch
  have hκ₀_ne : κ 0 ≠ 0 := (hκ 0).ne'
  have hκ₁_ne : κ 1 ≠ 0 := (hκ 1).ne'
  have hκ₂_ne : κ 2 ≠ 0 := (hκ 2).ne'
  have hsimpl : (κ 1) ^ 2 * (-(Real.sqrt s / κ 1) * uHat 0 0 s) +
      (κ 2) ^ 2 * (-(Real.sqrt s / κ 2) * uHat 0 0 s) =
      -(κ 1 + κ 2) * Real.sqrt s * uHat 0 0 s := by
    field_simp [hκ₁_ne, hκ₂_ne]
    ring
  rw [hsimpl] at hkirch
  calc uHat₁X₀
      = ((κ 0) ^ 2 * uHat₁X₀) / (κ 0) ^ 2 := by field_simp [hκ₀_ne]
    _ = (-(κ 1 + κ 2) * Real.sqrt s * uHat 0 0 s) / (κ 0) ^ 2 := by rw [hkirch]
    _ = -((κ 1 + κ 2) / (κ 0) ^ 2) * Real.sqrt s * uHat 0 0 s := by ring

/-- Time-domain non-local vertex boundary flux operator on the incoming branch $b_1$
(repaired `\eqref{eq:tbc27}`):
$$-\frac{\kappa_2 + \kappa_3}{\kappa_1^2\sqrt{\pi}}
\int_0^t \frac{1}{\sqrt{t - \tau}}\frac{\partial u_1(0, \tau)}{\partial \tau}\,d\tau.$$ -/
noncomputable def starGraphIncomingTBCFlux (κ : Fin 3 → ℝ) (g' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -((κ 1 + κ 2) / (κ 0) ^ 2) * halfDerivConv g' t

theorem starGraphIncomingTBCFlux_def (κ : Fin 3 → ℝ) (g' : ℝ → ℝ) (t : ℝ) :
    starGraphIncomingTBCFlux κ g' t =
      -((κ 1 + κ 2) / ((κ 0) ^ 2 * Real.sqrt Real.pi)) *
        ∫ τ in Set.Ioc (0 : ℝ) t, (t - τ) ^ (-(1 / 2 : ℝ)) * g' τ := by
  rw [starGraphIncomingTBCFlux, halfDerivConv_def]
  ring

/-- Laplace transform of `starGraphIncomingTBCFlux` matches the incoming vertex DtN relation
`starGraph_incoming_laplace_dtn` for $s > 0$ when $g(0) = 0$. -/
theorem laplaceTransform_starGraphIncomingTBCFlux (κ : Fin 3 → ℝ) {g g' : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s)
    (hcont : ContinuousWithinAt g (Set.Ici 0) 0)
    (hg0 : g 0 = 0)
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t)
    (hint_g : IntegrableOn (fun t ↦ g t * Real.exp (-s * t)) (Set.Ioi 0))
    (hint_g' : IntegrableOn (fun t ↦ g' t * Real.exp (-s * t)) (Set.Ioi 0))
    (htendsto : Tendsto (fun t ↦ g t * Real.exp (-s * t)) atTop (nhds 0))
    (hint_joint : Integrable
      (Set.indicator {p : ℝ × ℝ | p.2 < p.1}
        (fun p ↦ (p.1 - p.2) ^ (-(1 / 2 : ℝ)) * g' p.2 * Real.exp (-s * p.1)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ))))) :
    laplaceTransform (starGraphIncomingTBCFlux κ g') s =
      -((κ 1 + κ 2) / (κ 0) ^ 2) * Real.sqrt s * laplaceTransform g s := by
  have heq : starGraphIncomingTBCFlux κ g' =
      fun t ↦ -((κ 1 + κ 2) / (κ 0) ^ 2) * halfDerivConv g' t := rfl
  rw [heq, laplaceTransform_smul, laplaceTransform_halfDerivConv hs hint_joint,
    laplaceTransform_deriv_of_zero hcont hg0 hderiv hint_g hint_g' htendsto]
  have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  calc -((κ 1 + κ 2) / (κ 0) ^ 2) * ((1 / Real.sqrt s) * (s * laplaceTransform g s))
      = -((κ 1 + κ 2) / (κ 0) ^ 2) *
          ((1 / Real.sqrt s) * ((Real.sqrt s * Real.sqrt s) * laplaceTransform g s)) := by
        rw [hsq]
    _ = -((κ 1 + κ 2) / (κ 0) ^ 2) * Real.sqrt s * laplaceTransform g s := by
        field_simp [hsqrt_ne]

/-- Algebraic transparency equivalence (`\eqref{sum_r}`): for positive diffusivities
$\kappa_j > 0$, the star-graph DtN coefficient $(\kappa_2 + \kappa_3)/\kappa_1^2$ equals the
unbounded-line TBC coefficient $1/\kappa_1$ if and only if $\kappa_1 = \kappa_2 + \kappa_3$. -/
theorem starGraph_laplace_transparency_iff {κ : Fin 3 → ℝ} (hκ : ∀ j : Fin 3, 0 < κ j) :
    (κ 1 + κ 2) / (κ 0) ^ 2 = 1 / κ 0 ↔ SatisfiesDiffusivitySumRule κ := by
  have hκ₀_ne : κ 0 ≠ 0 := (hκ 0).ne'
  rw [SatisfiesDiffusivitySumRule]
  constructor
  · intro h
    have hmul := congrArg (fun r ↦ (κ 0) ^ 2 * r) h
    field_simp [hκ₀_ne] at hmul
    linarith
  · intro hsum
    rw [← hsum]
    field_simp [hκ₀_ne]

/-- Time-domain transparency theorem (`\eqref{sum_r}`, lines 418–426):
under `SatisfiesDiffusivitySumRule κ` ($\kappa_1 = \kappa_2 + \kappa_3$), the star-graph vertex
boundary operator `starGraphIncomingTBCFlux` coincides identically with the unbounded-line
exterior TBC operator `exteriorTBCFlux (κ 0)` (`\eqref{eq:TBC}`). Conversely, equality at any
time $t$ with nonzero half-derivative `halfDerivConv g' t ≠ 0` implies the sum rule. -/
theorem starGraph_time_tbc_transparency_iff {κ : Fin 3 → ℝ} (hκ : ∀ j : Fin 3, 0 < κ j)
    (g' : ℝ → ℝ) (t : ℝ) (hne : halfDerivConv g' t ≠ 0) :
    starGraphIncomingTBCFlux κ g' t = exteriorTBCFlux (κ 0) g' t ↔
      SatisfiesDiffusivitySumRule κ := by
  have hext : exteriorTBCFlux (κ 0) g' t = -(1 / κ 0) * halfDerivConv g' t := by
    rw [exteriorTBCFlux_def, halfDerivConv_def]
    ring
  rw [starGraphIncomingTBCFlux, hext, ← starGraph_laplace_transparency_iff hκ]
  constructor
  · intro h
    have h1 := mul_right_cancel₀ hne h
    linarith
  · intro h
    rw [h]

/-- Exact analytical reflectionless Gaussian profile on the three-bond star graph:
on the incoming branch $b_1 \sim (-\infty, 0]$ (`j = 0`), $u_1(x, t)$ equals the free-space
1D Gaussian solution with diffusivity $\kappa_1^2$; on the outgoing branches $b_2, b_3 \sim
[0, +\infty)$ (`j = 1, 2`), $u_j(x, t) = u_1((\kappa_1/\kappa_j)x, t)$. -/
noncomputable def starGraphTransparentGaussian (u₀ x₀ σ : ℝ) (κ : Fin 3 → ℝ)
    (j : Fin 3) (x t : ℝ) : ℝ :=
  if j = 0 then
    gaussianHeatSolution u₀ x₀ σ (κ 0) x t
  else
    gaussianHeatSolution u₀ x₀ σ (κ 0) ((κ 0 / κ j) * x) t

/-- On the incoming branch $b_1 \sim (-\infty, 0]$, `starGraphTransparentGaussian` coincides
identically with the free-space real-line Gaussian solution for all $(x, t)$. -/
@[simp]
theorem starGraphTransparentGaussian_incoming (u₀ x₀ σ : ℝ) (κ : Fin 3 → ℝ) (x t : ℝ) :
    starGraphTransparentGaussian u₀ x₀ σ κ 0 x t =
      gaussianHeatSolution u₀ x₀ σ (κ 0) x t := by
  simp [starGraphTransparentGaussian]

/-- `starGraphTransparentGaussian` satisfies vertex temperature continuity
$u_1(0, t) = u_2(0, t) = u_3(0, t)$ at $x = 0$ for all $t \in \mathbb{R}$. -/
theorem starGraphTransparentGaussian_satisfies_continuity (u₀ x₀ σ : ℝ) (κ : Fin 3 → ℝ) (t : ℝ) :
    SatisfiesVertexContinuity (starGraphTransparentGaussian u₀ x₀ σ κ) t := by
  simp [SatisfiesVertexContinuity, starGraphTransparentGaussian]

private lemma starGraphTransparentGaussian_branch_hasHeatDeriv1D (u₀ x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {κ : Fin 3 → ℝ} (hκ : ∀ j : Fin 3, 0 < κ j) (j : Fin 3) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasHeatDeriv1D (κ j) (starGraphTransparentGaussian u₀ x₀ σ κ j) x t := by
  by_cases hj : j = 0
  · subst hj
    have hfn : starGraphTransparentGaussian u₀ x₀ σ κ 0 =
        gaussianHeatSolution u₀ x₀ σ (κ 0) := by
      ext y s
      exact starGraphTransparentGaussian_incoming u₀ x₀ σ κ y s
    rw [hfn]
    exact gaussianHeatSolution_isHeatSolution1D u₀ x₀ hσ (κ 0) x t ht
  · have hfn : starGraphTransparentGaussian u₀ x₀ σ κ j =
        fun y s ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) ((κ 0 / κ j) * y) s := by
      ext y s
      simp [starGraphTransparentGaussian, hj]
    rw [hfn]
    set c : ℝ := κ 0 / κ j
    have hκj_ne : κ j ≠ 0 := (hκ j).ne'
    have hbase := gaussianHeatSolution_isHeatSolution1D u₀ x₀ hσ (κ 0) (c * x) t ht
    rcases hbase with ⟨ux, uxx, ut, hux, huxx, hut, heq⟩
    have hux_c : HasDerivAt (fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) (c * z) t)
        (ux * c) x :=
      (hux.comp x ((hasDerivAt_id x).const_mul c)).congr_deriv (by ring)
    have hux_all : ∀ y : ℝ,
        deriv (fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) (c * z) t) y =
          deriv (fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) z t) (c * y) * c := by
      intro y
      have hby := gaussianHeatSolution_isHeatSolution1D u₀ x₀ hσ (κ 0) (c * y) t ht
      rcases hby with ⟨uy, _, _, huy, _, _, _⟩
      have hcomp : HasDerivAt (fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) (c * z) t)
          (uy * c) y :=
        (huy.comp y ((hasDerivAt_id y).const_mul c)).congr_deriv (by ring)
      rw [hcomp.deriv, huy.deriv]
    have huxx_c : HasDerivAt
        (fun y ↦ deriv (fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) (c * z) t) y)
        ((uxx * c) * c) x := by
      have hfn2 : (fun y ↦ deriv (fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) (c * z) t) y) =
          fun y ↦ deriv (fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) z t) (c * y) * c := by
        ext y
        exact hux_all y
      rw [hfn2]
      exact ((huxx.comp x ((hasDerivAt_id x).const_mul c)).congr_deriv (by ring)).mul_const c
    refine ⟨ux * c, (uxx * c) * c, ut, hux_c, huxx_c, hut, ?_⟩
    rw [heq]
    dsimp [c]
    field_simp [hκj_ne]

/-- `starGraphTransparentGaussian` satisfies the bondwise heat equations (`\eqref{eq:heat2}`)
on all three bonds of the metric star graph. -/
theorem starGraphTransparentGaussian_satisfies_pde (u₀ x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {κ : Fin 3 → ℝ} (hκ : ∀ j : Fin 3, 0 < κ j) :
    StarGraphHeatEq κ (starGraphTransparentGaussian u₀ x₀ σ κ) := by
  intro j x t _ ht
  exact starGraphTransparentGaussian_branch_hasHeatDeriv1D u₀ x₀ hσ hκ j x ht

/-- Sufficiency and necessity of the diffusivity sum rule $\kappa_1 = \kappa_2 + \kappa_3$
for `starGraphTransparentGaussian`: for any non-trivial off-center pulse ($u_0 \ne 0$,
$x_0 \ne 0$, $\sigma > 0$, $t \ge 0$), `starGraphTransparentGaussian` satisfies the Kirchhoff
flux balance rule (`\eqref{eq:kirchhoff}`) at $x = 0$ if and only if
`SatisfiesDiffusivitySumRule κ` ($\kappa_1 = \kappa_2 + \kappa_3$). -/
theorem starGraphTransparentGaussian_kirchhoff_iff_sum_rule {u₀ x₀ σ t : ℝ}
    (hu₀ : u₀ ≠ 0) (hx₀ : x₀ ≠ 0) (hσ : 0 < σ) (ht : 0 ≤ t)
    {κ : Fin 3 → ℝ} (hκ : ∀ j : Fin 3, 0 < κ j) :
    SatisfiesKirchhoffRule κ
        (fun j τ ↦ deriv (fun z ↦ starGraphTransparentGaussian u₀ x₀ σ κ j z τ) 0) t ↔
      SatisfiesDiffusivitySumRule κ := by
  have hV : 0 < σ ^ 2 + 2 * (κ 0) ^ 2 * t := by
    have h1 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have h2 : 0 ≤ 2 * (κ 0) ^ 2 * t := by positivity
    linarith
  have hbase := gaussianHeatSolution_hasHeatDeriv1D u₀ x₀ σ (κ 0) 0 t hV
  rcases hbase with ⟨ux₀, _, _, hux₀, _, _, _⟩
  have hd0 : deriv (fun z ↦ starGraphTransparentGaussian u₀ x₀ σ κ 0 z t) 0 = ux₀ := by
    have hfn : (fun z ↦ starGraphTransparentGaussian u₀ x₀ σ κ 0 z t) =
        fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) z t := by
      ext z
      exact starGraphTransparentGaussian_incoming u₀ x₀ σ κ z t
    rw [hfn, hux₀.deriv]
  have hd_out : ∀ j : Fin 3, j ≠ 0 →
      deriv (fun z ↦ starGraphTransparentGaussian u₀ x₀ σ κ j z t) 0 =
        ux₀ * (κ 0 / κ j) := by
    intro j hj
    have hfn : (fun z ↦ starGraphTransparentGaussian u₀ x₀ σ κ j z t) =
        fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) ((κ 0 / κ j) * z) t := by
      ext z
      simp [starGraphTransparentGaussian, hj]
    rw [hfn]
    have h0 : (κ 0 / κ j) * 0 = 0 := mul_zero _
    have hux₀' : HasDerivAt (fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) z t)
        ux₀ ((κ 0 / κ j) * 0) := by
      rwa [h0]
    have hcomp : HasDerivAt (fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) ((κ 0 / κ j) * z) t)
        (ux₀ * (κ 0 / κ j)) 0 :=
      (hux₀'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul (κ 0 / κ j))).congr_deriv (by ring)
    exact hcomp.deriv
  have hd1 := hd_out 1 (by decide)
  have hd2 := hd_out 2 (by decide)
  have hux₀_ne : ux₀ ≠ 0 := by
    have hexp_pos : 0 < gaussianHeatSolution u₀ x₀ σ (κ 0) 0 t ∨
        gaussianHeatSolution u₀ x₀ σ (κ 0) 0 t < 0 := by
      rw [gaussianHeatSolution_def]
      have hsqrt_pos : 0 < Real.sqrt (σ ^ 2 + 2 * (κ 0) ^ 2 * t) := Real.sqrt_pos.mpr hV
      have hexp_gt : 0 < Real.exp (-((0 - x₀) ^ 2 / (2 * (σ ^ 2 + 2 * (κ 0) ^ 2 * t)))) :=
        Real.exp_pos _
      rcases lt_trichotomy u₀ 0 with hu_neg | rfl | hu_pos
      · right
        have hamp_neg : u₀ * σ / Real.sqrt (σ ^ 2 + 2 * (κ 0) ^ 2 * t) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hu_neg hσ) hsqrt_pos
        exact mul_neg_of_neg_of_pos hamp_neg hexp_gt
      · exact absurd rfl hu₀
      · left
        have hamp_pos : 0 < u₀ * σ / Real.sqrt (σ ^ 2 + 2 * (κ 0) ^ 2 * t) :=
          div_pos (mul_pos hu_pos hσ) hsqrt_pos
        exact mul_pos hamp_pos hexp_gt
    have hg_ne : gaussianHeatSolution u₀ x₀ σ (κ 0) 0 t ≠ 0 := by
      rcases hexp_pos with h1 | h2
      · exact h1.ne'
      · exact h2.ne
    have hV_ne : σ ^ 2 + 2 * (κ 0) ^ 2 * t ≠ 0 := hV.ne'
    have h0_eq : ux₀ = -((0 - x₀) / (σ ^ 2 + 2 * (κ 0) ^ 2 * t)) *
        gaussianHeatSolution u₀ x₀ σ (κ 0) 0 t := by
      have h1 : HasDerivAt (fun z ↦ z - x₀) 1 0 := (hasDerivAt_id (0 : ℝ)).sub_const x₀
      have h2 : HasDerivAt (fun z ↦ (z - x₀) ^ 2) (2 * (0 - x₀) ^ 1 * 1) 0 := h1.pow 2
      have h3 : HasDerivAt (fun z ↦ -((z - x₀) ^ 2 / (2 * (σ ^ 2 + 2 * (κ 0) ^ 2 * t))))
          (-(2 * (0 - x₀) ^ 1 * 1 / (2 * (σ ^ 2 + 2 * (κ 0) ^ 2 * t)))) 0 :=
        (h2.div_const _).neg
      have h4 : HasDerivAt (fun z ↦ gaussianHeatSolution u₀ x₀ σ (κ 0) z t)
          (-((0 - x₀) / (σ ^ 2 + 2 * (κ 0) ^ 2 * t)) *
            gaussianHeatSolution u₀ x₀ σ (κ 0) 0 t) 0 := by
        simp only [gaussianHeatSolution_def]
        refine ((h3.exp).const_mul (u₀ * σ / Real.sqrt (σ ^ 2 + 2 * (κ 0) ^ 2 * t))).congr_deriv ?_
        have h2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
        field_simp [h2_ne]
      exact hux₀.unique h4
    rw [h0_eq]
    intro hzero
    rcases mul_eq_zero.mp hzero with hfrac | hval
    · field_simp [hV_ne] at hfrac
      apply hx₀
      linarith
    · exact hg_ne hval
  rw [SatisfiesKirchhoffRule, SatisfiesDiffusivitySumRule, hd0, hd1, hd2]
  have hκ₀_ne : κ 0 ≠ 0 := (hκ 0).ne'
  have hκ₁_ne : κ 1 ≠ 0 := (hκ 1).ne'
  have hκ₂_ne : κ 2 ≠ 0 := (hκ 2).ne'
  have hrhs : (κ 1) ^ 2 * (ux₀ * (κ 0 / κ 1)) + (κ 2) ^ 2 * (ux₀ * (κ 0 / κ 2)) =
      κ 0 * ux₀ * (κ 1 + κ 2) := by
    field_simp [hκ₁_ne, hκ₂_ne]
  rw [hrhs]
  constructor
  · intro h
    have h1 : κ 0 * ux₀ * κ 0 = κ 0 * ux₀ * (κ 1 + κ 2) := by linarith
    have hprod_ne : κ 0 * ux₀ ≠ 0 := mul_ne_zero hκ₀_ne hux₀_ne
    exact mul_left_cancel₀ hprod_ne h1
  · intro hsum
    rw [hsum]
    ring

end Papers.arxiv_2608_12937
