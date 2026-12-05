module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19250.RadiusDependentCertificate

/-!
# Affine-in-Radius and Quadratic-FOM CoRE Certificates

Formalizes the polynomial/affine-in-radius and closed-form quadratic full-order model certificate
constructions of Section V-B (`\label{sec:burgers}`, line 483) of Luis Pabon, Johannes Köhler,
Revant Kasichainula, and Marco Pavone, *Full-Order Safety for Nonlinear Reduced-Order MPC*
(`arXiv:2610.19250v1`):

1. **Affine-in-Radius Quasimonotonicity and Certificate** (`\label{sec:burgers}`, line 483):
   `isQuasimonotoneNondecreasingOn_affine_radius` and `core_certificate_affine_radius`.
2. **Quadratic FOM with Linear Lifting** (`\label{sec:burgers}`, line 483):
   `quadraticFOMRHS`, `quadLinOp`, `linearComplProjToKer`, `quadM₀`, `quadM₁` (`quadM₁_def`),
   `quadM₂` (`quadM₂_def`), `quadB₀`, `quadraticFOM_satisfiesErrorBounds_affine`, and
   `core_certificate_quadraticFOM_linearLift`.

## Main declarations

* `Papers.arxiv_2610_19250.isQuasimonotoneNondecreasingOn_affine_radius`,
  `Papers.arxiv_2610_19250.core_certificate_affine_radius`.
* `Papers.arxiv_2610_19250.quadraticFOMRHS`, `Papers.arxiv_2610_19250.quadLinOp`,
  `Papers.arxiv_2610_19250.linearComplProjToKer`, `Papers.arxiv_2610_19250.quadM₀`,
  `Papers.arxiv_2610_19250.quadM₁`, `Papers.arxiv_2610_19250.quadM₁_def`,
  `Papers.arxiv_2610_19250.quadM₂`, `Papers.arxiv_2610_19250.quadM₂_def`,
  `Papers.arxiv_2610_19250.quadB₀`,
  `Papers.arxiv_2610_19250.quadraticFOM_satisfiesErrorBounds_affine`,
  `Papers.arxiv_2610_19250.core_certificate_quadraticFOM_linearLift`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section V-B
  `\label{sec:burgers}` (line 483).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_19250
open Matrix Set
open scoped InnerProductSpace NNReal

/-! ### 2. Section V-B Affine-in-Radius and Quadratic-FOM Certificates -/
section AffineAndQuadraticFOM

variable {X Z U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- **Affine-in-radius quasimonotonicity**: for $M(\rho) = M_0 + \rho_0 M_1 + \rho_1 M_2$ and
$b(\rho) = b_0 + \rho_0 b_1 + \rho_1 b_2$ with $M_0$ Metzler and $M_1, M_2, b_1, b_2 \ge 0$, the
quadratic comparison field $\rho \mapsto M(\rho)\rho + b(\rho)$ is quasimonotone nondecreasing on
$\{\rho \in \mathbb{R}^2 : \rho \ge 0\}$. -/
theorem isQuasimonotoneNondecreasingOn_affine_radius
    {M₀ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ} {b₀ b₁ b₂ : Fin 2 → ℝ}
    (hM₀ : M₀.IsMetzler) (hM₁ : ∀ i j, 0 ≤ M₁ i j) (hM₂ : ∀ i j, 0 ≤ M₂ i j)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) : ODE.IsQuasimonotoneNondecreasingOn {ρ : Fin 2 → ℝ | 0 ≤ ρ}
      (fun ρ ↦ (M₀ + ρ 0 • M₁ + ρ 1 • M₂) *ᵥ ρ + (b₀ + ρ 0 • b₁ + ρ 1 • b₂)) := by
  refine ODE.isQuasimonotoneNondecreasingOn_param_mulVec_add (fun _ hw ↦ hw)
    (fun w hw ↦ (hM₀.add (Matrix.IsMetzler.smul (hw 0) fun i j _ ↦ hM₁ i j)).add
      (Matrix.IsMetzler.smul (hw 1) fun i j _ ↦ hM₂ i j))
    (fun _ _ _ _ hle i j ↦ ?_) (fun _ _ _ _ hle i ↦ ?_)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hle 0) (hM₁ i j)))
      (mul_le_mul_of_nonneg_right (hle 1) (hM₂ i j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hle 0) (hb₁ i)))
      (mul_le_mul_of_nonneg_right (hle 1) (hb₂ i))

/-- **Section V-B polynomial affine-in-radius CoRE certificate**: for compact $\mathcal{Z},
\mathcal{U}$ and affine-in-$\rho$ comparison matrices $M(z, u, \rho) = M_0(z, u) + \rho_0 M_1(z, u)
+ \rho_1 M_2(z, u)$ and $b(z, u, \rho) = b_0(z, u) + \rho_0 b_1(z, u) + \rho_1 b_2(z, u)$ with
continuous $M_0, M_1, M_2, b_1, b_2$ and $M_1, M_2, b_1, b_2 \ge 0$ on $\mathcal{Z} \times
\mathcal{U}$, solving $\dot{\rho} = M(z, u, \rho)\rho + b(z, u, \rho)$ certifies
$(\|e_\parallel(t)\|, \|e_\perp(t)\|) \le \rho(t)$ on $[t_0, t_1]$ via Corollary 2. -/
theorem core_certificate_affine_radius [TopologicalSpace U]
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} (hPΦ : IsLeftInverseLifting P Φ)
    {ZSet : Set Z} {USet : Set U} {dBar t₀ t₁ : ℝ}
    {M₀ M₁ M₂ : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b₀ b₁ b₂ : Z → U → (Fin 2 → ℝ)}
    {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {ρ : ℝ → (Fin 2 → ℝ)}
    (hZ : IsCompact ZSet) (hU : IsCompact USet)
    (hM₀_cont : ∀ i j, ContinuousOn (fun p : Z × U ↦ M₀ p.1 p.2 i j) (ZSet ×ˢ USet))
    (hM₁_cont : ∀ i j, ContinuousOn (fun p : Z × U ↦ M₁ p.1 p.2 i j) (ZSet ×ˢ USet))
    (hM₂_cont : ∀ i j, ContinuousOn (fun p : Z × U ↦ M₂ p.1 p.2 i j) (ZSet ×ˢ USet))
    (hb₁_cont : ∀ i, ContinuousOn (fun p : Z × U ↦ b₁ p.1 p.2 i) (ZSet ×ˢ USet))
    (hb₂_cont : ∀ i, ContinuousOn (fun p : Z × U ↦ b₂ p.1 p.2 i) (ZSet ×ˢ USet))
    (hM₁_nn : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ i j, 0 ≤ M₁ z' u' i j)
    (hM₂_nn : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ i j, 0 ≤ M₂ z' u' i j)
    (hb₁_nn : ∀ z' ∈ ZSet, ∀ u' ∈ USet, 0 ≤ b₁ z' u')
    (hb₂_nn : ∀ z' ∈ ZSet, ∀ u' ∈ USet, 0 ≤ b₂ z' u')
    (hz : IsROMTrajectory R u t₀ t₁ z) (hx : IsFOMTrajectory F u d dBar t₀ t₁ x)
    (hΦ_diff : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ Φ (P (x t)))
    (hzu : ∀ t ∈ Ico t₀ t₁, z t ∈ ZSet ∧ u t ∈ USet)
    (hBounds : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ w : Fin 2 → ℝ, 0 ≤ w →
      SatisfiesErrorBoundsAt P Φ F R dBar w
        (fun z'' u'' ↦ (M₀ z'' u'' + w 0 • M₁ z'' u'' + w 1 • M₂ z'' u'') 0 0)
        (fun z'' u'' ↦ (M₀ z'' u'' + w 0 • M₁ z'' u'' + w 1 • M₂ z'' u'') 0 1)
        (fun z'' u'' ↦ (M₀ z'' u'' + w 0 • M₁ z'' u'' + w 1 • M₂ z'' u'') 1 0)
        (fun z'' u'' ↦ (M₀ z'' u'' + w 0 • M₁ z'' u'' + w 1 • M₂ z'' u'') 1 1)
        (fun z'' u'' ↦ (b₀ z'' u'' + w 0 • b₁ z'' u'' + w 1 • b₂ z'' u'') 0)
        (fun z'' u'' ↦ (b₀ z'' u'' + w 0 • b₁ z'' u'' + w 1 • b₂ z'' u'') 1) z' u')
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Icc t₀ t₁))
    (hρ_deriv : ∀ t ∈ Ico t₀ t₁, ∀ i,
      HasDerivWithinAt (fun s ↦ ρ s i)
        (((M₀ (z t) (u t) + ρ t 0 • M₁ (z t) (u t) + ρ t 1 • M₂ (z t) (u t)) *ᵥ ρ t +
          (b₀ (z t) (u t) + ρ t 0 • b₁ (z t) (u t) + ρ t 1 • b₂ (z t) (u t))) i) (Ici t) t)
    (hinit : errorNormVec P Φ (x t₀) (z t₀) ≤ ρ t₀) :
    ∀ t ∈ Icc t₀ t₁, errorNormVec P Φ (x t) (z t) ≤ ρ t := by
  let entry (c₀ c₁ c₂ : Z → U → ℝ) (z' : Z) (u' : U) (w : Fin 2 → ℝ) : ℝ :=
    c₀ z' u' + w 0 * c₁ z' u' + w 1 * c₂ z' u'
  have entry_cont {c₀ c₁ c₂ : Z → U → ℝ}
      (h0 : ContinuousOn (fun p : Z × U ↦ c₀ p.1 p.2) (ZSet ×ˢ USet))
      (h1 : ContinuousOn (fun p : Z × U ↦ c₁ p.1 p.2) (ZSet ×ˢ USet))
      (h2 : ContinuousOn (fun p : Z × U ↦ c₂ p.1 p.2) (ZSet ×ˢ USet)) :
      ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ entry c₀ c₁ c₂ p.1.1 p.1.2 p.2)
        ((ZSet ×ˢ USet) ×ˢ univ) := by
    have hp0 : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ c₀ p.1.1 p.1.2)
        ((ZSet ×ˢ USet) ×ˢ univ) := h0.comp continuousOn_fst fun _ h ↦ h.1
    have hp1 : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ c₁ p.1.1 p.1.2)
        ((ZSet ×ˢ USet) ×ˢ univ) := h1.comp continuousOn_fst fun _ h ↦ h.1
    have hp2 : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ c₂ p.1.1 p.1.2)
        ((ZSet ×ˢ USet) ×ˢ univ) := h2.comp continuousOn_fst fun _ h ↦ h.1
    have hw0 : Continuous (fun p : (Z × U) × (Fin 2 → ℝ) ↦ p.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have hw1 : Continuous (fun p : (Z × U) × (Fin 2 → ℝ) ↦ p.2 1) :=
      (continuous_apply 1).comp continuous_snd
    exact (hp0.add (hw0.continuousOn.mul hp1)).add (hw1.continuousOn.mul hp2)
  have entry_lip (c₀ c₁ c₂ : Z → U → ℝ)
      (h1 : ContinuousOn (fun p : Z × U ↦ c₁ p.1 p.2) (ZSet ×ˢ USet))
      (h2 : ContinuousOn (fun p : Z × U ↦ c₂ p.1 p.2) (ZSet ×ˢ USet)) :
      ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z' ∈ ZSet, ∀ u' ∈ USet,
        LipschitzOnWith L (entry c₀ c₁ c₂ z' u') (Metric.closedBall 0 Rad) := by
    intro Rad _
    obtain ⟨C1, hC1⟩ := (hZ.prod hU).exists_bound_of_continuousOn h1
    obtain ⟨C2, hC2⟩ := (hZ.prod hU).exists_bound_of_continuousOn h2
    refine ⟨⟨max C1 0 + max C2 0, add_nonneg (le_max_right _ _) (le_max_right _ _)⟩,
      fun z' hz' u' hu' ↦
        LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun w w' ↦ ?_)⟩
    have hc1 : |c₁ z' u'| ≤ max C1 0 := (Real.norm_eq_abs _ ▸ hC1 (z', u') ⟨hz', hu'⟩).trans
      (le_max_left _ _)
    have hc2 : |c₂ z' u'| ≤ max C2 0 := (Real.norm_eq_abs _ ▸ hC2 (z', u') ⟨hz', hu'⟩).trans
      (le_max_left _ _)
    have hd0 : |w 0 - w' 0| ≤ dist w w' := by
      simpa only [Real.dist_eq] using dist_le_pi_dist w w' 0
    have hd1 : |w 1 - w' 1| ≤ dist w w' := by
      simpa only [Real.dist_eq] using dist_le_pi_dist w w' 1
    rw [Real.dist_eq, show entry c₀ c₁ c₂ z' u' w - entry c₀ c₁ c₂ z' u' w' =
        (w 0 - w' 0) * c₁ z' u' + (w 1 - w' 1) * c₂ z' u' by simp [entry]; ring]
    calc |(w 0 - w' 0) * c₁ z' u' + (w 1 - w' 1) * c₂ z' u'|
      _ ≤ |w 0 - w' 0| * |c₁ z' u'| + |w 1 - w' 1| * |c₂ z' u'| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ dist w w' * max C1 0 + dist w w' * max C2 0 :=
          add_le_add (mul_le_mul hd0 hc1 (abs_nonneg _) dist_nonneg)
            (mul_le_mul hd1 hc2 (abs_nonneg _) dist_nonneg)
      _ = (↑(⟨max C1 0 + max C2 0, add_nonneg (le_max_right _ _) (le_max_right _ _)⟩ : ℝ≥0)) *
            dist w w' := by
          dsimp; ring
  have hmat_eq (z' : Z) (u' : U) (w : Fin 2 → ℝ) :
      rateMatrix
          (fun z'' u'' ↦ entry (fun a b ↦ M₀ a b 0 0) (fun a b ↦ M₁ a b 0 0)
            (fun a b ↦ M₂ a b 0 0) z'' u'' w)
          (fun z'' u'' ↦ entry (fun a b ↦ M₀ a b 0 1) (fun a b ↦ M₁ a b 0 1)
            (fun a b ↦ M₂ a b 0 1) z'' u'' w)
          (fun z'' u'' ↦ entry (fun a b ↦ M₀ a b 1 0) (fun a b ↦ M₁ a b 1 0)
            (fun a b ↦ M₂ a b 1 0) z'' u'' w)
          (fun z'' u'' ↦ entry (fun a b ↦ M₀ a b 1 1) (fun a b ↦ M₁ a b 1 1)
            (fun a b ↦ M₂ a b 1 1) z'' u'' w) z' u' =
        M₀ z' u' + w 0 • M₁ z' u' + w 1 • M₂ z' u' := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hvec_eq (z' : Z) (u' : U) (w : Fin 2 → ℝ) :
      forcingVec
          (fun z'' u'' ↦ entry (fun a b ↦ b₀ a b 0) (fun a b ↦ b₁ a b 0)
            (fun a b ↦ b₂ a b 0) z'' u'' w)
          (fun z'' u'' ↦ entry (fun a b ↦ b₀ a b 1) (fun a b ↦ b₁ a b 1)
            (fun a b ↦ b₂ a b 1) z'' u'' w) z' u' =
        b₀ z' u' + w 0 • b₁ z' u' + w 1 • b₂ z' u' := by
    ext i; fin_cases i <;> rfl
  refine core_certificate_radius_dependent hPΦ hZ hU
    (entry_cont (hM₀_cont 0 0) (hM₁_cont 0 0) (hM₂_cont 0 0))
    (entry_cont (hM₀_cont 0 1) (hM₁_cont 0 1) (hM₂_cont 0 1))
    (entry_cont (hM₀_cont 1 0) (hM₁_cont 1 0) (hM₂_cont 1 0))
    (entry_cont (hM₀_cont 1 1) (hM₁_cont 1 1) (hM₂_cont 1 1))
    (entry_lip _ _ _ (hM₁_cont 0 0) (hM₂_cont 0 0))
    (entry_lip _ _ _ (hM₁_cont 0 1) (hM₂_cont 0 1))
    (entry_lip _ _ _ (hM₁_cont 1 0) (hM₂_cont 1 0))
    (entry_lip _ _ _ (hM₁_cont 1 1) (hM₂_cont 1 1))
    (entry_lip _ _ _ (hb₁_cont 0) (hb₂_cont 0))
    (entry_lip _ _ _ (hb₁_cont 1) (hb₂_cont 1))
    hz hx hΦ_diff hzu
    (fun z' hz' u' hu' w hw ↦ by
      have hB := hBounds z' hz' u' hu' w hw
      simpa only [entry, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.add_apply, Pi.smul_apply] using hB)
    (fun z' hz' u' hu' w w' _ hle i j ↦ by
      rw [hmat_eq z' u' w, hmat_eq z' u' w']
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hle 0)
        (hM₁_nn z' hz' u' hu' i j)))
        (mul_le_mul_of_nonneg_right (hle 1) (hM₂_nn z' hz' u' hu' i j)))
    (fun z' hz' u' hu' w w' _ hle i ↦ by
      rw [hvec_eq z' u' w, hvec_eq z' u' w']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hle 0)
        (hb₁_nn z' hz' u' hu' i)))
        (mul_le_mul_of_nonneg_right (hle 1) (hb₂_nn z' hz' u' hu' i)))
    hρ_cont
    (fun t ht i ↦ by
      have hd := hρ_deriv t ht i
      rwa [← hmat_eq (z t) (u t) (ρ t), ← hvec_eq (z t) (u t) (ρ t)] at hd)
    hinit

end AffineAndQuadraticFOM

section QuadraticFOMDefs

/-- State-quadratic full-order vector field $F(x, u) := f_0(u) + A(u)x + B(u)(x, x)$ appearing
in discretized PDE models such as the viscous Burgers equation. -/
def quadraticFOMRHS {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f₀ : U → X) (A : U → (X →L[ℝ] X)) (B : U → (X →L[ℝ] X →L[ℝ] X))
    (x : X) (u : U) : X :=
  f₀ u + A u x + B u x x

/-- Definitional unfolding of `quadraticFOMRHS`. -/
theorem quadraticFOMRHS_def {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f₀ : U → X) (A : U → (X →L[ℝ] X)) (B : U → (X →L[ℝ] X →L[ℝ] X))
    (x : X) (u : U) :
    quadraticFOMRHS f₀ A B x u = f₀ u + A u x + B u x x := rfl

@[simp, grind =]
theorem quadraticFOMRHS_apply {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f₀ : U → X) (A : U → (X →L[ℝ] X)) (B : U → (X →L[ℝ] X →L[ℝ] X))
    (x : X) (u : U) :
    quadraticFOMRHS f₀ A B x u = f₀ u + A u x + B u x x := rfl

end QuadraticFOMDefs

section AffineAndQuadraticFOM

variable {X Z U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Linearization operator $A(u) + B(u)(Vz, \cdot) + B(u)(\cdot, Vz)$ of the quadratic FOM
`quadraticFOMRHS` along the linear lifting $\Phi = V$. -/
noncomputable def quadLinOp (V : Z →L[ℝ] X) (A : U → (X →L[ℝ] X))
    (B : U → (X →L[ℝ] X →L[ℝ] X)) (z : Z) (u : U) : X →L[ℝ] X :=
  A u + B u (V z) + (B u).flip (V z)

/-- Definitional unfolding of `quadLinOp`. -/
theorem quadLinOp_def (V : Z →L[ℝ] X) (A : U → (X →L[ℝ] X))
    (B : U → (X →L[ℝ] X →L[ℝ] X)) (z : Z) (u : U) :
    quadLinOp V A B z u = A u + B u (V z) + (B u).flip (V z) := rfl

/-- Oblique projection $I - V \circ P$ codomain-restricted to $\ker P$ under $P \circ V =
\mathrm{id}_Z$. -/
noncomputable def linearComplProjToKer (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (hPV : IsLeftInverseLifting P V) : X →L[ℝ] LinearMap.ker (P : X →ₗ[ℝ] Z) :=
  (ContinuousLinearMap.id ℝ X - V.comp P).codRestrict (LinearMap.ker (P : X →ₗ[ℝ] Z))
    fun v ↦ by
      rw [LinearMap.mem_ker]
      simp [map_sub, hPV (P v)]

/-- Definitional unfolding of the ambient coercion of `linearComplProjToKer`. -/
@[simp, grind =]
theorem coe_linearComplProjToKer (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (hPV : IsLeftInverseLifting P V) (v : X) :
    ((linearComplProjToKer P V hPV v : LinearMap.ker (P : X →ₗ[ℝ] Z)) : X) = v - V (P v) := rfl

/-- Constant-in-radius rate matrix $M_0(z, u)$ for `quadraticFOMRHS` with linear lifting $V$. -/
noncomputable def quadM₀ (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (hPV : IsLeftInverseLifting P V) (A : U → (X →L[ℝ] X))
    (B : U → (X →L[ℝ] X →L[ℝ] X)) (z : Z) (u : U) : Matrix (Fin 2) (Fin 2) ℝ :=
  let L := quadLinOp V A B z u
  let Q₀ := ContinuousLinearMap.id ℝ X - V.comp P
  let Qker := linearComplProjToKer P V hPV
  let kerP := LinearMap.ker (P : X →ₗ[ℝ] Z)
  !![((P.comp L).comp V).logNorm, ‖(P.comp L).comp kerP.subtypeL‖;
     ‖(Q₀.comp L).comp V‖, (Qker.comp (L.comp kerP.subtypeL)).logNorm]

/-- Definitional unfolding of `quadM₀`. -/
theorem quadM₀_def (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (hPV : IsLeftInverseLifting P V) (A : U → (X →L[ℝ] X))
    (B : U → (X →L[ℝ] X →L[ℝ] X)) (z : Z) (u : U) :
    quadM₀ P V hPV A B z u =
      !![((P.comp (quadLinOp V A B z u)).comp V).logNorm,
          ‖(P.comp (quadLinOp V A B z u)).comp (LinearMap.ker (P : X →ₗ[ℝ] Z)).subtypeL‖;
        ‖((ContinuousLinearMap.id ℝ X - V.comp P).comp (quadLinOp V A B z u)).comp V‖,
          ((linearComplProjToKer P V hPV).comp
            ((quadLinOp V A B z u).comp
              (LinearMap.ker (P : X →ₗ[ℝ] Z)).subtypeL)).logNorm] := rfl

/-- Tangential-radius slope matrix $M_1(z, u)$ multiplying $\rho_0$ for `quadraticFOMRHS`. -/
noncomputable def quadM₁ (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (B : U → (X →L[ℝ] X →L[ℝ] X)) (_ : Z) (u : U) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Q₀ := ContinuousLinearMap.id ℝ X - V.comp P
  !![‖P‖ * ‖B u‖ * ‖V‖ ^ 2, 2 * ‖P‖ * ‖B u‖ * ‖V‖;
     ‖Q₀‖ * ‖B u‖ * ‖V‖ ^ 2, 2 * ‖Q₀‖ * ‖B u‖ * ‖V‖]

/-- Definitional unfolding of `quadM₁`. -/
theorem quadM₁_def (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (B : U → (X →L[ℝ] X →L[ℝ] X)) (z : Z) (u : U) :
    quadM₁ P V B z u =
      !![‖P‖ * ‖B u‖ * ‖V‖ ^ 2, 2 * ‖P‖ * ‖B u‖ * ‖V‖;
        ‖ContinuousLinearMap.id ℝ X - V.comp P‖ * ‖B u‖ * ‖V‖ ^ 2,
          2 * ‖ContinuousLinearMap.id ℝ X - V.comp P‖ * ‖B u‖ * ‖V‖] := rfl

/-- Transverse-radius slope matrix $M_2(z, u)$ multiplying $\rho_1$ for `quadraticFOMRHS`. -/
noncomputable def quadM₂ (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (B : U → (X →L[ℝ] X →L[ℝ] X)) (_ : Z) (u : U) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Q₀ := ContinuousLinearMap.id ℝ X - V.comp P
  !![0, ‖P‖ * ‖B u‖; 0, ‖Q₀‖ * ‖B u‖]

/-- Definitional unfolding of `quadM₂`. -/
theorem quadM₂_def (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (B : U → (X →L[ℝ] X →L[ℝ] X)) (z : Z) (u : U) :
    quadM₂ P V B z u =
      !![0, ‖P‖ * ‖B u‖; 0, ‖ContinuousLinearMap.id ℝ X - V.comp P‖ * ‖B u‖] := rfl

/-- Constant-in-radius residual and disturbance forcing $b_0(z, u)$ for `quadraticFOMRHS`. -/
noncomputable def quadB₀ (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (f₀ : U → X) (A : U → (X →L[ℝ] X)) (B : U → (X →L[ℝ] X →L[ℝ] X)) (R : Z → U → Z)
    (dBar : ℝ) (z : Z) (u : U) : Fin 2 → ℝ :=
  let Q₀ := ContinuousLinearMap.id ℝ X - V.comp P
  ![‖tangentialDrift P V (quadraticFOMRHS f₀ A B) R z u 0 0‖ + ‖P‖ * max 0 dBar,
    ‖transverseDrift P V (quadraticFOMRHS f₀ A B) z u 0 0‖ + ‖Q₀‖ * max 0 dBar]

/-- Definitional unfolding of `quadB₀`. -/
theorem quadB₀_def (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (f₀ : U → X) (A : U → (X →L[ℝ] X)) (B : U → (X →L[ℝ] X →L[ℝ] X)) (R : Z → U → Z)
    (dBar : ℝ) (z : Z) (u : U) :
    quadB₀ P V f₀ A B R dBar z u =
      ![‖tangentialDrift P V (quadraticFOMRHS f₀ A B) R z u 0 0‖ + ‖P‖ * max 0 dBar,
        ‖transverseDrift P V (quadraticFOMRHS f₀ A B) z u 0 0‖ +
          ‖ContinuousLinearMap.id ℝ X - V.comp P‖ * max 0 dBar] := rfl

private lemma quadLinOp_continuousOn [TopologicalSpace U] {V : Z →L[ℝ] X}
    {A : U → (X →L[ℝ] X)} {B : U → (X →L[ℝ] X →L[ℝ] X)} {ZSet : Set Z} {USet : Set U}
    (hA : ContinuousOn A USet) (hB : ContinuousOn B USet) :
    ContinuousOn (fun p : Z × U ↦ quadLinOp V A B p.1 p.2) (ZSet ×ˢ USet) := by
  have hAu : ContinuousOn (fun p : Z × U ↦ A p.2) (ZSet ×ˢ USet) :=
    hA.comp continuousOn_snd fun _ hp ↦ hp.2
  have hBu : ContinuousOn (fun p : Z × U ↦ B p.2) (ZSet ×ˢ USet) :=
    hB.comp continuousOn_snd fun _ hp ↦ hp.2
  have hVz : ContinuousOn (fun p : Z × U ↦ V p.1) (ZSet ×ˢ USet) :=
    (V.continuous.comp continuous_fst).continuousOn
  have hBflip : ContinuousOn (fun p : Z × U ↦ (B p.2).flip) (ZSet ×ˢ USet) :=
    (ContinuousLinearMap.flipₗᵢ ℝ X X X).continuous.comp_continuousOn hBu
  exact (hAu.add (hBu.clm_apply hVz)).add (hBflip.clm_apply hVz)

/-- **Closed-form affine-in-radius error bounds for quadratic FOM dynamics with linear lifting**
(`\label{sec:burgers}`, line 483): for $F(x, u) = f_0(u) + A(u)x + B(u)(x, x)$ and $\Phi = V$,
the drift increments and residuals yield closed-form comparison matrices $M_0(z, u) + \rho_0
M_1(z, u) + \rho_1 M_2(z, u)$ and constant forcing $b_0(z, u)$ with $M_1, M_2 \ge 0$ satisfying
`SatisfiesErrorBoundsAt` on $\mathcal{E}_w$ for every $w \ge 0$. -/
theorem quadraticFOM_satisfiesErrorBounds_affine {P : X →L[ℝ] Z} {V : Z →L[ℝ] X}
    (hPV : IsLeftInverseLifting P V) (f₀ : U → X) (A : U → (X →L[ℝ] X))
    (B : U → (X →L[ℝ] X →L[ℝ] X)) (R : Z → U → Z) (dBar : ℝ) (z : Z) (u : U) :
    let M₀ := quadM₀ P V hPV A B
    let M₁ := quadM₁ P V B
    let M₂ := quadM₂ P V B
    let b₀ := quadB₀ P V f₀ A B R dBar
    (∀ i j, 0 ≤ M₁ z u i j) ∧ (∀ i j, 0 ≤ M₂ z u i j) ∧
    ∀ w : Fin 2 → ℝ, 0 ≤ w →
      SatisfiesErrorBoundsAt P V (quadraticFOMRHS f₀ A B) R dBar w
        (fun z' u' ↦ (M₀ z' u' + w 0 • M₁ z' u' + w 1 • M₂ z' u') 0 0)
        (fun z' u' ↦ (M₀ z' u' + w 0 • M₁ z' u' + w 1 • M₂ z' u') 0 1)
        (fun z' u' ↦ (M₀ z' u' + w 0 • M₁ z' u' + w 1 • M₂ z' u') 1 0)
        (fun z' u' ↦ (M₀ z' u' + w 0 • M₁ z' u' + w 1 • M₂ z' u') 1 1)
        (fun z' u' ↦ b₀ z' u' 0) (fun z' u' ↦ b₀ z' u' 1) z u := by
  intro M₀ M₁ M₂ b₀
  have hM₁_nn : ∀ i j, 0 ≤ M₁ z u i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> exact by dsimp [M₁, quadM₁]; positivity
  have hM₂_nn : ∀ i j, 0 ≤ M₂ z u i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> exact by dsimp [M₂, quadM₂]; positivity
  refine ⟨hM₁_nn, hM₂_nn, fun w hw ↦ ?_⟩
  let Q₀ : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - V.comp P
  let Qker : X →L[ℝ] LinearMap.ker (P : X →ₗ[ℝ] Z) := linearComplProjToKer P V hPV
  let kerP := LinearMap.ker (P : X →ₗ[ℝ] Z)
  let L : X →L[ℝ] X := quadLinOp V A B z u
  have hF_diff (x₀ δ : X) :
      quadraticFOMRHS f₀ A B (x₀ + δ) u - quadraticFOMRHS f₀ A B x₀ u =
        A u δ + B u x₀ δ + B u δ x₀ + B u δ δ := by
    simp only [quadraticFOMRHS_apply, map_add, add_apply]
    abel
  have hL_apply (v : X) : L v = A u v + B u (V z) v + B u v (V z) := rfl
  have h01_nn : 0 ≤ (M₀ z u + w 0 • M₁ z u + w 1 • M₂ z u) 0 1 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M₀, quadM₀, M₁, quadM₁,
      M₂, quadM₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hw0 : 0 ≤ w 0 := hw 0
    have hw1 : 0 ≤ w 1 := hw 1
    positivity
  have h10_nn : 0 ≤ (M₀ z u + w 0 • M₁ z u + w 1 • M₂ z u) 1 0 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M₀, quadM₀, M₁, quadM₁,
      M₂, quadM₂, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero]
    have hw0 : 0 ≤ w 0 := hw 0
    positivity
  have hb0_nn : 0 ≤ b₀ z u 0 := by dsimp [b₀, quadB₀]; positivity
  have hb1_nn : 0 ≤ b₀ z u 1 := by dsimp [b₀, quadB₀]; positivity
  refine ⟨h01_nn, h10_nn, hb0_nn, hb1_nn, ?_, ?_⟩
  · rintro ⟨ePar, ePerp⟩ ⟨hPe, hePar, hePerp⟩
    have hpar_split :
        tangentialDrift P V (quadraticFOMRHS f₀ A B) R z u ePar 0 -
          tangentialDrift P V (quadraticFOMRHS f₀ A B) R z u 0 0 =
        ((P.comp L).comp V) ePar + P (B u (V ePar) (V ePar)) := by
      rw [tangentialDrift_apply, tangentialDrift_apply, add_zero, add_zero, add_zero, map_add,
        sub_sub_sub_cancel_right, ← map_sub, hF_diff (V z) (V ePar)]
      simp only [ContinuousLinearMap.comp_apply, L, quadLinOp, add_apply,
        ContinuousLinearMap.flip_apply, map_add]
    have hperp0_split :
        transverseDrift P V (quadraticFOMRHS f₀ A B) z u ePar 0 -
          transverseDrift P V (quadraticFOMRHS f₀ A B) z u 0 0 =
        ((Q₀.comp L).comp V) ePar + Q₀ (B u (V ePar) (V ePar)) := by
      rw [transverseDrift_apply, transverseDrift_apply, obliqueProj_of_linear,
        obliqueProj_of_linear, add_zero, add_zero, add_zero, ← map_sub]
      rw [show V (z + ePar) = V z + V ePar from map_add V z ePar, hF_diff (V z) (V ePar)]
      simp only [ContinuousLinearMap.comp_apply, Q₀, L, quadLinOp, add_apply,
        ContinuousLinearMap.flip_apply, map_add]
    have hpar_perp_split :
        tangentialDrift P V (quadraticFOMRHS f₀ A B) R z u ePar ePerp -
          tangentialDrift P V (quadraticFOMRHS f₀ A B) R z u ePar 0 =
        ((P.comp L).comp kerP.subtypeL) ⟨ePerp, LinearMap.mem_ker.mpr hPe⟩ +
          P (B u (V ePar) ePerp + B u ePerp (V ePar) + B u ePerp ePerp) := by
      rw [tangentialDrift_apply, tangentialDrift_apply, add_zero, sub_sub_sub_cancel_right,
        ← map_sub, hF_diff (V (z + ePar)) ePerp,
        show V (z + ePar) = V z + V ePar from map_add V z ePar]
      simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        L, quadLinOp, add_apply, ContinuousLinearMap.flip_apply, map_add]
      abel
    have hperp_split :
        transverseDrift P V (quadraticFOMRHS f₀ A B) z u ePar ePerp -
          transverseDrift P V (quadraticFOMRHS f₀ A B) z u ePar 0 =
        Q₀ (L ePerp) + Q₀ (B u (V ePar) ePerp + B u ePerp (V ePar) + B u ePerp ePerp) := by
      rw [transverseDrift_apply, transverseDrift_apply, obliqueProj_of_linear,
        add_zero, ← map_sub, hF_diff (V (z + ePar)) ePerp,
        show V (z + ePar) = V z + V ePar from map_add V z ePar]
      simp only [Q₀, L, quadLinOp, add_apply,
        ContinuousLinearMap.flip_apply, map_add]
      abel
    have hB_bilin (a b : X) : ‖B u a b‖ ≤ ‖B u‖ * ‖a‖ * ‖b‖ :=
      ((B u a).le_opNorm b).trans (mul_le_mul_of_nonneg_right ((B u).le_opNorm a) (norm_nonneg b))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpar_split, inner_add_right]
      have h1 := ((P.comp L).comp V).inner_le_logNorm_mul_norm_sq ePar
      have h2 : ⟪ePar, P (B u (V ePar) (V ePar))⟫_ℝ ≤
          w 0 * (‖P‖ * ‖B u‖ * ‖V‖ ^ 2) * ‖ePar‖ ^ 2 := by
        have hcs := real_inner_le_norm ePar (P (B u (V ePar) (V ePar)))
        have hPB : ‖P (B u (V ePar) (V ePar))‖ ≤ ‖P‖ * (‖B u‖ * (‖V‖ * ‖ePar‖) * (‖V‖ * ‖ePar‖)) :=
          (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((hB_bilin (V ePar) (V ePar)).trans (mul_le_mul (mul_le_mul_of_nonneg_left
              (V.le_opNorm ePar) (by positivity)) (V.le_opNorm ePar) (norm_nonneg _)
              (by positivity))) (norm_nonneg P))
        have hPB' : ‖P (B u (V ePar) (V ePar))‖ ≤ ‖P‖ * ‖B u‖ * ‖V‖ ^ 2 * ‖ePar‖ ^ 2 := by
          linarith [show ‖P‖ * (‖B u‖ * (‖V‖ * ‖ePar‖) * (‖V‖ * ‖ePar‖)) =
            ‖P‖ * ‖B u‖ * ‖V‖ ^ 2 * ‖ePar‖ ^ 2 by ring]
        have h3 : ‖ePar‖ * ‖P (B u (V ePar) (V ePar))‖ ≤
            (‖P‖ * ‖B u‖ * ‖V‖ ^ 2 * ‖ePar‖) * ‖ePar‖ ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hPB' (norm_nonneg ePar)]
        have h4 : ‖P‖ * ‖B u‖ * ‖V‖ ^ 2 * ‖ePar‖ ≤ w 0 * (‖P‖ * ‖B u‖ * ‖V‖ ^ 2) := by
          have : 0 ≤ ‖P‖ * ‖B u‖ * ‖V‖ ^ 2 := by positivity
          nlinarith
        exact hcs.trans (h3.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)))
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M₀, quadM₀, M₁, quadM₁,
        M₂, quadM₂, Matrix.of_apply, Matrix.cons_val_zero, mul_zero, add_zero]
      linarith
    · rw [hperp0_split]
      have h1 : ‖((Q₀.comp L).comp V) ePar‖ ≤ ‖(Q₀.comp L).comp V‖ * ‖ePar‖ :=
        ((Q₀.comp L).comp V).le_opNorm ePar
      have h2 : ‖Q₀ (B u (V ePar) (V ePar))‖ ≤ w 0 * (‖Q₀‖ * ‖B u‖ * ‖V‖ ^ 2) * ‖ePar‖ := by
        have hQB : ‖Q₀ (B u (V ePar) (V ePar))‖ ≤ ‖Q₀‖ * ‖B u‖ * ‖V‖ ^ 2 * ‖ePar‖ ^ 2 :=
          (Q₀.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
            ((hB_bilin (V ePar) (V ePar)).trans (mul_le_mul (mul_le_mul_of_nonneg_left
              (V.le_opNorm ePar) (by positivity)) (V.le_opNorm ePar) (norm_nonneg _)
              (by positivity))) (norm_nonneg Q₀)).trans_eq (by ring))
        have h3 : ‖Q₀‖ * ‖B u‖ * ‖V‖ ^ 2 * ‖ePar‖ ^ 2 ≤
            w 0 * (‖Q₀‖ * ‖B u‖ * ‖V‖ ^ 2) * ‖ePar‖ := by
          have hnn : 0 ≤ ‖Q₀‖ * ‖B u‖ * ‖V‖ ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hePar hnn)
            (norm_nonneg ePar)]
        exact hQB.trans h3
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M₀, quadM₀, M₁, quadM₁,
        M₂, quadM₂, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero]
      exact (norm_add_le _ _).trans (by nlinarith)
    · rw [hpar_perp_split]
      let eK : kerP := ⟨ePerp, LinearMap.mem_ker.mpr hPe⟩
      have h1 : ‖((P.comp L).comp kerP.subtypeL) eK‖ ≤ ‖(P.comp L).comp kerP.subtypeL‖ * ‖ePerp‖ :=
        ((P.comp L).comp kerP.subtypeL).le_opNorm eK
      have h2 : ‖P (B u (V ePar) ePerp + B u ePerp (V ePar) + B u ePerp ePerp)‖ ≤
          (w 0 * (2 * ‖P‖ * ‖B u‖ * ‖V‖) + w 1 * (‖P‖ * ‖B u‖)) * ‖ePerp‖ := by
        have hb1 : ‖B u (V ePar) ePerp‖ ≤ ‖B u‖ * ‖V‖ * w 0 * ‖ePerp‖ := by
          have h0 := (hB_bilin (V ePar) ePerp).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (V.le_opNorm ePar)
              (norm_nonneg (B u))) (norm_nonneg ePerp))
          nlinarith [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hePar (by positivity : 0 ≤ ‖B u‖ * ‖V‖))
            (norm_nonneg ePerp)]
        have hb2 : ‖B u ePerp (V ePar)‖ ≤ ‖B u‖ * ‖V‖ * w 0 * ‖ePerp‖ := by
          have h0 := (hB_bilin ePerp (V ePar)).trans
            (mul_le_mul_of_nonneg_left (V.le_opNorm ePar) (by positivity))
          nlinarith [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hePar (by positivity : 0 ≤ ‖B u‖ * ‖V‖))
            (norm_nonneg ePerp)]
        have hb3 : ‖B u ePerp ePerp‖ ≤ ‖B u‖ * w 1 * ‖ePerp‖ := by
          nlinarith [hB_bilin ePerp ePerp,
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hePerp (norm_nonneg (B u)))
              (norm_nonneg ePerp)]
        have hsum : ‖B u (V ePar) ePerp + B u ePerp (V ePar) + B u ePerp ePerp‖ ≤
            (2 * ‖B u‖ * ‖V‖ * w 0 + ‖B u‖ * w 1) * ‖ePerp‖ := by
          exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
            (by linarith)
        exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hsum (norm_nonneg P)).trans_eq
          (by ring))
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M₀, quadM₀, M₁, quadM₁,
        M₂, quadM₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (norm_add_le _ _).trans (by nlinarith)
    · rw [hperp_split, inner_add_right]
      let eK : kerP := ⟨ePerp, LinearMap.mem_ker.mpr hPe⟩
      have h1 : ⟪ePerp, Q₀ (L ePerp)⟫_ℝ ≤
          (Qker.comp (L.comp kerP.subtypeL)).logNorm * ‖ePerp‖ ^ 2 := by
        have heq : ⟪ePerp, Q₀ (L ePerp)⟫_ℝ = ⟪eK, (Qker.comp (L.comp kerP.subtypeL)) eK⟫_ℝ := rfl
        rw [heq]
        exact (Qker.comp (L.comp kerP.subtypeL)).inner_le_logNorm_mul_norm_sq eK
      have h2 : ⟪ePerp, Q₀ (B u (V ePar) ePerp + B u ePerp (V ePar) + B u ePerp ePerp)⟫_ℝ ≤
          (w 0 * (2 * ‖Q₀‖ * ‖B u‖ * ‖V‖) + w 1 * (‖Q₀‖ * ‖B u‖)) * ‖ePerp‖ ^ 2 := by
        have hb1 : ‖B u (V ePar) ePerp‖ ≤ ‖B u‖ * ‖V‖ * w 0 * ‖ePerp‖ := by
          have h0 := (hB_bilin (V ePar) ePerp).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (V.le_opNorm ePar)
              (norm_nonneg (B u))) (norm_nonneg ePerp))
          nlinarith [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hePar (by positivity : 0 ≤ ‖B u‖ * ‖V‖))
            (norm_nonneg ePerp)]
        have hb2 : ‖B u ePerp (V ePar)‖ ≤ ‖B u‖ * ‖V‖ * w 0 * ‖ePerp‖ := by
          have h0 := (hB_bilin ePerp (V ePar)).trans
            (mul_le_mul_of_nonneg_left (V.le_opNorm ePar) (by positivity))
          nlinarith [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hePar (by positivity : 0 ≤ ‖B u‖ * ‖V‖))
            (norm_nonneg ePerp)]
        have hb3 : ‖B u ePerp ePerp‖ ≤ ‖B u‖ * w 1 * ‖ePerp‖ := by
          nlinarith [hB_bilin ePerp ePerp,
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hePerp (norm_nonneg (B u)))
              (norm_nonneg ePerp)]
        have hsum : ‖Q₀ (B u (V ePar) ePerp + B u ePerp (V ePar) + B u ePerp ePerp)‖ ≤
            (w 0 * (2 * ‖Q₀‖ * ‖B u‖ * ‖V‖) + w 1 * (‖Q₀‖ * ‖B u‖)) * ‖ePerp‖ := by
          have hinner_sum : ‖B u (V ePar) ePerp + B u ePerp (V ePar) + B u ePerp ePerp‖ ≤
              (2 * ‖B u‖ * ‖V‖ * w 0 + ‖B u‖ * w 1) * ‖ePerp‖ :=
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
          exact (Q₀.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hinner_sum
            (norm_nonneg Q₀)).trans_eq (by ring))
        exact (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hsum (norm_nonneg ePerp)).trans_eq (by ring))
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M₀, quadM₀, M₁, quadM₁,
        M₂, quadM₂, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
  · intro ePar _
    have hd_le : dBar ≤ max 0 dBar := le_max_right 0 dBar
    refine ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_le (norm_nonneg P)), ?_⟩
    rw [obliqueProj_of_linear]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_le (norm_nonneg Q₀))

/-- **Section V-B full quadratic-FOM + linear-lift CoRE certificate**: if $F(x, u) = f_0(u) +
A(u)x + B(u)(x, x)$ with $A, B$ continuous on compact $\mathcal{U}$, $\Phi = V$ is a continuous
linear lifting with left inverse $P$ on compact $\mathcal{Z}$, and $\rho$ solves the closed-form
affine-in-$\rho$ comparison system $\dot{\rho} = (M_0 + \rho_0 M_1 + \rho_1 M_2)\rho + b_0$,
then $(\|e_\parallel(t)\|, \|e_\perp(t)\|) \le \rho(t)$ on $[t_0, t_1]$ without any barrier
$\rho < \bar{\rho}$. -/
theorem core_certificate_quadraticFOM_linearLift [TopologicalSpace U]
    {P : X →L[ℝ] Z} {V : Z →L[ℝ] X} (hPV : IsLeftInverseLifting P V)
    {f₀ : U → X} {A : U → (X →L[ℝ] X)} {B : U → (X →L[ℝ] X →L[ℝ] X)} {R : Z → U → Z}
    {ZSet : Set Z} {USet : Set U} {dBar t₀ t₁ : ℝ}
    (hZ : IsCompact ZSet) (hU : IsCompact USet)
    (hA_cont : ContinuousOn A USet) (hB_cont : ContinuousOn B USet)
    {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {ρ : ℝ → (Fin 2 → ℝ)}
    (hz : IsROMTrajectory R u t₀ t₁ z)
    (hx : IsFOMTrajectory (quadraticFOMRHS f₀ A B) u d dBar t₀ t₁ x)
    (hzu : ∀ t ∈ Ico t₀ t₁, z t ∈ ZSet ∧ u t ∈ USet)
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Icc t₀ t₁))
    (hρ_deriv : ∀ t ∈ Ico t₀ t₁, ∀ i,
      HasDerivWithinAt (fun s ↦ ρ s i)
        (((quadM₀ P V hPV A B (z t) (u t) +
            ρ t 0 • quadM₁ P V B (z t) (u t) +
            ρ t 1 • quadM₂ P V B (z t) (u t)) *ᵥ ρ t +
          quadB₀ P V f₀ A B R dBar (z t) (u t)) i) (Ici t) t)
    (hinit : errorNormVec P V (x t₀) (z t₀) ≤ ρ t₀) :
    ∀ t ∈ Icc t₀ t₁, errorNormVec P V (x t) (z t) ≤ ρ t := by
  let M₀ := quadM₀ P V hPV A B
  let M₁ := quadM₁ P V B
  let M₂ := quadM₂ P V B
  let b₀ := quadB₀ P V f₀ A B R dBar
  have hL_cont : ContinuousOn (fun p : Z × U ↦ quadLinOp V A B p.1 p.2) (ZSet ×ˢ USet) :=
    quadLinOp_continuousOn hA_cont hB_cont
  have hB_prod : ContinuousOn (fun p : Z × U ↦ ‖B p.2‖) (ZSet ×ˢ USet) :=
    continuous_norm.comp_continuousOn (hB_cont.comp continuousOn_snd fun _ h ↦ h.2)
  have hM₀_cont : ∀ i j, ContinuousOn (fun p : Z × U ↦ M₀ p.1 p.2 i j) (ZSet ×ˢ USet) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact ContinuousLinearMap.continuous_logNorm.comp_continuousOn
        ((continuousOn_const.clm_comp hL_cont).clm_comp continuousOn_const)
    · exact continuous_norm.comp_continuousOn
        ((continuousOn_const.clm_comp hL_cont).clm_comp continuousOn_const)
    · exact continuous_norm.comp_continuousOn
        ((continuousOn_const.clm_comp hL_cont).clm_comp continuousOn_const)
    · exact ContinuousLinearMap.continuous_logNorm.comp_continuousOn
        (continuousOn_const.clm_comp (hL_cont.clm_comp continuousOn_const))
  have hM₁_cont : ∀ i j, ContinuousOn (fun p : Z × U ↦ M₁ p.1 p.2 i j) (ZSet ×ˢ USet) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact ((continuousOn_const.mul hB_prod).mul continuousOn_const)
    · exact ((continuousOn_const.mul hB_prod).mul continuousOn_const)
    · exact ((continuousOn_const.mul hB_prod).mul continuousOn_const)
    · exact ((continuousOn_const.mul hB_prod).mul continuousOn_const)
  have hM₂_cont : ∀ i j, ContinuousOn (fun p : Z × U ↦ M₂ p.1 p.2 i j) (ZSet ×ˢ USet) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact continuousOn_const
    · exact continuousOn_const.mul hB_prod
    · exact continuousOn_const
    · exact continuousOn_const.mul hB_prod
  exact core_certificate_affine_radius hPV hZ hU hM₀_cont hM₁_cont hM₂_cont
    (b₀ := b₀) (b₁ := fun _ _ ↦ 0) (b₂ := fun _ _ ↦ 0)
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
    (fun z' _ u' _ ↦ (quadraticFOM_satisfiesErrorBounds_affine hPV f₀ A B R dBar z' u').1)
    (fun z' _ u' _ ↦ (quadraticFOM_satisfiesErrorBounds_affine hPV f₀ A B R dBar z' u').2.1)
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl)
    hz hx (fun _ _ ↦ V.differentiableAt) hzu
    (fun z' _ u' _ w hw ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, add_zero] using
        (quadraticFOM_satisfiesErrorBounds_affine hPV f₀ A B R dBar z' u').2.2 w hw)
    hρ_cont
    (fun t ht i ↦ by simpa only [smul_zero, add_zero] using hρ_deriv t ht i)
    hinit

end AffineAndQuadraticFOM

end Papers.arxiv_2610_19250
