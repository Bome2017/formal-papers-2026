module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debomita Chakraborty, Saurabh Trivedi, "On
   Strong Bi-Lipschitz Triviality of Deformations", arXiv:2609.17034,
   https://arxiv.org/abs/2609.17034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PaperLib.Topology.MetricSpace.BiLipschitz

/-!
# Definitions for Deformations and Strong Bi-Lipschitz Triviality

Core definitions from Debomita Chakraborty and Saurabh Trivedi, *On Strong Bi-Lipschitz Triviality
of Deformations* (`arXiv:2609.17034`), covering one-parameter deformations of smooth function
germs at the origin, bi-Lipschitz triviality, strong bi-Lipschitz triviality via the Thom–Levine
vector-field equation, and the explicit two-variable counterexample deformation
$F(x, y, t) = \rho(\kappa(x, t)) + y^2$.

## Main declarations

- `Papers.arxiv_2609_17034.IsOneParamDeformation`: smooth one-parameter deformation of a smooth
  function germ $f : (\mathbb{R}^n, 0) \to (\mathbb{R}, 0)$.
- `Papers.arxiv_2609_17034.IsBiLipschitzTrivial`: existence of a parameter-preserving
  bi-Lipschitz homeomorphism germ trivializing a deformation.
- `Papers.arxiv_2609_17034.IsStronglyBiLipschitzTrivial`: existence of a locally Lipschitz-in-$x$
  (uniformly in $t$), continuous-in-$t$ vector field vanishing along $\{0\} \times \mathbb{R}$ and
  solving the Thom–Levine PDE.
- `Papers.arxiv_2609_17034.rho`: the flat smooth function $\rho(u) = e^{-1/u^2}$ for $u \neq 0$
  and $\rho(0) = 0$.
- `Papers.arxiv_2609_17034.kappa`: the homogeneous degree-$1$ perturbation
  $\kappa(x, t) = x + \varepsilon t x / \sqrt{x^2 + t^2}$ (and $0$ at $(0, 0)$).
- `Papers.arxiv_2609_17034.centralGerm`, `Papers.arxiv_2609_17034.counterexampleDefm`,
  `Papers.arxiv_2609_17034.counterexampleSlice`: the central germ $f_0(x, y) = \rho(x) + y^2$,
  its deformation $F(x, y, t) = \rho(\kappa(x, t)) + y^2$, and time-$t$ slices $f_t$.

## Source correspondence

- `StrongTriviality.tex:50-57`: `IsOneParamDeformation`, `IsBiLipschitzTrivial`.
- `StrongTriviality.tex:61-71`: `IsStronglyBiLipschitzTrivial`.
- `StrongTriviality.tex:80-96`: `rho`, `kappa`, `centralGerm`, `counterexampleDefm`,
  `counterexampleSlice`.

## Formalization Notes

None.
-/

public section

open scoped Topology NNReal

namespace Papers.arxiv_2609_17034

/-! ### General Deformation and Triviality Definitions -/

/-- A smooth map `F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ` is a one-parameter deformation of a smooth
function germ `f : EuclideanSpace ℝ (Fin n) → ℝ` at `0` if `f` and `F` are `C^∞` near `0`,
`f 0 = 0`, `F (x, 0) = f x` near `0`, and `F (0, t) = 0` near `t = 0`. -/
@[expose, nolint defsWithUnderscore]
def IsOneParamDeformation {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ContDiffAt ℝ (⊤ : ℕ∞) f 0 ∧
  f 0 = 0 ∧
  ContDiffAt ℝ (⊤ : ℕ∞) F (0, 0) ∧
  (∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), F (x, 0) = f x) ∧
  (∀ᶠ t in 𝓝 (0 : ℝ), F (0, t) = 0)

theorem isOneParamDeformation_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsOneParamDeformation f F =
      (ContDiffAt ℝ (⊤ : ℕ∞) f 0 ∧ f 0 = 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) F (0, 0) ∧
        (∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), F (x, 0) = f x) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), F (0, t) = 0)) :=
  rfl

theorem isOneParamDeformation_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsOneParamDeformation f F ↔
      ContDiffAt ℝ (⊤ : ℕ∞) f 0 ∧ f 0 = 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) F (0, 0) ∧
        (∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), F (x, 0) = f x) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), F (0, t) = 0) :=
  Iff.rfl

/-- A deformation `F` of `f` is bi-Lipschitz trivial if there exists a parameter-preserving
bi-Lipschitz homeomorphism germ `H(x, t) = (h_t(x), t)` at `(0, 0)` with `h_0(0) = 0`,
`h_0 = id` near `0`, and `F(h_t(x), t) = f(x)` near `(0, 0)`. -/
@[expose, nolint defsWithUnderscore]
def IsBiLipschitzTrivial {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ∃ (U V : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (K₁ K₂ : ℝ≥0)
    (h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∧
    V ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∧
    Set.BijOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (h p.2 p.1, p.2)) U V ∧
    BiLipschitzOnWith K₁ K₂ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (h p.2 p.1, p.2)) U ∧
    h 0 0 = 0 ∧
    (∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), h 0 x = x) ∧
    (∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ), F (h p.2 p.1, p.2) = f p.1)

theorem isBiLipschitzTrivial_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsBiLipschitzTrivial f F =
      (∃ (U V : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (K₁ K₂ : ℝ≥0)
        (h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∧
        V ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∧
        Set.BijOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (h p.2 p.1, p.2)) U V ∧
        BiLipschitzOnWith K₁ K₂ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (h p.2 p.1, p.2)) U ∧
        h 0 0 = 0 ∧
        (∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), h 0 x = x) ∧
        (∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ), F (h p.2 p.1, p.2) = f p.1)) :=
  rfl

/-- A deformation `F` is strongly bi-Lipschitz trivial if there exists a time-dependent spatial
vector field `v(x, t)` defined near `(0, 0)` that is locally Lipschitz in `x` uniformly with
respect to `t`, continuous in `t` on a neighborhood of `(0, 0)`, vanishes at `(0, t)` for `t`
near `0`, and satisfies the Thom–Levine equation `∂_t F + ⟨∇_x F, v⟩ = 0` near `(0, 0)`. -/
@[expose, nolint defsWithUnderscore]
def IsStronglyBiLipschitzTrivial {n : ℕ} (F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ∃ (v : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (K : ℝ≥0),
    U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∧
    (∀ p₁ ∈ U, ∀ p₂ ∈ U, p₁.2 = p₂.2 → dist (v p₁) (v p₂) ≤ K * dist p₁.1 p₂.1) ∧
    (∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ), ContinuousAt (fun t ↦ v (p.1, t)) p.2) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), v (0, t) = 0) ∧
    ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ),
      fderiv ℝ F p (v p, 1) = 0

theorem isStronglyBiLipschitzTrivial_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsStronglyBiLipschitzTrivial F =
      (∃ (v : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
        (U : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (K : ℝ≥0),
        U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∧
        (∀ p₁ ∈ U, ∀ p₂ ∈ U, p₁.2 = p₂.2 → dist (v p₁) (v p₂) ≤ K * dist p₁.1 p₂.1) ∧
        (∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ), ContinuousAt (fun t ↦ v (p.1, t)) p.2) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), v (0, t) = 0) ∧
        ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin n) × ℝ),
          fderiv ℝ F p (v p, 1) = 0) :=
  rfl

/-! ### Coordinate Helpers for `EuclideanSpace ℝ (Fin 2)` -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates `(x, y)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mkVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

theorem mkVec2_def (x y : ℝ) : mkVec2 x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] :=
  rfl

@[simp]
theorem mkVec2_zero_coord (x y : ℝ) : mkVec2 x y 0 = x := by
  simp [mkVec2]

@[simp]
theorem mkVec2_one_coord (x y : ℝ) : mkVec2 x y 1 = y := by
  simp [mkVec2]

@[simp]
theorem mkVec2_zero_zero : mkVec2 0 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem mkVec2_coords (p : EuclideanSpace ℝ (Fin 2)) : mkVec2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp

theorem norm_mkVec2_sq (x y : ℝ) : ‖mkVec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem dist_mkVec2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkVec2 x₁ y₁) (mkVec2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : mkVec2 x₁ y₁ - mkVec2 x₂ y₂ = mkVec2 (x₁ - x₂) (y₁ - y₂) := by
    ext i; fin_cases i <;> simp
  rw [hsub, ← Real.sqrt_sq (norm_nonneg _), norm_mkVec2_sq]

/-! ### The Counterexample Function `ρ`, Perturbation `κ`, and Deformation `F` -/

/-- Cauchy's flat function `ρ(u) = exp(-1 / u^2)` for `u ≠ 0` and `ρ(0) = 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rho (u : ℝ) : ℝ :=
  expNegInvGlue (u ^ 2)

theorem rho_def (u : ℝ) : rho u = expNegInvGlue (u ^ 2) :=
  rfl

@[simp]
theorem rho_zero : rho 0 = 0 := by
  simp [rho]

theorem rho_of_ne_zero {u : ℝ} (hu : u ≠ 0) : rho u = Real.exp (-(u ^ 2)⁻¹) := by
  have hpos : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  simp [rho, expNegInvGlue, not_le.2 hpos]

theorem rho_nonneg (u : ℝ) : 0 ≤ rho u :=
  expNegInvGlue.nonneg (u ^ 2)

theorem rho_pos {u : ℝ} (hu : u ≠ 0) : 0 < rho u :=
  expNegInvGlue.pos_of_pos (sq_pos_of_ne_zero hu)

@[simp]
theorem rho_eq_zero_iff {u : ℝ} : rho u = 0 ↔ u = 0 := by
  simp [rho]

@[simp]
theorem rho_neg (u : ℝ) : rho (-u) = rho u := by
  simp [rho]

/-- The homogeneous degree-`1` function `κ_ε(x, t) = x + ε * t * x / √(x^2 + t^2)` for
`(x, t) ≠ (0, 0)` and `κ_ε(0, 0) = 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kappa (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z = 0 then 0 else z.1 + ε * (z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2))

theorem kappa_def (ε : ℝ) (z : ℝ × ℝ) :
    kappa ε z = if z = 0 then 0 else z.1 + ε * (z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) :=
  rfl

@[simp]
theorem kappa_zero (ε : ℝ) : kappa ε 0 = 0 := by
  simp [kappa]

theorem kappa_of_ne (ε : ℝ) {z : ℝ × ℝ} (hz : z ≠ 0) :
    kappa ε z = z.1 + ε * (z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) := by
  simp [kappa, hz]

@[simp]
theorem kappa_zero_right (ε x : ℝ) : kappa ε (x, 0) = x := by
  by_cases hx : x = 0
  · subst hx; exact kappa_zero ε
  · have hz : (x, (0 : ℝ)) ≠ 0 := by simp [hx]
    simp [kappa_of_ne ε hz]

@[simp]
theorem kappa_zero_left (ε t : ℝ) : kappa ε (0, t) = 0 := by
  by_cases ht : t = 0
  · subst ht; exact kappa_zero ε
  · have hz : ((0 : ℝ), t) ≠ 0 := by simp [ht]
    simp [kappa_of_ne ε hz]

@[simp]
theorem kappa_neg_fst (ε x t : ℝ) : kappa ε (-x, t) = -kappa ε (x, t) := by
  by_cases hz : (x, t) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz; simp
  · have hnz : (-x, t) ≠ 0 := fun h ↦
      hz (Prod.ext (neg_eq_zero.1 (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    rw [kappa_of_ne ε hnz, kappa_of_ne ε hz]
    simp only [neg_sq, mul_neg]
    ring

theorem kappa_smul_of_pos (ε : ℝ) {c : ℝ} (hc : 0 < c) (z : ℝ × ℝ) :
    kappa ε (c • z) = c * kappa ε z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hcz : c • z ≠ 0 := smul_ne_zero hc.ne' hz
    rw [kappa_of_ne ε hcz, kappa_of_ne ε hz]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hsq : (c * z.1) ^ 2 + (c * z.2) ^ 2 = c ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    have hpos : 0 < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := by
      refine Real.sqrt_pos.2 ?_
      by_cases hx : z.1 = 0
      · have ht : z.2 ≠ 0 := fun ht ↦ hz (Prod.ext hx ht)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    field_simp [hc.ne', hpos.ne']

theorem abs_kappa_le (ε : ℝ) (z : ℝ × ℝ) : |kappa ε z| ≤ (1 + |ε|) * |z.1| := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [kappa_of_ne ε hz]
    have hden : |z.2| ≤ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hfrac : |z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)| ≤ |z.1| := by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
      by_cases hrt : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = 0
      · simp [hrt]
      · rw [div_le_iff₀ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hrt))]
        calc |z.2| * |z.1| = |z.1| * |z.2| := mul_comm _ _
          _ ≤ |z.1| * Real.sqrt (z.1 ^ 2 + z.2 ^ 2) :=
              mul_le_mul_of_nonneg_left hden (abs_nonneg _)
    calc |z.1 + ε * (z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2))|
        ≤ |z.1| + |ε * (z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2))| := abs_add_le _ _
      _ = |z.1| + |ε| * |z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)| := by rw [abs_mul]
      _ ≤ |z.1| + |ε| * |z.1| := by gcongr
      _ = (1 + |ε|) * |z.1| := by ring

/-- The central function germ `f_0(x, y) = ρ(x) + y^2` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def centralGerm (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  rho (p 0) + (p 1) ^ 2

theorem centralGerm_def (p : EuclideanSpace ℝ (Fin 2)) :
    centralGerm p = rho (p 0) + (p 1) ^ 2 :=
  rfl

@[simp]
theorem centralGerm_apply (p : EuclideanSpace ℝ (Fin 2)) :
    centralGerm p = rho (p 0) + (p 1) ^ 2 :=
  rfl

theorem centralGerm_zero : centralGerm 0 = 0 := by
  simp [centralGerm]

/-- The one-parameter deformation `F_ε(x, y, t) = ρ(κ_ε(x, t)) + y^2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def counterexampleDefm (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  rho (kappa ε (p.1 0, p.2)) + (p.1 1) ^ 2

theorem counterexampleDefm_def (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    counterexampleDefm ε p = rho (kappa ε (p.1 0, p.2)) + (p.1 1) ^ 2 :=
  rfl

@[simp]
theorem counterexampleDefm_apply (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    counterexampleDefm ε p = rho (kappa ε (p.1 0, p.2)) + (p.1 1) ^ 2 :=
  rfl

theorem counterexampleDefm_zero_time (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    counterexampleDefm ε (p, 0) = centralGerm p := by
  simp [counterexampleDefm, centralGerm]

theorem counterexampleDefm_zero_space (ε t : ℝ) :
    counterexampleDefm ε (0, t) = 0 := by
  simp [counterexampleDefm]

/-- The time-`t` slice `f_t(x, y) = F_ε(x, y, t)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def counterexampleSlice (ε t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  counterexampleDefm ε (p, t)

theorem counterexampleSlice_def (ε t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    counterexampleSlice ε t p = counterexampleDefm ε (p, t) :=
  rfl

@[simp]
theorem counterexampleSlice_apply (ε t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    counterexampleSlice ε t p = rho (kappa ε (p 0, t)) + (p 1) ^ 2 :=
  rfl

@[simp]
theorem counterexampleSlice_zero_time (ε : ℝ) :
    counterexampleSlice ε 0 = centralGerm := by
  ext p; simp

end Papers.arxiv_2609_17034
