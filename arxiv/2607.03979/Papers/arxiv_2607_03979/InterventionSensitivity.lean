module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "What R₀ Deletes:
Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction Number",
arXiv:2607.03979 (v1), https://arxiv.org/abs/2607.03979. Original paper copyright (c) 2026
Fabio Sanchez, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_03979.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Group-Targeted Intervention Sensitivity and Policy Divergence

Group-targeted susceptibility perturbations, exact finite-efficacy monotonicity of $R_0$,
first-order logarithmic sensitivity of the spectral radius, marginal $R_0$-control versus
mortality-control objectives, and compositional per-infection lethality shifts, formalizing
Section 8 (`\label{sec:decision}`, Eq. (11), and Table 2 `\label{tab:alloc}`) of Fabio Sanchez,
*What $R_0$ Deletes: Eigenvectors, Non-Normality, and the Social Content of the Basic
Reproduction Number* (`arXiv:2607.03979v1`).

## Main declarations

* Group-targeted protection and finite-efficacy monotonicity (`protectGroupSusceptibility`,
  `protectGroupMatrix`, `susceptibilityNextGen_protectGroupSusceptibility`,
  `isIrreducible_protectGroupMatrix`, `basicReproductionNumber_protectGroupMatrix_pos`,
  `basicReproductionNumber_protectGroupMatrix_sub`,
  `basicReproductionNumber_protectGroupMatrix_strictAntiOn`,
  `basicReproductionNumber_protectGroupMatrix_lt`): rank-one row perturbation
  $K(\varepsilon) = K - \varepsilon e_g e_g^{\top} K$ induced by scaling
  $u_g \mapsto (1 - \varepsilon) u_g$, irreducibility for $\varepsilon < 1$, exact
  finite-perturbation difference identity, and strict decrease of $R_0$ across
  $\varepsilon \in (-\infty, 1)$ (in particular for $\varepsilon \in (0, 1)$).
* Continuity of the burden eigenvector and Equation (11) (`tendsto_burdenVec_protectGroupMatrix`,
  `hasDerivAt_basicReproductionNumber_protectGroupMatrix`,
  `hasDerivAt_neg_log_basicReproductionNumber_protectGroupMatrix`,
  `deriv_neg_log_basicReproductionNumber_protectGroupMatrix`,
  `hasDerivAt_neg_log_basicReproductionNumber_protectGroupSusceptibility`,
  `deriv_neg_log_basicReproductionNumber_protectGroupSusceptibility`): continuity of
  `burdenVec (protectGroupMatrix K g ε)` at $\varepsilon = 0$ via sequential compactness on the
  unit nonnegative sphere, simple-Perron-root derivative of $R_0$, and exact logarithmic
  elasticity
  $-\frac{d \log \rho}{d \varepsilon}\big|_{\varepsilon = 0} = \frac{w_g v_g}{w^{\top} v}$.
* Marginal $R_0$ versus direct mortality objectives (`r0Sensitivity`, `mortalitySensitivity`,
  `sum_r0Sensitivity_eq_one`, `r0Sensitivity_proportional_mortalitySensitivity_iff`,
  `r0Sensitivity_and_mortalitySensitivity_divergent`,
  `no_common_maximizer_of_unique_r0Sensitivity`,
  `no_common_maximizer_of_unique_mortalitySensitivity`): elasticity distribution summing to $1$,
  proportionality with $v_g\, \mathrm{IFR}_g$ iff $\mathrm{IFR} = \alpha w$ for some $\alpha > 0$,
  and impossibility of a common optimal target under opposite reproductive-value and severity
  rankings.
* Compositional per-infection lethality and Planner R vs. Planner E divergence
  (`infectionLethality`, `infectionLethality_eq_of_mulVec`,
  `infectionLethality_eq_sum_of_sum_eq_one`, `infectionLethality_protectGroupMatrix_fin_two`,
  `plannerContact`, `plannerSusceptibility`, `plannerIFR`, `plannerNextGen`,
  `planner_marginal_sensitivity_divergence`, `planner_r0_and_lethality_divergence`):
  scale-invariant expected fatality per invading infection, universal two-group theorem proving
  that protecting the low-IFR group at any $\varepsilon \in (0, 1)$ strictly lowers $R_0$ while
  strictly raising `infectionLethality` whereas protecting the high-IFR group strictly lowers
  both, and an explicit symmetric-contact `Fin 2` next-generation operator realizing both marginal
  and finite-budget planner divergence.

## Source correspondence

* Section 8 (`\label{sec:decision}`), lines 221–225 and Eq. (11): `protectGroupSusceptibility`,
  `protectGroupMatrix`, `susceptibilityNextGen_protectGroupSusceptibility`,
  `isIrreducible_protectGroupMatrix`, `basicReproductionNumber_protectGroupMatrix_sub`,
  `basicReproductionNumber_protectGroupMatrix_lt`, `tendsto_burdenVec_protectGroupMatrix`,
  `hasDerivAt_basicReproductionNumber_protectGroupMatrix`,
  `hasDerivAt_neg_log_basicReproductionNumber_protectGroupMatrix`,
  `deriv_neg_log_basicReproductionNumber_protectGroupMatrix`,
  `deriv_neg_log_basicReproductionNumber_protectGroupSusceptibility`.
* Section 8 (`\label{sec:decision}`), lines 225–226: `r0Sensitivity`, `mortalitySensitivity`,
  `sum_r0Sensitivity_eq_one`, `r0Sensitivity_proportional_mortalitySensitivity_iff`,
  `r0Sensitivity_and_mortalitySensitivity_divergent`,
  `no_common_maximizer_of_unique_r0Sensitivity`,
  `no_common_maximizer_of_unique_mortalitySensitivity`.
* Section 8 (`\label{sec:decision}`), lines 227–247 and Table 2 (`\label{tab:alloc}`):
  `infectionLethality`, `infectionLethality_eq_of_mulVec`,
  `infectionLethality_eq_sum_of_sum_eq_one`, `infectionLethality_protectGroupMatrix_fin_two`,
  `plannerContact`, `plannerSusceptibility`, `plannerIFR`, `plannerNextGen`,
  `planner_marginal_sensitivity_divergence`, `planner_r0_and_lethality_divergence`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2607_03979.EpidemicEigenstructure

/-! ### 1. Group-targeted susceptibility protection and finite-efficacy monotonicity -/

section ProtectSusceptibility
variable {n : Type*} [DecidableEq n]

/-- Susceptibility profile obtained by protecting group `g` with efficacy `ε`, scaling
$u_g \mapsto (1 - \varepsilon) u_g$ while leaving all other groups unchanged. -/
def protectGroupSusceptibility (u : n → ℝ) (g : n) (ε : ℝ) : n → ℝ :=
  Function.update u g ((1 - ε) * u g)
/-- Definitional unfolding of `protectGroupSusceptibility`. -/
theorem protectGroupSusceptibility_def (u : n → ℝ) (g : n) (ε : ℝ) :
    protectGroupSusceptibility u g ε = Function.update u g ((1 - ε) * u g) := by rfl
@[simp, grind =] theorem protectGroupSusceptibility_apply_same (u : n → ℝ) (g : n) (ε : ℝ) :
    protectGroupSusceptibility u g ε g = (1 - ε) * u g := by
  rw [protectGroupSusceptibility_def, Function.update_self]
@[simp, grind =] theorem protectGroupSusceptibility_apply_of_ne (u : n → ℝ) {g i : n} (ε : ℝ)
    (hi : i ≠ g) : protectGroupSusceptibility u g ε i = u i := by
  rw [protectGroupSusceptibility_def, Function.update_of_ne hi]
/-- At zero efficacy `ε = 0`, `protectGroupSusceptibility u g 0 = u`. -/
@[simp, grind =] theorem protectGroupSusceptibility_zero (u : n → ℝ) (g : n) :
    protectGroupSusceptibility u g 0 = u := by
  ext i; by_cases hi : i = g
  · subst hi; simp
  · simp [hi]
/-- Nonnegativity of `protectGroupSusceptibility u g ε` when `u ≥ 0` and `ε ≤ 1`. -/
theorem protectGroupSusceptibility_nonneg {u : n → ℝ} (hu : ∀ i, 0 ≤ u i) (g : n) {ε : ℝ}
    (hε : ε ≤ 1) (i : n) : 0 ≤ protectGroupSusceptibility u g ε i := by
  by_cases hi : i = g
  · subst hi; rw [protectGroupSusceptibility_apply_same]
    exact mul_nonneg (sub_nonneg.mpr hε) (hu i)
  · rw [protectGroupSusceptibility_apply_of_ne u ε hi]; exact hu i
/-- Strict positivity of `protectGroupSusceptibility u g ε` when `u > 0` and `ε < 1`. -/
theorem protectGroupSusceptibility_pos {u : n → ℝ} (hu : ∀ i, 0 < u i) (g : n) {ε : ℝ}
    (hε : ε < 1) (i : n) : 0 < protectGroupSusceptibility u g ε i := by
  by_cases hi : i = g
  · subst hi; rw [protectGroupSusceptibility_apply_same]; exact mul_pos (sub_pos.mpr hε) (hu i)
  · rw [protectGroupSusceptibility_apply_of_ne u ε hi]; exact hu i
end ProtectSusceptibility

section ProtectMatrix
private lemma isIrreducible_of_pos_iff' {n : Type*} {A B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < A i j ↔ 0 < B i j) (hA : A.IsIrreducible) : B.IsIrreducible := by
  refine ⟨hB, fun i j ↦ ?_⟩; let _ : Quiver n := A.toQuiver
  have hmap : ∀ {x y : n} (p : Quiver.Path x y),
      ∃ q : @Quiver.Path n B.toQuiver x y, @Quiver.Path.length n B.toQuiver x y q = p.length := by
    intro x y p; induction p with
    | nil => exact ⟨@Quiver.Path.nil n B.toQuiver x, rfl⟩
    | @cons b c _ e ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨@Quiver.Path.cons n B.toQuiver x b c q' (PLift.up ((hpos b c).mp e.down)),
        by simpa only [Quiver.Path.length_cons] using congrArg Nat.succ hq'⟩
  obtain ⟨p, hp⟩ := hA.connected i j; obtain ⟨q, hq⟩ := hmap p; exact ⟨q, hq.symm ▸ hp⟩
private lemma isIrreducible_of_forall_pos' {n : Type*} {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 < A i j) : A.IsIrreducible :=
  ⟨fun i j ↦ (hA i j).le, fun i j ↦
    ⟨@Quiver.Path.cons n A.toQuiver i i j (@Quiver.Path.nil n A.toQuiver i) (PLift.up (hA i j)),
      Nat.one_pos⟩⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rank-one row perturbation $K - \varepsilon e_g e_g^{\top} K$ scaling row `g` by `1 - ε`. -/
def protectGroupMatrix (K : Matrix n n ℝ) (g : n) (ε : ℝ) : Matrix n n ℝ :=
  K - ε • (Matrix.single g g 1 * K)
/-- Definitional unfolding of `protectGroupMatrix`. -/
theorem protectGroupMatrix_def (K : Matrix n n ℝ) (g : n) (ε : ℝ) :
    protectGroupMatrix K g ε = K - ε • (Matrix.single g g 1 * K) := by rfl
@[simp, grind =] theorem protectGroupMatrix_apply (K : Matrix n n ℝ) (g : n) (ε : ℝ) (i j : n) :
    protectGroupMatrix K g ε i j = if i = g then (1 - ε) * K g j else K i j := by
  rw [protectGroupMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  by_cases hi : i = g
  · subst hi; simp only [↓reduceIte]; rw [Finset.sum_eq_single i]
    · simp only [Matrix.single_apply_same, one_mul]; ring
    · intro k _ hki; simp [Matrix.single, hki.symm]
    · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
  · simp only [hi, ↓reduceIte]; rw [Finset.sum_eq_zero]
    · ring
    · intro k _; simp [Matrix.single, Ne.symm hi]
/-- At zero efficacy `ε = 0`, `protectGroupMatrix K g 0 = K`. -/
@[simp, grind =] theorem protectGroupMatrix_zero (K : Matrix n n ℝ) (g : n) :
    protectGroupMatrix K g 0 = K := by
  ext i j; by_cases hi : i = g <;> simp [hi]
/-- Protecting susceptibility in group `g` by `u_g ↦ (1 - ε) u_g` induces the exact rank-one row
perturbation `protectGroupMatrix (susceptibilityNextGen u C) g ε`. -/
theorem susceptibilityNextGen_protectGroupSusceptibility (u : n → ℝ) (C : Matrix n n ℝ)
    (g : n) (ε : ℝ) :
    susceptibilityNextGen (protectGroupSusceptibility u g ε) C =
      protectGroupMatrix (susceptibilityNextGen u C) g ε := by
  ext i j; by_cases hi : i = g
  · subst hi; simp [mul_assoc]
  · simp [hi]
/-- Sequential composition of group-`g` row protections multiplies survival factors `1 - ε`. -/
theorem protectGroupMatrix_protectGroupMatrix (K : Matrix n n ℝ) (g : n) (ε₁ ε₂ : ℝ) :
    protectGroupMatrix (protectGroupMatrix K g ε₁) g ε₂ =
      protectGroupMatrix K g (1 - (1 - ε₂) * (1 - ε₁)) := by
  ext i j; by_cases hi : i = g
  · subst hi; simp only [protectGroupMatrix_apply, ↓reduceIte]; ring
  · simp [hi]
/-- Entrywise nonnegativity of `protectGroupMatrix K g ε` when `K ≥ 0` and `ε ≤ 1`. -/
theorem protectGroupMatrix_nonneg {K : Matrix n n ℝ} (hK : ∀ i j, 0 ≤ K i j) (g : n) {ε : ℝ}
    (hε : ε ≤ 1) (i j : n) : 0 ≤ protectGroupMatrix K g ε i j := by
  rw [protectGroupMatrix_apply]; split_ifs with hi
  · exact mul_nonneg (sub_nonneg.mpr hε) (hK g j)
  · exact hK i j
/-- Entrywise positivity equivalence `0 < protectGroupMatrix K g ε i j ↔ 0 < K i j` for `ε < 1`. -/
@[grind =] theorem protectGroupMatrix_pos_iff (K : Matrix n n ℝ) (g : n) {ε : ℝ} (hε : ε < 1)
    (i j : n) : 0 < protectGroupMatrix K g ε i j ↔ 0 < K i j := by
  rw [protectGroupMatrix_apply]; split_ifs with hi
  · subst hi; exact mul_pos_iff_of_pos_left (sub_pos.mpr hε)
  · rfl
/-- Protecting group `g` with any efficacy `ε < 1` preserves irreducibility of `K`. -/
theorem isIrreducible_protectGroupMatrix {K : Matrix n n ℝ} (hK : K.IsIrreducible) (g : n)
    {ε : ℝ} (hε : ε < 1) : (protectGroupMatrix K g ε).IsIrreducible :=
  isIrreducible_of_pos_iff' (protectGroupMatrix_nonneg hK.nonneg g hε.le)
    (fun i j ↦ (protectGroupMatrix_pos_iff K g hε i j).symm) hK
/-- Strict positivity of `basicReproductionNumber (protectGroupMatrix K g ε)` for irreducible `K`
and `ε < 1`. -/
theorem basicReproductionNumber_protectGroupMatrix_pos {K : Matrix n n ℝ} (hK : K.IsIrreducible)
    (g : n) {ε : ℝ} (hε : ε < 1) : 0 < basicReproductionNumber (protectGroupMatrix K g ε) := by
  let _ : Nonempty n := ⟨g⟩
  exact basicReproductionNumber_pos_of_isIrreducible (isIrreducible_protectGroupMatrix hK g hε)

private lemma protectGroupMatrix_mulVec_apply (K : Matrix n n ℝ) (g : n) (ε : ℝ) (x : n → ℝ)
    (i : n) :
    (protectGroupMatrix K g ε *ᵥ x) i = if i = g then (1 - ε) * (K *ᵥ x) g else (K *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct, protectGroupMatrix_apply]; split_ifs with hi
  · subst hi; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rfl
private lemma dotProduct_protectGroupMatrix_mulVec (K : Matrix n n ℝ) (g : n) (ε : ℝ)
    (w x : n → ℝ) :
    w ⬝ᵥ (protectGroupMatrix K g ε *ᵥ x) = w ⬝ᵥ (K *ᵥ x) - ε * (w g * (K *ᵥ x) g) := by
  have hterm (i : n) : w i * (protectGroupMatrix K g ε *ᵥ x) i =
      w i * (K *ᵥ x) i - if i = g then ε * (w g * (K *ᵥ x) g) else 0 := by
    rw [protectGroupMatrix_mulVec_apply]; split_ifs with hi
    · subst hi; ring
    · ring
  simp only [dotProduct]
  calc ∑ i : n, w i * (protectGroupMatrix K g ε *ᵥ x) i
      = ∑ i : n, (w i * (K *ᵥ x) i - if i = g then ε * (w g * (K *ᵥ x) g) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : n, w i * (K *ᵥ x) i) - ∑ i : n, (if i = g then ε * (w g * (K *ᵥ x) g) else 0) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ i : n, w i * (K *ᵥ x) i) - ε * (w g * (K *ᵥ x) g) := by
        rw [Finset.sum_ite_eq' Finset.univ g]; simp
private lemma mulVec_burdenVec_protectGroupMatrix_pos {K : Matrix n n ℝ} (hK : K.IsIrreducible)
    (g : n) {ε : ℝ} (hε : ε < 1) : 0 < (K *ᵥ burdenVec (protectGroupMatrix K g ε)) g := by
  have hKε := isIrreducible_protectGroupMatrix hK g hε
  have heig : (1 - ε) * (K *ᵥ burdenVec (protectGroupMatrix K g ε)) g =
      basicReproductionNumber (protectGroupMatrix K g ε) *
        burdenVec (protectGroupMatrix K g ε) g := by
    simpa only [protectGroupMatrix_mulVec_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul] using
      congrFun (mulVec_burdenVec hKε) g
  have hprod : 0 < (1 - ε) * (K *ᵥ burdenVec (protectGroupMatrix K g ε)) g :=
    heig ▸ mul_pos (basicReproductionNumber_protectGroupMatrix_pos hK g hε) (burdenVec_pos hKε g)
  exact pos_of_mul_pos_right hprod (sub_pos.mpr hε).le

/-- Exact finite-perturbation eigenvalue difference identity for any irreducible `K`, any positive
left Perron eigenvector `w` (`w ᵥ* K = basicReproductionNumber K • w`), and any `ε < 1`. -/
theorem basicReproductionNumber_protectGroupMatrix_sub {K : Matrix n n ℝ} (hK : K.IsIrreducible)
    {w : n → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_eig : w ᵥ* K = basicReproductionNumber K • w)
    (g : n) {ε : ℝ} (hε : ε < 1) :
    basicReproductionNumber (protectGroupMatrix K g ε) - basicReproductionNumber K =
      -ε * (w g * (K *ᵥ burdenVec (protectGroupMatrix K g ε)) g) /
        (w ⬝ᵥ burdenVec (protectGroupMatrix K g ε)) := by
  let _ : Nonempty n := ⟨g⟩
  set Kε := protectGroupMatrix K g ε; set vε := burdenVec Kε
  have hKε : Kε.IsIrreducible := isIrreducible_protectGroupMatrix hK g hε
  have hwv_pos : 0 < w ⬝ᵥ vε :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw_pos i) (burdenVec_pos hKε i)) Finset.univ_nonempty
  have hlhs : w ⬝ᵥ (Kε *ᵥ vε) = basicReproductionNumber Kε * (w ⬝ᵥ vε) := by
    rw [mulVec_burdenVec hKε, dotProduct_smul, smul_eq_mul]
  have hrhs : w ⬝ᵥ (Kε *ᵥ vε) =
      basicReproductionNumber K * (w ⬝ᵥ vε) - ε * (w g * (K *ᵥ vε) g) := by
    rw [dotProduct_protectGroupMatrix_mulVec, Matrix.dotProduct_mulVec, hw_eig, smul_dotProduct,
      smul_eq_mul]
  rw [eq_div_iff hwv_pos.ne']; linarith
/-- Protecting group `g` with any positive efficacy `ε ∈ (0, 1)` strictly lowers
`basicReproductionNumber`. -/
theorem basicReproductionNumber_protectGroupMatrix_lt {K : Matrix n n ℝ} (hK : K.IsIrreducible)
    (g : n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    basicReproductionNumber (protectGroupMatrix K g ε) < basicReproductionNumber K := by
  let _ : Nonempty n := ⟨g⟩
  have hKε := isIrreducible_protectGroupMatrix hK g hε1
  have hsub := basicReproductionNumber_protectGroupMatrix_sub hK (sourceVec_pos hK)
    (vecMul_sourceVec hK) g hε1
  have hwv_pos : 0 < sourceVec K ⬝ᵥ burdenVec (protectGroupMatrix K g ε) :=
    Finset.sum_pos (fun i _ ↦ mul_pos (sourceVec_pos hK i) (burdenVec_pos hKε i))
      Finset.univ_nonempty
  have hnum_neg : -ε * (sourceVec K g * (K *ᵥ burdenVec (protectGroupMatrix K g ε)) g) < 0 := by
    have hpos := mul_pos (sourceVec_pos hK g) (mulVec_burdenVec_protectGroupMatrix_pos hK g hε1)
    nlinarith
  linarith [div_neg_of_neg_of_pos hnum_neg hwv_pos]
/-- Strict antitonicity of `ε ↦ basicReproductionNumber (protectGroupMatrix K g ε)` across the
entire irreducibility domain `(-∞, 1)`. -/
theorem basicReproductionNumber_protectGroupMatrix_strictAntiOn {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) (g : n) :
    StrictAntiOn (fun ε : ℝ ↦ basicReproductionNumber (protectGroupMatrix K g ε)) (Set.Iio 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt; dsimp only
  have h1 : 0 < 1 - ε₁ := sub_pos.mpr hε₁
  set t : ℝ := (ε₂ - ε₁) / (1 - ε₁)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hlt) h1
  have ht1 : t < 1 := (div_lt_one h1).mpr (by linarith [Set.mem_Iio.mp hε₂])
  have hcomp : protectGroupMatrix K g ε₂ =
      protectGroupMatrix (protectGroupMatrix K g ε₁) g t := by
    rw [protectGroupMatrix_protectGroupMatrix]; congr 1; dsimp only [t]; field_simp; ring
  rw [hcomp]
  exact basicReproductionNumber_protectGroupMatrix_lt
    (isIrreducible_protectGroupMatrix hK g hε₁) g ht0 ht1
end ProtectMatrix

/-! ### 2. Continuity of the burden eigenvector and Equation (11) -/

section EigenvalueSensitivity
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuity at `ε = 0` of the canonical unit right Perron eigenvector
`burdenVec (protectGroupMatrix K g ε)` for irreducible `K`. -/
theorem tendsto_burdenVec_protectGroupMatrix {K : Matrix n n ℝ} (hK : K.IsIrreducible) (g : n) :
    Filter.Tendsto (fun ε : ℝ ↦ burdenVec (protectGroupMatrix K g ε))
      (nhds 0) (nhds (burdenVec K)) := by
  let _ : Nonempty n := ⟨g⟩
  set f : ℝ → n → ℝ := fun ε ↦ burdenVec (protectGroupMatrix K g ε); set v₀ := burdenVec K
  set S : Set (n → ℝ) := (⋂ i : n, {x : n → ℝ | 0 ≤ x i}) ∩ {x : n → ℝ | x ⬝ᵥ x = 1}
  have hdot_cont : Continuous (fun x : n → ℝ ↦ x ⬝ᵥ x) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i)
  have hS_closed : IsClosed S :=
    IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq hdot_cont continuous_const)
  have hS_sub : S ⊆ Set.univ.pi fun _ : n ↦ Set.Icc (0 : ℝ) 1 := fun x hx i _ ↦
    ⟨Set.mem_iInter.mp hx.1 i, by
      have hsq : x i * x i ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)).trans_eq hx.2
      nlinarith [Set.mem_iInter.mp hx.1 i]⟩
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hS_closed hS_sub
  by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  have hex (m : ℕ) : ∃ t : ℝ, dist t 0 < 1 / ((m : ℝ) + 2) ∧ δ ≤ dist (f t) v₀ := by
    by_contra hm_all; push Not at hm_all
    exact hfreq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity))
      fun t ht ↦ not_le_of_gt (hm_all t ht))
  choose εseq hε_dist hε_far using hex
  have hε_lt1 (m : ℕ) : εseq m < 1 := by
    have hd := hε_dist m; rw [Real.dist_eq, sub_zero] at hd
    have hle : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith [le_abs_self (εseq m)]
  have hε_lim : Filter.Tendsto εseq Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro r hr; obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    refine ⟨N, fun m hm ↦ (hε_dist m).trans_le ?_⟩
    have hm2 : 1 / r < (m : ℝ) + 2 := by linarith [show (N : ℝ) ≤ m from Nat.cast_le.mpr hm]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hr).mp hm2])
  have hf_mem (m : ℕ) : f (εseq m) ∈ S := by
    have hKm := isIrreducible_protectGroupMatrix hK g (hε_lt1 m)
    exact ⟨Set.mem_iInter.mpr fun i ↦ (burdenVec_pos hKm i).le, burdenVec_dotProduct_self hKm⟩
  obtain ⟨v_star, hv_star_mem, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hf_mem
  have hεφ_lim : Filter.Tendsto (fun k ↦ εseq (φ k)) Filter.atTop (nhds 0) :=
    hε_lim.comp hφ_mono.tendsto_atTop
  have hKφ_lim (i j : n) : Filter.Tendsto
      (fun k ↦ protectGroupMatrix K g (εseq (φ k)) i j) Filter.atTop (nhds (K i j)) := by
    have hcont : Continuous (fun t : ℝ ↦ protectGroupMatrix K g t i j) := by
      simp only [protectGroupMatrix_apply]; split_ifs
      · exact (continuous_const.sub continuous_id).mul continuous_const
      · exact continuous_const
    have h0 : protectGroupMatrix K g 0 i j = K i j := by rw [protectGroupMatrix_zero]
    have hcomp := (hcont.tendsto 0).comp hεφ_lim; rwa [h0] at hcomp
  have hmul_lim (i : n) : Filter.Tendsto
      (fun k ↦ (protectGroupMatrix K g (εseq (φ k)) *ᵥ f (εseq (φ k))) i)
      Filter.atTop (nhds ((K *ᵥ v_star) i)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum _ fun j _ ↦
      (hKφ_lim i j).mul ((continuous_apply j).tendsto _ |>.comp hφ_lim)
  have hρ_eq (k : ℕ) : basicReproductionNumber (protectGroupMatrix K g (εseq (φ k))) =
      f (εseq (φ k)) ⬝ᵥ (protectGroupMatrix K g (εseq (φ k)) *ᵥ f (εseq (φ k))) := by
    have hKk := isIrreducible_protectGroupMatrix hK g (hε_lt1 (φ k)); dsimp only [f]
    rw [mulVec_burdenVec hKk, dotProduct_smul, smul_eq_mul, burdenVec_dotProduct_self hKk, mul_one]
  set r_star : ℝ := v_star ⬝ᵥ (K *ᵥ v_star)
  have hρ_lim : Filter.Tendsto
      (fun k ↦ basicReproductionNumber (protectGroupMatrix K g (εseq (φ k))))
      Filter.atTop (nhds r_star) := by
    simp_rw [hρ_eq, dotProduct]
    exact tendsto_finsetSum _ fun i _ ↦
      ((continuous_apply i).tendsto _ |>.comp hφ_lim).mul (hmul_lim i)
  have heig_star : K *ᵥ v_star = r_star • v_star := funext fun i ↦ by
    have hrhs_lim := hρ_lim.mul ((continuous_apply i).tendsto _ |>.comp hφ_lim)
    have hstep_eq (k : ℕ) : (protectGroupMatrix K g (εseq (φ k)) *ᵥ f (εseq (φ k))) i =
        basicReproductionNumber (protectGroupMatrix K g (εseq (φ k))) * f (εseq (φ k)) i :=
      by simpa [f] using congrFun (mulVec_burdenVec
        (isIrreducible_protectGroupMatrix hK g (hε_lt1 (φ k)))) i
    have hmul_lim' := hmul_lim i; simp_rw [hstep_eq] at hmul_lim'
    exact tendsto_nhds_unique hmul_lim' hrhs_lim
  have hv_nn : 0 ≤ v_star := fun i ↦ Set.mem_iInter.mp hv_star_mem.1 i
  have hv_norm : v_star ⬝ᵥ v_star = 1 := hv_star_mem.2
  have hv_ne : v_star ≠ 0 := by rintro rfl; simp [dotProduct] at hv_norm
  obtain ⟨c, hc_pos, hcv⟩ := exists_pos_smul_burdenVec hK hv_nn hv_ne heig_star
  have hc_sq : c ^ 2 = 1 := by
    simpa [hcv, smul_dotProduct, dotProduct_smul, smul_eq_mul, burdenVec_dotProduct_self hK, sq]
      using hv_norm
  have hv_eq : v_star = v₀ := by rw [hcv, show c = 1 by nlinarith, one_smul]
  rw [hv_eq] at hφ_lim
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hφ_lim) δ hδ_pos
  exact (hK₀ K₀ le_rfl).not_ge (hε_far (φ K₀))

private lemma hasDerivAt_basicReproductionNumber_protectGroupMatrix_burdenVec
    {K : Matrix n n ℝ} (hK : K.IsIrreducible) {w : n → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_eig : w ᵥ* K = basicReproductionNumber K • w) (g : n) :
    HasDerivAt (fun ε : ℝ ↦ basicReproductionNumber (protectGroupMatrix K g ε))
      (-(basicReproductionNumber K * (w g * burdenVec K g) / (w ⬝ᵥ burdenVec K))) 0 := by
  let _ : Nonempty n := ⟨g⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]; set v₀ := burdenVec K
  have hwv₀ : 0 < w ⬝ᵥ v₀ :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw_pos i) (burdenVec_pos hK i)) Finset.univ_nonempty
  have hv_lim : Filter.Tendsto (fun t : ℝ ↦ burdenVec (protectGroupMatrix K g t))
      (nhdsWithin 0 {0}ᶜ) (nhds v₀) :=
    (tendsto_burdenVec_protectGroupMatrix hK g).mono_left nhdsWithin_le_nhds
  have hKg_cont : Continuous (fun x : n → ℝ ↦ -(w g * (K *ᵥ x) g)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))).neg
  have hw_cont : Continuous (fun x : n → ℝ ↦ w ⬝ᵥ x) := by
    simp only [dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hquot_lim := ((hKg_cont.tendsto v₀).comp hv_lim).div ((hw_cont.tendsto v₀).comp hv_lim)
    hwv₀.ne'
  have htarget_eq : -(w g * (K *ᵥ v₀) g) / (w ⬝ᵥ v₀) =
      -(basicReproductionNumber K * (w g * v₀ g) / (w ⬝ᵥ v₀)) := by
    have hKv₀ : (K *ᵥ v₀) g = basicReproductionNumber K * v₀ g := by
      simpa [v₀] using congrFun (mulVec_burdenVec hK) g
    rw [hKv₀, neg_div]; congr 1; ring
  rw [htarget_eq] at hquot_lim; refine hquot_lim.congr' ?_
  filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    self_mem_nhdsWithin] with t ⟨ht1, ht0⟩
  simp only [Pi.div_apply, Function.comp_apply, zero_add, protectGroupMatrix_zero, smul_eq_mul,
    basicReproductionNumber_protectGroupMatrix_sub hK hw_pos hw_eig g ht1]
  have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
  field_simp

/-- First-order sensitivity of `basicReproductionNumber` under row-`g` protection for any
irreducible `K` and any positive right and left Perron eigenvectors `v`, `w`. -/
theorem hasDerivAt_basicReproductionNumber_protectGroupMatrix {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) {v w : n → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv_eig : K *ᵥ v = basicReproductionNumber K • v) (hw_pos : ∀ i, 0 < w i)
    (hw_eig : w ᵥ* K = basicReproductionNumber K • w) (g : n) :
    HasDerivAt (fun ε : ℝ ↦ basicReproductionNumber (protectGroupMatrix K g ε))
      (-(basicReproductionNumber K * (w g * v g) / (w ⬝ᵥ v))) 0 := by
  have hv_ne : v ≠ 0 := fun h ↦ (hv_pos g).ne' (congrFun h g)
  obtain ⟨c, hc_pos, rfl⟩ :=
    exists_pos_smul_burdenVec hK (fun i ↦ (hv_pos i).le) hv_ne hv_eig
  have hscale :
      -(basicReproductionNumber K * (w g * (c • burdenVec K) g) / (w ⬝ᵥ (c • burdenVec K))) =
        -(basicReproductionNumber K * (w g * burdenVec K g) / (w ⬝ᵥ burdenVec K)) := by
    simp only [Pi.smul_apply, dotProduct_smul, smul_eq_mul]
    rw [show basicReproductionNumber K * (w g * (c * burdenVec K g)) =
      c * (basicReproductionNumber K * (w g * burdenVec K g)) by ring,
      mul_div_mul_left _ _ hc_pos.ne']
  rw [hscale]
  exact hasDerivAt_basicReproductionNumber_protectGroupMatrix_burdenVec hK hw_pos hw_eig g
/-- First-order logarithmic sensitivity of `basicReproductionNumber` under row-`g` protection:
`ε ↦ -Real.log (basicReproductionNumber (protectGroupMatrix K g ε))` has derivative
`w g * v g / (w ⬝ᵥ v)` at `ε = 0`. -/
theorem hasDerivAt_neg_log_basicReproductionNumber_protectGroupMatrix {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) {v w : n → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv_eig : K *ᵥ v = basicReproductionNumber K • v) (hw_pos : ∀ i, 0 < w i)
    (hw_eig : w ᵥ* K = basicReproductionNumber K • w) (g : n) :
    HasDerivAt (fun ε : ℝ ↦ -Real.log (basicReproductionNumber (protectGroupMatrix K g ε)))
      (w g * v g / (w ⬝ᵥ v)) 0 := by
  let _ : Nonempty n := ⟨g⟩
  have hρ_pos : 0 < basicReproductionNumber K := basicReproductionNumber_pos_of_isIrreducible hK
  have hρ0 : basicReproductionNumber (protectGroupMatrix K g 0) ≠ 0 := by
    rw [protectGroupMatrix_zero]; exact hρ_pos.ne'
  convert ((hasDerivAt_basicReproductionNumber_protectGroupMatrix hK hv_pos hv_eig hw_pos
    hw_eig g).log hρ0).neg using 1
  rw [protectGroupMatrix_zero]; have hρ_ne : basicReproductionNumber K ≠ 0 := hρ_pos.ne'
  field_simp
/-- `deriv` form of the logarithmic sensitivity formula
$-\frac{d \log \rho}{d\varepsilon}\big|_{\varepsilon = 0} = \frac{w_g v_g}{w^{\top} v}$ for
`protectGroupMatrix K g ε`. -/
theorem deriv_neg_log_basicReproductionNumber_protectGroupMatrix {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) {v w : n → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv_eig : K *ᵥ v = basicReproductionNumber K • v) (hw_pos : ∀ i, 0 < w i)
    (hw_eig : w ᵥ* K = basicReproductionNumber K • w) (g : n) :
    deriv (fun ε : ℝ ↦ -Real.log (basicReproductionNumber (protectGroupMatrix K g ε))) 0 =
      w g * v g / (w ⬝ᵥ v) :=
  (hasDerivAt_neg_log_basicReproductionNumber_protectGroupMatrix hK hv_pos hv_eig hw_pos
    hw_eig g).deriv
/-- First-order logarithmic sensitivity of `basicReproductionNumber` under group-`g`
susceptibility protection `u_g ↦ (1 - ε) u_g` on `K = susceptibilityNextGen u C`. -/
theorem hasDerivAt_neg_log_basicReproductionNumber_protectGroupSusceptibility
    {u : n → ℝ} (hu : ∀ i, 0 < u i) {C : Matrix n n ℝ} (hC : C.IsIrreducible)
    {v w : n → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv_eig : susceptibilityNextGen u C *ᵥ v =
      basicReproductionNumber (susceptibilityNextGen u C) • v)
    (hw_pos : ∀ i, 0 < w i)
    (hw_eig : w ᵥ* susceptibilityNextGen u C =
      basicReproductionNumber (susceptibilityNextGen u C) • w) (g : n) :
    HasDerivAt
      (fun ε : ℝ ↦ -Real.log
        (basicReproductionNumber (susceptibilityNextGen (protectGroupSusceptibility u g ε) C)))
      (w g * v g / (w ⬝ᵥ v)) 0 := by
  simp_rw [susceptibilityNextGen_protectGroupSusceptibility]
  exact hasDerivAt_neg_log_basicReproductionNumber_protectGroupMatrix
    (isIrreducible_susceptibilityNextGen hu hC) hv_pos hv_eig hw_pos hw_eig g
/-- `deriv` form of the logarithmic sensitivity formula under group-`g` susceptibility protection
`u_g ↦ (1 - ε) u_g` on `K = susceptibilityNextGen u C`. -/
theorem deriv_neg_log_basicReproductionNumber_protectGroupSusceptibility
    {u : n → ℝ} (hu : ∀ i, 0 < u i) {C : Matrix n n ℝ} (hC : C.IsIrreducible)
    {v w : n → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv_eig : susceptibilityNextGen u C *ᵥ v =
      basicReproductionNumber (susceptibilityNextGen u C) • v)
    (hw_pos : ∀ i, 0 < w i)
    (hw_eig : w ᵥ* susceptibilityNextGen u C =
      basicReproductionNumber (susceptibilityNextGen u C) • w) (g : n) :
    deriv
      (fun ε : ℝ ↦ -Real.log
        (basicReproductionNumber (susceptibilityNextGen (protectGroupSusceptibility u g ε) C))) 0 =
      w g * v g / (w ⬝ᵥ v) :=
  (hasDerivAt_neg_log_basicReproductionNumber_protectGroupSusceptibility hu hC hv_pos hv_eig
    hw_pos hw_eig g).deriv
end EigenvalueSensitivity

/-! ### 3. Marginal $R_0$ versus direct mortality objectives -/

section MortalitySensitivity
variable {n : Type*}

/-- Marginal direct mortality-averted objective `v g * ifr g` for protecting group `g`, equal to
the group's infection share `v g` times its infection fatality risk `ifr g`. -/
def mortalitySensitivity (v ifr : n → ℝ) (g : n) : ℝ := v g * ifr g
/-- Definitional unfolding of `mortalitySensitivity`. -/
theorem mortalitySensitivity_def (v ifr : n → ℝ) (g : n) :
    mortalitySensitivity v ifr g = v g * ifr g := by rfl
@[simp, grind =] theorem mortalitySensitivity_apply (v ifr : n → ℝ) (g : n) :
    mortalitySensitivity v ifr g = v g * ifr g := by rfl
/-- Strict positivity of `mortalitySensitivity v ifr g` when `v g > 0` and `ifr g > 0`. -/
theorem mortalitySensitivity_pos {v ifr : n → ℝ} {g : n} (hv : 0 < v g) (hifr : 0 < ifr g) :
    0 < mortalitySensitivity v ifr g := mul_pos hv hifr
end MortalitySensitivity

section R0VsMortalityObjectives
variable {n : Type*} [Fintype n]

/-- Marginal logarithmic $R_0$-control sensitivity `w g * v g / (w ⬝ᵥ v)` of group `g`. -/
noncomputable def r0Sensitivity (v w : n → ℝ) (g : n) : ℝ := w g * v g / (w ⬝ᵥ v)
/-- Definitional unfolding of `r0Sensitivity`. -/
theorem r0Sensitivity_def (v w : n → ℝ) (g : n) :
    r0Sensitivity v w g = w g * v g / (w ⬝ᵥ v) := by rfl
/-- Scale invariance of `r0Sensitivity` in `v` for `c ≠ 0`. -/
theorem r0Sensitivity_smul_left {c : ℝ} (hc : c ≠ 0) (v w : n → ℝ) (g : n) :
    r0Sensitivity (c • v) w g = r0Sensitivity v w g := by
  rw [r0Sensitivity_def, r0Sensitivity_def, Pi.smul_apply, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, show w g * (c * v g) = c * (w g * v g) by ring, mul_div_mul_left _ _ hc]
/-- Scale invariance of `r0Sensitivity` in `w` for `c ≠ 0`. -/
theorem r0Sensitivity_smul_right {c : ℝ} (hc : c ≠ 0) (v w : n → ℝ) (g : n) :
    r0Sensitivity v (c • w) g = r0Sensitivity v w g := by
  rw [r0Sensitivity_def, r0Sensitivity_def, Pi.smul_apply, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, mul_assoc, mul_div_mul_left _ _ hc]
/-- Strict positivity of `r0Sensitivity v w g` when `v > 0` and `w > 0`. -/
theorem r0Sensitivity_pos {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (g : n) :
    0 < r0Sensitivity v w g := by
  let _ : Nonempty n := ⟨g⟩
  exact div_pos (mul_pos (hw g) (hv g))
    (Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hv i)) Finset.univ_nonempty)
/-- For strictly positive `v` and `w` on a nonempty finite type, the group $R_0$ elasticities
`r0Sensitivity v w g` sum to `1`. -/
@[simp, grind =] theorem sum_r0Sensitivity_eq_one [Nonempty n] {v w : n → ℝ} (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 < w i) : ∑ g : n, r0Sensitivity v w g = 1 := by
  have hwv : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hv i)) Finset.univ_nonempty
  simp only [r0Sensitivity_def, ← Finset.sum_div]; exact div_self hwv.ne'
/-- Order comparison of `r0Sensitivity v w` across groups when `v, w > 0`. -/
theorem r0Sensitivity_lt_r0Sensitivity_iff {v w : n → ℝ} (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 < w i) (g₁ g₂ : n) :
    r0Sensitivity v w g₁ < r0Sensitivity v w g₂ ↔ w g₁ * v g₁ < w g₂ * v g₂ := by
  let _ : Nonempty n := ⟨g₁⟩
  have hwv : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hv i)) Finset.univ_nonempty
  rw [r0Sensitivity_def, r0Sensitivity_def, div_lt_div_iff_of_pos_right hwv]
/-- Exact proportionality characterization: for strictly positive right and left eigenvectors
`v, w > 0` on a nonempty finite type, `mortalitySensitivity v ifr` is positively proportional to
`r0Sensitivity v w` across all groups if and only if `ifr = α • w` for some `α > 0`. -/
theorem r0Sensitivity_proportional_mortalitySensitivity_iff [Nonempty n] {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (ifr : n → ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ g, mortalitySensitivity v ifr g = c * r0Sensitivity v w g) ↔
      ∃ α : ℝ, 0 < α ∧ ifr = α • w := by
  have hwv : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hv i)) Finset.univ_nonempty
  constructor
  · rintro ⟨c, hc, hprop⟩
    refine ⟨c / (w ⬝ᵥ v), div_pos hc hwv, funext fun g ↦ ?_⟩
    have hg := hprop g; rw [mortalitySensitivity_def, r0Sensitivity_def] at hg
    simp only [Pi.smul_apply, smul_eq_mul]
    refine mul_left_cancel₀ (hv g).ne' ?_; rw [hg]; ring
  · rintro ⟨α, hα, rfl⟩
    refine ⟨α * (w ⬝ᵥ v), mul_pos hα hwv, fun g ↦ ?_⟩
    rw [mortalitySensitivity_def, r0Sensitivity_def, Pi.smul_apply, smul_eq_mul]
    have hwv_ne : w ⬝ᵥ v ≠ 0 := hwv.ne'; field_simp
/-- Opposite sensitivity rankings across two groups `g_R` and `g_E`: when
`w g_E * v g_E < w g_R * v g_R` and `v g_R * ifr g_R < v g_E * ifr g_E` for `v, w > 0`, `g_R`
strictly beats `g_E` on `r0Sensitivity`, `g_E` strictly beats `g_R` on `mortalitySensitivity`,
and `g_R ≠ g_E`. -/
theorem r0Sensitivity_and_mortalitySensitivity_divergent {v w ifr : n → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) {g_R g_E : n}
    (hR : w g_E * v g_E < w g_R * v g_R) (hE : v g_R * ifr g_R < v g_E * ifr g_E) :
    r0Sensitivity v w g_E < r0Sensitivity v w g_R ∧
      mortalitySensitivity v ifr g_R < mortalitySensitivity v ifr g_E ∧ g_R ≠ g_E := by
  have h1 := (r0Sensitivity_lt_r0Sensitivity_iff hv hw g_E g_R).mpr hR
  have h2 : mortalitySensitivity v ifr g_R < mortalitySensitivity v ifr g_E := by simpa using hE
  refine ⟨h1, h2, fun heq ↦ ?_⟩; subst heq; exact h1.ne rfl
/-- When `g_R` uniquely maximizes `r0Sensitivity v w` and scores strictly lower than `g_E` on
`mortalitySensitivity v ifr`, no single group can maximize both objectives simultaneously. -/
theorem no_common_maximizer_of_unique_r0Sensitivity {v w ifr : n → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) {g_R g_E : n}
    (hR_max : ∀ g, g ≠ g_R → w g * v g < w g_R * v g_R)
    (hE : v g_R * ifr g_R < v g_E * ifr g_E) :
    ¬ ∃ g : n, (∀ i, r0Sensitivity v w i ≤ r0Sensitivity v w g) ∧
        (∀ i, mortalitySensitivity v ifr i ≤ mortalitySensitivity v ifr g) := by
  rintro ⟨g, hgR, hgE⟩
  have hggR : g = g_R := by
    by_contra hne
    exact ((r0Sensitivity_lt_r0Sensitivity_iff hv hw g g_R).mpr (hR_max g hne)).not_ge (hgR g_R)
  subst hggR; have hm := hgE g_E; simp only [mortalitySensitivity_apply] at hm; linarith
/-- When `g_E` uniquely maximizes `mortalitySensitivity v ifr` and scores strictly lower than `g_R`
on `r0Sensitivity v w`, no single group can maximize both objectives simultaneously. -/
theorem no_common_maximizer_of_unique_mortalitySensitivity {v w ifr : n → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) {g_R g_E : n}
    (hR : w g_E * v g_E < w g_R * v g_R)
    (hE_max : ∀ g, g ≠ g_E → v g * ifr g < v g_E * ifr g_E) :
    ¬ ∃ g : n, (∀ i, r0Sensitivity v w i ≤ r0Sensitivity v w g) ∧
        (∀ i, mortalitySensitivity v ifr i ≤ mortalitySensitivity v ifr g) := by
  rintro ⟨g, hgR, hgE⟩
  have hggE : g = g_E := by
    by_contra hne; have hm := hgE g_E; simp only [mortalitySensitivity_apply] at hm
    linarith [hE_max g hne]
  subst hggE; exact ((r0Sensitivity_lt_r0Sensitivity_iff hv hw g g_R).mpr hR).not_ge (hgR g_R)
/-- Bridge connecting `deriv_neg_log_basicReproductionNumber_protectGroupMatrix` directly to
`r0Sensitivity v w g`. -/
theorem deriv_neg_log_basicReproductionNumber_eq_r0Sensitivity [DecidableEq n]
    {K : Matrix n n ℝ} (hK : K.IsIrreducible) {v w : n → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv_eig : K *ᵥ v = basicReproductionNumber K • v) (hw_pos : ∀ i, 0 < w i)
    (hw_eig : w ᵥ* K = basicReproductionNumber K • w) (g : n) :
    deriv (fun ε : ℝ ↦ -Real.log (basicReproductionNumber (protectGroupMatrix K g ε))) 0 =
      r0Sensitivity v w g := by
  rw [r0Sensitivity_def]
  exact deriv_neg_log_basicReproductionNumber_protectGroupMatrix hK hv_pos hv_eig hw_pos hw_eig g
end R0VsMortalityObjectives

/-! ### 4. Compositional per-infection lethality and universal two-group shift -/

section InfectionLethality
variable {n : Type*} [Fintype n]

/-- Expected per-infection lethality `(∑ i, ifr i * burdenVec K i) / (∑ i, burdenVec K i)` under
the invading burden distribution of `K`. -/
noncomputable def infectionLethality (K : Matrix n n ℝ) (ifr : n → ℝ) : ℝ :=
  (∑ i : n, ifr i * burdenVec K i) / (∑ i : n, burdenVec K i)
/-- Definitional unfolding of `infectionLethality`. -/
theorem infectionLethality_def (K : Matrix n n ℝ) (ifr : n → ℝ) :
    infectionLethality K ifr = (∑ i : n, ifr i * burdenVec K i) / (∑ i : n, burdenVec K i) := by
  rfl
/-- Scale-invariant evaluation of `infectionLethality K ifr` on any positive right Perron
eigenvector `v` of irreducible `K`. -/
theorem infectionLethality_eq_of_mulVec [Nonempty n] {K : Matrix n n ℝ} (hK : K.IsIrreducible)
    {v : n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_eig : K *ᵥ v = basicReproductionNumber K • v)
    (ifr : n → ℝ) :
    infectionLethality K ifr = (∑ i : n, ifr i * v i) / (∑ i : n, v i) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hv_ne : v ≠ 0 := fun h ↦ (hv_pos i₀).ne' (congrFun h i₀)
  obtain ⟨c, hc_pos, rfl⟩ :=
    exists_pos_smul_burdenVec hK (fun i ↦ (hv_pos i).le) hv_ne hv_eig
  rw [infectionLethality_def]
  have hnum : (∑ i : n, ifr i * (c • burdenVec K) i) = c * ∑ i : n, ifr i * burdenVec K i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hden : (∑ i : n, (c • burdenVec K) i) = c * ∑ i : n, burdenVec K i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]
  rw [hnum, hden, mul_div_mul_left _ _ hc_pos.ne']
/-- When `v` is an $\ell^1$-normalized positive right Perron eigenvector (`∑ i, v i = 1`),
`infectionLethality K ifr = ∑ i, ifr i * v i`. -/
theorem infectionLethality_eq_sum_of_sum_eq_one {K : Matrix n n ℝ} (hK : K.IsIrreducible)
    {v : n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_sum : ∑ i : n, v i = 1)
    (hv_eig : K *ᵥ v = basicReproductionNumber K • v) (ifr : n → ℝ) :
    infectionLethality K ifr = ∑ i : n, ifr i * v i := by
  have _ : Nonempty n := by by_contra hempty; rw [not_nonempty_iff] at hempty; simp at hv_sum
  rw [infectionLethality_eq_of_mulVec hK hv_pos hv_eig ifr, hv_sum, div_one]
/-- Sandwich bounds `m ≤ infectionLethality K ifr ≤ M` when `m ≤ ifr i ≤ M` on irreducible `K`. -/
theorem infectionLethality_bounds [Nonempty n] {K : Matrix n n ℝ} (hK : K.IsIrreducible)
    {ifr : n → ℝ} {m M : ℝ} (hifr : ∀ i, m ≤ ifr i ∧ ifr i ≤ M) :
    m ≤ infectionLethality K ifr ∧ infectionLethality K ifr ≤ M := by
  have hsum_pos : 0 < ∑ i : n, burdenVec K i :=
    Finset.sum_pos (fun i _ ↦ burdenVec_pos hK i) Finset.univ_nonempty
  rw [infectionLethality_def, le_div_iff₀ hsum_pos, div_le_iff₀ hsum_pos, Finset.mul_sum,
    Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hifr i).1 (burdenVec_pos hK i).le,
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hifr i).2 (burdenVec_pos hK i).le⟩
end InfectionLethality

section FinTwoLethalityShift
private lemma fin_two_diag_lt_basicReproductionNumber {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 < A i j) :
    A 0 0 < basicReproductionNumber A ∧ A 1 1 < basicReproductionNumber A ∧
      (basicReproductionNumber A - A 0 0) * burdenVec A 0 = A 0 1 * burdenVec A 1 ∧
      (basicReproductionNumber A - A 1 1) * burdenVec A 1 = A 1 0 * burdenVec A 0 := by
  have hAirr := isIrreducible_of_forall_pos' hA
  have hv0 := burdenVec_pos hAirr 0; have hv1 := burdenVec_pos hAirr 1
  have hrow0 : A 0 0 * burdenVec A 0 + A 0 1 * burdenVec A 1 =
      basicReproductionNumber A * burdenVec A 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (mulVec_burdenVec hAirr) 0
  have hrow1 : A 1 0 * burdenVec A 0 + A 1 1 * burdenVec A 1 =
      basicReproductionNumber A * burdenVec A 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (mulVec_burdenVec hAirr) 1
  have heq0 : (basicReproductionNumber A - A 0 0) * burdenVec A 0 = A 0 1 * burdenVec A 1 := by
    linarith
  have heq1 : (basicReproductionNumber A - A 1 1) * burdenVec A 1 = A 1 0 * burdenVec A 0 := by
    linarith
  exact ⟨sub_pos.mp (pos_of_mul_pos_left (heq0 ▸ mul_pos (hA 0 1) hv1) hv0.le),
    sub_pos.mp (pos_of_mul_pos_left (heq1 ▸ mul_pos (hA 1 0) hv0) hv1.le), heq0, heq1⟩
private lemma infectionLethality_fin_two_row_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 < A i j) (ifr : Fin 2 → ℝ) :
    infectionLethality A ifr =
      ifr 0 + (ifr 1 - ifr 0) * A 1 0 / (A 1 0 + basicReproductionNumber A - A 1 1) := by
  have hAirr := isIrreducible_of_forall_pos' hA
  obtain ⟨_, hlt1, _, heq1⟩ := fin_two_diag_lt_basicReproductionNumber hA
  have hv_ne : burdenVec A 0 + burdenVec A 1 ≠ 0 :=
    (add_pos (burdenVec_pos hAirr 0) (burdenVec_pos hAirr 1)).ne'
  have hden_ne : A 1 0 + basicReproductionNumber A - A 1 1 ≠ 0 :=
    (show 0 < A 1 0 + basicReproductionNumber A - A 1 1 by linarith [hA 1 0]).ne'
  rw [infectionLethality_def, Fin.sum_univ_two, Fin.sum_univ_two]
  field_simp; linear_combination (ifr 1 - ifr 0) * heq1
private lemma infectionLethality_fin_two_row_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 < A i j) (ifr : Fin 2 → ℝ) :
    infectionLethality A ifr =
      ifr 1 - (ifr 1 - ifr 0) * A 0 1 / (A 0 1 + basicReproductionNumber A - A 0 0) := by
  have hAirr := isIrreducible_of_forall_pos' hA
  obtain ⟨hlt0, _, heq0, _⟩ := fin_two_diag_lt_basicReproductionNumber hA
  have hv_ne : burdenVec A 0 + burdenVec A 1 ≠ 0 :=
    (add_pos (burdenVec_pos hAirr 0) (burdenVec_pos hAirr 1)).ne'
  have hden_ne : A 0 1 + basicReproductionNumber A - A 0 0 ≠ 0 :=
    (show 0 < A 0 1 + basicReproductionNumber A - A 0 0 by linarith [hA 0 1]).ne'
  rw [infectionLethality_def, Fin.sum_univ_two, Fin.sum_univ_two]
  field_simp; linear_combination -(ifr 1 - ifr 0) * heq0

/-- Universal two-group compositional lethality shift: for any strictly positive $2 \times 2$
next-generation matrix `K`, any fatality profile `ifr` with `ifr 0 < ifr 1`, and any protection
efficacy `ε ∈ Set.Ioo 0 1`, protecting group `0` strictly lowers `basicReproductionNumber` yet
strictly raises `infectionLethality`, whereas protecting group `1` strictly lowers both. -/
theorem infectionLethality_protectGroupMatrix_fin_two {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ i j, 0 < K i j) {ifr : Fin 2 → ℝ} (hifr : ifr 0 < ifr 1) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) :
    basicReproductionNumber (protectGroupMatrix K 0 ε) < basicReproductionNumber K ∧
      infectionLethality K ifr < infectionLethality (protectGroupMatrix K 0 ε) ifr ∧
      basicReproductionNumber (protectGroupMatrix K 1 ε) < basicReproductionNumber K ∧
      infectionLethality (protectGroupMatrix K 1 ε) ifr < infectionLethality K ifr := by
  obtain ⟨hε0, hε1⟩ := hε; have hKirr := isIrreducible_of_forall_pos' hK
  have hK0_pos : ∀ i j, 0 < protectGroupMatrix K 0 ε i j := fun i j ↦
    (protectGroupMatrix_pos_iff K 0 hε1 i j).mpr (hK i j)
  have hK1_pos : ∀ i j, 0 < protectGroupMatrix K 1 ε i j := fun i j ↦
    (protectGroupMatrix_pos_iff K 1 hε1 i j).mpr (hK i j)
  refine ⟨basicReproductionNumber_protectGroupMatrix_lt hKirr 0 hε0 hε1, ?_,
    basicReproductionNumber_protectGroupMatrix_lt hKirr 1 hε0 hε1, ?_⟩
  · rw [infectionLethality_fin_two_row_one hK ifr, infectionLethality_fin_two_row_one hK0_pos ifr]
    have h10 : protectGroupMatrix K 0 ε 1 0 = K 1 0 := by simp
    have h11 : protectGroupMatrix K 0 ε 1 1 = K 1 1 := by simp
    obtain ⟨_, hK0_lt1, _, _⟩ := fin_two_diag_lt_basicReproductionNumber hK0_pos
    rw [h10, h11]; rw [h11] at hK0_lt1
    have hden_pos : 0 < K 1 0 + basicReproductionNumber (protectGroupMatrix K 0 ε) - K 1 1 := by
      linarith [hK 1 0]
    have hden_lt : K 1 0 + basicReproductionNumber (protectGroupMatrix K 0 ε) - K 1 1 <
        K 1 0 + basicReproductionNumber K - K 1 1 := by
      linarith [basicReproductionNumber_protectGroupMatrix_lt hKirr 0 hε0 hε1]
    linarith [div_lt_div_of_pos_left (mul_pos (sub_pos.mpr hifr) (hK 1 0)) hden_pos hden_lt]
  · rw [infectionLethality_fin_two_row_zero hK1_pos ifr, infectionLethality_fin_two_row_zero hK ifr]
    have h00 : protectGroupMatrix K 1 ε 0 0 = K 0 0 := by simp
    have h01 : protectGroupMatrix K 1 ε 0 1 = K 0 1 := by simp
    obtain ⟨hK1_lt0, _, _, _⟩ := fin_two_diag_lt_basicReproductionNumber hK1_pos
    rw [h00, h01]; rw [h00] at hK1_lt0
    have hden_pos : 0 < K 0 1 + basicReproductionNumber (protectGroupMatrix K 1 ε) - K 0 0 := by
      linarith [hK 0 1]
    have hden_lt : K 0 1 + basicReproductionNumber (protectGroupMatrix K 1 ε) - K 0 0 <
        K 0 1 + basicReproductionNumber K - K 0 0 := by
      linarith [basicReproductionNumber_protectGroupMatrix_lt hKirr 1 hε0 hε1]
    linarith [div_lt_div_of_pos_left (mul_pos (sub_pos.mpr hifr) (hK 0 1)) hden_pos hden_lt]
end FinTwoLethalityShift

/-! ### 5. Explicit Planner R versus Planner E divergence on $K = \mathrm{diag}(u)\, C$ -/

section PlannerWitness
/-- Symmetric strictly positive `Fin 2` contact matrix `[[4, 1], [1, 1]]`. -/
def plannerContact : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 1]]
/-- Definitional unfolding of `plannerContact`. -/
theorem plannerContact_def : plannerContact = Matrix.of ![![4, 1], ![1, 1]] := by rfl
/-- Heterogeneous susceptibility profile `u = (1, 2)` rising toward group `1`. -/
def plannerSusceptibility : Fin 2 → ℝ := ![1, 2]
/-- Definitional unfolding of `plannerSusceptibility`. -/
theorem plannerSusceptibility_def : plannerSusceptibility = ![1, 2] := by rfl
/-- Steeply skewed infection fatality profile `(0.001, 0.1)` across the two groups. -/
noncomputable def plannerIFR : Fin 2 → ℝ := ![1 / 1000, 1 / 10]
/-- Definitional unfolding of `plannerIFR`. -/
theorem plannerIFR_def : plannerIFR = ![1 / 1000, 1 / 10] := by rfl
/-- Baseline next-generation matrix `susceptibilityNextGen plannerSusceptibility plannerContact`. -/
def plannerNextGen : Matrix (Fin 2) (Fin 2) ℝ :=
  susceptibilityNextGen plannerSusceptibility plannerContact
/-- Definitional unfolding of `plannerNextGen`. -/
theorem plannerNextGen_def :
    plannerNextGen = susceptibilityNextGen plannerSusceptibility plannerContact := by rfl
/-- `plannerContact` is symmetric. -/
theorem isSymm_plannerContact : plannerContact.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> rfl
/-- Every entry of `plannerContact` is strictly positive. -/
theorem plannerContact_pos (i j : Fin 2) : 0 < plannerContact i j := by
  fin_cases i <;> fin_cases j <;> simp [plannerContact]
/-- `plannerContact` is irreducible. -/
theorem isIrreducible_plannerContact : plannerContact.IsIrreducible :=
  isIrreducible_of_forall_pos' plannerContact_pos
/-- Every coordinate of `plannerSusceptibility` is strictly positive. -/
theorem plannerSusceptibility_pos (i : Fin 2) : 0 < plannerSusceptibility i := by
  fin_cases i <;> simp [plannerSusceptibility]
/-- Every entry of `plannerNextGen` is strictly positive. -/
theorem plannerNextGen_pos (i j : Fin 2) : 0 < plannerNextGen i j := by
  rw [plannerNextGen_def, susceptibilityNextGen_apply]
  exact mul_pos (plannerSusceptibility_pos i) (plannerContact_pos i j)
/-- `plannerNextGen` is irreducible. -/
theorem isIrreducible_plannerNextGen : plannerNextGen.IsIrreducible :=
  isIrreducible_susceptibilityNextGen plannerSusceptibility_pos isIrreducible_plannerContact
/-- Protecting group `0` at efficacy `1 / 2` reduces `basicReproductionNumber` to `3`. -/
theorem basicReproductionNumber_protect_plannerNextGen_zero :
    basicReproductionNumber (protectGroupMatrix plannerNextGen 0 (1 / 2)) = 3 := by
  have hirr := isIrreducible_protectGroupMatrix isIrreducible_plannerNextGen 0
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine basicReproductionNumber_eq_of_isIrreducible_mulVec hirr (by norm_num)
    (u := ![1, 2]) (fun i ↦ by fin_cases i <;> norm_num) ?_
  ext i; fin_cases i <;>
    norm_num [plannerNextGen_def, plannerSusceptibility_def, plannerContact_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Protecting group `0` at efficacy `1 / 2` achieves a strictly smaller `basicReproductionNumber`
than protecting group `1` at efficacy `1 / 2` (Planner R strictly prefers group `0`). -/
theorem basicReproductionNumber_protect_plannerNextGen_zero_lt_one :
    basicReproductionNumber (protectGroupMatrix plannerNextGen 0 (1 / 2)) <
      basicReproductionNumber (protectGroupMatrix plannerNextGen 1 (1 / 2)) := by
  rw [basicReproductionNumber_protect_plannerNextGen_zero]
  have hK1_pos : ∀ i j, 0 < protectGroupMatrix plannerNextGen 1 (1 / 2) i j := fun i j ↦
    (protectGroupMatrix_pos_iff plannerNextGen 1 (by norm_num) i j).mpr (plannerNextGen_pos i j)
  obtain ⟨hlt0, _, _, _⟩ := fin_two_diag_lt_basicReproductionNumber hK1_pos
  have h00 : protectGroupMatrix plannerNextGen 1 (1 / 2) 0 0 = 4 := by
    norm_num [plannerNextGen_def, plannerSusceptibility_def, plannerContact_def]
  linarith

/-- Marginal sensitivity divergence on `plannerNextGen`: group `0` strictly maximizes
`r0Sensitivity`, whereas group `1` strictly maximizes `mortalitySensitivity`, so no group can
simultaneously maximize both marginal objectives. -/
theorem planner_marginal_sensitivity_divergence :
    r0Sensitivity (burdenVec plannerNextGen) (sourceVec plannerNextGen) 1 <
      r0Sensitivity (burdenVec plannerNextGen) (sourceVec plannerNextGen) 0 ∧
    mortalitySensitivity (burdenVec plannerNextGen) plannerIFR 0 <
      mortalitySensitivity (burdenVec plannerNextGen) plannerIFR 1 ∧
    ¬ ∃ g : Fin 2,
      (∀ i, r0Sensitivity (burdenVec plannerNextGen) (sourceVec plannerNextGen) i ≤
        r0Sensitivity (burdenVec plannerNextGen) (sourceVec plannerNextGen) g) ∧
      (∀ i, mortalitySensitivity (burdenVec plannerNextGen) plannerIFR i ≤
        mortalitySensitivity (burdenVec plannerNextGen) plannerIFR g) := by
  have hsqrt3_gt : (17 / 10 : ℝ) < √3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  let v : Fin 2 → ℝ := ![1, √3 - 1]; let w : Fin 2 → ℝ := ![2, √3 - 1]
  have hv_pos : ∀ i, 0 < v i := Fin.forall_fin_two.mpr ⟨by simp [v], by simp [v]; linarith⟩
  have hw_pos : ∀ i, 0 < w i := Fin.forall_fin_two.mpr ⟨by simp [w], by simp [w]; linarith⟩
  have hv_mul : plannerNextGen *ᵥ v = (3 + √3) • v := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [plannerNextGen_def, susceptibilityNextGen_apply, plannerSusceptibility_def,
        plannerContact_def, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [plannerNextGen_def, susceptibilityNextGen_apply, plannerSusceptibility_def,
        plannerContact_def, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      linear_combination -hsqrt3_sq
  have hρ : basicReproductionNumber plannerNextGen = 3 + √3 :=
    basicReproductionNumber_eq_of_isIrreducible_mulVec isIrreducible_plannerNextGen
      (by linarith) hv_pos hv_mul
  have hv_eig : plannerNextGen *ᵥ v = basicReproductionNumber plannerNextGen • v := hρ ▸ hv_mul
  have hw_eig : w ᵥ* plannerNextGen = basicReproductionNumber plannerNextGen • w := by
    rw [hρ]; refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [plannerNextGen_def, susceptibilityNextGen_apply, plannerSusceptibility_def,
        plannerContact_def, w, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [plannerNextGen_def, susceptibilityNextGen_apply, plannerSusceptibility_def,
        plannerContact_def, w, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      linear_combination -hsqrt3_sq
  have hv_ne : v ≠ 0 := fun h ↦ (hv_pos 0).ne' (congrFun h 0)
  have hw_ne : w ≠ 0 := fun h ↦ (hw_pos 0).ne' (congrFun h 0)
  obtain ⟨cv, hcv_pos, hcv⟩ :=
    exists_pos_smul_burdenVec isIrreducible_plannerNextGen (fun i ↦ (hv_pos i).le) hv_ne hv_eig
  obtain ⟨cw, hcw_pos, hcw⟩ :=
    exists_pos_smul_sourceVec isIrreducible_plannerNextGen (fun i ↦ (hw_pos i).le) hw_ne hw_eig
  have hr0_eq (g : Fin 2) : r0Sensitivity v w g =
      r0Sensitivity (burdenVec plannerNextGen) (sourceVec plannerNextGen) g := by
    rw [hcv, hcw, r0Sensitivity_smul_left hcv_pos.ne', r0Sensitivity_smul_right hcw_pos.ne']
  have hr0_lt : r0Sensitivity v w 1 < r0Sensitivity v w 0 := by
    rw [r0Sensitivity_lt_r0Sensitivity_iff hv_pos hw_pos]
    simp only [v, w, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hsqrt3_sq, hsqrt3_gt]
  rw [hr0_eq 1, hr0_eq 0] at hr0_lt
  have hm_lt_v : mortalitySensitivity v plannerIFR 0 < mortalitySensitivity v plannerIFR 1 := by
    simp only [mortalitySensitivity_apply, v, plannerIFR_def, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith
  have hm_lt : mortalitySensitivity (burdenVec plannerNextGen) plannerIFR 0 <
      mortalitySensitivity (burdenVec plannerNextGen) plannerIFR 1 := by
    have h0 : mortalitySensitivity v plannerIFR 0 =
        cv * mortalitySensitivity (burdenVec plannerNextGen) plannerIFR 0 := by
      simp [hcv, mul_assoc]
    have h1 : mortalitySensitivity v plannerIFR 1 =
        cv * mortalitySensitivity (burdenVec plannerNextGen) plannerIFR 1 := by
      simp [hcv, mul_assoc]
    rw [h0, h1] at hm_lt_v; exact lt_of_mul_lt_mul_left hm_lt_v hcv_pos.le
  refine ⟨hr0_lt, hm_lt, no_common_maximizer_of_unique_r0Sensitivity (g_R := 0) (g_E := 1)
    (burdenVec_pos isIrreducible_plannerNextGen) (sourceVec_pos isIrreducible_plannerNextGen)
    (fun g hg ↦ ?_) (by simpa using hm_lt)⟩
  fin_cases g
  · exact (hg rfl).elim
  · exact (r0Sensitivity_lt_r0Sensitivity_iff
      (burdenVec_pos isIrreducible_plannerNextGen)
      (sourceVec_pos isIrreducible_plannerNextGen) 1 0).mp hr0_lt

/-- Finite-efficacy Planner R vs. Planner E divergence on `plannerNextGen` (`K = diag(u) C` with
symmetric irreducible `plannerContact`) at protection efficacy `ε = 1 / 2`: Planner R (targeting
group `0`) achieves a strictly smaller `basicReproductionNumber` than Planner E (targeting group
`1`) yet strictly raises `infectionLethality` above baseline, whereas Planner E strictly lowers
both `basicReproductionNumber` and `infectionLethality` below baseline. -/
theorem planner_r0_and_lethality_divergence :
    plannerContact.IsSymm ∧
      plannerContact.IsIrreducible ∧
      basicReproductionNumber (protectGroupMatrix plannerNextGen 0 (1 / 2)) <
        basicReproductionNumber (protectGroupMatrix plannerNextGen 1 (1 / 2)) ∧
      basicReproductionNumber (protectGroupMatrix plannerNextGen 1 (1 / 2)) <
        basicReproductionNumber plannerNextGen ∧
      infectionLethality plannerNextGen plannerIFR <
        infectionLethality (protectGroupMatrix plannerNextGen 0 (1 / 2)) plannerIFR ∧
      infectionLethality (protectGroupMatrix plannerNextGen 1 (1 / 2)) plannerIFR <
        infectionLethality plannerNextGen plannerIFR := by
  have hifr : plannerIFR 0 < plannerIFR 1 := by norm_num [plannerIFR_def]
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨_, hleth0, hρ1, hleth1⟩ :=
    infectionLethality_protectGroupMatrix_fin_two plannerNextGen_pos hifr hε
  exact ⟨isSymm_plannerContact, isIrreducible_plannerContact,
    basicReproductionNumber_protect_plannerNextGen_zero_lt_one, hρ1, hleth0, hleth1⟩
end PlannerWitness

end Papers.arxiv_2607_03979.EpidemicEigenstructure
