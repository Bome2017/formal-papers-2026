module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar A. Abuloha, Marwan Aloqeili, Ahmad Y.
   Al-Dweik, F. M. Mahomed, "Linearization Problem for Third-Order ODEs with Four- and
   Five-Dimensional Lie Symmetry Algebras under Contact Transformations", arXiv:2605.06704 (v1),
   https://arxiv.org/abs/2605.06704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06704.Examples
public import Papers.arxiv_2605_06704.FrobeniusCurvatures
public import Papers.arxiv_2605_06704.InvariantPullback

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

/-!
# Main Contact Linearization Theorems for Third-Order ODEs

This module combines the necessity (`InvariantPullback`) and sufficiency (`FrobeniusCurvatures`)
directions of Section 3 (`Theorem 3.1` and `Theorem 3.2`, equations `(3.1)`–`(3.2)`) of Abuloha,
Aloqeili, Al-Dweik, and Mahomed (`arXiv:2605.06704v1`), together with concrete joint domain
witness theorems from Section 4 (`Examples`):

1. **Theorem 3.1 (`theorem_3_1`, `theorem_3_1_canonical`)**: full local `↔` characterization of
   contact equivalence of $u''' = f(x, u, p, q)$ to the five-symmetry canonical form
   $L_{5;1}: \bar{u}''' = s\bar{u}' + \bar{u}$ via $I_3 \neq 0$,
   $I_6 = I_8 = I_{10} = I_{11} = I_{12} = 0$, and $K_x = K_u = K_p = K_q = 0$ with $s = K$.
2. **Theorem 3.2 (`theorem_3_2`, `theorem_3_2_of_global_invariants`)**: full local `↔`
   characterization of contact equivalence of $u''' = f(x, u, p, q)$ to an admissible four-symmetry
   canonical form $L_{4;1}: \bar{u}''' = \bar{a}(\bar{x})^3 \bar{u}$ via $I_3 \neq 0$,
   $I_6 = I_8 = I_{10} = I_{11} = I_{12} = I_{13} = I_{14} = I_{15} = 0$, and $\hat{D}_x K \neq 0$.
3. **Joint domain witnesses (`example43_joint_witness_theorem31`,
   `example45_joint_witness_theorem32`)**: explicit verification on `example43RHS 1` and
   `example45RHS` at `mkJet2 0 0 1 1` that all hypotheses of Theorems 3.1 and 3.2 hold jointly on
   genuinely non-point-linearizable ($I_4 \neq 0$) smooth third-order ODEs.

## Main declarations

- `Papers.arxiv_2605_06704.theorem_3_1`,
  `Papers.arxiv_2605_06704.theorem_3_1_of_global_invariants`,
  `Papers.arxiv_2605_06704.theorem_3_1_canonical`
- `Papers.arxiv_2605_06704.theorem_3_2`,
  `Papers.arxiv_2605_06704.theorem_3_2_of_global_invariants`
- `Papers.arxiv_2605_06704.example43_satisfies_theorem31`,
  `Papers.arxiv_2605_06704.example45_satisfies_theorem32`
- `Papers.arxiv_2605_06704.example43_joint_witness_theorem31`,
  `Papers.arxiv_2605_06704.example45_joint_witness_theorem32`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Section 3, `Theorem 3.1`, `Theorem 3.2`, equations
  `(3.1)`–`(3.2)`, and Section 4 (`Example 4.3`, `Remark 4.4`, `Example 4.5`, `Remark 4.6`).

## Formalization notes

None in Section 3 theorems (see `CanonicalForms.lean` and `Papers/arxiv_2605_06704/README.md`
under `## Formalization Notes` for Table 1 $L_{4;1}$).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Matrix Set Topology
open scoped ContDiff Topology

/-! ### 1. Main Theorems 3.1 and 3.2 (`↔` local contact linearization) -/

/-- **Theorem 3.1**: a smooth scalar third-order ODE $u''' = f(x, u, p, q)$ on
an open set `U ⊆ Jet2` is locally contact equivalent around `z₀ ∈ U` to the five-symmetry canonical
form $L_{5;1}: \bar{u}''' = s\bar{u}' + \bar{u}$ iff the Cartan invariant conditions
`SatisfiesTheorem31InvariantsOn V f s` (`I₃ ≠ 0`, `I₆ = I₈ = I₁₀ = I₁₁ = I₁₂ = 0`,
`K_x = K_u = K_p = K_q = 0`, `K = s`) hold on a neighborhood `V ⊆ U` of `z₀`. -/
theorem theorem_3_1 {U : Set Jet2} {z₀ : Jet2}
    {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (s : ℝ) :
    (∃ V ⊆ U, IsOpen V ∧ z₀ ∈ V ∧
      ∃ φ ψ χ : Jet1 → ℝ, IsContactEquivOn V f (canonicalL51 s) φ ψ χ) ↔
    ∃ V ⊆ U, IsOpen V ∧ z₀ ∈ V ∧ SatisfiesTheorem31InvariantsOn V f s := by
  constructor
  · rintro ⟨V, hVU, hVopen, hz₀V, φ, ψ, χ, heq⟩
    exact ⟨V, hVU, hVopen, hz₀V, theorem_3_1_necessary (hf.mono hVU) heq⟩
  · rintro ⟨V, hVU, hVopen, hz₀V, hinv⟩
    obtain ⟨W, hWV, hWopen, hz₀W, φ, ψ, χ, heq⟩ :=
      theorem_3_1_sufficient hVopen hz₀V (hf.mono hVU) hinv
    exact ⟨W, hWV.trans hVU, hWopen, hz₀W, φ, ψ, χ, heq⟩

/-- Global-domain consequence of Theorem 3.1: when `SatisfiesTheorem31InvariantsOn U f s` holds on
an open set `U`, every `z₀ ∈ U` admits an open neighborhood `V ⊆ U` contact-equivalent to
`canonicalL51 s`. -/
theorem theorem_3_1_of_global_invariants {U : Set Jet2} (hU : IsOpen U)
    {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {s : ℝ}
    (hinv : SatisfiesTheorem31InvariantsOn U f s) :
    ∀ z₀ ∈ U, ∃ V ⊆ U, IsOpen V ∧ z₀ ∈ V ∧
      ∃ φ ψ χ : Jet1 → ℝ, IsContactEquivOn V f (canonicalL51 s) φ ψ χ :=
  fun _ hz₀ ↦ theorem_3_1_sufficient hU hz₀ hf hinv

private lemma fderiv_eq_zero_of_jet2Partials_zero {g : Jet2 → ℝ} {z : Jet2}
    (hg : DifferentiableAt ℝ g z)
    (h0 : partialX g z = 0) (h1 : partialU g z = 0)
    (h2 : partialP g z = 0) (h3 : partialQ g z = 0) :
    fderiv ℝ g z = 0 := by
  ext v
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
      v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
    ext j; fin_cases j <;> simp
  have hp : ∀ i : Fin 4, fderiv ℝ g z (Pi.single i 1) = jet2Partial i g z := by
    intro i
    have hline : (fun t : ℝ ↦ g (jet2Line z i t)) =
        g ∘ fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ) := by
      funext t; congr 1; ext j
      by_cases hji : j = i
      · subst hji; rw [jet2Line_apply_self]; dsimp only; simp [Pi.single_eq_same]
      · rw [jet2Line_apply_of_ne _ hji]; dsimp only; simp [hji]
    have hd1 : HasDerivAt (fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ))
        (Pi.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add z
    have hgz : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
      simpa using hg.hasFDerivAt
    rw [jet2Partial_eq_deriv, hline, (hgz.comp_hasDerivAt 0 hd1).deriv]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, hp 0, hp 1, hp 2, hp 3,
    ← partialX_def, ← partialU_def, ← partialP_def, ← partialQ_def,
    h0, h1, h2, h3, mul_zero, add_zero, zero_apply]

/-- **Theorem 3.1 (Parameter-free formulation)**: a smooth third-order ODE $u''' = f(x, u, p, q)$
is locally contact equivalent around `z₀ ∈ U` to $L_{5;1}: \bar{u}''' = s\bar{u}' + \bar{u}$ for
some constant `s` iff on an open neighborhood `V ⊆ U` of `z₀`, $I_3 \neq 0$ and
$I_6 = I_8 = I_{10} = I_{11} = I_{12} = K_x = K_u = K_p = K_q = 0$, in which case necessarily
`s = invK f z₀`. -/
theorem theorem_3_1_canonical {U : Set Jet2} {z₀ : Jet2}
    {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    (∃ V ⊆ U, IsOpen V ∧ z₀ ∈ V ∧ ∃ s : ℝ,
      ∃ φ ψ χ : Jet1 → ℝ, IsContactEquivOn V f (canonicalL51 s) φ ψ χ ∧
        s = invK f z₀) ↔
    ∃ V ⊆ U, IsOpen V ∧ z₀ ∈ V ∧
      ∀ z ∈ V,
        invI3 f z ≠ 0 ∧ invI6 f z = 0 ∧ invI8 f z = 0 ∧ invI10 f z = 0 ∧
        invI11 f z = 0 ∧ invI12 f z = 0 ∧ partialX (invK f) z = 0 ∧
        partialU (invK f) z = 0 ∧ partialP (invK f) z = 0 ∧ partialQ (invK f) z = 0 := by
  constructor
  · rintro ⟨V, hVU, hVopen, hz₀V, s, φ, ψ, χ, heq, _⟩
    have hinv := (satisfiesTheorem31InvariantsOn_iff V f s).mp
      (theorem_3_1_necessary (hf.mono hVU) heq)
    refine ⟨V, hVU, hVopen, hz₀V, fun z hz ↦ ?_⟩
    obtain ⟨h3, h6, h8, h10, h11, h12, hx, hu, hp, hq, _⟩ := hinv z hz
    exact ⟨h3, h6, h8, h10, h11, h12, hx, hu, hp, hq⟩
  · rintro ⟨V, hVU, hVopen, hz₀V, hinv⟩
    obtain ⟨r, hr_pos, hB_sub⟩ := Metric.isOpen_iff.mp hVopen z₀ hz₀V
    let B := Metric.ball z₀ r
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hB_conv : Convex ℝ B := convex_ball z₀ r
    have hB_diff : DifferentiableOn ℝ (invK f) B := by
      intro z hz
      have hfz := (hf.mono (hB_sub.trans hVU)).contDiffAt (hB_open.mem_nhds hz)
      have hK_cd :=
        (contDiffAt_invariants_of_ne hfz (hinv z (hB_sub hz)).1).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact (hK_cd.differentiableAt (by decide)).differentiableWithinAt
    have hB_fd : ∀ z ∈ B, fderivWithin ℝ (invK f) B z = 0 := by
      intro z hz
      rw [fderivWithin_of_isOpen hB_open hz]
      obtain ⟨_, _, _, _, _, _, hkx, hku, hkp, hkq⟩ := hinv z (hB_sub hz)
      exact fderiv_eq_zero_of_jet2Partials_zero
        ((hB_diff z hz).differentiableAt (hB_open.mem_nhds hz)) hkx hku hkp hkq
    have hK_const : ∀ z ∈ B, invK f z = invK f z₀ := fun z hz ↦
      hB_conv.is_const_of_fderivWithin_eq_zero hB_diff hB_fd hz (Metric.mem_ball_self hr_pos)
    have hinv31 : SatisfiesTheorem31InvariantsOn B f (invK f z₀) := by
      rw [satisfiesTheorem31InvariantsOn_iff]
      intro z hz
      obtain ⟨h3, h6, h8, h10, h11, h12, hx, hu, hp, hq⟩ := hinv z (hB_sub hz)
      exact ⟨h3, h6, h8, h10, h11, h12, hx, hu, hp, hq, hK_const z hz⟩
    obtain ⟨W, hWB, hWopen, hz₀W, φ, ψ, χ, heq⟩ :=
      theorem_3_1_sufficient hB_open (Metric.mem_ball_self hr_pos)
        (hf.mono (hB_sub.trans hVU)) hinv31
    exact ⟨W, hWB.trans (hB_sub.trans hVU), hWopen, hz₀W, invK f z₀, φ, ψ, χ, heq, rfl⟩

/-- **Theorem 3.2**: a smooth scalar third-order ODE $u''' = f(x, u, p, q)$ on
an open set `U ⊆ Jet2` is locally contact equivalent around `z₀ ∈ U` to an admissible
four-symmetry canonical form $L_{4;1}: \bar{u}''' = \bar{a}(\bar{x})^3 \bar{u}$ iff the Cartan
invariant conditions `SatisfiesTheorem32InvariantsOn V f` (`I₃ ≠ 0`,
`I₆ = I₈ = I₁₀ = I₁₁ = I₁₂ = I₁₃ = I₁₄ = I₁₅ = 0`, `D̂_x K ≠ 0`) hold on a neighborhood
`V ⊆ U` of `z₀`. -/
theorem theorem_3_2 {U : Set Jet2} {z₀ : Jet2}
    {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    (∃ V ⊆ U, IsOpen V ∧ z₀ ∈ V ∧
      ∃ (abar : ℝ → ℝ) (φ ψ χ : Jet1 → ℝ),
        IsContactEquivOn V f (canonicalL41 abar) φ ψ χ ∧
        ∀ z ∈ V, ContDiffAt ℝ ∞ abar (φ (projJet1 z)) ∧
          IsAdmissibleL41Coeff abar (φ (projJet1 z))) ↔
    ∃ V ⊆ U, IsOpen V ∧ z₀ ∈ V ∧ SatisfiesTheorem32InvariantsOn V f := by
  constructor
  · rintro ⟨V, hVU, hVopen, hz₀V, abar, φ, ψ, χ, heq, ha⟩
    exact ⟨V, hVU, hVopen, hz₀V, theorem_3_2_necessary (hf.mono hVU) heq ha⟩
  · rintro ⟨V, hVU, hVopen, hz₀V, hinv⟩
    obtain ⟨W, hWV, hWopen, hz₀W, abar, φ, ψ, χ, heq, ha⟩ :=
      theorem_3_2_sufficient hVopen hz₀V (hf.mono hVU) hinv
    exact ⟨W, hWV.trans hVU, hWopen, hz₀W, abar, φ, ψ, χ, heq, ha⟩

/-- Global-domain consequence of Theorem 3.2: when `SatisfiesTheorem32InvariantsOn U f` holds on
an open set `U`, every `z₀ ∈ U` admits an open neighborhood `V ⊆ U` contact-equivalent to an
admissible canonical form `canonicalL41 abar`. -/
theorem theorem_3_2_of_global_invariants {U : Set Jet2} (hU : IsOpen U)
    {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hinv : SatisfiesTheorem32InvariantsOn U f) :
    ∀ z₀ ∈ U, ∃ V ⊆ U, IsOpen V ∧ z₀ ∈ V ∧
      ∃ (abar : ℝ → ℝ) (φ ψ χ : Jet1 → ℝ),
        IsContactEquivOn V f (canonicalL41 abar) φ ψ χ ∧
        ∀ z ∈ V, ContDiffAt ℝ ∞ abar (φ (projJet1 z)) ∧
          IsAdmissibleL41Coeff abar (φ (projJet1 z)) :=
  fun _ hz₀ ↦ theorem_3_2_sufficient hU hz₀ hf hinv

/-! ### 2. Joint intended-domain non-vacuity witnesses (`Example 4.3`, `Example 4.5`) -/

/-- `example43RHS α` satisfies `SatisfiesTheorem31InvariantsOn` on `example43Domain` for every
`α` with `2 α³ - 9 α² + 9 α ≠ 0`. -/
theorem example43_satisfies_theorem31 (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0) :
    SatisfiesTheorem31InvariantsOn example43Domain (example43RHS α) (example43Param α) := by
  rw [satisfiesTheorem31InvariantsOn_iff]
  intro z hz
  obtain ⟨_, _, _, hi3, _, _, _, hi6, _, hi8, _, hi10, hi11, hi12,
    hiK, _, hkx, hku, hkp, hkq⟩ := example43_invariants α hα hz
  exact ⟨hi3, hi6, hi8, hi10, hi11, hi12, hkx, hku, hkp, hkq, hiK⟩

/-- `example45RHS` satisfies `SatisfiesTheorem32InvariantsOn` on `example45Domain`. -/
theorem example45_satisfies_theorem32 :
    SatisfiesTheorem32InvariantsOn example45Domain example45RHS := by
  rw [satisfiesTheorem32InvariantsOn_iff]
  intro z hz
  obtain ⟨_, _, _, hi3, _, _, _, hi6, _, hi8, _, hi10, hi11, hi12,
    _, hi13, hi14, hi15, _, htdK⟩ := example45_invariants hz
  exact ⟨hi3, hi6, hi8, hi10, hi11, hi12, hi13, hi14, hi15, htdK⟩

/-- Joint intended-domain witness for Theorem 3.1 (`theorem_3_1`, `theorem_3_1_necessary`,
`theorem_3_1_sufficient`): at `z₀ = mkJet2 0 0 1 1 ∈ example43Domain` and `α = 1`, the nonlinear
ODE $u''' = u''^2 / u'$ is smooth on the open domain `example43Domain`, satisfies
`SatisfiesTheorem31InvariantsOn`, is genuinely contact-equivalent (and not point-linearizable,
$I_4 \neq 0$) to `canonicalL51 (example43Param 1)`, and satisfies the full `theorem_3_1`
equivalence. -/
theorem example43_joint_witness_theorem31 :
    let z₀ : Jet2 := mkJet2 0 0 1 1
    IsOpen example43Domain ∧
    z₀ ∈ example43Domain ∧
    ContDiffOn ℝ ∞ (example43RHS 1) example43Domain ∧
    invI4 (example43RHS 1) z₀ ≠ 0 ∧
    IsContactEquivOn example43Domain (example43RHS 1) (canonicalL51 (example43Param 1))
      (example43Phi 1) (example43Psi 1) (example43Chi 1) ∧
    SatisfiesTheorem31InvariantsOn example43Domain (example43RHS 1) (example43Param 1) ∧
    (∃ V ⊆ example43Domain, IsOpen V ∧ z₀ ∈ V ∧
      ∃ φ ψ χ : Jet1 → ℝ,
        IsContactEquivOn V (example43RHS 1) (canonicalL51 (example43Param 1)) φ ψ χ) := by
  have hz₀ : mkJet2 0 0 1 1 ∈ example43Domain := ⟨zero_lt_one, one_ne_zero⟩
  have hα : (2 * (1 : ℝ) ^ 3 - 9 * (1 : ℝ) ^ 2 + 9 * (1 : ℝ)) ≠ 0 := by norm_num
  have heq := example43_contact_equiv 1 hα
  have hinv := theorem_3_1_necessary (contDiffOn_example43RHS 1) heq
  exact ⟨isOpen_example43Domain, hz₀, contDiffOn_example43RHS 1,
    (remark44_not_point_linearizable 1 hα hz₀).1, heq, hinv,
    (theorem_3_1 (contDiffOn_example43RHS 1) (example43Param 1)).mpr
      ⟨example43Domain, Subset.rfl, isOpen_example43Domain, hz₀, hinv⟩⟩

/-- Joint intended-domain witness for Theorem 3.2 (`theorem_3_2`, `theorem_3_2_necessary`,
`theorem_3_2_sufficient`): at `z₀ = mkJet2 0 0 1 1 ∈ example45Domain`, the nonlinear ODE
$u''' = -x u'^4 u''^3 + u u'^3 u''^3$ is smooth on the open domain `example45Domain`, satisfies
`SatisfiesTheorem32InvariantsOn`, is genuinely contact-equivalent (and not point-linearizable,
$I_4 \neq 0$) to `canonicalL41 (fun x ↦ x)` with admissible coefficient, and satisfies the full
`theorem_3_2` equivalence. -/
theorem example45_joint_witness_theorem32 :
    let z₀ : Jet2 := mkJet2 0 0 1 1
    IsOpen example45Domain ∧
    z₀ ∈ example45Domain ∧
    ContDiffOn ℝ ∞ example45RHS example45Domain ∧
    invI4 example45RHS z₀ ≠ 0 ∧
    IsContactEquivOn example45Domain example45RHS (canonicalL41 fun x ↦ x)
      example45Phi example45Psi example45Chi ∧
    SatisfiesTheorem32InvariantsOn example45Domain example45RHS ∧
    (∃ V ⊆ example45Domain, IsOpen V ∧ z₀ ∈ V ∧
      ∃ (abar : ℝ → ℝ) (φ ψ χ : Jet1 → ℝ),
        IsContactEquivOn V example45RHS (canonicalL41 abar) φ ψ χ ∧
        ∀ z ∈ V, ContDiffAt ℝ ∞ abar (φ (projJet1 z)) ∧
          IsAdmissibleL41Coeff abar (φ (projJet1 z))) := by
  have hz₀ : mkJet2 0 0 1 1 ∈ example45Domain := ⟨one_ne_zero, one_ne_zero⟩
  have heq := example45_contact_equiv
  have ha : ∀ z ∈ example45Domain,
      ContDiffAt ℝ ∞ (fun x : ℝ ↦ x) (example45Phi (projJet1 z)) ∧
        IsAdmissibleL41Coeff (fun x ↦ x) (example45Phi (projJet1 z)) :=
    fun z hz ↦ ⟨contDiff_id.contDiffAt, example45_admissible_coeff hz.1⟩
  have hinv := theorem_3_2_necessary contDiffOn_example45RHS heq ha
  exact ⟨isOpen_example45Domain, hz₀, contDiffOn_example45RHS,
    (remark46_not_point_linearizable hz₀).1, heq, hinv,
    (theorem_3_2 contDiffOn_example45RHS).mpr
      ⟨example45Domain, Subset.rfl, isOpen_example45Domain, hz₀, hinv⟩⟩

end Papers.arxiv_2605_06704
