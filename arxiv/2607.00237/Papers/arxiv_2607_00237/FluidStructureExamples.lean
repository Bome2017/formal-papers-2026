module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Valencia-Negrete, Cristhian
   Garay-Lopez, Marco Favela-Rodriguez, Alonso Andapia-Viveros, "Tropical Geometry as a
   Restricted Architecture for Physics-Informed Neural Networks: Applications in Nonlinear
   Fluid-Structure Examples", arXiv:2607.00237, https://arxiv.org/abs/2607.00237v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carla Valencia-Negrete, Cristhian Garay-Lopez,
Marco Favela-Rodriguez, and Alonso Andapia-Viveros, "Tropical Geometry as a Restricted
Architecture for Physics-Informed Neural Networks: Applications in Nonlinear Fluid-Structure
Examples", arXiv:2607.00237 (v1), https://arxiv.org/abs/2607.00237v1. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2607_00237/README.md.
-/

public import Papers.arxiv_2607_00237.ValuationSupport

/-!
# Tropical Differential Analysis of Fluid–Structure Benchmark Equations

Formalizes the tropical balance, resonance-gap, and topological bifurcation analyses of the three
nonlinear fluid–structure benchmark equations in Section 4 of Carla
Valencia-Negrete, Cristhian Garay-Lopez, Marco Favela-Rodriguez, and Alonso Andapia-Viveros,
*Tropical Geometry as a Restricted Architecture for Physics-Informed Neural Networks: Applications
in Nonlinear Fluid-Structure Examples* (`arXiv:2607.00237v1`):

1. **Van der Pol Oscillator** (Section 4.1, lines 255–257):
   - Homogeneous oscillator `y'' - μ (1 - y^2) y' + y = 0` (`vdpDiffPoly μ`): for `μ ≠ 0`, no
     support `A ⊆ ℕ` with minimum element `p ≥ 2` is a tropical differential solution because
     `y_2` strictly dominates (`p - 2 < p - 1 < p < 3p - 1`).
   - Forced oscillator `y'' - μ (1 - y^2) y' + y - f_0 = 0` (`forcedVdpDiffPoly μ f₀`): for
     `μ ≠ 0` and `f_0 ≠ 0`, `{2}` is a valid tropical support balancing `y_2` and `1` at
     valuation `0`.
2. **Viscous Burgers' Equation** (Section 4.1.1, lines 260–270):
   - Traveling-wave ODE `-ν y'' + y y' - c y' = 0` (`burgersDiffPoly ν c`): tropicalization
     `1_𝔹 y_2 + 1_𝔹 y_0 y_1 + 1_𝔹 y_1`, indicial pole balance `i - 2 = 2 i - 1 ↔ i = -1`
     (`burgers_indicial_pole_iff`), and absence of holomorphic supports starting at `p ≥ 2`
     (`not_isTropDiffSol_burgers_of_ge_two`).
3. **Blasius and Falkner–Skan Boundary Layer Equations** (Section 4.2, lines 272–322):
   - Differential polynomial `y''' + y y'' + β (1 - (y')^2) = 0` (`falknerSkanDiffPoly β`).
   - Standard Blasius (`β = 0`): failure of `{2}`, resonance balance `a_1 - 3 = 2 ↔ a_1 = 5`
     (`r_res = 3`), and tropical solvability of both `{2, 5}` and the infinite sparse support
     `{2, 5, 8, 11, ...}`.
   - Falkner–Skan (`β ≠ 0`): failure of `{2}`, resonance balance `a_1 - 3 = 0 ↔ a_1 = 3`
     (`r_res = 1`), and tropical solvability of both `{2, 3}` and the infinite dense support
     `{2, 3, 4, 5, ...}`.

## Main declarations

* `Papers.arxiv_2607_00237.vdpDiffPoly`, `Papers.arxiv_2607_00237.forcedVdpDiffPoly`,
  `Papers.arxiv_2607_00237.not_isTropDiffSol_vdp_of_ge_two`,
  `Papers.arxiv_2607_00237.forcedVdp_singleton_two_mem_tropDiffSolSet`.
* `Papers.arxiv_2607_00237.burgersDiffPoly`,
  `Papers.arxiv_2607_00237.tropPoly_burgersDiffPoly`,
  `Papers.arxiv_2607_00237.burgers_indicial_pole_iff`,
  `Papers.arxiv_2607_00237.not_isTropDiffSol_burgers_of_ge_two`.
* `Papers.arxiv_2607_00237.falknerSkanDiffPoly`,
  `Papers.arxiv_2607_00237.fsMonY3`, `Papers.arxiv_2607_00237.fsMonY0Y2`,
  `Papers.arxiv_2607_00237.blasius_resonance_exponent_iff`,
  `Papers.arxiv_2607_00237.blasius_pair_two_five_mem_tropDiffSolSet`,
  `Papers.arxiv_2607_00237.blasius_infinite_support_mem_tropDiffSolSet`,
  `Papers.arxiv_2607_00237.falknerSkan_resonance_exponent_iff`,
  `Papers.arxiv_2607_00237.falknerSkan_pair_two_three_mem_tropDiffSolSet`,
  `Papers.arxiv_2607_00237.falknerSkan_infinite_support_mem_tropDiffSolSet`.

## Source correspondence

* `elsarticle-template-harv.tex` (`arXiv:2607.00237v1`):
  * Section 4.1 (lines 255–257): `vdpDiffPoly`, `forcedVdpDiffPoly`,
    `not_isTropDiffSol_vdp_of_ge_two`, `forcedVdp_singleton_two_mem_tropDiffSolSet`.
  * Section 4.1.1 (lines 260–270): `burgersDiffPoly`, `tropPoly_burgersDiffPoly`,
    `burgers_indicial_pole_iff`, `not_isTropDiffSol_burgers_of_ge_two`.
  * Section 4.2 (`\label{eq:Falkner-Skan}`, lines 274–322): `falknerSkanDiffPoly`,
    `blasius_singleton_two_notMem_tropDiffSolSet`, `blasius_resonance_exponent_iff`,
    `blasius_pair_two_five_mem_tropDiffSolSet`, `blasius_infinite_support_mem_tropDiffSolSet`,
    `falknerSkan_singleton_two_notMem_tropDiffSolSet`, `falknerSkan_resonance_exponent_iff`,
    `falknerSkan_pair_two_three_mem_tropDiffSolSet`,
    `falknerSkan_infinite_support_mem_tropDiffSolSet`.

## Formalization Notes

None for the tropical support derivations in Section 4 (`arXiv:2607.00237v1`).
-/

@[expose] public section

namespace Papers.arxiv_2607_00237

private lemma mvCoeffAdd (P Q : MvPolynomial ℕ ℂ) (d : ℕ →₀ ℕ) :
    (P + Q).coeff d = P.coeff d + Q.coeff d :=
  DFunLike.congr_fun
    (AddMonoidAlgebra.coeff_add (P : AddMonoidAlgebra ℂ (ℕ →₀ ℕ)) (Q : AddMonoidAlgebra ℂ (ℕ →₀ ℕ)))
    d

private lemma mvCoeffSub (P Q : MvPolynomial ℕ ℂ) (d : ℕ →₀ ℕ) :
    (P - Q).coeff d = P.coeff d - Q.coeff d :=
  DFunLike.congr_fun
    (AddMonoidAlgebra.coeff_sub (P : AddMonoidAlgebra ℂ (ℕ →₀ ℕ)) (Q : AddMonoidAlgebra ℂ (ℕ →₀ ℕ)))
    d

private lemma mvCoeffAddBool (P Q : MvPolynomial ℕ BoolSemifield) (d : ℕ →₀ ℕ) :
    (P + Q).coeff d = P.coeff d + Q.coeff d :=
  DFunLike.congr_fun
    (AddMonoidAlgebra.coeff_add (P : AddMonoidAlgebra BoolSemifield (ℕ →₀ ℕ))
      (Q : AddMonoidAlgebra BoolSemifield (ℕ →₀ ℕ))) d

section VanDerPol

/-- Homogeneous Van der Pol differential polynomial `y_2 - μ (1 - y_0^2) y_1 + y_0 ∈ ℂ{y}`. -/
noncomputable def vdpDiffPoly (μ : ℂ) : MvPolynomial ℕ ℂ :=
  MvPolynomial.X 2 - MvPolynomial.C μ * (1 - MvPolynomial.X 0 ^ 2) * MvPolynomial.X 1 +
    MvPolynomial.X 0

/-- Forced Van der Pol differential polynomial `y_2 - μ (1 - y_0^2) y_1 + y_0 - f_0 ∈ ℂ{y}`. -/
noncomputable def forcedVdpDiffPoly (μ f₀ : ℂ) : MvPolynomial ℕ ℂ :=
  vdpDiffPoly μ - MvPolynomial.C f₀

private noncomputable def vdpMonY2 : ℕ →₀ ℕ := Finsupp.single 2 1
private noncomputable def vdpMonY1 : ℕ →₀ ℕ := Finsupp.single 1 1
private noncomputable def vdpMonY0SqY1 : ℕ →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
private noncomputable def vdpMonY0 : ℕ →₀ ℕ := Finsupp.single 0 1

private lemma vdpDiffPoly_expand (μ : ℂ) :
    vdpDiffPoly μ =
      MvPolynomial.monomial vdpMonY2 1 + MvPolynomial.monomial vdpMonY1 (-μ) +
        MvPolynomial.monomial vdpMonY0SqY1 μ + MvPolynomial.monomial vdpMonY0 1 := by
  have h1 : (MvPolynomial.X 2 : MvPolynomial ℕ ℂ) = MvPolynomial.monomial vdpMonY2 1 := rfl
  have h2 : (MvPolynomial.X 1 : MvPolynomial ℕ ℂ) = MvPolynomial.monomial vdpMonY1 1 := rfl
  have h3 : (MvPolynomial.X 0 : MvPolynomial ℕ ℂ) ^ 2 * MvPolynomial.X 1 =
      MvPolynomial.monomial vdpMonY0SqY1 1 := by
    rw [sq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, one_mul, ← Finsupp.single_add]
    rfl
  have h4 : (MvPolynomial.X 0 : MvPolynomial ℕ ℂ) = MvPolynomial.monomial vdpMonY0 1 := rfl
  calc vdpDiffPoly μ
      = MvPolynomial.X 2 + -(MvPolynomial.C μ * MvPolynomial.X 1) +
          MvPolynomial.C μ * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) + MvPolynomial.X 0 := by
          unfold vdpDiffPoly; ring
    _ = MvPolynomial.monomial vdpMonY2 1 + MvPolynomial.monomial vdpMonY1 (-μ) +
          MvPolynomial.monomial vdpMonY0SqY1 μ + MvPolynomial.monomial vdpMonY0 1 := by
          rw [h1, h3, h4, h2, MvPolynomial.C_mul_monomial, mul_one,
            ← map_neg (MvPolynomial.monomial vdpMonY1) μ, MvPolynomial.C_mul_monomial, mul_one]

private lemma vdpMon_distinct :
    vdpMonY2 ≠ vdpMonY1 ∧ vdpMonY2 ≠ vdpMonY0SqY1 ∧ vdpMonY2 ≠ vdpMonY0 ∧
      vdpMonY1 ≠ vdpMonY0SqY1 ∧ vdpMonY1 ≠ vdpMonY0 ∧ vdpMonY0SqY1 ≠ vdpMonY0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := DFunLike.congr_fun h 2; simp [vdpMonY2, vdpMonY1] at this
  · have := DFunLike.congr_fun h 2; simp [vdpMonY2, vdpMonY0SqY1] at this
  · have := DFunLike.congr_fun h 2; simp [vdpMonY2, vdpMonY0] at this
  · have := DFunLike.congr_fun h 0; simp [vdpMonY1, vdpMonY0SqY1] at this
  · have := DFunLike.congr_fun h 0; simp [vdpMonY1, vdpMonY0] at this
  · have := DFunLike.congr_fun h 0; simp [vdpMonY0SqY1, vdpMonY0] at this

private lemma vdpMon_ne_zero :
    vdpMonY2 ≠ 0 ∧ vdpMonY1 ≠ 0 ∧ vdpMonY0SqY1 ≠ 0 ∧ vdpMonY0 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · have := DFunLike.congr_fun h 2; simp [vdpMonY2] at this
  · have := DFunLike.congr_fun h 1; simp [vdpMonY1] at this
  · have := DFunLike.congr_fun h 0; simp [vdpMonY0SqY1] at this
  · have := DFunLike.congr_fun h 0; simp [vdpMonY0] at this

private lemma support_vdpDiffPoly {μ : ℂ} (hμ : μ ≠ 0) :
    (vdpDiffPoly μ).support = {vdpMonY2, vdpMonY1, vdpMonY0SqY1, vdpMonY0} := by
  classical
  obtain ⟨h21, h2021, h20, h1021, h10, h0210⟩ := vdpMon_distinct
  ext d
  rw [MvPolynomial.mem_support_iff, vdpDiffPoly_expand, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton]
  simp only [mvCoeffAdd, MvPolynomial.coeff_monomial]
  by_cases hd2 : d = vdpMonY2
  · subst hd2; simp [h21.symm, h2021.symm, h20.symm]
  · by_cases hd1 : d = vdpMonY1
    · subst hd1; simp [h21, h1021.symm, h10.symm, hμ]
    · by_cases hd021 : d = vdpMonY0SqY1
      · subst hd021; simp [h2021, h1021, h0210.symm, hμ]
      · by_cases hd0 : d = vdpMonY0
        · subst hd0; simp [h20, h10, h0210]
        · simp [hd2, hd1, hd021, hd0, Ne.symm hd2, Ne.symm hd1, Ne.symm hd021, Ne.symm hd0]

/-- For `μ ≠ 0`, no support set `A : Set ℕ` with minimum element `p ≥ 2` is a tropical
differential solution of the homogeneous Van der Pol oscillator `vdpDiffPoly μ`. -/
theorem not_isTropDiffSol_vdp_of_ge_two {μ : ℂ} (hμ : μ ≠ 0) {A : Set ℕ} {p : ℕ}
    (hp : p ∈ A) (hmin : ∀ a ∈ A, p ≤ a) (hp2 : 2 ≤ p) :
    ¬ (MvPolynomial.tropPoly (vdpDiffPoly μ)).IsTropDiffSol A := by
  have hv0 : PowerSeries.tropDerivVal 0 A = (p : ℕ∞) := by
    simpa using PowerSeries.tropDerivVal_of_least hp hmin (Nat.zero_le p)
  have hv1 : PowerSeries.tropDerivVal 1 A = ((p - 1 : ℕ) : ℕ∞) :=
    PowerSeries.tropDerivVal_of_least hp hmin (by omega)
  have hv2 : PowerSeries.tropDerivVal 2 A = ((p - 2 : ℕ) : ℕ∞) :=
    PowerSeries.tropDerivVal_of_least hp hmin hp2
  have he2 : MvPolynomial.tropDiffMonomialEval vdpMonY2 A = ((p - 2 : ℕ) : ℕ∞) := by
    simp [vdpMonY2, hv2]
  have he1 : MvPolynomial.tropDiffMonomialEval vdpMonY1 A = ((p - 1 : ℕ) : ℕ∞) := by
    simp [vdpMonY1, hv1]
  have he0 : MvPolynomial.tropDiffMonomialEval vdpMonY0 A = (p : ℕ∞) := by
    simp [vdpMonY0, hv0]
  have he021 : MvPolynomial.tropDiffMonomialEval vdpMonY0SqY1 A =
      ((2 * p + (p - 1) : ℕ) : ℕ∞) := by
    rw [vdpMonY0SqY1, MvPolynomial.tropDiffMonomialEval_add,
      MvPolynomial.tropDiffMonomialEval_single, MvPolynomial.tropDiffMonomialEval_single,
      hv0, hv1, nsmul_eq_mul, one_nsmul, ← Nat.cast_mul, ← Nat.cast_add]
  have hstrict : ∀ d ∈ (vdpDiffPoly μ).support, d ≠ vdpMonY2 →
      MvPolynomial.tropDiffMonomialEval vdpMonY2 A < MvPolynomial.tropDiffMonomialEval d A := by
    intro d hd hne
    rw [support_vdpDiffPoly hμ] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [he2, he1]; exact Nat.cast_lt.mpr (by omega)
    · rw [he2, he021]; exact Nat.cast_lt.mpr (by omega)
    · rw [he2, he0]; exact Nat.cast_lt.mpr (by omega)
  have heval_le : (MvPolynomial.tropPoly (vdpDiffPoly μ)).tropDiffEval A ≤
      MvPolynomial.tropDiffMonomialEval vdpMonY2 A :=
    MvPolynomial.tropDiffEval_le_of_mem_support
      (MvPolynomial.support_tropPoly (vdpDiffPoly μ) ▸ support_vdpDiffPoly hμ ▸ by simp) A
  rw [MvPolynomial.isTropDiffSol_iff, MvPolynomial.support_tropPoly]
  rintro (htop | ⟨d₁, hd₁, d₂, hd₂, hne, hm₁, hm₂⟩)
  · exact (@ENat.natCast_ne_top (p - 2)) (top_unique (htop ▸ he2 ▸ heval_le))
  · by_cases h1 : d₁ = vdpMonY2
    · subst h1; exact (hstrict d₂ hd₂ hne.symm).not_ge (hm₂ ▸ heval_le)
    · exact (hstrict d₁ hd₁ h1).not_ge (hm₁ ▸ heval_le)

/-- For `μ ≠ 0` and nonzero forcing `f₀ ≠ 0`, the support `{2}` is a tropical differential
solution of `forcedVdpDiffPoly μ f₀`, balancing `y_2` against the constant forcing term `1` at
valuation `0`. -/
theorem forcedVdp_singleton_two_mem_tropDiffSolSet {μ f₀ : ℂ} (hμ : μ ≠ 0) (hf₀ : f₀ ≠ 0) :
    ({2} : Set ℕ) ∈ (MvPolynomial.tropPoly (forcedVdpDiffPoly μ f₀)).tropDiffSolSet := by
  obtain ⟨hz2, hz1, hz021, hz0⟩ := vdpMon_ne_zero
  have hcoeff0 : (forcedVdpDiffPoly μ f₀).coeff 0 = -f₀ := by
    rw [forcedVdpDiffPoly, mvCoeffSub, MvPolynomial.coeff_C, vdpDiffPoly_expand]
    simp [MvPolynomial.coeff_monomial, hz2, hz1, hz021, hz0]
  have h0_supp : (0 : ℕ →₀ ℕ) ∈ (forcedVdpDiffPoly μ f₀).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff0]; exact neg_ne_zero.mpr hf₀
  have hcoeff2 : (forcedVdpDiffPoly μ f₀).coeff vdpMonY2 = 1 := by
    obtain ⟨h21, h2021, h20, _, _, _⟩ := vdpMon_distinct
    rw [forcedVdpDiffPoly, mvCoeffSub, MvPolynomial.coeff_C,
      ite_eq_right (fun h ↦ absurd h hz2.symm), vdpDiffPoly_expand]
    simp [MvPolynomial.coeff_monomial, h21.symm, h2021.symm, h20.symm]
  have h2_supp : vdpMonY2 ∈ (forcedVdpDiffPoly μ f₀).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff2]; exact one_ne_zero
  have hsupp_sub : (forcedVdpDiffPoly μ f₀).support ⊆
      {0, vdpMonY2, vdpMonY1, vdpMonY0SqY1, vdpMonY0} := by
    intro d hd
    have hsub : (forcedVdpDiffPoly μ f₀).support ⊆
        (vdpDiffPoly μ).support ∪ (MvPolynomial.C f₀ : MvPolynomial ℕ ℂ).support :=
      Finsupp.support_sub
    rcases Finset.mem_union.mp (hsub hd) with hv | hc
    · rw [support_vdpDiffPoly hμ] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp
    · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial,
        ite_eq_right (fun h ↦ absurd h hf₀), Finset.mem_singleton] at hc
      subst hc; simp
  have he2 : MvPolynomial.tropDiffMonomialEval vdpMonY2 {2} = 0 := by
    simp [vdpMonY2, PowerSeries.tropDerivVal_singleton_of_le (le_refl 2)]
  have he0 : MvPolynomial.tropDiffMonomialEval 0 {2} = 0 :=
    MvPolynomial.tropDiffMonomialEval_zero {2}
  have heval_zero : (MvPolynomial.tropPoly (forcedVdpDiffPoly μ f₀)).tropDiffEval {2} = 0 := by
    have h0_trop : (0 : ℕ →₀ ℕ) ∈ (MvPolynomial.tropPoly (forcedVdpDiffPoly μ f₀)).support := by
      rw [MvPolynomial.support_tropPoly]; exact h0_supp
    refine le_antisymm
      ((MvPolynomial.tropDiffEval_le_of_mem_support h0_trop {2}).trans_eq he0) ?_
    rw [MvPolynomial.tropDiffEval_tropPoly, Finset.le_inf_iff]; intro d hd
    have hd' := hsupp_sub hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
    rcases hd' with rfl | rfl | rfl | rfl | rfl
    · exact he0.ge
    · exact he2.ge
    · simp [vdpMonY1, PowerSeries.tropDerivVal_singleton_of_le (by decide : 1 ≤ 2)]
    · rw [vdpMonY0SqY1, MvPolynomial.tropDiffMonomialEval_add,
        MvPolynomial.tropDiffMonomialEval_single, MvPolynomial.tropDiffMonomialEval_single,
        PowerSeries.tropDerivVal_singleton_of_le (Nat.zero_le 2),
        PowerSeries.tropDerivVal_singleton_of_le (by decide : 1 ≤ 2)]
      exact bot_le
    · simp [vdpMonY0, PowerSeries.tropDerivVal_singleton_of_le (Nat.zero_le 2)]
  rw [MvPolynomial.mem_tropDiffSolSet_iff, MvPolynomial.isTropDiffSol_iff,
    MvPolynomial.support_tropPoly]
  exact Or.inr ⟨vdpMonY2, h2_supp, 0, h0_supp, hz2, he2.trans heval_zero.symm,
    he0.trans heval_zero.symm⟩

end VanDerPol

section ViscousBurgers

/-- Traveling-wave viscous Burgers differential polynomial `-ν y_2 + y_0 y_1 - c y_1 ∈ ℂ{y}`. -/
noncomputable def burgersDiffPoly (ν c : ℂ) : MvPolynomial ℕ ℂ :=
  -MvPolynomial.C ν * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 1 -
    MvPolynomial.C c * MvPolynomial.X 1

private noncomputable def burgMonY2 : ℕ →₀ ℕ := Finsupp.single 2 1
private noncomputable def burgMonY0Y1 : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private noncomputable def burgMonY1 : ℕ →₀ ℕ := Finsupp.single 1 1

private lemma burgersDiffPoly_expand (ν c : ℂ) :
    burgersDiffPoly ν c =
      MvPolynomial.monomial burgMonY2 (-ν) + MvPolynomial.monomial burgMonY0Y1 1 +
        MvPolynomial.monomial burgMonY1 (-c) := by
  have h2 : (MvPolynomial.X 2 : MvPolynomial ℕ ℂ) = MvPolynomial.monomial burgMonY2 1 := rfl
  have h01 : (MvPolynomial.X 0 : MvPolynomial ℕ ℂ) * MvPolynomial.X 1 =
      MvPolynomial.monomial burgMonY0Y1 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]; rfl
  have h1 : (MvPolynomial.X 1 : MvPolynomial ℕ ℂ) = MvPolynomial.monomial burgMonY1 1 := rfl
  calc burgersDiffPoly ν c
      = -(MvPolynomial.C ν * MvPolynomial.X 2) + MvPolynomial.X 0 * MvPolynomial.X 1 +
          -(MvPolynomial.C c * MvPolynomial.X 1) := by unfold burgersDiffPoly; ring
    _ = MvPolynomial.monomial burgMonY2 (-ν) + MvPolynomial.monomial burgMonY0Y1 1 +
          MvPolynomial.monomial burgMonY1 (-c) := by
          rw [h2, h01, h1, MvPolynomial.C_mul_monomial, mul_one,
            ← map_neg (MvPolynomial.monomial burgMonY2) ν,
            MvPolynomial.C_mul_monomial, mul_one,
            ← map_neg (MvPolynomial.monomial burgMonY1) c]

private lemma burgMon_distinct :
    burgMonY2 ≠ burgMonY0Y1 ∧ burgMonY2 ≠ burgMonY1 ∧ burgMonY0Y1 ≠ burgMonY1 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have := DFunLike.congr_fun h 2; simp [burgMonY2, burgMonY0Y1] at this
  · have := DFunLike.congr_fun h 2; simp [burgMonY2, burgMonY1] at this
  · have := DFunLike.congr_fun h 0; simp [burgMonY0Y1, burgMonY1] at this

private lemma support_burgersDiffPoly {ν c : ℂ} (hν : ν ≠ 0) (hc : c ≠ 0) :
    (burgersDiffPoly ν c).support = {burgMonY2, burgMonY0Y1, burgMonY1} := by
  classical
  obtain ⟨h201, h21, h011⟩ := burgMon_distinct
  ext d
  rw [MvPolynomial.mem_support_iff, burgersDiffPoly_expand, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton]
  simp only [mvCoeffAdd, MvPolynomial.coeff_monomial]
  by_cases hd2 : d = burgMonY2
  · subst hd2; simp [h201.symm, h21.symm, hν]
  · by_cases hd01 : d = burgMonY0Y1
    · subst hd01; simp [h201, h011.symm]
    · by_cases hd1 : d = burgMonY1
      · subst hd1; simp [h21, h011, hc]
      · simp [hd2, hd01, hd1, Ne.symm hd2, Ne.symm hd01, Ne.symm hd1]

/-- Tropicalization of the traveling-wave viscous Burgers differential polynomial for `ν ≠ 0` and
`c ≠ 0`: `tropPoly (burgersDiffPoly ν c) = X 2 + X 0 * X 1 + X 1`. -/
theorem tropPoly_burgersDiffPoly {ν c : ℂ} (hν : ν ≠ 0) (hc : c ≠ 0) :
    MvPolynomial.tropPoly (burgersDiffPoly ν c) =
      MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 := by
  classical
  obtain ⟨h201, h21, h011⟩ := burgMon_distinct
  apply MvPolynomial.ext; intro d
  rw [MvPolynomial.coeff_tropPoly, burgersDiffPoly_expand]
  have hrhs : (MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 :
      MvPolynomial ℕ BoolSemifield) =
      MvPolynomial.monomial burgMonY2 1 + MvPolynomial.monomial burgMonY0Y1 1 +
        MvPolynomial.monomial burgMonY1 1 := by
    have h01 : (MvPolynomial.X 0 : MvPolynomial ℕ BoolSemifield) * MvPolynomial.X 1 =
        MvPolynomial.monomial burgMonY0Y1 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]; rfl
    rw [h01]; rfl
  rw [hrhs]
  simp only [mvCoeffAdd, mvCoeffAddBool, MvPolynomial.coeff_monomial]
  by_cases hd2 : d = burgMonY2
  · subst hd2; simp [h201.symm, h21.symm, BoolSemifield.trivialVal_of_ne_zero (neg_ne_zero.mpr hν)]
  · by_cases hd01 : d = burgMonY0Y1
    · subst hd01; simp [h201, h011.symm]
    · by_cases hd1 : d = burgMonY1
      · subst hd1; simp [h21, h011, BoolSemifield.trivialVal_of_ne_zero (neg_ne_zero.mpr hc)]
      · simp [Ne.symm hd2, Ne.symm hd01, Ne.symm hd1]

/-- **Viscous Burgers' indicial pole balance**: balancing the diffusion exponent `i - 2` (`y_2`)
against the nonlinear advection exponent `2 i - 1` (`y_0 y_1`) uniquely selects the simple-pole
valuation `i = -1`. -/
theorem burgers_indicial_pole_iff (i : ℤ) : i - 2 = 2 * i - 1 ↔ i = -1 := by omega

/-- For `ν ≠ 0` and `c ≠ 0`, no support set `A : Set ℕ` with minimum element `p ≥ 2` is a
tropical differential solution of `burgersDiffPoly ν c`, reflecting the `1 / ξ` shock pole
singularity (`i = -1 < 0`). -/
theorem not_isTropDiffSol_burgers_of_ge_two {ν c : ℂ} (hν : ν ≠ 0) (hc : c ≠ 0) {A : Set ℕ}
    {p : ℕ} (hp : p ∈ A) (hmin : ∀ a ∈ A, p ≤ a) (hp2 : 2 ≤ p) :
    ¬ (MvPolynomial.tropPoly (burgersDiffPoly ν c)).IsTropDiffSol A := by
  have hv0 : PowerSeries.tropDerivVal 0 A = (p : ℕ∞) := by
    simpa using PowerSeries.tropDerivVal_of_least hp hmin (Nat.zero_le p)
  have hv1 : PowerSeries.tropDerivVal 1 A = ((p - 1 : ℕ) : ℕ∞) :=
    PowerSeries.tropDerivVal_of_least hp hmin (by omega)
  have hv2 : PowerSeries.tropDerivVal 2 A = ((p - 2 : ℕ) : ℕ∞) :=
    PowerSeries.tropDerivVal_of_least hp hmin hp2
  have he2 : MvPolynomial.tropDiffMonomialEval burgMonY2 A = ((p - 2 : ℕ) : ℕ∞) := by
    simp [burgMonY2, hv2]
  have he1 : MvPolynomial.tropDiffMonomialEval burgMonY1 A = ((p - 1 : ℕ) : ℕ∞) := by
    simp [burgMonY1, hv1]
  have he01 : MvPolynomial.tropDiffMonomialEval burgMonY0Y1 A = ((p + (p - 1) : ℕ) : ℕ∞) := by
    rw [burgMonY0Y1, MvPolynomial.tropDiffMonomialEval_add,
      MvPolynomial.tropDiffMonomialEval_single, MvPolynomial.tropDiffMonomialEval_single,
      hv0, hv1, one_nsmul, one_nsmul, ← Nat.cast_add]
  have hstrict : ∀ d ∈ (burgersDiffPoly ν c).support, d ≠ burgMonY2 →
      MvPolynomial.tropDiffMonomialEval burgMonY2 A < MvPolynomial.tropDiffMonomialEval d A := by
    intro d hd hne
    rw [support_burgersDiffPoly hν hc] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [he2, he01]; exact Nat.cast_lt.mpr (by omega)
    · rw [he2, he1]; exact Nat.cast_lt.mpr (by omega)
  have heval_le : (MvPolynomial.tropPoly (burgersDiffPoly ν c)).tropDiffEval A ≤
      MvPolynomial.tropDiffMonomialEval burgMonY2 A :=
    MvPolynomial.tropDiffEval_le_of_mem_support
      (MvPolynomial.support_tropPoly (burgersDiffPoly ν c) ▸
        support_burgersDiffPoly hν hc ▸ by simp) A
  rw [MvPolynomial.isTropDiffSol_iff, MvPolynomial.support_tropPoly]
  rintro (htop | ⟨d₁, hd₁, d₂, hd₂, hne, hm₁, hm₂⟩)
  · exact (@ENat.natCast_ne_top (p - 2)) (top_unique (htop ▸ he2 ▸ heval_le))
  · by_cases h1 : d₁ = burgMonY2
    · subst h1; exact (hstrict d₂ hd₂ hne.symm).not_ge (hm₂ ▸ heval_le)
    · exact (hstrict d₁ hd₁ h1).not_ge (hm₁ ▸ heval_le)

end ViscousBurgers

section BlasiusAndFalknerSkan

/-- Falkner–Skan boundary-layer differential polynomial
`y_3 + y_0 y_2 + β (1 - y_1^2) ∈ ℂ{y}`. -/
noncomputable def falknerSkanDiffPoly (β : ℂ) : MvPolynomial ℕ ℂ :=
  MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C β * (1 - MvPolynomial.X 1 ^ 2)

/-- Exponent multi-index of the third-derivative term `y_3` in `falknerSkanDiffPoly`. -/
noncomputable def fsMonY3 : ℕ →₀ ℕ := Finsupp.single 3 1

/-- Exponent multi-index of the convective term `y_0 y_2` in `falknerSkanDiffPoly`. -/
noncomputable def fsMonY0Y2 : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1

private noncomputable def fsMonY1Sq : ℕ →₀ ℕ := Finsupp.single 1 2

private lemma falknerSkanDiffPoly_expand (β : ℂ) :
    falknerSkanDiffPoly β =
      MvPolynomial.monomial fsMonY3 1 + MvPolynomial.monomial fsMonY0Y2 1 +
        MvPolynomial.monomial 0 β + MvPolynomial.monomial fsMonY1Sq (-β) := by
  have h3 : (MvPolynomial.X 3 : MvPolynomial ℕ ℂ) = MvPolynomial.monomial fsMonY3 1 := rfl
  have h02 : (MvPolynomial.X 0 : MvPolynomial ℕ ℂ) * MvPolynomial.X 2 =
      MvPolynomial.monomial fsMonY0Y2 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]; rfl
  have h0 : (MvPolynomial.C β : MvPolynomial ℕ ℂ) = MvPolynomial.monomial 0 β :=
    MvPolynomial.C_apply
  have h11 : (MvPolynomial.X 1 : MvPolynomial ℕ ℂ) ^ 2 = MvPolynomial.monomial fsMonY1Sq 1 := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    rfl
  calc falknerSkanDiffPoly β
      = MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.C β +
          -(MvPolynomial.C β * MvPolynomial.X 1 ^ 2) := by unfold falknerSkanDiffPoly; ring
    _ = MvPolynomial.monomial fsMonY3 1 + MvPolynomial.monomial fsMonY0Y2 1 +
          MvPolynomial.monomial 0 β + MvPolynomial.monomial fsMonY1Sq (-β) := by
          rw [h3, h02, h11, MvPolynomial.C_mul_monomial, mul_one, h0,
            ← map_neg (MvPolynomial.monomial fsMonY1Sq) β]

private lemma fsMon_distinct :
    fsMonY3 ≠ fsMonY0Y2 ∧ fsMonY3 ≠ 0 ∧ fsMonY3 ≠ fsMonY1Sq ∧
      fsMonY0Y2 ≠ 0 ∧ fsMonY0Y2 ≠ fsMonY1Sq ∧ (0 : ℕ →₀ ℕ) ≠ fsMonY1Sq := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := DFunLike.congr_fun h 3; simp [fsMonY3, fsMonY0Y2] at this
  · have := DFunLike.congr_fun h 3; simp [fsMonY3] at this
  · have := DFunLike.congr_fun h 3; simp [fsMonY3, fsMonY1Sq] at this
  · have := DFunLike.congr_fun h 0; simp [fsMonY0Y2] at this
  · have := DFunLike.congr_fun h 0; simp [fsMonY0Y2, fsMonY1Sq] at this
  · have := DFunLike.congr_fun h 1; simp [fsMonY1Sq] at this

private lemma support_falknerSkanDiffPoly_zero :
    (falknerSkanDiffPoly 0).support = {fsMonY3, fsMonY0Y2} := by
  classical
  obtain ⟨h302, _, _, _, _, _⟩ := fsMon_distinct
  ext d
  rw [MvPolynomial.mem_support_iff, falknerSkanDiffPoly_expand, Finset.mem_insert,
    Finset.mem_singleton]
  simp only [neg_zero, MvPolynomial.monomial_zero, add_zero, mvCoeffAdd,
    MvPolynomial.coeff_monomial]
  by_cases hd3 : d = fsMonY3
  · subst hd3; simp [h302.symm]
  · by_cases hd02 : d = fsMonY0Y2
    · subst hd02; simp [h302]
    · simp [hd3, hd02, Ne.symm hd3, Ne.symm hd02]

private lemma support_falknerSkanDiffPoly_of_ne_zero {β : ℂ} (hβ : β ≠ 0) :
    (falknerSkanDiffPoly β).support = {fsMonY3, fsMonY0Y2, 0, fsMonY1Sq} := by
  classical
  obtain ⟨h302, h30, h311, h020, h0211, h011⟩ := fsMon_distinct
  ext d
  rw [MvPolynomial.mem_support_iff, falknerSkanDiffPoly_expand, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  simp only [mvCoeffAdd, MvPolynomial.coeff_monomial]
  by_cases hd3 : d = fsMonY3
  · subst hd3; simp [h302.symm, h30.symm, h311.symm]
  · by_cases hd02 : d = fsMonY0Y2
    · subst hd02; simp [h302, h020.symm, h0211.symm]
    · by_cases hd0 : d = 0
      · subst hd0; simp [h30, h020, h011.symm, hβ]
      · by_cases hd11 : d = fsMonY1Sq
        · subst hd11; simp [h311, h0211, h011, hβ]
        · simp [hd3, hd02, hd0, hd11, Ne.symm hd3, Ne.symm hd02, Ne.symm hd0, Ne.symm hd11]

/-- For the standard Blasius equation (`β = 0`), the minimal wall support `{2}` is not a tropical
differential solution because `y_0 y_2` (`2`) strictly dominates `y_3` (`⊤`). -/
theorem blasius_singleton_two_notMem_tropDiffSolSet :
    ({2} : Set ℕ) ∉ (MvPolynomial.tropPoly (falknerSkanDiffPoly 0)).tropDiffSolSet := by
  have he02 : MvPolynomial.tropDiffMonomialEval fsMonY0Y2 {2} = (2 : ℕ∞) := by
    rw [fsMonY0Y2, MvPolynomial.tropDiffMonomialEval_add,
      MvPolynomial.tropDiffMonomialEval_single, MvPolynomial.tropDiffMonomialEval_single,
      PowerSeries.tropDerivVal_singleton_of_le (Nat.zero_le 2),
      PowerSeries.tropDerivVal_singleton_of_le (le_refl 2), one_nsmul, one_nsmul, ← Nat.cast_add]
    rfl
  have he3 : MvPolynomial.tropDiffMonomialEval fsMonY3 {2} = ⊤ := by
    simp [fsMonY3, PowerSeries.tropDerivVal_singleton_of_lt (by decide : 2 < 3)]
  have hdom : fsMonY0Y2 ∈ (falknerSkanDiffPoly 0).support := by
    rw [support_falknerSkanDiffPoly_zero]; simp
  exact valuationSupport_unique_dominant_notMem_tropDiffSolSet (falknerSkanDiffPoly 0) 2
    hdom (by simp [he02]) fun d hd hne ↦ by
      rw [support_falknerSkanDiffPoly_zero] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · rw [he02, he3]; exact ENat.natCast_lt_top 2
      · exact absurd rfl hne

/-- **Standard Blasius resonance equation (`β = 0`)**: on `φ_1 = {2, a_1}` (`3 ≤ a_1`), matching
`1_𝔹 y_3(φ_1) = a_1 - 3` with `1_𝔹 y_0 y_2(φ_1) = 2` holds if and only if `a_1 = 5` (resonance
gap `r_res = 5 - 2 = 3`). -/
theorem blasius_resonance_exponent_iff {a₁ : ℕ} (ha₁ : 3 ≤ a₁) :
    MvPolynomial.tropDiffMonomialEval fsMonY3 {2, a₁} =
        MvPolynomial.tropDiffMonomialEval fsMonY0Y2 {2, a₁} ↔
      a₁ = 5 := by
  have h2a₁ : 2 < a₁ := by omega
  have he3 : MvPolynomial.tropDiffMonomialEval fsMonY3 {2, a₁} = ((a₁ - 3 : ℕ) : ℕ∞) := by
    simp [fsMonY3, PowerSeries.tropDerivVal_pair_of_gt_of_le (by decide : 2 < 3) ha₁]
  have he02 : MvPolynomial.tropDiffMonomialEval fsMonY0Y2 {2, a₁} = ((2 : ℕ) : ℕ∞) := by
    rw [fsMonY0Y2, MvPolynomial.tropDiffMonomialEval_add,
      MvPolynomial.tropDiffMonomialEval_single, MvPolynomial.tropDiffMonomialEval_single,
      PowerSeries.tropDerivVal_pair_of_le h2a₁ (Nat.zero_le 2),
      PowerSeries.tropDerivVal_pair_of_le h2a₁ (le_refl 2), one_nsmul, one_nsmul, ← Nat.cast_add]
  rw [he3, he02, Nat.cast_inj]; omega

/-- Two-term resonant Blasius support `{2, 5}` belongs to
`(MvPolynomial.tropPoly (falknerSkanDiffPoly 0)).tropDiffSolSet`. -/
theorem blasius_pair_two_five_mem_tropDiffSolSet :
    ({2, 5} : Set ℕ) ∈ (MvPolynomial.tropPoly (falknerSkanDiffPoly 0)).tropDiffSolSet := by
  obtain ⟨h302, _, _, _, _, _⟩ := fsMon_distinct
  have he3 : MvPolynomial.tropDiffMonomialEval fsMonY3 {2, 5} = (2 : ℕ∞) := by
    simp [fsMonY3,
      PowerSeries.tropDerivVal_pair_of_gt_of_le (by decide : 2 < 3) (by decide : 3 ≤ 5)]
  have he02 : MvPolynomial.tropDiffMonomialEval fsMonY0Y2 {2, 5} = (2 : ℕ∞) :=
    (blasius_resonance_exponent_iff (by decide : 3 ≤ 5)).mpr rfl ▸ he3
  have heval : (MvPolynomial.tropPoly (falknerSkanDiffPoly 0)).tropDiffEval {2, 5} = (2 : ℕ∞) := by
    rw [MvPolynomial.tropDiffEval_tropPoly, support_falknerSkanDiffPoly_zero,
      Finset.inf_insert, Finset.inf_singleton, he3, he02, min_self]
  have h3_supp : fsMonY3 ∈ (falknerSkanDiffPoly 0).support := by
    rw [support_falknerSkanDiffPoly_zero]; simp
  have h02_supp : fsMonY0Y2 ∈ (falknerSkanDiffPoly 0).support := by
    rw [support_falknerSkanDiffPoly_zero]; simp
  exact (valuationSupport_resonance_balance (falknerSkanDiffPoly 0) (by decide : 2 < 5)
    h3_supp h02_supp h302.symm (he3.trans heval.symm) (he02.trans he3.symm)).1

/-- The full infinite sparse Blasius support `A = {2, 5, 8, 11, ...}` belongs to
`(MvPolynomial.tropPoly (falknerSkanDiffPoly 0)).tropDiffSolSet`. -/
theorem blasius_infinite_support_mem_tropDiffSolSet :
    {k : ℕ | ∃ m : ℕ, k = 2 + 3 * m} ∈
      (MvPolynomial.tropPoly (falknerSkanDiffPoly 0)).tropDiffSolSet := by
  let A : Set ℕ := {k : ℕ | ∃ m : ℕ, k = 2 + 3 * m}
  obtain ⟨h302, _, _, _, _, _⟩ := fsMon_distinct
  have h2A : 2 ∈ A := ⟨0, rfl⟩
  have h5A : 5 ∈ A := ⟨1, rfl⟩
  have hmin : ∀ a ∈ A, 2 ≤ a := by rintro _ ⟨m, rfl⟩; omega
  have hv3 : PowerSeries.tropDerivVal 3 A = ((2 : ℕ) : ℕ∞) := by
    refine le_antisymm (PowerSeries.tropDerivVal_le_of_mem h5A (by decide : 3 ≤ 5)) (le_sInf ?_)
    rintro _ ⟨a, ⟨hm, h3a⟩, rfl⟩
    rcases hm with ⟨m, rfl⟩
    have hm' : 3 ≤ 2 + 3 * m := h3a
    exact Nat.cast_le.mpr (by omega)
  have he3 : MvPolynomial.tropDiffMonomialEval fsMonY3 A = (2 : ℕ∞) := by simp [fsMonY3, hv3]
  have he02 : MvPolynomial.tropDiffMonomialEval fsMonY0Y2 A = (2 : ℕ∞) := by
    rw [fsMonY0Y2, MvPolynomial.tropDiffMonomialEval_add,
      MvPolynomial.tropDiffMonomialEval_single, MvPolynomial.tropDiffMonomialEval_single,
      PowerSeries.tropDerivVal_of_least h2A hmin (Nat.zero_le 2),
      PowerSeries.tropDerivVal_of_least h2A hmin (le_refl 2), one_nsmul, one_nsmul, ← Nat.cast_add]
    rfl
  have heval : (MvPolynomial.tropPoly (falknerSkanDiffPoly 0)).tropDiffEval A = (2 : ℕ∞) := by
    rw [MvPolynomial.tropDiffEval_tropPoly, support_falknerSkanDiffPoly_zero,
      Finset.inf_insert, Finset.inf_singleton, he3, he02, min_self]
  rw [MvPolynomial.mem_tropDiffSolSet_iff, MvPolynomial.isTropDiffSol_iff,
    MvPolynomial.support_tropPoly, support_falknerSkanDiffPoly_zero]
  exact Or.inr ⟨fsMonY3, by simp, fsMonY0Y2, by simp, h302, he3.trans heval.symm,
    he02.trans heval.symm⟩

/-- For Falkner–Skan flows with nonzero pressure gradient `β ≠ 0`, `{2}` is not a tropical
differential solution because the constant pressure-gradient term `1` (`0`) strictly dominates
`y_0 y_2` (`2`), `y_1^2` (`2`), and `y_3` (`⊤`). -/
theorem falknerSkan_singleton_two_notMem_tropDiffSolSet {β : ℂ} (hβ : β ≠ 0) :
    ({2} : Set ℕ) ∉ (MvPolynomial.tropPoly (falknerSkanDiffPoly β)).tropDiffSolSet := by
  have he0 : MvPolynomial.tropDiffMonomialEval 0 {2} = 0 :=
    MvPolynomial.tropDiffMonomialEval_zero {2}
  have h0_supp : (0 : ℕ →₀ ℕ) ∈ (falknerSkanDiffPoly β).support := by
    rw [support_falknerSkanDiffPoly_of_ne_zero hβ]; simp
  exact valuationSupport_unique_dominant_notMem_tropDiffSolSet (falknerSkanDiffPoly β) 2
    h0_supp (by simp [he0]) fun d hd hne ↦ by
      rw [support_falknerSkanDiffPoly_of_ne_zero hβ] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [he0]; simp [fsMonY3, PowerSeries.tropDerivVal_singleton_of_lt (by decide : 2 < 3)]
      · rw [he0, fsMonY0Y2, MvPolynomial.tropDiffMonomialEval_add,
          MvPolynomial.tropDiffMonomialEval_single, MvPolynomial.tropDiffMonomialEval_single,
          PowerSeries.tropDerivVal_singleton_of_le (Nat.zero_le 2),
          PowerSeries.tropDerivVal_singleton_of_le (le_refl 2)]
        exact Nat.cast_lt.mpr (by decide)
      · exact absurd rfl hne
      · rw [he0, fsMonY1Sq, MvPolynomial.tropDiffMonomialEval_single,
          PowerSeries.tropDerivVal_singleton_of_le (by decide : 1 ≤ 2)]
        exact Nat.cast_lt.mpr (by decide)

/-- **Falkner–Skan resonance equation (`β ≠ 0`)**: on `φ_1 = {2, a_1}` (`3 ≤ a_1`), matching
`1_𝔹 y_3(φ_1) = a_1 - 3` with the pressure-gradient constant evaluation `0` holds if and only if
`a_1 = 3` (resonance gap `r_res = 3 - 2 = 1`). -/
theorem falknerSkan_resonance_exponent_iff {a₁ : ℕ} (ha₁ : 3 ≤ a₁) :
    MvPolynomial.tropDiffMonomialEval fsMonY3 {2, a₁} =
        MvPolynomial.tropDiffMonomialEval 0 {2, a₁} ↔
      a₁ = 3 := by
  have he3 : MvPolynomial.tropDiffMonomialEval fsMonY3 {2, a₁} = ((a₁ - 3 : ℕ) : ℕ∞) := by
    simp [fsMonY3, PowerSeries.tropDerivVal_pair_of_gt_of_le (by decide : 2 < 3) ha₁]
  rw [he3, MvPolynomial.tropDiffMonomialEval_zero, Nat.cast_eq_zero]; omega

/-- For `β ≠ 0`, the two-term support `{2, 3}` belongs to
`(MvPolynomial.tropPoly (falknerSkanDiffPoly β)).tropDiffSolSet`. -/
theorem falknerSkan_pair_two_three_mem_tropDiffSolSet {β : ℂ} (hβ : β ≠ 0) :
    ({2, 3} : Set ℕ) ∈ (MvPolynomial.tropPoly (falknerSkanDiffPoly β)).tropDiffSolSet := by
  obtain ⟨_, h30, _, _, _, _⟩ := fsMon_distinct
  have he3 : MvPolynomial.tropDiffMonomialEval fsMonY3 {2, 3} = 0 := by
    simp [fsMonY3, PowerSeries.tropDerivVal_pair_of_gt_of_le (by decide : 2 < 3) (le_refl 3)]
  have he0 : MvPolynomial.tropDiffMonomialEval 0 {2, 3} = 0 :=
    MvPolynomial.tropDiffMonomialEval_zero {2, 3}
  have h0_supp : (0 : ℕ →₀ ℕ) ∈ (falknerSkanDiffPoly β).support := by
    rw [support_falknerSkanDiffPoly_of_ne_zero hβ]; simp
  have h3_supp : fsMonY3 ∈ (falknerSkanDiffPoly β).support := by
    rw [support_falknerSkanDiffPoly_of_ne_zero hβ]; simp
  have h0_trop : (0 : ℕ →₀ ℕ) ∈ (MvPolynomial.tropPoly (falknerSkanDiffPoly β)).support := by
    rw [MvPolynomial.support_tropPoly]; exact h0_supp
  have heval : (MvPolynomial.tropPoly (falknerSkanDiffPoly β)).tropDiffEval {2, 3} = 0 := by
    refine le_antisymm
      ((MvPolynomial.tropDiffEval_le_of_mem_support h0_trop {2, 3}).trans_eq he0) ?_
    rw [MvPolynomial.tropDiffEval_tropPoly, Finset.le_inf_iff]; intro _ _
    exact bot_le
  exact (valuationSupport_resonance_balance (falknerSkanDiffPoly β) (by decide : 2 < 3)
    h0_supp h3_supp h30 (he0.trans heval.symm) (he3.trans he0.symm)).1

/-- For `β ≠ 0`, the full infinite dense Falkner–Skan support `A = {2, 3, 4, 5, ...}` belongs to
`(MvPolynomial.tropPoly (falknerSkanDiffPoly β)).tropDiffSolSet`. -/
theorem falknerSkan_infinite_support_mem_tropDiffSolSet {β : ℂ} (hβ : β ≠ 0) :
    {k : ℕ | 2 ≤ k} ∈ (MvPolynomial.tropPoly (falknerSkanDiffPoly β)).tropDiffSolSet := by
  let A : Set ℕ := {k : ℕ | 2 ≤ k}
  obtain ⟨_, h30, _, _, _, _⟩ := fsMon_distinct
  have h3A : 3 ∈ A := by decide
  have he3 : MvPolynomial.tropDiffMonomialEval fsMonY3 A = 0 := by
    simp [fsMonY3, PowerSeries.tropDerivVal_eq_zero_iff.mpr h3A]
  have he0 : MvPolynomial.tropDiffMonomialEval 0 A = 0 :=
    MvPolynomial.tropDiffMonomialEval_zero A
  have h0_trop : (0 : ℕ →₀ ℕ) ∈ (MvPolynomial.tropPoly (falknerSkanDiffPoly β)).support := by
    rw [MvPolynomial.support_tropPoly, support_falknerSkanDiffPoly_of_ne_zero hβ]; simp
  have heval : (MvPolynomial.tropPoly (falknerSkanDiffPoly β)).tropDiffEval A = 0 := by
    refine le_antisymm
      ((MvPolynomial.tropDiffEval_le_of_mem_support h0_trop A).trans_eq he0) ?_
    rw [MvPolynomial.tropDiffEval_tropPoly, Finset.le_inf_iff]; intro _ _
    exact bot_le
  rw [MvPolynomial.mem_tropDiffSolSet_iff, MvPolynomial.isTropDiffSol_iff,
    MvPolynomial.support_tropPoly, support_falknerSkanDiffPoly_of_ne_zero hβ]
  exact Or.inr ⟨fsMonY3, by simp, 0, by simp, h30, he3.trans heval.symm, he0.trans heval.symm⟩

end BlasiusAndFalknerSkan

end Papers.arxiv_2607_00237

end
