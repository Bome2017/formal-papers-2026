module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos and Marin Varivoda, "A Complex Analogue of Spencer's Six Standard Deviations Theorem
and the Complex Banach--Mazur Distance", arXiv:2602.12868 (v1), https://arxiv.org/abs/2602.12868.
Original paper copyright (c) 2026 Tomasz Kobos and Marin Varivoda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_12868/README.md. -/

public import Papers.arxiv_2602_12868.Preliminaries
public import Papers.arxiv_2602_12868.ThreeDim
public import Papers.arxiv_2602_12868.TwoDim

/-!
# Main Theorem Assembly and Non-Unimodular 3D Equality Family (`arXiv:2602.12868v1`)

Capstone module assembling the unconditional main theorems of Tomasz Kobos and Marin Varivoda,
*A Complex Analogue of Spencer's Six Standard Deviations Theorem and the Complex Banach--Mazur
Distance* (`PaperArxiv.tex`, `arXiv:2602.12868v1`), together with
the non-unimodular equality family for Conjecture 1.2 in dimension $3$.

## Main declarations

- `Papers.arxiv_2602_12868.exists_not_isUnimodularVec_discrepancy_eq_sqrt_three`: the
  non-unimodular row family $(1, \omega, 0), (1, \omega^2, 0), (1, 1, 0)$ satisfies
  $\|a_i\|_\infty \le 1$, incurs discrepancy at least $\sqrt{3}$ against every unimodular
  $x \in \mathbb{C}^3$, and attains equality $\sqrt{3}$.
- `Papers.arxiv_2602_12868.complexBanachMazurL1LInfConjectureAt_three`: unconditional proof that
  $d_{BM}(\ell_1^3(\mathbb{C}), \ell_\infty^3(\mathbb{C})) = \sqrt{3}$.
- `Papers.arxiv_2602_12868.main_theorem`: full assembly of Conjecture 1.2 for $n = 2, 3$,
  Conjecture 1.3 for $n = 2, 3$, and Conjecture 1.4 for $n = 2$.

## Source correspondence

- Section 1 (`lines 138, 186–188`) and Section 4 (`lines 405–417`):
  `exists_not_isUnimodularVec_discrepancy_eq_sqrt_three`,
  `complexBanachMazurL1LInfConjectureAt_three`, and `main_theorem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_12868

/-- Non-unimodular equality family in Conjecture 1.2 for $n = 3$ (Section 1 `line 138` and
Section 4 `lines 405–417`): the vectors $(1, \omega, 0)$, $(1, \omega^2, 0)$, $(1, 1, 0)$ satisfy
$\|a_i\|_\infty \le 1$, are not unimodular, incur discrepancy at least $\sqrt{3}$ for every
unimodular $x \in \mathbb{C}^3$, and attain optimal max-min discrepancy $\sqrt{3}$. -/
theorem exists_not_isUnimodularVec_discrepancy_eq_sqrt_three :
    ∃ a : Fin 3 → Fin 3 → ℂ, (∀ i j, ‖a i j‖ ≤ 1) ∧ (∀ i, ¬ IsUnimodularVec (a i)) ∧
      (∀ x : Fin 3 → ℂ, IsUnimodularVec x → ∃ i, √3 ≤ ‖∑ j, x j * star (a i j)‖) ∧
      (∃ x : Fin 3 → ℂ, IsUnimodularVec x ∧
        (∀ i, ‖∑ j, x j * star (a i j)‖ ≤ √3) ∧ ∃ i, ‖∑ j, x j * star (a i j)‖ = √3) := by
  let a : Fin 3 → Fin 3 → ℂ := ![ ![1, omega3, 0], ![1, omega3 ^ 2, 0], ![1, 1, 0] ]
  have ha1 : ∀ i j, ‖a i j‖ ≤ 1 := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [a]
  have hnot : ∀ i, ¬ IsUnimodularVec (a i) := fun i h ↦ by
    have hz : ‖a i 2‖ = 1 := (isUnimodularVec_def.mp h) 2
    fin_cases i <;> simp [a] at hz
  have hlower : ∀ x : Fin 3 → ℂ, IsUnimodularVec x → ∃ i, √3 ≤ ‖∑ j, x j * star (a i j)‖ := by
    intro x hx; rw [isUnimodularVec_def] at hx
    obtain ⟨t₁, ht₁⟩ := Circle.exp_surjective
      ⟨x 1 * star (x 0), mem_sphere_zero_iff_norm.mpr (by simp [hx 0, hx 1])⟩
    obtain ⟨t₂, ht₂⟩ := Circle.exp_surjective
      ⟨x 2 * star (x 0), mem_sphere_zero_iff_norm.mpr (by simp [hx 0, hx 2])⟩
    let θ : Torus2 := ((t₁ : AddCircle (2 * Real.pi)), (t₂ : AddCircle (2 * Real.pi)))
    have hx_eq : ∀ v : Fin 3 → ℂ, ‖cInner v (toricPoint θ)‖ = ‖∑ j, x j * star (v j)‖ := fun v ↦ by
      have h0 : x 0 * star (x 0) = 1 := by rw [Complex.star_def, Complex.mul_conj', hx 0]; norm_num
      have hmul : x 0 * cInner (toricPoint θ) v = ∑ j, x j * star (v j) := by
        rw [Fin.sum_univ_three, cInner_def, Fin.sum_univ_three]
        simp only [θ, toricPoint_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          congrArg Subtype.val ht₁, congrArg Subtype.val ht₂]
        linear_combination x 1 * star (v 1) * h0 + x 2 * star (v 2) * h0
      rw [norm_cInner_comm, ← hmul, norm_mul, hx 0, one_mul]
    rcases (closedToricBody_strip_cover ▸ Set.mem_univ θ :
        θ ∈ closedToricBody ![1, omega3, 0] ∪ closedToricBody ![1, omega3 ^ 2, 0] ∪
          closedToricBody ![1, 1, 0]) with (h0 | h1) | h2
    · exact ⟨0, (mem_closedToricBody_iff.mp h0).trans_eq (hx_eq _)⟩
    · exact ⟨1, (mem_closedToricBody_iff.mp h1).trans_eq (hx_eq _)⟩
    · exact ⟨2, (mem_closedToricBody_iff.mp h2).trans_eq (hx_eq _)⟩
  obtain ⟨x, hx, hle⟩ :=
    (Discrepancy.complexSpencerConjectureAt_iff.mp complexSpencerConjectureAt_three) a ha1
  rw [show √((3 : ℕ) : ℝ) = √3 by norm_num] at hle
  obtain ⟨i, hi⟩ := hlower x hx
  exact ⟨a, ha1, hnot, hlower, x, hx, hle, i, le_antisymm (hle i) hi⟩

/-- Unconditional verification of the complex $\ell_1$--$\ell_\infty$ Banach--Mazur conjecture at
dimension $3$: $d_{BM}(\ell_1^3(\mathbb{C}), \ell_\infty^3(\mathbb{C})) = \sqrt{3}$. -/
theorem complexBanachMazurL1LInfConjectureAt_three :
    TauCeti.ComplexBanachMazurL1LInfConjectureAt 3 :=
  complexBanachMazurL1LInfConjectureAt_of_complexSpencerConjectureAt
    complexSpencerConjectureAt_three

/-- **Main theorem**: the Complex Spencer Conjecture (`Discrepancy.ComplexSpencerConjectureAt`)
holds for $n = 2, 3$; hence the complex $\ell_1$--$\ell_\infty$ Banach--Mazur conjecture holds
for $n = 2, 3$; and the complex $\ell_p$--$\ell_q$ Banach--Mazur conjecture holds for $n = 2$. -/
theorem main_theorem :
    Discrepancy.ComplexSpencerConjectureAt 2 ∧ Discrepancy.ComplexSpencerConjectureAt 3 ∧
      TauCeti.ComplexBanachMazurL1LInfConjectureAt 2 ∧
      TauCeti.ComplexBanachMazurL1LInfConjectureAt 3 ∧
      TauCeti.ComplexBanachMazurLpLqConjectureAt 2 :=
  ⟨complexSpencerConjectureAt_two, complexSpencerConjectureAt_three,
    complexBanachMazurL1LInfConjectureAt_two, complexBanachMazurL1LInfConjectureAt_three,
    complexBanachMazurLpLqConjectureAt_two⟩

end Papers.arxiv_2602_12868
