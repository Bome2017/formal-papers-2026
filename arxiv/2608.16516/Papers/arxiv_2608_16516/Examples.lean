module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Lukomskii, "Construction of step
   scaling functions in the Vilenkin group", arXiv:2608.16516, https://arxiv.org/abs/2608.16516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16516.ExampleTrees
public import Papers.arxiv_2608_16516.MainTheorem

/-!
# Worked Examples on the Ternary Vilenkin Group (Section 4)

This module formalizes the three ternary ($p = 3$, $N = M = 2$) constructions of Section 4 of
Sergei Lukomskii (`arXiv:2608.16516`, `VilenkStepRefFunc.tex`,
lines 671--1510):

1. **Section 4.1 (Example 1, $n = 232$)**: `example1_step_refinable` applies `theorem3_1` to
   $\alpha = (1, 2, 1, 2, 2)$ ($n = 232$), yielding a step scaling function
   $\varphi_1 \in \mathfrak{D}_{G_2}(G_{-2})$ with $\widehat{\varphi}_1 \in
   \mathfrak{D}_{G_{-2}^\bot}(G_2^\bot)$ non-vanishing on $G_2^\bot \setminus G_1^\bot$.
2. **Section 4.2 (Example 2, three-path tree with weights $\alpha_0, \alpha_1, \alpha_2$)**:
   - `example2_step_refinable` constructs a step scaling function $\varphi_2 \in
     \mathfrak{D}_{G_2}(G_{-2})$ from the three-path tree $0 \to 2 \to 8 \to 25 \to \{75, 76, 77\}$
     for any nonzero weights $\alpha_0, \alpha_1, \alpha_2 \in \mathbb{C}$.
   - `example2PhiHat`, `example2_phiHat_mem_inDualStepSpace`, and `example2_invFourier_formula`
     establish the exact $7$-coset Fourier transform $\widehat{\varphi}_2$ (including the three
     intermediate cosets $G_{-2}^\bot r_{-2}^2$, $G_{-2}^\bot r_{-2}^2 r_{-1}^2$, and
     $G_{-2}^\bot r_{-2} r_{-1}^2 r_0^2$ corresponding to $m = 2, 8, 25$) and the explicit
     physical-space formula for $\varphi_2 = \check{\widehat{\varphi}}_2$.
3. **Section 4.3 (Example 3, $n = 130$)**:
   - `example3_step_refinable` applies `theorem3_1` to $\alpha = (1, 1, 2, 1, 1)$ ($n = 130$).
   - `example3PhiHat`, `example3_phiHat_mem_inDualStepSpace`, and `example3_invFourier_formula`
     establish the exact $5$-coset Fourier transform $\widehat{\varphi}_3$ (with fifth coset
     $G_{-2}^\bot r_{-2} r_{-1}^2 r_0 r_1$ at $m = 43$) and physical-space scaling function
     $\varphi_3 = \check{\widehat{\varphi}}_3$.

## Main declarations

- `Papers.arxiv_2608_16516.example1_step_refinable`: step scaling function for Example 1.
- `Papers.arxiv_2608_16516.example2_step_refinable`, `Papers.arxiv_2608_16516.example2PhiHat`,
  `Papers.arxiv_2608_16516.example2_phiHat_mem_inDualStepSpace`,
  `Papers.arxiv_2608_16516.example2_invFourier_formula`: three-path step scaling function and
  exact Fourier/physical formulas for Example 2.
- `Papers.arxiv_2608_16516.example3_step_refinable`, `Papers.arxiv_2608_16516.example3PhiHat`,
  `Papers.arxiv_2608_16516.example3_phiHat_mem_inDualStepSpace`,
  `Papers.arxiv_2608_16516.example3_invFourier_formula`: step scaling function and exact
  Fourier/physical formulas for Example 3.

## Source correspondence

Corresponds to `VilenkStepRefFunc.tex` (Sections 4.1--4.3,
lines 671--1510).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2608_16516

private lemma dualStepCoset_mem_dualAnnihilatorSubgroup {p M N : ℕ} [NeZero p]
    {a : Fin (M + N) → Fin p} {χ : VilenkinDual p} (hχ : χ ∈ dualStepCoset p M N a) :
    χ ∈ dualAnnihilatorSubgroup p (M : ℤ) := by
  rcases hχ with ⟨ψ, hψ, rfl⟩
  have hm : (-(N : ℤ)) + ((M + N : ℕ) : ℤ) = (M : ℤ) := by
    push_cast
    ring
  have hrep : dualStepCosetRep p M N a ∈ dualAnnihilatorSubgroup p (M : ℤ) := by
    rw [← hm]
    exact rademacherBlockProd_mem_dualAnnihilatorSubgroup p (-(N : ℤ)) (M + N) _
  exact (dualAnnihilatorSubgroup p (M : ℤ)).mul_mem
    (dualAnnihilatorSubgroup_mono p (by omega) hψ) hrep

private lemma mul_mem_dualStepCoset_of_mem {p M N : ℕ} [NeZero p]
    {a : Fin (M + N) → Fin p} {χ ψ : VilenkinDual p}
    (hχ : χ ∈ dualStepCoset p M N a) (hψ : ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ))) :
    ψ * χ ∈ dualStepCoset p M N a := by
  rcases hχ with ⟨ψ₁, hψ₁, rfl⟩
  exact ⟨ψ * ψ₁, (dualAnnihilatorSubgroup p (-(N : ℤ))).mul_mem hψ hψ₁,
    by dsimp only; rw [mul_assoc]⟩

private lemma mem_dualStepCoset_of_mul_mem {p M N : ℕ} [NeZero p]
    {a : Fin (M + N) → Fin p} {χ ψ : VilenkinDual p}
    (hψχ : ψ * χ ∈ dualStepCoset p M N a) (hψ : ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ))) :
    χ ∈ dualStepCoset p M N a := by
  rcases hψχ with ⟨ψ₁, hψ₁, hEq⟩
  dsimp only at hEq
  refine ⟨ψ⁻¹ * ψ₁,
    (dualAnnihilatorSubgroup p (-(N : ℤ))).mul_mem
      ((dualAnnihilatorSubgroup p (-(N : ℤ))).inv_mem hψ) hψ₁, ?_⟩
  dsimp only
  calc
    (ψ⁻¹ * ψ₁) * dualStepCosetRep p M N a = ψ⁻¹ * (ψ₁ * dualStepCosetRep p M N a) := by
      rw [mul_assoc]
    _ = ψ⁻¹ * (ψ * χ) := by rw [hEq]
    _ = χ := inv_mul_cancel_left ψ χ

private lemma dualStepCosetRep_mem_dualStepCoset (p M N : ℕ) [NeZero p]
    (a : Fin (M + N) → Fin p) :
    dualStepCosetRep p M N a ∈ dualStepCoset p M N a :=
  ⟨1, one_mem _, one_mul _⟩

private lemma dualStepCosetRep_notMem_of_ne {p M N : ℕ} [NeZero p] (hp : 1 < p)
    {a b : Fin (M + N) → Fin p} (hab : a ≠ b) :
    dualStepCosetRep p M N a ∉ dualStepCoset p M N b := by
  rintro ⟨ψ, hψ, hEq⟩
  apply hab
  ext i
  have hval := congr_arg
    (fun χ : VilenkinDual p ↦ charPair p χ (basicElem p (-(N : ℤ) + (i.1 : ℤ)))) hEq
  have hg_mem : basicElem p (-(N : ℤ) + (i.1 : ℤ)) ∈ filtrationSubgroup p (-(N : ℤ)) :=
    filtrationSubgroup_anti p (by omega) (basicElem_mem_filtrationSubgroup p _)
  simp only [charPair_mul_left, hψ _ hg_mem, one_mul, dualStepCosetRep_def,
    charPair_rademacherBlockProd_basicElem p hp] at hval
  exact congr_arg Fin.val (omegaCircle_pow_injective_fin hp hval.symm)

private lemma indicator_dualStepCoset_inDualStepSpace (p M N : ℕ) [NeZero p]
    (a : Fin (M + N) → Fin p) :
    InDualStepSpace p M N ((dualStepCoset p M N a).indicator (1 : VilenkinDual p → ℂ)) := by
  refine ⟨fun χ hχ ↦ Set.indicator_of_notMem (fun hm ↦
    hχ (dualStepCoset_mem_dualAnnihilatorSubgroup hm)) _, fun χ ψ hψ ↦ ?_⟩
  by_cases hχ : χ ∈ dualStepCoset p M N a
  · rw [Set.indicator_of_mem (mul_mem_dualStepCoset_of_mem hχ hψ), Set.indicator_of_mem hχ]
    simp
  · rw [Set.indicator_of_notMem fun hm ↦ hχ (mem_dualStepCoset_of_mul_mem hm hψ),
      Set.indicator_of_notMem hχ]

private lemma inDualStepSpace_add {p M N : ℕ} {F G : VilenkinDual p → ℂ}
    (hF : InDualStepSpace p M N F) (hG : InDualStepSpace p M N G) :
    InDualStepSpace p M N (fun χ ↦ F χ + G χ) :=
  ⟨fun χ hχ ↦ by simp [hF.1 χ hχ, hG.1 χ hχ],
   fun χ ψ hψ ↦ by simp [hF.2 χ ψ hψ, hG.2 χ ψ hψ]⟩

private lemma inDualStepSpace_const_mul {p M N : ℕ} (c : ℂ) {F : VilenkinDual p → ℂ}
    (hF : InDualStepSpace p M N F) :
    InDualStepSpace p M N (fun χ ↦ c * F χ) :=
  ⟨fun χ hχ ↦ by simp [hF.1 χ hχ],
   fun χ ψ hψ ↦ by simp [hF.2 χ ψ hψ]⟩

/-! ### Section 4.1: Example 1 ($N = M = 2, p = 3, n = 232$) -/

/-- **Section 4.1 (Example 1)** (`VilenkStepRefFunc.tex`, lines 672--806): for $p = 3$, $N = M = 2$,
and $\alpha = (1, 2, 1, 2, 2)$ ($n = 232$), Theorem 3.1 produces a trigonometric mask $m_0$,
a Fourier-side step refinable function
$\widehat{\varphi}_1 \in \mathfrak{D}_{G_{-2}^\bot}(G_2^\bot)$ non-vanishing on
$G_2^\bot \setminus G_1^\bot$, and a physical-space step scaling function
$\varphi_1 \in \mathfrak{D}_{G_2}(G_{-2})$. -/
theorem example1_step_refinable :
    ∃ (β : (Fin 3 → Fin 3) → ℂ) (phiHat : VilenkinDual 3 → ℂ)
      (phi : VilenkinGroup 3 → ℂ),
      (∀ ψ ∈ dualAnnihilatorSubgroup 3 (-2), vilenkinMask 3 2 β ψ = 1) ∧
      InDualStepSpace 3 2 2 phiHat ∧
      InStepSpace 3 2 2 phi ∧
      (∀ χ : VilenkinDual 3, phiHat χ = phiHat ((dilateDual 3).symm χ) * vilenkinMask 3 2 β χ) ∧
      (∃ χ ∈ dualAnnihilatorSubgroup 3 2,
        χ ∉ dualAnnihilatorSubgroup 3 1 ∧ phiHat χ ≠ 0) ∧
      (∀ χ : VilenkinDual 3, vilenkinFourier 3 phi χ = phiHat χ) := by
  have hα : ∀ i : Fin 5, 0 < (![1, 2, 1, 2, 2] : Fin 5 → ℕ) i ∧
      (![1, 2, 1, 2, 2] : Fin 5 → ℕ) i < 3 := by
    intro i
    fin_cases i <;> decide
  exact theorem3_1 (by decide) (by decide) (by decide) hα example1_slidingWindow_injective

/-! ### Section 4.2: Example 2 ($N = M = 2, p = 3$, Three-Path Tree) -/

/-- **Section 4.2 (Example 2, existence)** (`VilenkStepRefFunc.tex`, lines 809--1216): for any
nonzero weights $\alpha_0, \alpha_1, \alpha_2 \in \mathbb{C}$ on the three paths
$0 \to 2 \to 8 \to 25 \to \{75, 76, 77\}$, `example2TreeNode α₀ α₁ α₂` yields a trigonometric
mask $m_0$, a Fourier-side step refinable function
$\widehat{\varphi}_2 \in \mathfrak{D}_{G_{-2}^\bot}(G_2^\bot)$ non-vanishing on
$G_2^\bot \setminus G_1^\bot$, and a physical-space step scaling function
$\varphi_2 \in \mathfrak{D}_{G_2}(G_{-2})$. -/
theorem example2_step_refinable {α₀ α₁ α₂ : ℂ}
    (hα₀ : α₀ ≠ 0) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    ∃ (β : (Fin 3 → Fin 3) → ℂ) (phiHat : VilenkinDual 3 → ℂ)
      (phi : VilenkinGroup 3 → ℂ),
      (∀ ψ ∈ dualAnnihilatorSubgroup 3 (-2), vilenkinMask 3 2 β ψ = 1) ∧
      InDualStepSpace 3 2 2 phiHat ∧
      InStepSpace 3 2 2 phi ∧
      (∀ χ : VilenkinDual 3, phiHat χ = phiHat ((dilateDual 3).symm χ) * vilenkinMask 3 2 β χ) ∧
      (∃ χ ∈ dualAnnihilatorSubgroup 3 2,
        χ ∉ dualAnnihilatorSubgroup 3 1 ∧ phiHat χ ≠ 0) ∧
      (∀ χ : VilenkinDual 3, vilenkinFourier 3 phi χ = phiHat χ) := by
  let lam := example2TreeNode α₀ α₁ α₂
  have h0 : lam 0 = 1 := by
    have hbt0 : bottomTuple 3 3 0 = ![0, 0, 0] := by
      ext i
      fin_cases i <;> decide
    simp [lam, example2TreeNode_def, example2TreeVal_def, hbt0]
  have hper : ∀ k : ℕ, k < 3 ^ 5 → lam k = lam (k % 3 ^ 3) := by
    intro k _
    have h27 : (3 : ℕ) ^ 3 = 27 := by norm_num
    rw [h27]
    have hdiv := Nat.mod_add_div k 27
    conv_lhs => rw [← hdiv, mul_comm]
    exact example2TreeNode_periodic α₀ α₁ α₂ (k % 27) (k / 27)
  have hA1 : TreeConditionA1 3 2 2 lam := fun m hm ↦
    example2TreeNode_branch_vanish α₀ α₁ α₂ m (Finset.mem_Ico.mpr hm)
  have hA2 : TreeConditionA2 3 2 2 lam := by
    have hprod_surv : ∀ m ∈ ({75, 76, 77} : Finset ℕ),
        ∀ ν ∈ Finset.range 4, example2TreeNode α₀ α₁ α₂ (m / 3 ^ ν) ≠ 0 := by
      intro m hm ν hν
      have hprod := example2TreeNode_path_prod α₀ α₁ α₂ m (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by norm_num))
      have hprod_split :
          ∏ μ ∈ Finset.range 5, example2TreeNode α₀ α₁ α₂ (m / 3 ^ μ) =
            (∏ μ ∈ Finset.range 4, example2TreeNode α₀ α₁ α₂ (m / 3 ^ μ)) *
              example2TreeNode α₀ α₁ α₂ (m / 3 ^ 4) :=
        Finset.prod_range_succ _ 4
      rw [hprod_split] at hprod
      have hne : (∏ μ ∈ Finset.range 4, example2TreeNode α₀ α₁ α₂ (m / 3 ^ μ)) *
          example2TreeNode α₀ α₁ α₂ (m / 3 ^ 4) ≠ 0 := by
        rw [hprod]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · simp [hα₀]
        · simp [hα₁]
        · simp [hα₂]
      exact (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hne)) ν hν
    exact ⟨75, ⟨by norm_num, by norm_num⟩,
      hprod_surv 75 (Finset.mem_insert_self _ _)⟩
  exact exists_step_refinable_of_tree_conditions (by decide) (by decide) (by decide)
    lam h0 hper hA1 hA2

/-- Explicit $7$-coset Fourier transform $\widehat{\varphi}_2(\chi)$ for the three-path tree in
Example 2 (`VilenkStepRefFunc.tex`, Section 4.2, lines 1193--1199), including the three
intermediate cosets $G_{-2}^\bot r_{-2}^2$, $G_{-2}^\bot r_{-2}^2 r_{-1}^2$, and
$G_{-2}^\bot r_{-2} r_{-1}^2 r_0^2$ ($m = 2, 8, 25$) alongside $G_{-2}^\bot$ ($m = 0$) and the
three leaf cosets ($m = 75, 76, 77$). -/
noncomputable def example2PhiHat (α₀ α₁ α₂ : ℂ) (χ : VilenkinDual 3) : ℂ :=
  (dualStepCoset 3 2 2 ![0, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    (dualStepCoset 3 2 2 ![2, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    (dualStepCoset 3 2 2 ![2, 2, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    (dualStepCoset 3 2 2 ![1, 2, 2, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    α₀ * (dualStepCoset 3 2 2 ![0, 1, 2, 2]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    α₁ * (dualStepCoset 3 2 2 ![1, 1, 2, 2]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    α₂ * (dualStepCoset 3 2 2 ![2, 1, 2, 2]).indicator (1 : VilenkinDual 3 → ℂ) χ

theorem example2PhiHat_def (α₀ α₁ α₂ : ℂ) (χ : VilenkinDual 3) :
    example2PhiHat α₀ α₁ α₂ χ =
      (dualStepCoset 3 2 2 ![0, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
        (dualStepCoset 3 2 2 ![2, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
        (dualStepCoset 3 2 2 ![2, 2, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
        (dualStepCoset 3 2 2 ![1, 2, 2, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
        α₀ * (dualStepCoset 3 2 2 ![0, 1, 2, 2]).indicator (1 : VilenkinDual 3 → ℂ) χ +
        α₁ * (dualStepCoset 3 2 2 ![1, 1, 2, 2]).indicator (1 : VilenkinDual 3 → ℂ) χ +
        α₂ * (dualStepCoset 3 2 2 ![2, 1, 2, 2]).indicator (1 : VilenkinDual 3 → ℂ) χ :=
  rfl

/-- `example2PhiHat α₀ α₁ α₂` belongs to $\mathfrak{D}_{G_{-2}^\bot}(G_2^\bot)$. -/
theorem example2_phiHat_mem_inDualStepSpace (α₀ α₁ α₂ : ℂ) :
    InDualStepSpace 3 2 2 (example2PhiHat α₀ α₁ α₂) :=
  inDualStepSpace_add (inDualStepSpace_add (inDualStepSpace_add
    (inDualStepSpace_add (inDualStepSpace_add (inDualStepSpace_add
      (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![0, 0, 0, 0])
      (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![2, 0, 0, 0]))
      (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![2, 2, 0, 0]))
      (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![1, 2, 2, 0]))
      (inDualStepSpace_const_mul α₀
        (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![0, 1, 2, 2])))
      (inDualStepSpace_const_mul α₁
        (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![1, 1, 2, 2])))
      (inDualStepSpace_const_mul α₂
        (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![2, 1, 2, 2]))

/-- Physical-space step scaling function $\varphi_2 = \check{\widehat{\varphi}}_2$ for Example 2
(`VilenkStepRefFunc.tex`, Section 4.2, line 1215, with full $7$-term expansion). -/
theorem example2_invFourier_formula (α₀ α₁ α₂ : ℂ) (x : VilenkinGroup 3) :
    vilenkinInvFourier 3 (example2PhiHat α₀ α₁ α₂) x =
      ((3 : ℝ) ^ (-2 : ℤ) : ℂ) *
        (1 +
          charPair 3 (rademacherChar 3 (-2)) x ^ 2 +
          charPair 3 (rademacherChar 3 (-2)) x ^ 2 * charPair 3 (rademacherChar 3 (-1)) x ^ 2 +
          charPair 3 (rademacherChar 3 (-2)) x * charPair 3 (rademacherChar 3 (-1)) x ^ 2 *
            charPair 3 (rademacherChar 3 0) x ^ 2 +
          charPair 3 (rademacherChar 3 (-1)) x * charPair 3 (rademacherChar 3 0) x ^ 2 *
            charPair 3 (rademacherChar 3 1) x ^ 2 *
            (α₀ + α₁ * charPair 3 (rademacherChar 3 (-2)) x +
              α₂ * charPair 3 (rademacherChar 3 (-2)) x ^ 2)) *
        (filtrationSubgroup 3 (-2) : Set (VilenkinGroup 3)).indicator
          (1 : VilenkinGroup 3 → ℂ) x := by
  rw [vilenkinInvFourier_eq_sum_of_inDualStepSpace (by decide)
    (example2_phiHat_mem_inDualStepSpace α₀ α₁ α₂) x]
  congr 1
  let a0 : Fin 4 → Fin 3 := ![0, 0, 0, 0]
  let a2 : Fin 4 → Fin 3 := ![2, 0, 0, 0]
  let a8 : Fin 4 → Fin 3 := ![2, 2, 0, 0]
  let a25 : Fin 4 → Fin 3 := ![1, 2, 2, 0]
  let a75 : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  let a76 : Fin 4 → Fin 3 := ![1, 1, 2, 2]
  let a77 : Fin 4 → Fin 3 := ![2, 1, 2, 2]
  let S : Finset (Fin 4 → Fin 3) := {a0, a2, a8, a25, a75, a76, a77}
  have hphi_val : ∀ a : Fin 4 → Fin 3,
      example2PhiHat α₀ α₁ α₂ (dualStepCosetRep 3 2 2 a) =
        (if a = a0 then 1 else 0) +
        (if a = a2 then 1 else 0) +
        (if a = a8 then 1 else 0) +
        (if a = a25 then 1 else 0) +
        α₀ * (if a = a75 then 1 else 0) +
        α₁ * (if a = a76 then 1 else 0) +
        α₂ * (if a = a77 then 1 else 0) := by
    intro a
    have hind : ∀ b : Fin 4 → Fin 3,
        (dualStepCoset 3 2 2 b).indicator (1 : VilenkinDual 3 → ℂ) (dualStepCosetRep 3 2 2 a) =
          if a = b then 1 else 0 := by
      intro b
      by_cases hab : a = b
      · subst hab
        rw [Set.indicator_of_mem (dualStepCosetRep_mem_dualStepCoset 3 2 2 a)]
        simp
      · rw [Set.indicator_of_notMem (dualStepCosetRep_notMem_of_ne (by decide) hab)]
        simp [hab]
    simp only [example2PhiHat, hind]
    rfl
  have hsum_sub : (∑ a : Fin 4 → Fin 3,
      example2PhiHat α₀ α₁ α₂ (dualStepCosetRep 3 2 2 a) *
        ((((3 : ℕ) : ℝ) : ℂ) ^ (-((2 : ℕ) : ℤ))) *
        charPair 3 (dualStepCosetRep 3 2 2 a) x) =
      ∑ a ∈ S,
        example2PhiHat α₀ α₁ α₂ (dualStepCosetRep 3 2 2 a) *
          ((((3 : ℕ) : ℝ) : ℂ) ^ (-((2 : ℕ) : ℤ))) *
          charPair 3 (dualStepCosetRep 3 2 2 a) x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at haS
    rcases haS with ⟨h0, h2, h8, h25, h75, h76, h77⟩
    rw [hphi_val a]
    simp only [h0, h2, h8, h25, h75, h76, h77, ↓reduceIte]
    ring
  rw [hsum_sub]
  have hnot_mem :
      a0 ∉ ({a2, a8, a25, a75, a76, a77} : Finset (Fin 4 → Fin 3)) ∧
      a2 ∉ ({a8, a25, a75, a76, a77} : Finset (Fin 4 → Fin 3)) ∧
      a8 ∉ ({a25, a75, a76, a77} : Finset (Fin 4 → Fin 3)) ∧
      a25 ∉ ({a75, a76, a77} : Finset (Fin 4 → Fin 3)) ∧
      a75 ∉ ({a76, a77} : Finset (Fin 4 → Fin 3)) ∧
      a76 ∉ ({a77} : Finset (Fin 4 → Fin 3)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp only [Finset.mem_singleton]; decide⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;>
      refine ⟨?_, ?_⟩ <;> decide
  rcases hnot_mem with ⟨hm0, hm2, hm8, hm25, hm75, hm76⟩
  dsimp only [S]
  rw [Finset.sum_insert hm0, Finset.sum_insert hm2, Finset.sum_insert hm8,
    Finset.sum_insert hm25, Finset.sum_insert hm75, Finset.sum_insert hm76,
    Finset.sum_singleton]
  have hv0 : example2PhiHat α₀ α₁ α₂ (dualStepCosetRep 3 2 2 a0) = 1 := by
    rw [hphi_val]; simp [a0, a2, a8, a25, a75, a76, a77]
  have hv2 : example2PhiHat α₀ α₁ α₂ (dualStepCosetRep 3 2 2 a2) = 1 := by
    rw [hphi_val]; simp [a0, a2, a8, a25, a75, a76, a77]
  have hv8 : example2PhiHat α₀ α₁ α₂ (dualStepCosetRep 3 2 2 a8) = 1 := by
    rw [hphi_val]; simp [a0, a2, a8, a25, a75, a76, a77]
  have hv25 : example2PhiHat α₀ α₁ α₂ (dualStepCosetRep 3 2 2 a25) = 1 := by
    rw [hphi_val]; simp [a0, a2, a8, a25, a75, a76, a77]
  have hv75 : example2PhiHat α₀ α₁ α₂ (dualStepCosetRep 3 2 2 a75) = α₀ := by
    rw [hphi_val]; simp [a0, a2, a8, a25, a75, a76, a77]
  have hv76 : example2PhiHat α₀ α₁ α₂ (dualStepCosetRep 3 2 2 a76) = α₁ := by
    rw [hphi_val]; simp [a0, a2, a8, a25, a75, a76, a77]
  have hv77 : example2PhiHat α₀ α₁ α₂ (dualStepCosetRep 3 2 2 a77) = α₂ := by
    rw [hphi_val]; simp [a0, a2, a8, a25, a75, a76, a77]
  rw [hv0, hv2, hv8, hv25, hv75, hv76, hv77]
  have hrep_eval : ∀ a : Fin 4 → Fin 3,
      charPair 3 (dualStepCosetRep 3 2 2 a) x =
        charPair 3 (rademacherChar 3 (-2)) x ^ (a 0).1 *
        charPair 3 (rademacherChar 3 (-1)) x ^ (a 1).1 *
        charPair 3 (rademacherChar 3 0) x ^ (a 2).1 *
        charPair 3 (rademacherChar 3 1) x ^ (a 3).1 := by
    intro a
    simp only [dualStepCosetRep_def, rademacherBlockProd_def, Fin.prod_univ_succ,
      Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ, charPair_mul_left, charPair_pow_left]
    norm_num
    ring
  have hvec : ∀ (v₀ v₁ v₂ v₃ : Fin 3),
      ((![v₀, v₁, v₂, v₃] : Fin 4 → Fin 3) 0).1 = v₀.1 ∧
      ((![v₀, v₁, v₂, v₃] : Fin 4 → Fin 3) 1).1 = v₁.1 ∧
      ((![v₀, v₁, v₂, v₃] : Fin 4 → Fin 3) 2).1 = v₂.1 ∧
      ((![v₀, v₁, v₂, v₃] : Fin 4 → Fin 3) 3).1 = v₃.1 := fun _ _ _ _ ↦
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [hrep_eval, a0, a2, a8, a25, a75, a76, a77, hvec, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one]
  ring

/-! ### Section 4.3: Example 3 ($N = M = 2, p = 3, n = 130$) -/

/-- **Section 4.3 (Example 3, existence)** (`VilenkStepRefFunc.tex`, lines 1217--1510): for $p = 3$,
$N = M = 2$, and $\alpha = (1, 1, 2, 1, 1)$ ($n = 130$), Theorem 3.1 produces a trigonometric
mask $m_0$, a Fourier-side step refinable function
$\widehat{\varphi}_3 \in \mathfrak{D}_{G_{-2}^\bot}(G_2^\bot)$ non-vanishing on
$G_2^\bot \setminus G_1^\bot$, and a physical-space step scaling function
$\varphi_3 \in \mathfrak{D}_{G_2}(G_{-2})$. -/
theorem example3_step_refinable :
    ∃ (β : (Fin 3 → Fin 3) → ℂ) (phiHat : VilenkinDual 3 → ℂ)
      (phi : VilenkinGroup 3 → ℂ),
      (∀ ψ ∈ dualAnnihilatorSubgroup 3 (-2), vilenkinMask 3 2 β ψ = 1) ∧
      InDualStepSpace 3 2 2 phiHat ∧
      InStepSpace 3 2 2 phi ∧
      (∀ χ : VilenkinDual 3, phiHat χ = phiHat ((dilateDual 3).symm χ) * vilenkinMask 3 2 β χ) ∧
      (∃ χ ∈ dualAnnihilatorSubgroup 3 2,
        χ ∉ dualAnnihilatorSubgroup 3 1 ∧ phiHat χ ≠ 0) ∧
      (∀ χ : VilenkinDual 3, vilenkinFourier 3 phi χ = phiHat χ) := by
  have hα : ∀ i : Fin 5, 0 < (![1, 1, 2, 1, 1] : Fin 5 → ℕ) i ∧
      (![1, 1, 2, 1, 1] : Fin 5 → ℕ) i < 3 := by
    intro i
    fin_cases i <;> decide
  exact theorem3_1 (by decide) (by decide) (by decide) hα example3_slidingWindow_injective

/-- Explicit $5$-coset Fourier transform $\widehat{\varphi}_3(\chi)$ for Example 3
(`VilenkStepRefFunc.tex`, Section 4.3, lines 1480--1484, with the fifth coset
$G_{-2}^\bot r_{-2} r_{-1}^2 r_0 r_1$ at $m = 43$). -/
noncomputable def example3PhiHat (χ : VilenkinDual 3) : ℂ :=
  (dualStepCoset 3 2 2 ![0, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    (dualStepCoset 3 2 2 ![1, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    (dualStepCoset 3 2 2 ![1, 1, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    (dualStepCoset 3 2 2 ![2, 1, 1, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    (dualStepCoset 3 2 2 ![1, 2, 1, 1]).indicator (1 : VilenkinDual 3 → ℂ) χ

theorem example3PhiHat_def (χ : VilenkinDual 3) :
    example3PhiHat χ =
      (dualStepCoset 3 2 2 ![0, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
        (dualStepCoset 3 2 2 ![1, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
        (dualStepCoset 3 2 2 ![1, 1, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
        (dualStepCoset 3 2 2 ![2, 1, 1, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
        (dualStepCoset 3 2 2 ![1, 2, 1, 1]).indicator (1 : VilenkinDual 3 → ℂ) χ :=
  rfl

/-- `example3PhiHat` belongs to $\mathfrak{D}_{G_{-2}^\bot}(G_2^\bot)$. -/
theorem example3_phiHat_mem_inDualStepSpace :
    InDualStepSpace 3 2 2 example3PhiHat :=
  inDualStepSpace_add (inDualStepSpace_add (inDualStepSpace_add (inDualStepSpace_add
    (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![0, 0, 0, 0])
    (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![1, 0, 0, 0]))
    (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![1, 1, 0, 0]))
    (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![2, 1, 1, 0]))
    (indicator_dualStepCoset_inDualStepSpace 3 2 2 ![1, 2, 1, 1])

/-- Physical-space step scaling function $\varphi_3 = \check{\widehat{\varphi}}_3$ for Example 3
(`VilenkStepRefFunc.tex`, Section 4.3, lines 1504--1510, with the fifth term
$\frac{1}{9} r_{-2}(x) r_{-1}^2(x) r_0(x) r_1(x) \mathbf{1}_{G_{-2}}(x)$). -/
theorem example3_invFourier_formula (x : VilenkinGroup 3) :
    vilenkinInvFourier 3 example3PhiHat x =
      ((3 : ℝ) ^ (-2 : ℤ) : ℂ) *
        (1 +
          charPair 3 (rademacherChar 3 (-2)) x +
          charPair 3 (rademacherChar 3 (-2)) x * charPair 3 (rademacherChar 3 (-1)) x +
          charPair 3 (rademacherChar 3 (-2)) x ^ 2 * charPair 3 (rademacherChar 3 (-1)) x *
            charPair 3 (rademacherChar 3 0) x +
          charPair 3 (rademacherChar 3 (-2)) x * charPair 3 (rademacherChar 3 (-1)) x ^ 2 *
            charPair 3 (rademacherChar 3 0) x * charPair 3 (rademacherChar 3 1) x) *
        (filtrationSubgroup 3 (-2) : Set (VilenkinGroup 3)).indicator
          (1 : VilenkinGroup 3 → ℂ) x := by
  rw [vilenkinInvFourier_eq_sum_of_inDualStepSpace (by decide)
    example3_phiHat_mem_inDualStepSpace x]
  congr 1
  let a0 : Fin 4 → Fin 3 := ![0, 0, 0, 0]
  let a1 : Fin 4 → Fin 3 := ![1, 0, 0, 0]
  let a4 : Fin 4 → Fin 3 := ![1, 1, 0, 0]
  let a14 : Fin 4 → Fin 3 := ![2, 1, 1, 0]
  let a43 : Fin 4 → Fin 3 := ![1, 2, 1, 1]
  let S : Finset (Fin 4 → Fin 3) := {a0, a1, a4, a14, a43}
  have hphi_val : ∀ a : Fin 4 → Fin 3,
      example3PhiHat (dualStepCosetRep 3 2 2 a) =
        (if a = a0 then 1 else 0) +
        (if a = a1 then 1 else 0) +
        (if a = a4 then 1 else 0) +
        (if a = a14 then 1 else 0) +
        (if a = a43 then 1 else 0) := by
    intro a
    have hind : ∀ b : Fin 4 → Fin 3,
        (dualStepCoset 3 2 2 b).indicator (1 : VilenkinDual 3 → ℂ) (dualStepCosetRep 3 2 2 a) =
          if a = b then 1 else 0 := by
      intro b
      by_cases hab : a = b
      · subst hab
        rw [Set.indicator_of_mem (dualStepCosetRep_mem_dualStepCoset 3 2 2 a)]
        simp
      · rw [Set.indicator_of_notMem (dualStepCosetRep_notMem_of_ne (by decide) hab)]
        simp [hab]
    simp only [example3PhiHat, hind]
    rfl
  have hsum_sub : (∑ a : Fin 4 → Fin 3,
      example3PhiHat (dualStepCosetRep 3 2 2 a) *
        ((((3 : ℕ) : ℝ) : ℂ) ^ (-((2 : ℕ) : ℤ))) *
        charPair 3 (dualStepCosetRep 3 2 2 a) x) =
      ∑ a ∈ S,
        example3PhiHat (dualStepCosetRep 3 2 2 a) *
          ((((3 : ℕ) : ℝ) : ℂ) ^ (-((2 : ℕ) : ℤ))) *
          charPair 3 (dualStepCosetRep 3 2 2 a) x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at haS
    rcases haS with ⟨h0, h1, h4, h14, h43⟩
    rw [hphi_val a]
    simp only [h0, h1, h4, h14, h43, ↓reduceIte]
    ring
  rw [hsum_sub]
  have hnot_mem :
      a0 ∉ ({a1, a4, a14, a43} : Finset (Fin 4 → Fin 3)) ∧
      a1 ∉ ({a4, a14, a43} : Finset (Fin 4 → Fin 3)) ∧
      a4 ∉ ({a14, a43} : Finset (Fin 4 → Fin 3)) ∧
      a14 ∉ ({a43} : Finset (Fin 4 → Fin 3)) := by
    refine ⟨?_, ?_, ?_, by simp only [Finset.mem_singleton]; decide⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;>
      refine ⟨?_, ?_⟩ <;> decide
  rcases hnot_mem with ⟨hm0, hm1, hm4, hm14⟩
  dsimp only [S]
  rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm4,
    Finset.sum_insert hm14, Finset.sum_singleton]
  have hv0 : example3PhiHat (dualStepCosetRep 3 2 2 a0) = 1 := by
    rw [hphi_val]; simp [a0, a1, a4, a14, a43]
  have hv1 : example3PhiHat (dualStepCosetRep 3 2 2 a1) = 1 := by
    rw [hphi_val]; simp [a0, a1, a4, a14, a43]
  have hv4 : example3PhiHat (dualStepCosetRep 3 2 2 a4) = 1 := by
    rw [hphi_val]; simp [a0, a1, a4, a14, a43]
  have hv14 : example3PhiHat (dualStepCosetRep 3 2 2 a14) = 1 := by
    rw [hphi_val]; simp [a0, a1, a4, a14, a43]
  have hv43 : example3PhiHat (dualStepCosetRep 3 2 2 a43) = 1 := by
    rw [hphi_val]; simp [a0, a1, a4, a14, a43]
  rw [hv0, hv1, hv4, hv14, hv43]
  have hrep_eval : ∀ a : Fin 4 → Fin 3,
      charPair 3 (dualStepCosetRep 3 2 2 a) x =
        charPair 3 (rademacherChar 3 (-2)) x ^ (a 0).1 *
        charPair 3 (rademacherChar 3 (-1)) x ^ (a 1).1 *
        charPair 3 (rademacherChar 3 0) x ^ (a 2).1 *
        charPair 3 (rademacherChar 3 1) x ^ (a 3).1 := by
    intro a
    simp only [dualStepCosetRep_def, rademacherBlockProd_def, Fin.prod_univ_succ,
      Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ, charPair_mul_left, charPair_pow_left]
    norm_num
    ring
  have hvec : ∀ (v₀ v₁ v₂ v₃ : Fin 3),
      ((![v₀, v₁, v₂, v₃] : Fin 4 → Fin 3) 0).1 = v₀.1 ∧
      ((![v₀, v₁, v₂, v₃] : Fin 4 → Fin 3) 1).1 = v₁.1 ∧
      ((![v₀, v₁, v₂, v₃] : Fin 4 → Fin 3) 2).1 = v₂.1 ∧
      ((![v₀, v₁, v₂, v₃] : Fin 4 → Fin 3) 3).1 = v₃.1 := fun _ _ _ _ ↦
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [hrep_eval, a0, a1, a4, a14, a43, hvec, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one]
  ring

end Papers.arxiv_2608_16516
