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

public import Papers.arxiv_2608_16516.Examples

/-!
# Formalization Notes Counterexamples and Sharp Repairs (`arXiv:2608.16516v1`)

This module records compiling counterexamples on genuine carriers (`VilenkinGroup 3`,
`VilenkinDual 3`, `constructedTreeNode`, `example2TreeNode`, `vilenkinInvFourier`) and sharp
repairs for three discrepancies in `VilenkStepRefFunc.tex`
(`arXiv:2608.16516v1`):

1. **Section 3, Theorem 3.1 proof (`VilenkStepRefFunc.tex`, line 438 vs. line 665)**:
   Statement 3) on line 438 asserts $\lambda_{(n\,\mathrm{div}\,p^\nu)\dot+j} = 0$ for all
   $j = 1, \dots, p-1$ and all $\nu = 1, \dots, M + N$. At $\nu = M + N$, the sibling with
   $\tilde{\alpha}_M = 0$ ($r = 0$) is the root $0$ of the mask tree, where $\lambda_0 = 1 \ne 0$
   (as noted on line 665). Verified in `erratum1_counterexample` and repaired in `erratum1_repair`.
2. **Section 4.2, Example 2 (`VilenkStepRefFunc.tex`, lines 1193--1199 and line 1215)**:
   The displayed formula for $\widehat{\varphi}(\chi)$ omits the three intermediate path cosets
   $G_{-2}^\bot r_{-2}^2$, $G_{-2}^\bot r_{-2}^2 r_{-1}^2$, and $G_{-2}^\bot r_{-2} r_{-1}^2 r_0^2$
   ($m = 2, 8, 25$), and line 1215 correspondingly omits those three terms from $\varphi(x)$ (and
   sets $\alpha_0 = \alpha_1 = \alpha_2 = 1$). Verified in `erratum2_counterexample` and repaired in
   `erratum2_repair`.
3. **Section 4.3, Example 3 (`VilenkStepRefFunc.tex`, lines 1480--1484 and lines 1504--1510)**:
   The fifth term of $\widehat{\varphi}(\chi)$ is written as $\mathbf{1}_{G_{-1}^\bot r_{-1}^2 r_0}$
   (yielding $\frac{1}{9} r_{-1}^2(x) r_0(x) \mathbf{1}_{G_{-1}}(x)$ in $\varphi(x)$), which spans
   three cosets of $G_{-2}^\bot$ ($m \in \{15, 16, 17\}$) rather than the single surviving coset
   $G_{-2}^\bot r_{-2} r_{-1}^2 r_0 r_1$ ($m = 43$). Verified in `erratum3_counterexample` and
   repaired in `erratum3_repair`.

## Main declarations

- `Papers.arxiv_2608_16516.erratum1_counterexample`, `Papers.arxiv_2608_16516.erratum1_repair`
- `Papers.arxiv_2608_16516.paperExample2PhiHat`, `Papers.arxiv_2608_16516.paperExample2Phi`,
  `Papers.arxiv_2608_16516.erratum2_counterexample`, `Papers.arxiv_2608_16516.erratum2_repair`
- `Papers.arxiv_2608_16516.paperExample3PhiHat`, `Papers.arxiv_2608_16516.paperExample3Phi`,
  `Papers.arxiv_2608_16516.erratum3_counterexample`, `Papers.arxiv_2608_16516.erratum3_repair`
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2608_16516

/-! ### Erratum 1: Top-Level Zero Sibling in Proof of Theorem 3.1 (Line 438) -/

/-- **Erratum 1 counterexample** (`VilenkStepRefFunc.tex`, Section 3, line 438): for $p = 3$,
$M = N = 2$, and $\alpha = (1, 2, 1, 2, 2)$ ($n = 232$), at $\nu = 4 = N + M$ the sibling
corresponding to $\tilde{\alpha}_2 = 0$ ($r = 0$, $r \ne (232 / 3^4) \bmod 3 = 2$) is the root $0$,
where $\lambda_0 = 1 \ne 0$. -/
theorem erratum1_counterexample :
    let α : Fin 5 → ℕ := ![1, 2, 1, 2, 2]
    0 ≠ (pathLeafNat 3 2 2 α / 3 ^ 4) % 3 ∧
      constructedTreeNode 3 2 2 α (3 * ((pathLeafNat 3 2 2 α / 3 ^ 4) / 3) + 0) = 1 ∧
      constructedTreeNode 3 2 2 α (3 * ((pathLeafNat 3 2 2 α / 3 ^ 4) / 3) + 0) ≠ 0 := by
  have hn : pathLeafNat 3 2 2 ![1, 2, 1, 2, 2] = 232 := example1_pathLeafNat
  dsimp only
  rw [hn]
  refine ⟨by decide, ?_, ?_⟩
  · have h0 : 3 * ((232 / 3 ^ 4) / 3) + 0 = 0 := by norm_num
    rw [h0, constructedTreeNode_zero]
  · have h0 : 3 * ((232 / 3 ^ 4) / 3) + 0 = 0 := by norm_num
    rw [h0, constructedTreeNode_zero]
    exact one_ne_zero

/-- **Erratum 1 repair**: for every $1 \le \nu \le N + M$ and $r < p$ with
$r \ne (n / p^\nu) \bmod p$, all siblings with $\nu = N + M \to r \ne 0$ vanish, while the
$\nu = N + M, r = 0$ sibling equals the root weight $\lambda_0 = 1$. -/
theorem erratum1_repair {p M N : ℕ} (hN : 1 ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α)) :
    (∀ {ν r : ℕ}, ν ∈ Finset.Icc 1 (N + M) → r < p →
      r ≠ (pathLeafNat p M N α / p ^ ν) % p → (ν = N + M → r ≠ 0) →
      constructedTreeNode p M N α (p * ((pathLeafNat p M N α / p ^ ν) / p) + r) = 0) ∧
    constructedTreeNode p M N α (p * ((pathLeafNat p M N α / p ^ (N + M)) / p) + 0) = 1 :=
  ⟨fun hν hr hr_ne hr0 ↦ constructedTreeNode_path_sibling hN hα hinj hν hr hr_ne hr0,
   (constructedTreeNode_top_zero_sibling hα).2⟩

/-! ### Erratum 2: Omitted Intermediate Path Terms in Example 2 (Lines 1193--1199, 1215) -/

/-- The $4$-term formula for $\widehat{\varphi}(\chi)$ printed in `VilenkStepRefFunc.tex`,
Section 4.2, lines 1193--1199. -/
noncomputable def paperExample2PhiHat (α₀ α₁ α₂ : ℂ) (χ : VilenkinDual 3) : ℂ :=
  (dualStepCoset 3 2 2 ![0, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    α₀ * (dualStepCoset 3 2 2 ![0, 1, 2, 2]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    α₁ * (dualStepCoset 3 2 2 ![1, 1, 2, 2]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    α₂ * (dualStepCoset 3 2 2 ![2, 1, 2, 2]).indicator (1 : VilenkinDual 3 → ℂ) χ

/-- The $4$-term formula for $\varphi(x)$ printed in `VilenkStepRefFunc.tex`, Section 4.2,
line 1215. -/
noncomputable def paperExample2Phi (x : VilenkinGroup 3) : ℂ :=
  ((3 : ℝ) ^ (-2 : ℤ) : ℂ) *
    (1 +
      charPair 3 (rademacherChar 3 (-1)) x * charPair 3 (rademacherChar 3 0) x ^ 2 *
        charPair 3 (rademacherChar 3 1) x ^ 2 *
        (1 + charPair 3 (rademacherChar 3 (-2)) x +
          charPair 3 (rademacherChar 3 (-2)) x ^ 2)) *
    (filtrationSubgroup 3 (-2) : Set (VilenkinGroup 3)).indicator
      (1 : VilenkinGroup 3 → ℂ) x

private lemma dualStepCosetRep_mem_self_err (p M N : ℕ) [NeZero p]
    (a : Fin (M + N) → Fin p) :
    dualStepCosetRep p M N a ∈ dualStepCoset p M N a :=
  ⟨1, one_mem _, one_mul _⟩

private lemma dualStepCosetRep_notMem_ne_err {p M N : ℕ} [NeZero p] (hp : 1 < p)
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

private lemma indicator_dualStepCoset_rep_self (a : Fin 4 → Fin 3) :
    (dualStepCoset 3 2 2 a).indicator (1 : VilenkinDual 3 → ℂ) (dualStepCosetRep 3 2 2 a) = 1 := by
  rw [Set.indicator_of_mem (dualStepCosetRep_mem_self_err 3 2 2 a)]
  rfl

private lemma indicator_dualStepCoset_rep_of_ne {a b : Fin 4 → Fin 3} (hab : a ≠ b) :
    (dualStepCoset 3 2 2 b).indicator (1 : VilenkinDual 3 → ℂ) (dualStepCosetRep 3 2 2 a) = 0 :=
  Set.indicator_of_notMem
    (dualStepCosetRep_notMem_ne_err (p := 3) (M := 2) (N := 2) (by decide) hab)
    (1 : VilenkinDual 3 → ℂ)

/-- **Erratum 2 counterexample** (`VilenkStepRefFunc.tex`, Section 4.2, lines 1193--1199 and
line 1215):
1) On `VilenkinDual 3`, at $\chi_2 = r_{-2}^2 = \text{dualStepCosetRep } 3\, 2\, 2\, ![2, 0, 0, 0]$,
   the tree product is $1$ (`example2PhiHat α₀ α₁ α₂ χ₂ = 1`), whereas `paperExample2PhiHat`
   evaluates to $0$.
2) On `VilenkinGroup 3`, at $x = 0 \in G_{-2}$ with $\alpha_0 = \alpha_1 = \alpha_2 = 1$,
   `vilenkinInvFourier 3 (example2PhiHat 1 1 1) 0 = 7 / 9`, whereas `paperExample2Phi 0 = 4 / 9`. -/
theorem erratum2_counterexample (α₀ α₁ α₂ : ℂ) :
    let χ₂ := dualStepCosetRep 3 2 2 ![2, 0, 0, 0]
    (∏ ν ∈ Finset.range 5, example2TreeNode α₀ α₁ α₂ (2 / 3 ^ ν) = 1 ∧
      example2PhiHat α₀ α₁ α₂ χ₂ = 1 ∧
      paperExample2PhiHat α₀ α₁ α₂ χ₂ = 0) ∧
    (vilenkinInvFourier 3 (example2PhiHat 1 1 1) 0 = (7 : ℂ) / 9 ∧
      paperExample2Phi 0 = (4 : ℂ) / 9 ∧
      vilenkinInvFourier 3 (example2PhiHat 1 1 1) 0 ≠ paperExample2Phi 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have hp := example2TreeNode_path_prod α₀ α₁ α₂ 2 (Finset.mem_range.mpr (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, or_self, ↓reduceIte] at hp
    exact hp
  · simp only [example2PhiHat_def, indicator_dualStepCoset_rep_self,
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![2, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![0, 0, 0, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![2, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![2, 2, 0, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![2, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![1, 2, 2, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![2, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![0, 1, 2, 2]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![2, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![1, 1, 2, 2]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![2, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![2, 1, 2, 2])]
    ring
  · simp only [paperExample2PhiHat,
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![2, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![0, 0, 0, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![2, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![0, 1, 2, 2]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![2, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![1, 1, 2, 2]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![2, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![2, 1, 2, 2])]
    ring
  · rw [example2_invFourier_formula 1 1 1 0, Set.indicator_of_mem (zero_mem _)]
    simp only [charPair_zero_right, Pi.one_apply]
    norm_num
  · simp only [paperExample2Phi, Set.indicator_of_mem (zero_mem _), charPair_zero_right,
      Pi.one_apply]
    norm_num
  · rw [example2_invFourier_formula 1 1 1 0, Set.indicator_of_mem (zero_mem _)]
    simp only [paperExample2Phi, Set.indicator_of_mem (zero_mem _), charPair_zero_right,
      Pi.one_apply]
    norm_num

/-- **Erratum 2 repair**: `example2PhiHat α₀ α₁ α₂` and `example2_invFourier_formula` supply
all $7$ surviving cosets and terms for Example 2. -/
theorem erratum2_repair (α₀ α₁ α₂ : ℂ) (x : VilenkinGroup 3) :
    InDualStepSpace 3 2 2 (example2PhiHat α₀ α₁ α₂) ∧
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
            (1 : VilenkinGroup 3 → ℂ) x :=
  ⟨example2_phiHat_mem_inDualStepSpace α₀ α₁ α₂, example2_invFourier_formula α₀ α₁ α₂ x⟩

/-! ### Erratum 3: Fifth Term in Example 3 (Lines 1480--1484, 1504--1510) -/

/-- The formula for $\widehat{\varphi}(\chi)$ printed in `VilenkStepRefFunc.tex`, Section 4.3,
lines 1480--1484, whose fifth term is $\mathbf{1}_{G_{-1}^\bot r_{-1}^2 r_0}(\chi)$. -/
noncomputable def paperExample3PhiHat (χ : VilenkinDual 3) : ℂ :=
  (dualStepCoset 3 2 2 ![0, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    (dualStepCoset 3 2 2 ![1, 0, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    (dualStepCoset 3 2 2 ![1, 1, 0, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    (dualStepCoset 3 2 2 ![2, 1, 1, 0]).indicator (1 : VilenkinDual 3 → ℂ) χ +
    ((fun ψ ↦ ψ * (rademacherChar 3 (-1) ^ 2 * rademacherChar 3 0)) ''
      (dualAnnihilatorSubgroup 3 (-1) : Set (VilenkinDual 3))).indicator
      (1 : VilenkinDual 3 → ℂ) χ

/-- The formula for $\varphi(x)$ printed in `VilenkStepRefFunc.tex`, Section 4.3,
lines 1504--1510. -/
noncomputable def paperExample3Phi (x : VilenkinGroup 3) : ℂ :=
  ((3 : ℝ) ^ (-2 : ℤ) : ℂ) *
    (1 +
      charPair 3 (rademacherChar 3 (-2)) x +
      charPair 3 (rademacherChar 3 (-2)) x * charPair 3 (rademacherChar 3 (-1)) x +
      charPair 3 (rademacherChar 3 (-2)) x ^ 2 * charPair 3 (rademacherChar 3 (-1)) x *
        charPair 3 (rademacherChar 3 0) x) *
    (filtrationSubgroup 3 (-2) : Set (VilenkinGroup 3)).indicator
      (1 : VilenkinGroup 3 → ℂ) x +
  ((3 : ℝ) ^ (-2 : ℤ) : ℂ) *
    (charPair 3 (rademacherChar 3 (-1)) x ^ 2 * charPair 3 (rademacherChar 3 0) x) *
    (filtrationSubgroup 3 (-1) : Set (VilenkinGroup 3)).indicator
      (1 : VilenkinGroup 3 → ℂ) x

/-- **Erratum 3 counterexample** (`VilenkStepRefFunc.tex`, Section 4.3, lines 1483 and 1509):
1) On `VilenkinDual 3`, at
   $\chi_{15} = r_{-1}^2 r_0 = \text{dualStepCosetRep } 3\, 2\, 2\, ![0, 2, 1, 0]$,
   `paperExample3PhiHat χ₁₅ = 1`, whereas the tree product at $m = 15$ vanishes and
   `example3PhiHat χ₁₅ = 0`.
2) On `VilenkinGroup 3`, at $x = g_{-2} = \text{basicElem } 3\, (-2) \in G_{-2} \setminus G_{-1}$,
   `vilenkinInvFourier 3 example3PhiHat (basicElem 3 (-2)) = 2 * (omegaCircle 3 : ℂ) / 9`,
   whereas `paperExample3Phi (basicElem 3 (-2)) = (omegaCircle 3 : ℂ) / 9`, and the two differ. -/
theorem erratum3_counterexample :
    let χ₁₅ := dualStepCosetRep 3 2 2 ![0, 2, 1, 0]
    let g₂ : VilenkinGroup 3 := basicElem 3 (-2)
    (∏ ν ∈ Finset.range 5, constructedTreeNode 3 2 2 ![1, 1, 2, 1, 1] (15 / 3 ^ ν) = 0 ∧
      example3PhiHat χ₁₅ = 0 ∧
      paperExample3PhiHat χ₁₅ = 1) ∧
    (vilenkinInvFourier 3 example3PhiHat g₂ = 2 * (omegaCircle 3 : ℂ) / 9 ∧
      paperExample3Phi g₂ = (omegaCircle 3 : ℂ) / 9 ∧
      vilenkinInvFourier 3 example3PhiHat g₂ ≠ paperExample3Phi g₂) := by
  have hχ₁₅_eq : dualStepCosetRep 3 2 2 ![0, 2, 1, 0] =
      rademacherChar 3 (-1) ^ 2 * rademacherChar 3 0 := by
    simp only [dualStepCosetRep_def, rademacherBlockProd_def, Fin.prod_univ_succ,
      Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ]
    have hv : ((![0, 2, 1, 0] : Fin 4 → Fin 3) 0).1 = 0 ∧
        ((![0, 2, 1, 0] : Fin 4 → Fin 3) 1).1 = 2 ∧
        ((![0, 2, 1, 0] : Fin 4 → Fin 3) 2).1 = 1 ∧
        ((![0, 2, 1, 0] : Fin 4 → Fin 3) 3).1 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    simp only [hv, pow_zero, one_mul, mul_one]
    norm_num
  have hg₂_in : basicElem 3 (-2) ∈ (filtrationSubgroup 3 (-2) : Set (VilenkinGroup 3)) :=
    basicElem_mem_filtrationSubgroup 3 (-2)
  have hg₂_not : basicElem 3 (-2) ∉ (filtrationSubgroup 3 (-1) : Set (VilenkinGroup 3)) := by
    intro hm
    have h0 := hm (-2 : ℤ) (by omega)
    let x₂ : VilenkinGroup 3 := basicElem 3 (-2)
    have h1 : x₂ (-2 : ℤ) = (1 : ZMod 3) := by
      have : Fact (1 < 3) := ⟨by decide⟩
      exact basicElem_apply_self 3 (-2 : ℤ)
    change x₂ (-2 : ℤ) = 0 at h0
    rw [h1] at h0
    exact absurd h0 (by decide)
  have hrad_eval :
      charPair 3 (rademacherChar 3 (-2)) (basicElem 3 (-2)) = (omegaCircle 3 : ℂ) ∧
      charPair 3 (rademacherChar 3 (-1)) (basicElem 3 (-2)) = 1 ∧
      charPair 3 (rademacherChar 3 0) (basicElem 3 (-2)) = 1 ∧
      charPair 3 (rademacherChar 3 1) (basicElem 3 (-2)) = 1 := by
    have : Fact (1 < 3) := ⟨by decide⟩
    refine ⟨charPair_rademacherChar_basicElem_self 3 (by decide) (-2), ?_, ?_, ?_⟩
    · rw [charPair_rademacherChar, basicElem_apply_of_ne (p := 3) (by omega), ZMod.val_zero,
        pow_zero]
    · rw [charPair_rademacherChar, basicElem_apply_of_ne (p := 3) (by omega), ZMod.val_zero,
        pow_zero]
    · rw [charPair_rademacherChar, basicElem_apply_of_ne (p := 3) (by omega), ZMod.val_zero,
        pow_zero]
  have hcubic : (1 : ℂ) + (omegaCircle 3 : ℂ) + (omegaCircle 3 : ℂ) ^ 2 = 0 := by
    have hp3 : (omegaCircle 3 : ℂ) ^ 3 = 1 := by
      exact_mod_cast congr_arg Subtype.val (omegaCircle_pow_self 3)
    have hne1 : (omegaCircle 3 : ℂ) ≠ 1 := fun h ↦
      omegaCircle_ne_one (by decide : 1 < 3) (Subtype.ext h)
    have hfac : ((omegaCircle 3 : ℂ) - 1) *
        (1 + (omegaCircle 3 : ℂ) + (omegaCircle 3 : ℂ) ^ 2) = 0 := by
      linear_combination hp3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
  have htrue_g₂ : vilenkinInvFourier 3 example3PhiHat (basicElem 3 (-2)) =
      2 * (omegaCircle 3 : ℂ) / 9 := by
    rw [example3_invFourier_formula, Set.indicator_of_mem hg₂_in]
    simp only [hrad_eval, Pi.one_apply, mul_one, one_pow]
    norm_num
    linear_combination ((1 : ℂ) / 9) * hcubic
  have hpaper_g₂ : paperExample3Phi (basicElem 3 (-2)) = (omegaCircle 3 : ℂ) / 9 := by
    simp only [paperExample3Phi, Set.indicator_of_mem hg₂_in, Set.indicator_of_notMem hg₂_not,
      hrad_eval, Pi.one_apply, mul_one, mul_zero, add_zero]
    norm_num
    linear_combination ((1 : ℂ) / 9) * hcubic
  refine ⟨⟨?_, ?_, ?_⟩, ⟨htrue_g₂, hpaper_g₂, ?_⟩⟩
  · have hsurv := example3_surviving_nodes 15 (Finset.mem_range.mpr (by norm_num))
    by_contra hnz
    have hm15 : (15 : ℕ) ∈ ({0, 1, 4, 14, 43} : Finset ℕ) := hsurv.mp hnz
    revert hm15
    decide
  · simp only [example3PhiHat_def,
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![0, 2, 1, 0] : Fin 4 → Fin 3) ≠ ![0, 0, 0, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![0, 2, 1, 0] : Fin 4 → Fin 3) ≠ ![1, 0, 0, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![0, 2, 1, 0] : Fin 4 → Fin 3) ≠ ![1, 1, 0, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![0, 2, 1, 0] : Fin 4 → Fin 3) ≠ ![2, 1, 1, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![0, 2, 1, 0] : Fin 4 → Fin 3) ≠ ![1, 2, 1, 1])]
    ring
  · have hmem5 : dualStepCosetRep 3 2 2 ![0, 2, 1, 0] ∈
        (fun ψ ↦ ψ * (rademacherChar 3 (-1) ^ 2 * rademacherChar 3 0)) ''
          (dualAnnihilatorSubgroup 3 (-1) : Set (VilenkinDual 3)) :=
      ⟨1, one_mem _, by dsimp only; rw [one_mul, hχ₁₅_eq]⟩
    simp only [paperExample3PhiHat,
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![0, 2, 1, 0] : Fin 4 → Fin 3) ≠ ![0, 0, 0, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![0, 2, 1, 0] : Fin 4 → Fin 3) ≠ ![1, 0, 0, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![0, 2, 1, 0] : Fin 4 → Fin 3) ≠ ![1, 1, 0, 0]),
      indicator_dualStepCoset_rep_of_ne
        (by decide : (![0, 2, 1, 0] : Fin 4 → Fin 3) ≠ ![2, 1, 1, 0]),
      Set.indicator_of_mem hmem5, Pi.one_apply]
    ring
  · rw [htrue_g₂, hpaper_g₂]
    intro hEq
    have hω0 : (omegaCircle 3 : ℂ) = 0 := by linear_combination 9 * hEq
    have hnorm := Circle.norm_coe (omegaCircle 3)
    rw [hω0, norm_zero] at hnorm
    norm_num at hnorm

/-- **Erratum 3 repair**: `example3PhiHat` and `example3_invFourier_formula` replace the fifth
term by the single coset $G_{-2}^\bot r_{-2} r_{-1}^2 r_0 r_1$ ($m = 43$) and
$\frac{1}{9} r_{-2}(x) r_{-1}^2(x) r_0(x) r_1(x) \mathbf{1}_{G_{-2}}(x)$. -/
theorem erratum3_repair (x : VilenkinGroup 3) :
    InDualStepSpace 3 2 2 example3PhiHat ∧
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
            (1 : VilenkinGroup 3 → ℂ) x :=
  ⟨example3_phiHat_mem_inDualStepSpace, example3_invFourier_formula x⟩

end Papers.arxiv_2608_16516
