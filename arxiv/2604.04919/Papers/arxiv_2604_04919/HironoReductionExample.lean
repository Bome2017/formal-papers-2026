module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Mauricio Montes, "Categorical
   Perspectives on Chemical Reaction Networks", arXiv:2604.04919 (v1),
   https://arxiv.org/abs/2604.04919v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04919.Reduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Four-Species Seven-Reaction Hirono Reduction Example

This file formalizes Example `ex:2` (`cat_crn.tex`, lines 784–960, cf. Fig. 2 of Hirono et al.
2021) in Lean with standard Lean axioms.

The network $\Gamma$ has four species $V = \{v_1, v_2, v_3, v_4\}$ (`Fin 4`) and seven reactions
$E = \{e_1, \dots, e_7\}$ (`Fin 7`):
- $e_1$ (`0`): $v_1 \to v_3$,
- $e_2$ (`1`): $v_3 \to v_2$,
- $e_3$ (`2`): $v_2 \to v_1$,
- $e_4$ (`3`): $v_3 \to v_4$,
- $e_5$ (`4`): $v_4 \to v_1$,
- $e_6$ (`5`): $\varnothing \to v_1$,
- $e_7$ (`6`): $v_4 \to \varnothing$.

For the subnetwork $\gamma = (\{v_1, v_2\}, \{e_1, e_2, e_3\})$, we verify output-completeness,
surjectivity of $a_{11}$ and $S_\Gamma$, block compatibility $\ker(a_{11}) \le \ker(a_{21})$ and
$\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$, vanishing buffering index
$\lambda(\gamma) = 0$, the exact $2 \times 4$ Schur complement matrix
$\sigma = a_{22} - a_{21} a_{11}^+ a_{12}$, the rewired reduced CRN `schurReducedCRN` on
$\{v_3, v_4\}$ (rewiring $e_5 : v_4 \to v_1$ to $v_4 \to v_3$ and $e_6 : \varnothing \to v_1$ to
$\varnothing \to v_3$), and the categorical Schur decomposition and Hirono homology reduction
corollaries.

## Main declarations

- `Papers.arxiv_2604_04919.hironoEx2CRN`,
  `Papers.arxiv_2604_04919.hironoEx2Subnetwork`,
  `Papers.arxiv_2604_04919.hironoEx2StoichMatrix`,
  `Papers.arxiv_2604_04919.hironoEx2CRN_stoichMatrix_eq`,
  `Papers.arxiv_2604_04919.fin2EquivEx2VγCompl`,
  `Papers.arxiv_2604_04919.fin4EquivEx2EγCompl`:
  network, buffering subnetwork, $4 \times 7$ stoichiometry matrix, and complement index
  equivalences.
- `Papers.arxiv_2604_04919.isOutputComplete_hironoEx2Subnetwork`,
  `Papers.arxiv_2604_04919.surjective_hironoEx2CRN_stoichFunLin`,
  `Papers.arxiv_2604_04919.surjective_hironoEx2_block₁₁`,
  `Papers.arxiv_2604_04919.hironoEx2_ker_le`,
  `Papers.arxiv_2604_04919.hironoEx2_range_le`,
  `Papers.arxiv_2604_04919.hironoEx2_bufferingIndex_eq_zero`:
  output-completeness, surjectivity, compatibility conditions, and $\lambda(\gamma) = 0$.
- `Papers.arxiv_2604_04919.hironoEx2SchurMatrix`,
  `Papers.arxiv_2604_04919.hironoEx2_schurReducedMatrixEntry_eq`,
  `Papers.arxiv_2604_04919.hironoEx2_schurReducedCRN_reactions`,
  `Papers.arxiv_2604_04919.hironoEx2_catSchur_decomposition`,
  `Papers.arxiv_2604_04919.hironoEx2_homology_reduction`,
  `Papers.arxiv_2604_04919.exists_nontrivial_coker_hirono_homology_reduction`:
  exact $2 \times 4$ Schur complement, rewired reduced reactions, categorical complement,
  homology quotient isomorphisms, and non-surjective nontrivial-cokernel witness.

## Source correspondence

- Chapter 4, Example `ex:2` (`cat_crn.tex`, lines 784–960, `arXiv:2604.04919v1`, cf. Fig. 2 of
  Hirono et al. 2021).
-/

public section

namespace Papers.arxiv_2604_04919

open CategoryTheory

/-- Source map of the 4-species, 7-reaction network `hironoEx2CRN`. -/
@[expose] def hironoEx2Source : Option (Fin 7) → Fin 4 → ℝ
  | none => 0
  | some 0 => Pi.single 0 1
  | some 1 => Pi.single 2 1
  | some 2 => Pi.single 1 1
  | some 3 => Pi.single 2 1
  | some 4 => Pi.single 3 1
  | some 5 => 0
  | some 6 => Pi.single 3 1

/-- Target map of the 4-species, 7-reaction network `hironoEx2CRN`. -/
@[expose] def hironoEx2Target : Option (Fin 7) → Fin 4 → ℝ
  | none => 0
  | some 0 => Pi.single 2 1
  | some 1 => Pi.single 1 1
  | some 2 => Pi.single 0 1
  | some 3 => Pi.single 3 1
  | some 4 => Pi.single 0 1
  | some 5 => Pi.single 0 1
  | some 6 => 0

/-- The 4-species, 7-reaction chemical reaction network of Example `ex:2`. -/
@[expose] def hironoEx2CRN : CRN.{0} where
  V := Fin 4
  E := Fin 7
  s := hironoEx2Source
  t := hironoEx2Target
  s_none := rfl
  t_none := rfl

/-- Finite species instance on `hironoEx2CRN.V`. -/
local instance instFintypeHironoEx2V : Fintype hironoEx2CRN.V :=
  inferInstanceAs (Fintype (Fin 4))

/-- Finite reaction instance on `hironoEx2CRN.E`. -/
local instance instFintypeHironoEx2E : Fintype hironoEx2CRN.E :=
  inferInstanceAs (Fintype (Fin 7))

/-- Explicit $4 \times 7$ stoichiometry matrix of `hironoEx2CRN`, defined via `Matrix.of`. -/
def hironoEx2StoichMatrix : Matrix (Fin 4) (Fin 7) ℝ :=
  Matrix.of fun (i : Fin 4) (j : Fin 7) ↦
    match i.val, j.val with
    | 0, 0 => -1
    | 0, 2 => 1
    | 0, 4 => 1
    | 0, 5 => 1
    | 1, 1 => 1
    | 1, 2 => -1
    | 2, 0 => 1
    | 2, 1 => -1
    | 2, 3 => -1
    | 3, 3 => 1
    | 3, 4 => -1
    | 3, 6 => -1
    | _, _ => 0

/-- The stoichiometry matrix of `hironoEx2CRN` equals `hironoEx2StoichMatrix`. -/
theorem hironoEx2CRN_stoichMatrix_eq : hironoEx2CRN.stoichMatrix = hironoEx2StoichMatrix := by
  ext (i : Fin 4) (j : Fin 7)
  change hironoEx2Target (some j) i - hironoEx2Source (some j) i = hironoEx2StoichMatrix i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hironoEx2Source, hironoEx2Target, hironoEx2StoichMatrix, Pi.single_apply]

/-- The subnetwork $\gamma = (\{v_1, v_2\}, \{e_1, e_2, e_3\})$ of `hironoEx2CRN`. -/
@[expose] def hironoEx2Subnetwork : hironoEx2CRN.Subnetwork where
  Vγ := {v : Fin 4 | v.val < 2}
  Eγ := {e : Fin 7 | e.val < 3}

/-- `hironoEx2Subnetwork` is output-complete. -/
theorem isOutputComplete_hironoEx2Subnetwork : hironoEx2Subnetwork.IsOutputComplete := by
  intro (e : Fin 7) he (v : Fin 4) hv
  have hv' : v.val < 2 := hv
  have he' : ¬ e.val < 3 := he
  change hironoEx2Source (some e) v = 0
  fin_cases e <;> fin_cases v <;>
    first | exact absurd (by decide : _ < 3) he' | exact absurd hv' (by decide) |
      norm_num [hironoEx2Source, Pi.single_apply]

/-- Equivalence `Fin 2 ≃ ↑hironoEx2Subnetwork.Vγ`. -/
private def fin2EquivEx2Vγ : Fin 2 ≃ ↑hironoEx2Subnetwork.Vγ where
  toFun i := ⟨⟨i.val, by omega⟩, i.isLt⟩
  invFun v := ⟨v.1.val, v.2⟩
  left_inv i := by ext; rfl
  right_inv v := by ext; rfl

/-- Equivalence `Fin 3 ≃ ↑hironoEx2Subnetwork.Eγ`. -/
private def fin3EquivEx2Eγ : Fin 3 ≃ ↑hironoEx2Subnetwork.Eγ where
  toFun i := ⟨⟨i.val, by omega⟩, i.isLt⟩
  invFun e := ⟨e.1.val, e.2⟩
  left_inv i := by ext; rfl
  right_inv e := by ext; rfl

/-- Equivalence `Fin 2 ≃ ↑hironoEx2Subnetwork.Vγᶜ`. -/
def fin2EquivEx2VγCompl : Fin 2 ≃ ↑hironoEx2Subnetwork.Vγᶜ where
  toFun i := ⟨⟨i.val + 2, by omega⟩, by change ¬ (i.val + 2 < 2); omega⟩
  invFun v := ⟨v.1.val - 2, by have h := v.2; change ¬ (v.1.val < 2) at h; omega⟩
  left_inv i := by ext; simp
  right_inv := fun ⟨(v : Fin 4), hv⟩ ↦ by
    have hv' : ¬ v.val < 2 := hv
    fin_cases v <;> first | exact absurd (by decide : _ < 2) hv' | rfl

/-- Equivalence `Fin 4 ≃ ↑hironoEx2Subnetwork.Eγᶜ`. -/
def fin4EquivEx2EγCompl : Fin 4 ≃ ↑hironoEx2Subnetwork.Eγᶜ where
  toFun i := ⟨⟨i.val + 3, by omega⟩, by change ¬ (i.val + 3 < 3); omega⟩
  invFun e := ⟨e.1.val - 3, by have h := e.2; change ¬ (e.1.val < 3) at h; omega⟩
  left_inv i := by ext; simp
  right_inv := fun ⟨(e : Fin 7), he⟩ ↦ by
    have he' : ¬ e.val < 3 := he
    fin_cases e <;> first | exact absurd (by decide : _ < 3) he' | rfl

/-- Sum over `↑hironoEx2Subnetwork.Eγ`. -/
private theorem sum_ex2Eγ {inst : Fintype ↑hironoEx2Subnetwork.Eγ}
    (g : ↑hironoEx2Subnetwork.Eγ → ℝ) :
    @Finset.sum _ ℝ _ (@Finset.univ _ inst) g =
      g (fin3EquivEx2Eγ 0) + g (fin3EquivEx2Eγ 1) + g (fin3EquivEx2Eγ 2) := by
  let _ := inst
  rw [← fin3EquivEx2Eγ.sum_comp, Fin.sum_univ_three]

/-- Sum over `↑hironoEx2Subnetwork.Eγᶜ`. -/
private theorem sum_ex2EγCompl {inst : Fintype ↑hironoEx2Subnetwork.Eγᶜ}
    (g : ↑hironoEx2Subnetwork.Eγᶜ → ℝ) :
    @Finset.sum _ ℝ _ (@Finset.univ _ inst) g =
      g (fin4EquivEx2EγCompl 0) + g (fin4EquivEx2EγCompl 1) +
        g (fin4EquivEx2EγCompl 2) + g (fin4EquivEx2EγCompl 3) := by
  let _ := inst
  rw [← fin4EquivEx2EγCompl.sum_comp, Fin.sum_univ_four]

/-- `hironoEx2CRN.stoichFunLin` is surjective. -/
theorem surjective_hironoEx2CRN_stoichFunLin :
    Function.Surjective hironoEx2CRN.stoichFunLin := by
  intro y
  let r : hironoEx2CRN.E → ℝ := fun (j : Fin 7) ↦
    match j with
    | 0 => y (2 : Fin 4) + y (1 : Fin 4)
    | 1 => y (1 : Fin 4)
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => y (0 : Fin 4) + y (1 : Fin 4) + y (2 : Fin 4)
    | 6 => -y (3 : Fin 4)
  refine ⟨r, funext fun (v : Fin 4) ↦ ?_⟩
  have huniv : hironoEx2CRN.stoichFunLin r v =
      ∑ a : Fin 7, hironoEx2CRN.stoichMatrix v a * r a := by
    change ∑ a : hironoEx2CRN.E, hironoEx2CRN.stoichMatrix v a * r a = _
    exact Finset.sum_equiv (Equiv.refl (Fin 7))
      (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩) (fun _ _ ↦ rfl)
  rw [huniv, hironoEx2CRN_stoichMatrix_eq, Fin.sum_univ_seven]
  fin_cases v
  · change (-1 : ℝ) * (y (2 : Fin 4) + y (1 : Fin 4)) + 0 * y (1 : Fin 4) + 1 * 0 + 0 * 0 +
      1 * 0 + 1 * (y (0 : Fin 4) + y (1 : Fin 4) + y (2 : Fin 4)) + 0 * (-y (3 : Fin 4)) =
      y (0 : Fin 4)
    ring
  · change (0 : ℝ) * (y (2 : Fin 4) + y (1 : Fin 4)) + 1 * y (1 : Fin 4) + (-1) * 0 + 0 * 0 +
      0 * 0 + 0 * (y (0 : Fin 4) + y (1 : Fin 4) + y (2 : Fin 4)) + 0 * (-y (3 : Fin 4)) =
      y (1 : Fin 4)
    ring
  · change (1 : ℝ) * (y (2 : Fin 4) + y (1 : Fin 4)) + (-1) * y (1 : Fin 4) + 0 * 0 + (-1) * 0 +
      0 * 0 + 0 * (y (0 : Fin 4) + y (1 : Fin 4) + y (2 : Fin 4)) + 0 * (-y (3 : Fin 4)) =
      y (2 : Fin 4)
    ring
  · change (0 : ℝ) * (y (2 : Fin 4) + y (1 : Fin 4)) + 0 * y (1 : Fin 4) + 0 * 0 + 1 * 0 +
      (-1) * 0 + 0 * (y (0 : Fin 4) + y (1 : Fin 4) + y (2 : Fin 4)) + (-1) * (-y (3 : Fin 4)) =
      y (3 : Fin 4)
    ring

/-- The internal block $a_{11} : C_1^{\mathrm{int}} \to C_0^{\mathrm{int}}$ is surjective. -/
theorem surjective_hironoEx2_block₁₁ :
    Function.Surjective (subnetworkBlock₁₁ hironoEx2CRN hironoEx2Subnetwork) := by
  classical
  intro y
  let x : C₁int hironoEx2CRN hironoEx2Subnetwork :=
    WithLp.toLp 2 fun e : ↑hironoEx2Subnetwork.Eγ ↦
      if e.1.val = 0 then -y.ofLp (fin2EquivEx2Vγ 0)
      else if e.1.val = 1 then y.ofLp (fin2EquivEx2Vγ 1)
      else 0
  refine ⟨x, ?_⟩
  ext v
  rw [subnetworkBlock₁₁_apply_sum, sum_ex2Eγ]
  rcases v with ⟨(v : Fin 4), hv⟩
  have hv' : v.val < 2 := hv
  fin_cases v <;> try exact absurd hv' (by decide)
  · have h0 : hironoEx2CRN.stoichMatrix (0 : Fin 4) (0 : Fin 7) = -1 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    have h1 : hironoEx2CRN.stoichMatrix (0 : Fin 4) (1 : Fin 7) = 0 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    have h2 : hironoEx2CRN.stoichMatrix (0 : Fin 4) (2 : Fin 7) = 1 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    change hironoEx2CRN.stoichMatrix (0 : Fin 4) (0 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 0) +
        hironoEx2CRN.stoichMatrix (0 : Fin 4) (1 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 1) +
        hironoEx2CRN.stoichMatrix (0 : Fin 4) (2 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 2) =
      y.ofLp (fin2EquivEx2Vγ 0)
    rw [h0, h1, h2]
    change (-1 : ℝ) * (-y.ofLp (fin2EquivEx2Vγ 0)) + 0 * y.ofLp (fin2EquivEx2Vγ 1) + 1 * 0 =
      y.ofLp (fin2EquivEx2Vγ 0)
    ring
  · have h0 : hironoEx2CRN.stoichMatrix (1 : Fin 4) (0 : Fin 7) = 0 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    have h1 : hironoEx2CRN.stoichMatrix (1 : Fin 4) (1 : Fin 7) = 1 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    have h2 : hironoEx2CRN.stoichMatrix (1 : Fin 4) (2 : Fin 7) = -1 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    change hironoEx2CRN.stoichMatrix (1 : Fin 4) (0 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 0) +
        hironoEx2CRN.stoichMatrix (1 : Fin 4) (1 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 1) +
        hironoEx2CRN.stoichMatrix (1 : Fin 4) (2 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 2) =
      y.ofLp (fin2EquivEx2Vγ 1)
    rw [h0, h1, h2]
    change (0 : ℝ) * (-y.ofLp (fin2EquivEx2Vγ 0)) + 1 * y.ofLp (fin2EquivEx2Vγ 1) + (-1) * 0 =
      y.ofLp (fin2EquivEx2Vγ 1)
    ring

/-- Any $x \in \ker(a_{11})$ has equal internal reaction rates $x(e_1) = x(e_2) = x(e_3)$, hence
lies in $\ker(a_{21})$. -/
theorem hironoEx2_ker_le :
    LinearMap.ker (subnetworkBlock₁₁ hironoEx2CRN hironoEx2Subnetwork) ≤
      LinearMap.ker (subnetworkBlock₂₁ hironoEx2CRN hironoEx2Subnetwork) := by
  classical
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hrow0 := congrFun (congrArg WithLp.ofLp hx) (fin2EquivEx2Vγ 0)
  have hrow1 := congrFun (congrArg WithLp.ofLp hx) (fin2EquivEx2Vγ 1)
  rw [subnetworkBlock₁₁_apply_sum, sum_ex2Eγ] at hrow0 hrow1
  have hm00 : hironoEx2CRN.stoichMatrix (0 : Fin 4) (0 : Fin 7) = -1 := by
    rw [hironoEx2CRN_stoichMatrix_eq]; rfl
  have hm01 : hironoEx2CRN.stoichMatrix (0 : Fin 4) (1 : Fin 7) = 0 := by
    rw [hironoEx2CRN_stoichMatrix_eq]; rfl
  have hm02 : hironoEx2CRN.stoichMatrix (0 : Fin 4) (2 : Fin 7) = 1 := by
    rw [hironoEx2CRN_stoichMatrix_eq]; rfl
  have hm10 : hironoEx2CRN.stoichMatrix (1 : Fin 4) (0 : Fin 7) = 0 := by
    rw [hironoEx2CRN_stoichMatrix_eq]; rfl
  have hm11 : hironoEx2CRN.stoichMatrix (1 : Fin 4) (1 : Fin 7) = 1 := by
    rw [hironoEx2CRN_stoichMatrix_eq]; rfl
  have hm12 : hironoEx2CRN.stoichMatrix (1 : Fin 4) (2 : Fin 7) = -1 := by
    rw [hironoEx2CRN_stoichMatrix_eq]; rfl
  change hironoEx2CRN.stoichMatrix (0 : Fin 4) (0 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 0) +
      hironoEx2CRN.stoichMatrix (0 : Fin 4) (1 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 1) +
      hironoEx2CRN.stoichMatrix (0 : Fin 4) (2 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 2) = 0 at hrow0
  change hironoEx2CRN.stoichMatrix (1 : Fin 4) (0 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 0) +
      hironoEx2CRN.stoichMatrix (1 : Fin 4) (1 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 1) +
      hironoEx2CRN.stoichMatrix (1 : Fin 4) (2 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 2) = 0 at hrow1
  rw [hm00, hm01, hm02] at hrow0
  rw [hm10, hm11, hm12] at hrow1
  have he01 : x.ofLp (fin3EquivEx2Eγ 0) = x.ofLp (fin3EquivEx2Eγ 1) := by linarith
  ext v
  rw [subnetworkBlock₂₁_apply_sum, sum_ex2Eγ]
  rcases v with ⟨(v : Fin 4), hv⟩
  have hv' : ¬ v.val < 2 := hv
  fin_cases v <;> try exact absurd (by decide : _ < 2) hv'
  · have hm20 : hironoEx2CRN.stoichMatrix (2 : Fin 4) (0 : Fin 7) = 1 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    have hm21 : hironoEx2CRN.stoichMatrix (2 : Fin 4) (1 : Fin 7) = -1 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    have hm22 : hironoEx2CRN.stoichMatrix (2 : Fin 4) (2 : Fin 7) = 0 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    change hironoEx2CRN.stoichMatrix (2 : Fin 4) (0 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 0) +
        hironoEx2CRN.stoichMatrix (2 : Fin 4) (1 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 1) +
        hironoEx2CRN.stoichMatrix (2 : Fin 4) (2 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 2) = 0
    rw [hm20, hm21, hm22, he01]; ring
  · have hm30 : hironoEx2CRN.stoichMatrix (3 : Fin 4) (0 : Fin 7) = 0 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    have hm31 : hironoEx2CRN.stoichMatrix (3 : Fin 4) (1 : Fin 7) = 0 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    have hm32 : hironoEx2CRN.stoichMatrix (3 : Fin 4) (2 : Fin 7) = 0 := by
      rw [hironoEx2CRN_stoichMatrix_eq]; rfl
    change hironoEx2CRN.stoichMatrix (3 : Fin 4) (0 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 0) +
        hironoEx2CRN.stoichMatrix (3 : Fin 4) (1 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 1) +
        hironoEx2CRN.stoichMatrix (3 : Fin 4) (2 : Fin 7) * x.ofLp (fin3EquivEx2Eγ 2) = 0
    rw [hm30, hm31, hm32]; ring

/-- Compatibility condition $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$ holds for
`hironoEx2Subnetwork`. -/
theorem hironoEx2_range_le :
    LinearMap.range (subnetworkBlock₁₂ hironoEx2CRN hironoEx2Subnetwork) ≤
      LinearMap.range (subnetworkBlock₁₁ hironoEx2CRN hironoEx2Subnetwork) :=
  (bufferingIndex_eq_zero_iff_ker_le_of_surjective hironoEx2CRN hironoEx2Subnetwork
    surjective_hironoEx2_block₁₁ surjective_hironoEx2CRN_stoichFunLin).1

/-- In `hironoEx2CRN`, `hironoEx2Subnetwork` has buffering index $\lambda(\gamma) = 0$. -/
theorem hironoEx2_bufferingIndex_eq_zero :
    bufferingIndex hironoEx2CRN hironoEx2Subnetwork = 0 :=
  ((bufferingIndex_eq_zero_iff_ker_le_of_surjective hironoEx2CRN hironoEx2Subnetwork
    surjective_hironoEx2_block₁₁ surjective_hironoEx2CRN_stoichFunLin).2.2).mpr hironoEx2_ker_le

/-- Explicit $2 \times 4$ Schur complement matrix
$\begin{bmatrix} -1 & 1 & 1 & 0 \\ 1 & -1 & 0 & -1 \end{bmatrix}$ for Example `ex:2`. -/
def hironoEx2SchurMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 4) ↦
    match i.val, j.val with
    | 0, 0 => -1
    | 0, 1 => 1
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => -1
    | 1, 3 => -1
    | _, _ => 0

/-- Evaluation of `CRN.diracVec` on `↑hironoEx2Subnetwork.Eγᶜ`. -/
private theorem diracVec_ex2EγCompl_apply (a b : ↑hironoEx2Subnetwork.Eγᶜ) :
    CRN.diracVec a b = if b.1.val = a.1.val then 1 else 0 := by
  by_cases h : b.1.val = a.1.val
  · have hab : b = a := Subtype.ext (Fin.ext h)
    subst hab; simp
  · simp only [h, ↓reduceIte]
    exact CRN.diracVec_of_ne (fun hab ↦ h (congrArg (fun z ↦ z.1.val) hab))

/-- Every entry of `schurReducedMatrixEntry hironoEx2CRN hironoEx2Subnetwork` matches
`hironoEx2SchurMatrix`. -/
theorem hironoEx2_schurReducedMatrixEntry_eq (i : Fin 2) (j : Fin 4) :
    schurReducedMatrixEntry hironoEx2CRN hironoEx2Subnetwork (fin2EquivEx2VγCompl i)
      (fin4EquivEx2EγCompl j) = hironoEx2SchurMatrix i j := by
  classical
  rw [schurReducedMatrixEntry_def, subnetworkSchurComplement_eq_moorePenrose,
    moorePenroseSchurComplement_eq_relational _ _ _ _ hironoEx2_ker_le hironoEx2_range_le]
  let x : C₁ext hironoEx2CRN hironoEx2Subnetwork :=
    WithLp.toLp 2 (CRN.diracVec (V := ↑hironoEx2Subnetwork.Eγᶜ) (fin4EquivEx2EγCompl j))
  let c : ℝ := if j.val = 1 ∨ j.val = 2 then -1 else 0
  let y : C₁int hironoEx2CRN hironoEx2Subnetwork :=
    WithLp.toLp 2 fun e : ↑hironoEx2Subnetwork.Eγ ↦ if e.1.val = 0 then c else 0
  have hlift : subnetworkBlock₁₁ hironoEx2CRN hironoEx2Subnetwork y =
      subnetworkBlock₁₂ hironoEx2CRN hironoEx2Subnetwork x := by
    ext ⟨(v : Fin 4), hv⟩
    have hv' : v.val < 2 := hv
    rw [subnetworkBlock₁₁_apply_sum, subnetworkBlock₁₂_apply_sum, sum_ex2Eγ, sum_ex2EγCompl]
    fin_cases v <;> try exact absurd hv' (by decide)
    · fin_cases j <;>
        norm_num [x, y, c, hironoEx2CRN_stoichMatrix_eq, hironoEx2StoichMatrix,
          fin3EquivEx2Eγ, fin4EquivEx2EγCompl, diracVec_ex2EγCompl_apply]
    · fin_cases j <;>
        norm_num [x, y, c, hironoEx2CRN_stoichMatrix_eq, hironoEx2StoichMatrix,
          fin3EquivEx2Eγ, fin4EquivEx2EγCompl, diracVec_ex2EγCompl_apply]
  rw [relationalSchurComplement_apply_of_eq _ _ _ _ hironoEx2_ker_le hironoEx2_range_le hlift,
    WithLp.ofLp_sub, Pi.sub_apply, subnetworkBlock₂₂_apply_sum, subnetworkBlock₂₁_apply_sum,
    sum_ex2EγCompl, sum_ex2Eγ]
  fin_cases i <;> fin_cases j <;>
    norm_num [x, y, c, hironoEx2CRN_stoichMatrix_eq, hironoEx2StoichMatrix, hironoEx2SchurMatrix,
      fin2EquivEx2VγCompl, fin3EquivEx2Eγ, fin4EquivEx2EγCompl, diracVec_ex2EγCompl_apply]

/-- The Schur-reduced CRN of `hironoEx2CRN` along `hironoEx2Subnetwork` has the exact four
surviving/rewired reactions on $\{v_3, v_4\}$:
- $e'_4 : v_3 \to v_4$ (unchanged),
- $e'_5 : v_4 \to v_3$ (rewired from $v_4 \to v_1$),
- $e'_6 : \varnothing \to v_3$ (rewired from $\varnothing \to v_1$),
- $e'_7 : v_4 \to \varnothing$ (unchanged). -/
theorem hironoEx2_schurReducedCRN_reactions :
    let Γ' := schurReducedCRN hironoEx2CRN hironoEx2Subnetwork
    let v₃ := fin2EquivEx2VγCompl 0
    let v₄ := fin2EquivEx2VγCompl 1
    let e₄ := fin4EquivEx2EγCompl 0
    let e₅ := fin4EquivEx2EγCompl 1
    let e₆ := fin4EquivEx2EγCompl 2
    let e₇ := fin4EquivEx2EγCompl 3
    (Γ'.s (some e₄) v₃ = 1 ∧ Γ'.s (some e₄) v₄ = 0 ∧
      Γ'.t (some e₄) v₃ = 0 ∧ Γ'.t (some e₄) v₄ = 1) ∧
    (Γ'.s (some e₅) v₃ = 0 ∧ Γ'.s (some e₅) v₄ = 1 ∧
      Γ'.t (some e₅) v₃ = 1 ∧ Γ'.t (some e₅) v₄ = 0) ∧
    (Γ'.s (some e₆) v₃ = 0 ∧ Γ'.s (some e₆) v₄ = 0 ∧
      Γ'.t (some e₆) v₃ = 1 ∧ Γ'.t (some e₆) v₄ = 0) ∧
    (Γ'.s (some e₇) v₃ = 0 ∧ Γ'.s (some e₇) v₄ = 1 ∧
      Γ'.t (some e₇) v₃ = 0 ∧ Γ'.t (some e₇) v₄ = 0) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    first
    | exact (schurReducedCRN_s _ _ (some _) _).trans (by
        rw [Option.elim_some, hironoEx2_schurReducedMatrixEntry_eq]
        norm_num [hironoEx2SchurMatrix])
    | exact (schurReducedCRN_t _ _ (some _) _).trans (by
        rw [Option.elim_some, hironoEx2_schurReducedMatrixEntry_eq]
        norm_num [hironoEx2SchurMatrix])

/-- Categorical Schur complement decomposition and reduced stoichiometric arrow for Example
`ex:2`. -/
theorem hironoEx2_catSchur_decomposition :
    Nonempty (stoichArrowFunctor.obj hironoEx2CRN ≅
        arrowDirectSum (subnetworkBlock₁₁ hironoEx2CRN hironoEx2Subnetwork)
          (subnetworkSchurComplement hironoEx2CRN hironoEx2Subnetwork)) ∧
      Nonempty (stoichFunctor.obj hironoEx2CRN ≅ arrowToQuiverRep.obj
        (arrowDirectSum (subnetworkBlock₁₁ hironoEx2CRN hironoEx2Subnetwork)
          (subnetworkSchurComplement hironoEx2CRN hironoEx2Subnetwork))) ∧
      Nonempty (stoichArrowFunctor.obj (schurReducedCRN hironoEx2CRN hironoEx2Subnetwork) ≅
        arrowOfLin (subnetworkSchurComplement hironoEx2CRN hironoEx2Subnetwork)) ∧
      Nonempty (CRN.StoichReductionMorphism hironoEx2Subnetwork
        (schurReducedCRN hironoEx2CRN hironoEx2Subnetwork)) :=
  catSchur_of_surjective_of_bufferingIndex_eq_zero hironoEx2CRN hironoEx2Subnetwork
    surjective_hironoEx2_block₁₁ hironoEx2_bufferingIndex_eq_zero

/-- Hirono homology reduction isomorphisms for Example `ex:2`. -/
theorem hironoEx2_homology_reduction :
    ∃ (hker : LinearMap.ker (subnetworkBlock₁₁ hironoEx2CRN hironoEx2Subnetwork) ≤
        LinearMap.ker (subnetworkBlock₂₁ hironoEx2CRN hironoEx2Subnetwork))
      (hrange : LinearMap.range (subnetworkBlock₁₂ hironoEx2CRN hironoEx2Subnetwork) ≤
        LinearMap.range (subnetworkBlock₁₁ hironoEx2CRN hironoEx2Subnetwork)),
      Nonempty ((LinearMap.ker hironoEx2CRN.stoichLin ⧸
        kerStoichSubnetworkSubmodule hironoEx2CRN hironoEx2Subnetwork hker) ≃ₗ[ℝ]
        LinearMap.ker (schurReducedCRN hironoEx2CRN hironoEx2Subnetwork).stoichLin) ∧
      Nonempty ((((hironoEx2CRN.V → ℝ) ⧸ LinearMap.range hironoEx2CRN.stoichLin) ⧸
        cokerStoichSubnetworkSubmodule hironoEx2CRN hironoEx2Subnetwork hker hrange) ≃ₗ[ℝ]
        (((schurReducedCRN hironoEx2CRN hironoEx2Subnetwork).V → ℝ) ⧸
          LinearMap.range (schurReducedCRN hironoEx2CRN hironoEx2Subnetwork).stoichLin)) :=
  hirono_homology_reduction_of_surjective_of_bufferingIndex_eq_zero hironoEx2CRN hironoEx2Subnetwork
    surjective_hironoEx2_block₁₁ hironoEx2_bufferingIndex_eq_zero

/-- Non-trivial witness showing that
`hirono_homology_reduction_of_surjective_of_bufferingIndex_eq_zero` applies outside the
surjective-$S_\Gamma$ regime with a nontrivial $1$-dimensional conserved moiety
($\mathrm{coker}\,S_\Gamma \simeq \mathrm{coker}\,S_{\Gamma'} \simeq \mathbb{R}$, not $0 \simeq 0$),
realized by $e_0 : v_0 \to \varnothing$ on $\{v_0, v_1\}$ with internal subnetwork
$\gamma = (\{v_0\}, \{e_0\})$. -/
theorem exists_nontrivial_coker_hirono_homology_reduction :
    ∃ (Γ : CRN.{0}) (_ : Fintype Γ.V) (_ : Fintype Γ.E) (γ : Γ.Subnetwork),
      ¬ Function.Surjective Γ.stoichFunLin ∧
      Function.Surjective (subnetworkBlock₁₁ Γ γ) ∧
      bufferingIndex Γ γ = 0 ∧
      Module.finrank ℝ ((Γ.V → ℝ) ⧸ LinearMap.range Γ.stoichLin) = 1 ∧
      Module.finrank ℝ
        (((schurReducedCRN Γ γ).V → ℝ) ⧸ LinearMap.range (schurReducedCRN Γ γ).stoichLin) = 1 ∧
      (∃ (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤
            LinearMap.ker (subnetworkBlock₂₁ Γ γ))
          (hrange : LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤
            LinearMap.range (subnetworkBlock₁₁ Γ γ)),
          Nonempty ((LinearMap.ker Γ.stoichLin ⧸
            kerStoichSubnetworkSubmodule Γ γ hker) ≃ₗ[ℝ]
            LinearMap.ker (schurReducedCRN Γ γ).stoichLin) ∧
          Nonempty ((((Γ.V → ℝ) ⧸ LinearMap.range Γ.stoichLin) ⧸
            cokerStoichSubnetworkSubmodule Γ γ hker hrange) ≃ₗ[ℝ]
            (((schurReducedCRN Γ γ).V → ℝ) ⧸
              LinearMap.range (schurReducedCRN Γ γ).stoichLin))) := by
  let Γ : CRN.{0} :=
    { V := Fin 2, E := Fin 1,
      s := fun o ↦ o.elim 0 fun _ ↦ Pi.single (0 : Fin 2) (1 : ℝ),
      t := 0, s_none := rfl, t_none := rfl }
  let instV : Fintype Γ.V := inferInstanceAs (Fintype (Fin 2))
  let instE : Fintype Γ.E := inferInstanceAs (Fintype (Fin 1))
  let γ : Γ.Subnetwork := ⟨{(0 : Fin 2)}, {(0 : Fin 1)}⟩
  have hm00 : Γ.stoichMatrix (0 : Fin 2) (0 : Fin 1) = -1 := by
    change (0 : ℝ) - (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) (0 : Fin 2) = -1
    simp
  have hm10 : Γ.stoichMatrix (1 : Fin 2) (0 : Fin 1) = 0 := by
    change (0 : ℝ) - (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) (1 : Fin 2) = 0
    simp
  let eVγ : Fin 1 ≃ ↑γ.Vγ :=
    { toFun := fun _ ↦ ⟨(0 : Fin 2), Set.mem_singleton _⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hv).symm }
  let eEγ : Fin 1 ≃ ↑γ.Eγ :=
    { toFun := fun _ ↦ ⟨(0 : Fin 1), Set.mem_singleton _⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨e, he⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp he).symm }
  have h1_notMem : (1 : Fin 2) ∉ γ.Vγ := fun h ↦
    absurd (Set.mem_singleton_iff.mp h) (by decide)
  let eVγc : Fin 1 ≃ ↑γ.Vγᶜ :=
    { toFun := fun _ ↦ ⟨(1 : Fin 2), h1_notMem⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨(v : Fin 2), hv⟩ ↦ by
        fin_cases v
        · exact absurd (Set.mem_singleton (0 : Fin 2)) hv
        · rfl }
  have hEγc_empty : IsEmpty ↑γ.Eγᶜ :=
    ⟨fun ⟨(e : Fin 1), he⟩ ↦ by
      fin_cases e
      exact he (Set.mem_singleton (0 : Fin 1))⟩
  have hnotSurj : ¬ Function.Surjective Γ.stoichFunLin := by
    intro hsurj
    obtain ⟨r, hr⟩ := hsurj (Pi.single (1 : Fin 2) (1 : ℝ))
    have h1 := congrFun hr (1 : Fin 2)
    rw [CRN.stoichFunLin_apply] at h1
    have huniv : ∑ a : Γ.E, Γ.stoichMatrix (1 : Fin 2) a * r a =
        Γ.stoichMatrix (1 : Fin 2) (0 : Fin 1) * r (0 : Fin 1) := by
      change ∑ a : Fin 1, Γ.stoichMatrix (1 : Fin 2) a * r a = _
      exact Fin.sum_univ_one _
    rw [huniv, hm10, zero_mul, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have ha₁₁ : Function.Surjective (subnetworkBlock₁₁ Γ γ) := by
    classical
    intro y
    let x : C₁int Γ γ := WithLp.toLp 2 fun _ : ↑γ.Eγ ↦ -y.ofLp (eVγ 0)
    refine ⟨x, ?_⟩
    ext ⟨(v : Fin 2), hv⟩
    rw [subnetworkBlock₁₁_apply_sum]
    have hv0 : v = 0 := Set.mem_singleton_iff.mp hv
    subst hv0
    have hsum : ∑ e : ↑γ.Eγ, Γ.stoichMatrix (0 : Fin 2) e.1 * x.ofLp e =
        Γ.stoichMatrix (0 : Fin 2) (0 : Fin 1) * x.ofLp (eEγ 0) := by
      rw [← eEγ.sum_comp, Fin.sum_univ_one]
      rfl
    rw [hsum, hm00]
    have hsub : (⟨(0 : Fin 2), hv⟩ : ↑γ.Vγ) = eVγ 0 := rfl
    change (-1 : ℝ) * (-y.ofLp (eVγ 0)) = y.ofLp ⟨(0 : Fin 2), hv⟩
    rw [hsub]
    ring
  have htrans : ∀ y : Γ.V → ℝ, stoichTransposeLin Γ y (0 : Fin 1) = -y (0 : Fin 2) := by
    intro y
    rw [stoichTransposeLin_apply]
    have huniv : ∑ v : Γ.V, Γ.stoichMatrix v (0 : Fin 1) * y v =
        Γ.stoichMatrix (0 : Fin 2) (0 : Fin 1) * y (0 : Fin 2) +
          Γ.stoichMatrix (1 : Fin 2) (0 : Fin 1) * y (1 : Fin 2) := by
      change ∑ v : Fin 2, Γ.stoichMatrix v (0 : Fin 1) * y v = _
      exact Fin.sum_univ_two _
    rw [huniv, hm00, hm10]
    ring
  have hsupp : supportedKer Γ γ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro r hr
    rw [mem_supportedKer] at hr
    have h0 := congrFun hr.1 (0 : Fin 2)
    rw [CRN.stoichFunLin_apply] at h0
    have huniv : ∑ a : Γ.E, Γ.stoichMatrix (0 : Fin 2) a * r a =
        Γ.stoichMatrix (0 : Fin 2) (0 : Fin 1) * r (0 : Fin 1) := by
      change ∑ a : Fin 1, Γ.stoichMatrix (0 : Fin 2) a * r a = _
      exact Fin.sum_univ_one _
    rw [huniv, hm00, Pi.zero_apply] at h0
    have hr0 : r (0 : Fin 1) = 0 := by linarith
    ext (a : Fin 1)
    fin_cases a
    exact hr0
  have hproj : projectedCoker Γ γ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rw [mem_projectedCoker] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hy0 : y (0 : Fin 2) = 0 := by
      have h0 := congrFun hy (0 : Fin 1)
      rw [htrans y, Pi.zero_apply, neg_eq_zero] at h0
      exact h0
    ext ⟨v, hv⟩
    have hv0 : v = 0 := Set.mem_singleton_iff.mp hv
    subst hv0
    exact hy0
  have hcardV : Nat.card γ.Vγ = 1 := by
    change Nat.card ({(0 : Fin 2)} : Set (Fin 2)) = 1
    simp
  have hcardE : Nat.card γ.Eγ = 1 := by
    change Nat.card ({(0 : Fin 1)} : Set (Fin 1)) = 1
    simp
  have hbuf : bufferingIndex Γ γ = 0 := by
    rw [bufferingIndex_def, hcardV, hcardE, hsupp, hproj]
    simp
  have hcokerS :
      Module.finrank ℝ ((Γ.V → ℝ) ⧸ LinearMap.range Γ.stoichLin) = 1 := by
    rw [← range_stoichFunLin_eq_range_stoichLin Γ,
      ← finrank_ker_stoichTransposeLin_eq_finrank_coker Γ]
    let eKer : LinearMap.ker (stoichTransposeLin Γ) ≃ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ y.1 (1 : Fin 2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨fun (v : Fin 2) ↦ if v = 0 then 0 else c, by
          rw [LinearMap.mem_ker]
          ext (e : Fin 1)
          have he0 : e = 0 := Subsingleton.elim e 0
          subst he0
          rw [htrans]
          simp⟩
        left_inv := fun ⟨y, hy⟩ ↦ by
          have hy0 : y (0 : Fin 2) = 0 := by
            have h0 := congrFun (LinearMap.mem_ker.mp hy) (0 : Fin 1)
            rw [htrans y, Pi.zero_apply, neg_eq_zero] at h0
            exact h0
          apply Subtype.ext
          funext (v : Fin 2)
          match v with
          | 0 => simp [hy0]
          | 1 => rfl
        right_inv := fun c ↦ by
          change (if (1 : Fin 2) = 0 then 0 else c) = c
          split_ifs with h
          · exact absurd h (by decide)
          · rfl }
    exact eKer.finrank_eq.trans (Module.finrank_self ℝ)
  have hcokerS' :
      Module.finrank ℝ
        (((schurReducedCRN Γ γ).V → ℝ) ⧸ LinearMap.range (schurReducedCRN Γ γ).stoichLin) =
        1 := by
    have hrangeS' : LinearMap.range (schurReducedCRN Γ γ).stoichLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      have hx0 : x = 0 := Finsupp.ext fun e ↦ hEγc_empty.elim e
      rw [hx0, map_zero]
    let _ : Fintype (schurReducedCRN Γ γ).V := Fintype.ofEquiv (Fin 1) eVγc
    rw [(Submodule.quotEquivOfEqBot _ hrangeS').finrank_eq, Module.finrank_pi,
      Fintype.card_eq_nat_card]
    exact (Nat.card_congr eVγc.symm).trans (Nat.card_fin 1)
  exact ⟨Γ, instV, instE, γ, hnotSurj, ha₁₁, hbuf, hcokerS, hcokerS',
    hirono_homology_reduction_of_surjective_of_bufferingIndex_eq_zero Γ γ ha₁₁ hbuf⟩

end Papers.arxiv_2604_04919
