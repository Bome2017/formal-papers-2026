module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: GunSik Min, Youshin Chung, Yujin Kang, Jun
   Heo, "Defect-Adaptive Lattice Surgery on Irregular Boundary Surface-Code Patches",
   arXiv:2604.25524, https://arxiv.org/abs/2604.25524. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25524.Algorithm

import Mathlib.Data.Fintype.Card

/-!
# Three-Defect Seam-Boundary Worked Example and Joint Non-Vacuity Witnesses

Coordinate-level formalization of Section 3.5 (`\label{sec:worked_output}`, `main.tex:402-426`)
and Appendix B (`\label{app:a47a57b41_example}`, `main.tex:658-876`) of
"Defect-Adaptive Lattice Surgery on Irregular Boundary Surface-Code Patches" (`arXiv:2604.25524`),
together with intended-domain joint non-vacuity and failure-semantics witnesses on a two-patch
`[[8, 2, 2]]` surface code.

## Main definitions

* `Papers.arxiv_2604_25524.SeamQubit`: the 21 data qubits appearing in the distance-7 seam
  neighborhood of Appendix B (18 active + 3 defective qubits `D = {A47, A57, B41}`).
* `Papers.arxiv_2604_25524.threeDefectGrammar` and
  `Papers.arxiv_2604_25524.standardThreeDefectGrammar`: the proposed (with fused seam
  super-check $\tilde{e}_{23}$) and standard baseline (without $\tilde{e}_{23}$) seam grammars
  for the Appendix B worked example.
* `Papers.arxiv_2604_25524.twoPatchSurfaceCode`, `Papers.arxiv_2604_25524.twoPatchMergeGrammar`,
  and `Papers.arxiv_2604_25524.twoPatchBrokenGrammar`: a concrete `[[8, 2, 2]]` two-patch
  surface-code merge instance with nontrivial separated stabilizers ($\bm{\gamma} \neq 0$),
  nontrivial gauge inference, explicit nonzero quantum eigenstate witness, and a separated
  valid-patch parity-synthesis failure instance.

## Main results

* `Papers.arxiv_2604_25524.fused_seam_row_eq` (`\label{eq:fused_seam_row}`, `main.tex:704-714`)
  and `Papers.arxiv_2604_25524.reduced_Z_cluster_eq` (`\label{eq:reduced_Z_cluster}`,
  `main.tex:719-730`): exact binary-support cancellation of the defective qubits
  `D = {A47, A57, B41}` in $\tilde{e}_{23}$ and $S_Z^{\mathrm{red}}$.
* `Papers.arxiv_2604_25524.threeDefect_admissibility`: explicit verification of Eqs. (25)–(28)
  (`main.tex:734-749`), even overlap cardinality `6`, and Pauli commutation.
* `Papers.arxiv_2604_25524.threeDefect_synthesis_and_execution`: exact verification of
  Eqs. (29)–(46) (`main.tex:757-872`), unique selector $\bm{\alpha} = (1,1,1)^\top$, gauge
  decomposition $\tilde{e}_{23} = g_1 g_2 g_3 g_4$, raw selector $\bm{\beta} = (1,1,1,1,1,1)^\top$,
  executable parity rule, and Algorithm 1 execution.
* `Papers.arxiv_2604_25524.standardThreeDefect_fails_synthesis`: strict separation showing that
  the standard seam family `{e_1, e_4}` fails synthesis while the proposed grammar succeeds.
* `Papers.arxiv_2604_25524.twoPatch_joint_nonvacuity` and
  `Papers.arxiv_2604_25524.twoPatch_valid_patch_synthesis_failure`: unconditional non-degenerate
  joint-hypothesis witnesses for Theorem 1, Pauli-frame eigenvalue extraction, Algorithm 1, and
  Table 2's failure-layer separation.

## Source correspondence

* `main.tex`, Section 3.5 (`main.tex:402-426`), Table 1–2
  (`main.tex:438-472`), and Appendix B (`main.tex:658-876`).
-/

public section

namespace Papers.arxiv_2604_25524

open Finset Matrix
open InformationTheory.Coding (CSSCode PauliOp QubitHilbert)
open QuantumCoding.CSSCode (ofSupport support)

/-! ### 1. Coordinate-level three-defect seam neighborhood (Appendix B) -/

/-- The 21 data qubits appearing in the distance-7 seam neighborhood of Appendix B
(`main.tex:663-815`): 11 qubits on Patch A and 10 qubits on Patch B, including the three-defect
cluster $D = \{A47, A57, B41\}$. -/
inductive SeamQubit where
  /-- Patch A coordinate `(1, 7)`. -/ | A17
  /-- Patch A coordinate `(2, 7)`. -/ | A27
  /-- Patch A coordinate `(3, 6)`. -/ | A36
  /-- Patch A coordinate `(3, 7)`. -/ | A37
  /-- Patch A coordinate `(4, 6)`. -/ | A46
  /-- Patch A coordinate `(4, 7)` (defective). -/ | A47
  /-- Patch A coordinate `(5, 6)`. -/ | A56
  /-- Patch A coordinate `(5, 7)` (defective). -/ | A57
  /-- Patch A coordinate `(6, 6)`. -/ | A66
  /-- Patch A coordinate `(6, 7)`. -/ | A67
  /-- Patch A coordinate `(7, 7)`. -/ | A77
  /-- Patch B coordinate `(1, 1)`. -/ | B11
  /-- Patch B coordinate `(2, 1)`. -/ | B21
  /-- Patch B coordinate `(3, 1)`. -/ | B31
  /-- Patch B coordinate `(3, 2)`. -/ | B32
  /-- Patch B coordinate `(4, 1)` (defective). -/ | B41
  /-- Patch B coordinate `(4, 2)`. -/ | B42
  /-- Patch B coordinate `(5, 1)`. -/ | B51
  /-- Patch B coordinate `(5, 2)`. -/ | B52
  /-- Patch B coordinate `(6, 1)`. -/ | B61
  /-- Patch B coordinate `(7, 1)`. -/ | B71
  deriving DecidableEq, Repr

/-- Explicit index encoding of `SeamQubit` into `Fin 21`. -/
@[expose] def SeamQubit.toFin : SeamQubit → Fin 21
  | .A17 => 0  | .A27 => 1  | .A36 => 2  | .A37 => 3  | .A46 => 4
  | .A47 => 5  | .A56 => 6  | .A57 => 7  | .A66 => 8  | .A67 => 9
  | .A77 => 10 | .B11 => 11 | .B21 => 12 | .B31 => 13 | .B32 => 14
  | .B41 => 15 | .B42 => 16 | .B51 => 17 | .B52 => 18 | .B61 => 19
  | .B71 => 20

/-- Explicit decoding from `Fin 21` to `SeamQubit`. -/
@[expose] def SeamQubit.ofFin (i : Fin 21) : SeamQubit :=
  match i.1 with
  | 0  => .A17 | 1  => .A27 | 2  => .A36 | 3  => .A37
  | 4  => .A46 | 5  => .A47 | 6  => .A56 | 7  => .A57
  | 8  => .A66 | 9  => .A67 | 10 => .A77 | 11 => .B11
  | 12 => .B21 | 13 => .B31 | 14 => .B32 | 15 => .B41
  | 16 => .B42 | 17 => .B51 | 18 => .B52 | 19 => .B61
  | _  => .B71

/-- Equivalence `SeamQubit ≃ Fin 21`. -/
@[expose] def SeamQubit.equivFin : SeamQubit ≃ Fin 21 where
  toFun := SeamQubit.toFin
  invFun := SeamQubit.ofFin
  left_inv q := by cases q <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite-type instance on `SeamQubit`. -/
instance SeamQubit.instFintype : Fintype SeamQubit :=
  Fintype.ofEquiv (Fin 21) SeamQubit.equivFin.symm

/-- The three-defect cluster $D = \{A47, A57, B41\}$ (`main.tex:407, 664`). -/
@[expose] def defectCluster : Finset SeamQubit := {.A47, .A57, .B41}

/-- Ideal seam check $e_1 = X_{A17} X_{A27} X_{B11} X_{B21}$ (`main.tex:673`). -/
@[expose] def idealE1 : SeamQubit → ZMod 2 := ofSupport {.A17, .A27, .B11, .B21}

/-- Ideal seam check $e_2 = X_{A37} X_{A47} X_{B31} X_{B41}$ (`main.tex:674`). -/
@[expose] def idealE2 : SeamQubit → ZMod 2 := ofSupport {.A37, .A47, .B31, .B41}

/-- Ideal seam check $e_3 = X_{A57} X_{A67} X_{B51} X_{B61}$ (`main.tex:675`). -/
@[expose] def idealE3 : SeamQubit → ZMod 2 := ofSupport {.A57, .A67, .B51, .B61}

/-- Ideal seam check $e_4 = X_{A77} X_{B71}$ (`main.tex:676`). -/
@[expose] def idealE4 : SeamQubit → ZMod 2 := ofSupport {.A77, .B71}

/-- Damaged Patch-A $X$-plaquette $x_A = X_{A46} X_{A47} X_{A56} X_{A57}$ (`main.tex:682`). -/
@[expose] def damagedXA : SeamQubit → ZMod 2 := ofSupport {.A46, .A47, .A56, .A57}

/-- Damaged Patch-B $X$-plaquette $x_B = X_{B42} X_{B41} X_{B52} X_{B51}$ (`main.tex:684`). -/
@[expose] def damagedXB : SeamQubit → ZMod 2 := ofSupport {.B42, .B41, .B52, .B51}

/-- Damaged opposite-type check $z_A^{(u)} = Z_{A36} Z_{A37} Z_{A46} Z_{A47}$ (`main.tex:689`). -/
@[expose] def damagedZAu : SeamQubit → ZMod 2 := ofSupport {.A36, .A37, .A46, .A47}

/-- Damaged opposite-type boundary check $z_A^{(\mathrm{bd})} = Z_{A47} Z_{A57}$
(`main.tex:690`). -/
@[expose] def damagedZAbd : SeamQubit → ZMod 2 := ofSupport {.A47, .A57}

/-- Damaged opposite-type check $z_A^{(d)} = Z_{A56} Z_{A57} Z_{A66} Z_{A67}$ (`main.tex:691`). -/
@[expose] def damagedZAd : SeamQubit → ZMod 2 := ofSupport {.A56, .A57, .A66, .A67}

/-- Damaged opposite-type check $z_B^{(u)} = Z_{B32} Z_{B31} Z_{B42} Z_{B41}$ (`main.tex:692`). -/
@[expose] def damagedZBu : SeamQubit → ZMod 2 := ofSupport {.B32, .B31, .B42, .B41}

/-- Damaged opposite-type boundary check $z_B^{(\mathrm{bd})} = Z_{B41} Z_{B51}$
(`main.tex:693`). -/
@[expose] def damagedZBbd : SeamQubit → ZMod 2 := ofSupport {.B41, .B51}

/-- Fused defect-adapted seam super-check
$\tilde{e}_{23} = X_{A37} X_{A46} X_{A56} X_{A67} X_{B31} X_{B42} X_{B52} X_{B61}$
(`\label{eq:fused_seam_row}`, `main.tex:709-713`). -/
@[expose] def fusedE23 : SeamQubit → ZMod 2 :=
  ofSupport {.A37, .A46, .A56, .A67, .B31, .B42, .B52, .B61}

/-- Reduced opposite-type super-stabilizer
$S_Z^{\mathrm{red}} = Z_{A36} Z_{A37} Z_{A46} Z_{A56} Z_{A66} Z_{A67} Z_{B32} Z_{B31} Z_{B42}
Z_{B51}$ (`\label{eq:reduced_Z_cluster}`, `main.tex:725-729`). -/
@[expose] def reducedSZ : SeamQubit → ZMod 2 :=
  ofSupport {.A36, .A37, .A46, .A56, .A66, .A67, .B32, .B31, .B42, .B51}

/-- Raw gauge primitive $g_1 = X_{A37} X_{B31}$ (`main.tex:811`). -/
@[expose] def gaugeG1 : SeamQubit → ZMod 2 := ofSupport {.A37, .B31}

/-- Raw gauge primitive $g_2 = X_{A46} X_{A56}$ (`main.tex:812`). -/
@[expose] def gaugeG2 : SeamQubit → ZMod 2 := ofSupport {.A46, .A56}

/-- Raw gauge primitive $g_3 = X_{B42} X_{B52}$ (`main.tex:813`). -/
@[expose] def gaugeG3 : SeamQubit → ZMod 2 := ofSupport {.B42, .B52}

/-- Raw gauge primitive $g_4 = X_{A67} X_{B61}$ (`main.tex:814`). -/
@[expose] def gaugeG4 : SeamQubit → ZMod 2 := ofSupport {.A67, .B61}

/-- Intact seam rows `e_1` and `e_4` avoid the defect cluster `D = {A47, A57, B41}`, while
`e_2` and `e_3` both intersect `D` (`main.tex:678`). -/
theorem threeDefect_damage_profile :
    Disjoint (support idealE1) defectCluster ∧
    Disjoint (support idealE4) defectCluster ∧
    SeamQubit.A47 ∈ support idealE2 ∩ defectCluster ∧
    SeamQubit.B41 ∈ support idealE2 ∩ defectCluster ∧
    SeamQubit.A57 ∈ support idealE3 ∩ defectCluster := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Eqs. (7), (21)–(22)** (`\label{eq:fused_seam_row}`, `main.tex:411, 704-714`):
fusing the two broken seam windows with `x_A` and `x_B` cancels all defective data qubits in
`D = {A47, A57, B41}` and yields `fusedE23`, as binary vectors and multi-qubit `PauliOp`s. -/
theorem fused_seam_row_eq :
    idealE2 + idealE3 + damagedXA + damagedXB = fusedE23 ∧
    Disjoint (support fusedE23) defectCluster ∧
    PauliOp.pauliX idealE2 * PauliOp.pauliX idealE3 *
      PauliOp.pauliX damagedXA * PauliOp.pauliX damagedXB = PauliOp.pauliX fusedE23 := by
  have hvec : idealE2 + idealE3 + damagedXA + damagedXB = fusedE23 := by
    funext q; cases q <;> decide
  refine ⟨hvec, by decide, ?_⟩
  rw [PauliOp.pauliX_mul_pauliX, PauliOp.pauliX_mul_pauliX, PauliOp.pauliX_mul_pauliX, hvec]

/-- **Eqs. (23)–(24)** (`\label{eq:reduced_Z_cluster}`, `main.tex:719-730`):
the product of the five damaged opposite-type local rows cancels all defective qubits in `D`
and yields `reducedSZ`, both as binary vectors and as multi-qubit `PauliOp`s. -/
theorem reduced_Z_cluster_eq :
    damagedZAu + damagedZAbd + damagedZAd + damagedZBu + damagedZBbd = reducedSZ ∧
    Disjoint (support reducedSZ) defectCluster ∧
    PauliOp.pauliZ damagedZAu * PauliOp.pauliZ damagedZAbd * PauliOp.pauliZ damagedZAd *
      PauliOp.pauliZ damagedZBu * PauliOp.pauliZ damagedZBbd = PauliOp.pauliZ reducedSZ := by
  have hvec : damagedZAu + damagedZAbd + damagedZAd + damagedZBu + damagedZBbd = reducedSZ := by
    funext q; cases q <;> decide
  refine ⟨hvec, by decide, ?_⟩
  rw [PauliOp.pauliZ_mul_pauliZ, PauliOp.pauliZ_mul_pauliZ,
    PauliOp.pauliZ_mul_pauliZ, PauliOp.pauliZ_mul_pauliZ, hvec]

/-- **Eq. (41)** (`\label{eq:e23_gauge_product}`, `main.tex:818`):
the four raw gauge primitives multiply to `fusedE23` and avoid `defectCluster`. -/
theorem fused_seam_gauge_product_eq :
    gaugeG1 + gaugeG2 + gaugeG3 + gaugeG4 = fusedE23 ∧
    PauliOp.pauliX gaugeG1 * PauliOp.pauliX gaugeG2 *
      PauliOp.pauliX gaugeG3 * PauliOp.pauliX gaugeG4 = PauliOp.pauliX fusedE23 := by
  have hvec : gaugeG1 + gaugeG2 + gaugeG3 + gaugeG4 = fusedE23 := by
    funext q; cases q <;> decide
  refine ⟨hvec, ?_⟩
  rw [PauliOp.pauliX_mul_pauliX, PauliOp.pauliX_mul_pauliX, PauliOp.pauliX_mul_pauliX, hvec]

/-- Local opposite-type basis $\bm{q}_Z$ of length 10 (`main.tex:734-735`). -/
@[expose] def qZBasis : Fin 10 → SeamQubit
  | ⟨0, _⟩ => .A36 | ⟨1, _⟩ => .A37 | ⟨2, _⟩ => .A46 | ⟨3, _⟩ => .A56 | ⟨4, _⟩ => .A66
  | ⟨5, _⟩ => .A67 | ⟨6, _⟩ => .B32 | ⟨7, _⟩ => .B31 | ⟨8, _⟩ => .B42 | ⟨9, _⟩ => .B51

/-- Active $X$-basis $\bm{q}_X$ of length 14 (`main.tex:758-759`). -/
@[expose] def qXBasis : Fin 14 → SeamQubit
  | ⟨0, _⟩  => .A17 | ⟨1, _⟩  => .A27 | ⟨2, _⟩  => .B11 | ⟨3, _⟩  => .B21
  | ⟨4, _⟩  => .A37 | ⟨5, _⟩  => .A46 | ⟨6, _⟩  => .A56 | ⟨7, _⟩  => .A67
  | ⟨8, _⟩  => .B31 | ⟨9, _⟩  => .B42 | ⟨10, _⟩ => .B52 | ⟨11, _⟩ => .B61
  | ⟨12, _⟩ => .A77 | ⟨13, _⟩ => .B71

/-- **Eqs. (25)–(28)** (`main.tex:734-749`):
explicit local admissibility verification on the 10-qubit basis $\bm{q}_Z$ and globally on all
21 qubits (`fusedE23` has overlap cardinality 6 with `reducedSZ` and commutes with it). -/
theorem threeDefect_admissibility :
    (reducedSZ ∘ qZBasis) = (fun _ : Fin 10 ↦ (1 : ZMod 2)) ∧
    (fusedE23 ∘ qZBasis) = ![0, 1, 1, 1, 0, 1, 0, 1, 1, 0] ∧
    (fusedE23 ∘ qZBasis) ⬝ᵥ (reducedSZ ∘ qZBasis) = 0 ∧
    (support fusedE23 ∩ support reducedSZ).card = 6 ∧
    Commute (PauliOp.pauliX fusedE23) (PauliOp.pauliZ reducedSZ) := by
  have h1 : (reducedSZ ∘ qZBasis) = (fun _ : Fin 10 ↦ (1 : ZMod 2)) := by
    funext i; fin_cases i <;> decide
  have h2 : (fusedE23 ∘ qZBasis) = ![0, 1, 1, 1, 0, 1, 0, 1, 1, 0] := by
    funext i; fin_cases i <;> decide
  have h3 : (fusedE23 ∘ qZBasis) ⬝ᵥ (reducedSZ ∘ qZBasis) = 0 := by decide
  have h4 : (support fusedE23 ∩ support reducedSZ).card = 6 := by decide
  have h5 : Commute (PauliOp.pauliX fusedE23) (PauliOp.pauliZ reducedSZ) := by
    rw [← PauliType.pauliOp_X, ← PauliType.pauliOp_Z, ← PauliType.opp_X,
      PauliType.commute_pauliOp_opp_iff_even_inter PauliType.X, h4]
    exact ⟨3, rfl⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The $3 \times 14$ effective seam matrix $E_X$ for the three-defect cluster
(`\label{eq:EX_three_defect}`, `main.tex:768-774`). -/
@[expose] def exampleEX : Matrix (Fin 3) (Fin 14) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i with
    | ⟨0, _⟩ => idealE1 (qXBasis j)
    | ⟨1, _⟩ => fusedE23 (qXBasis j)
    | ⟨2, _⟩ => idealE4 (qXBasis j)

/-- Empty separated-state correction matrix $H_X^{\mathrm{sep}} = \varnothing$ (`main.tex:779`). -/
@[expose] def exampleHXSep : Matrix (Fin 0) (Fin 14) (ZMod 2) :=
  Matrix.of fun i _ ↦ Fin.elim0 i

/-- Single-row retained opposite-type matrix $S_Z^{\mathrm{red}}$ restricted to $\bm{q}_X$. -/
@[expose] def exampleHZRed : Matrix (Fin 1) (Fin 14) (ZMod 2) :=
  Matrix.of fun _ j ↦ reducedSZ (qXBasis j)

/-- The $6 \times 14$ raw gauge matrix ordered as $(e_1, g_1, g_2, g_3, g_4, e_4)$ on $\bm{q}_X$
(`main.tex:825-830`). -/
@[expose] def exampleGX : Matrix (Fin 6) (Fin 14) (ZMod 2) :=
  Matrix.of fun r j ↦
    match r with
    | ⟨0, _⟩ => idealE1 (qXBasis j)
    | ⟨1, _⟩ => gaugeG1 (qXBasis j)
    | ⟨2, _⟩ => gaugeG2 (qXBasis j)
    | ⟨3, _⟩ => gaugeG3 (qXBasis j)
    | ⟨4, _⟩ => gaugeG4 (qXBasis j)
    | ⟨5, _⟩ => idealE4 (qXBasis j)

/-- The $3 \times 6$ linear inference matrix $\widetilde{O}_X$
(`\label{eq:OX_three_defect}`, `main.tex:845-850`). -/
@[expose] def exampleOX : Matrix (Fin 3) (Fin 6) (ZMod 2) :=
  Matrix.of fun i r ↦
    match i, r with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨2, _⟩ => 1
    | ⟨1, _⟩, ⟨3, _⟩ => 1
    | ⟨1, _⟩, ⟨4, _⟩ => 1
    | ⟨2, _⟩, ⟨5, _⟩ => 1
    | _, _ => 0

/-- Target joint logical representative $\bm{\ell}_{X_L X_L} = (1, \dots, 1)$ on $\bm{q}_X$
(`\label{eq:l_three_defect}`, `main.tex:788-791`). -/
@[expose] def exampleTargetL : Fin 14 → ZMod 2 := fun _ ↦ 1

/-- Certified seam selector $\bm{\alpha} = (1, 1, 1)^\top$ (`main.tex:796`). -/
@[expose] def exampleAlpha : Fin 3 → ZMod 2 := ![1, 1, 1]

/-- Certified raw-bit selector $\bm{\beta} = (1, 1, 1, 1, 1, 1)^\top$ (`main.tex:860-865`). -/
@[expose] def exampleBeta : Fin 6 → ZMod 2 := ![1, 1, 1, 1, 1, 1]

/-- The admissible `SeamGrammar` for the proposed method on the Appendix B three-defect cluster. -/
def threeDefectGrammar : SeamGrammar (Fin 14) (Fin 3) (Fin 0) (Fin 1) (Fin 6) where
  pauliType := .X
  seamMatrix := exampleEX
  sepCheck := exampleHXSep
  oppCheck := exampleHZRed
  rawGaugeMatrix := exampleGX
  inferMap := exampleOX
  infer_eq := by ext i j; fin_cases i <;> fin_cases j <;> decide
  seam_comm_opp := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Explicit check of the three rows of `exampleEX` against Eq. (31) (`main.tex:768-774`) and
that `exampleTargetL` equals `(e_1 + \tilde{e}_{23} + e_4) ∘ qXBasis` (`main.tex:784-791`). -/
theorem threeDefect_matrix_entries :
    exampleEX.row 0 = ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    exampleEX.row 1 = ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] ∧
    exampleEX.row 2 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] ∧
    ((idealE1 + fusedE23 + idealE4) ∘ qXBasis) = exampleTargetL := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext j; fin_cases j <;> decide)

/-- Uniqueness of the certified seam selector `exampleAlpha = ![1, 1, 1]` on `exampleEX`. -/
theorem threeDefect_alpha_unique (α : Fin 3 → ZMod 2)
    (h : α ᵥ* exampleEX = exampleTargetL) : α = exampleAlpha := by
  funext i
  fin_cases i
  · have h0 := congrFun h 0
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, exampleEX, exampleTargetL,
      exampleAlpha, idealE1, fusedE23, idealE4, qXBasis,
      QuantumCoding.CSSCode.ofSupport_apply] using h0
  · have h4 := congrFun h 4
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, exampleEX, exampleTargetL,
      exampleAlpha, idealE1, fusedE23, idealE4, qXBasis,
      QuantumCoding.CSSCode.ofSupport_apply] using h4
  · have h12 := congrFun h 12
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, exampleEX, exampleTargetL,
      exampleAlpha, idealE1, fusedE23, idealE4, qXBasis,
      QuantumCoding.CSSCode.ofSupport_apply] using h12

/-- **Section 3.5 & Appendix B.3–B.4 end-to-end theorem** (`\label{eq:alpha_EX_equals_l}`,
`main.tex:415-425, 794-872`):
1. $\bm{\alpha}^\top E_X = \bm{\ell}_{X_L X_L}$;
2. $\bm{\beta} = \widetilde{O}_X^\top \bm{\alpha} = (1, 1, 1, 1, 1, 1)^\top$;
3. for every raw outcome vector `sRaw`, the executable parity rule is the exact 6-bit XOR
   $s(e_1) \oplus s(g_1) \oplus s(g_2) \oplus s(g_3) \oplus s(g_4) \oplus s(e_4)$;
4. `threeDefectGrammar` physically executes `exampleTargetL` on `xOnlyCSSCode exampleHXSep`;
5. Algorithm 1 (`certifiedSeamParitySynthesis`) succeeds and returns the exact unique selectors
   `exampleAlpha` and `exampleBeta`. -/
theorem threeDefect_synthesis_and_execution :
    exampleAlpha ᵥ* exampleEX = exampleTargetL ∧
    threeDefectGrammar.rawSelector exampleAlpha = exampleBeta ∧
    (∀ sRaw : Fin 6 → ZMod 2,
      threeDefectGrammar.executableParity exampleAlpha sRaw =
        sRaw 0 + sRaw 1 + sRaw 2 + sRaw 3 + sRaw 4 + sRaw 5) ∧
    threeDefectGrammar.IsExecutable (xOnlyCSSCode exampleHXSep) exampleTargetL ∧
    ∃ out : SynthesisOutput (Fin 3) (Fin 0) (Fin 6),
      certifiedSeamParitySynthesis threeDefectGrammar exampleTargetL = some out ∧
      out.alpha = exampleAlpha ∧
      out.beta = exampleBeta ∧
      ∀ sRaw : Fin 6 → ZMod 2,
        out.evalParity sRaw = sRaw 0 + sRaw 1 + sRaw 2 + sRaw 3 + sRaw 4 + sRaw 5 := by
  have hEq : exampleAlpha ᵥ* exampleEX = exampleTargetL := by
    funext j; fin_cases j <;> decide
  have hBeta : threeDefectGrammar.rawSelector exampleAlpha = exampleBeta := by
    rw [threeDefectGrammar.rawSelector_eq]
    funext r; fin_cases r <;> decide
  have hPar : ∀ sRaw : Fin 6 → ZMod 2,
      threeDefectGrammar.executableParity exampleAlpha sRaw =
        sRaw 0 + sRaw 1 + sRaw 2 + sRaw 3 + sRaw 4 + sRaw 5 := by
    intro sRaw
    rw [threeDefectGrammar.executableParity_eq, hBeta, dotProduct, Fin.sum_univ_six]
    simp [exampleBeta, add_assoc]
  have hSyn : threeDefectGrammar.IsSynthesizable exampleTargetL := by
    rw [threeDefectGrammar.isSynthesizable_iff]
    refine ⟨exampleAlpha, Fin.elim0, ?_⟩
    have hsep0 : Fin.elim0 ᵥ* threeDefectGrammar.sepCheck = 0 := by
      ext j; simp [Matrix.vecMul, dotProduct]
    rw [hsep0, add_zero]
    exact hEq
  have hExec : threeDefectGrammar.IsExecutable (xOnlyCSSCode exampleHXSep) exampleTargetL :=
    (threeDefectGrammar.certified_realizability (xOnlyCSSCode exampleHXSep)
      (cssPauliStabilizer_xOnlyCSSCode exampleHXSep) exampleTargetL).mpr hSyn
  have hSome : (certifiedSeamParitySynthesis threeDefectGrammar exampleTargetL).isSome :=
    (certifiedSeamParitySynthesis_isSome_iff_isSynthesizable
      threeDefectGrammar exampleTargetL).mpr hSyn
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hSome
  have hSound := certifiedSeamParitySynthesis_sound threeDefectGrammar exampleTargetL hout
  have hsep0 : out.gamma ᵥ* threeDefectGrammar.sepCheck = 0 := by
    ext j; simp [Matrix.vecMul, dotProduct]
  have houtAlpha : out.alpha = exampleAlpha := by
    apply threeDefect_alpha_unique
    simpa [threeDefectGrammar, hsep0] using hSound.1
  have houtBeta : out.beta = exampleBeta := by
    rw [hSound.2.1, houtAlpha, hBeta]
  refine ⟨hEq, hBeta, hPar, hExec, out, hout, houtAlpha, houtBeta, fun sRaw ↦ ?_⟩
  rw [SynthesisOutput.evalParity_eq, houtBeta, ← hBeta, ← threeDefectGrammar.executableParity_eq]
  exact hPar sRaw

/-- Baseline (standard method) seam grammar on the same three-defect cluster retaining only the
two intact native seam rows `{e_1, e_4}` without the fused seam super-check `\tilde{e}_{23}`
(Table 1 and Section 4.2, `main.tex:434-455, 515-518`). -/
def standardThreeDefectGrammar : SeamGrammar (Fin 14) (Fin 2) (Fin 0) (Fin 1) (Fin 2) where
  pauliType := .X
  seamMatrix := Matrix.of fun i j ↦
    match i with
    | ⟨0, _⟩ => idealE1 (qXBasis j)
    | ⟨1, _⟩ => idealE4 (qXBasis j)
  sepCheck := exampleHXSep
  oppCheck := exampleHZRed
  rawGaugeMatrix := Matrix.of fun r j ↦
    match r with
    | ⟨0, _⟩ => idealE1 (qXBasis j)
    | ⟨1, _⟩ => idealE4 (qXBasis j)
  inferMap := 1
  infer_eq := Matrix.one_mul _
  seam_comm_opp := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- **Standard vs. Proposed separation on the three-defect cluster**: without the fused seam
super-check $\tilde{e}_{23}$, the target parity $\bm{\ell}_{X_L X_L}$ is neither synthesizable nor
executable, and Algorithm 1 certifies parity-synthesis failure (`none`). -/
theorem standardThreeDefect_fails_synthesis :
    ¬ standardThreeDefectGrammar.IsSynthesizable exampleTargetL ∧
    ¬ standardThreeDefectGrammar.IsExecutable (xOnlyCSSCode exampleHXSep) exampleTargetL ∧
    certifiedSeamParitySynthesis standardThreeDefectGrammar exampleTargetL = none := by
  have hNotSyn : ¬ standardThreeDefectGrammar.IsSynthesizable exampleTargetL := by
    rw [standardThreeDefectGrammar.isSynthesizable_iff]
    rintro ⟨α, γ, hEq⟩
    have h4 := congrFun hEq 4
    have hzero : (α ᵥ* standardThreeDefectGrammar.seamMatrix +
        γ ᵥ* standardThreeDefectGrammar.sepCheck) 4 = 0 := by
      simp [standardThreeDefectGrammar, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        idealE1, idealE4, qXBasis, QuantumCoding.CSSCode.ofSupport_apply]
    rw [hzero] at h4
    exact zero_ne_one h4
  have hNotExec :
      ¬ standardThreeDefectGrammar.IsExecutable (xOnlyCSSCode exampleHXSep) exampleTargetL := by
    rw [standardThreeDefectGrammar.certified_realizability (xOnlyCSSCode exampleHXSep)
      (cssPauliStabilizer_xOnlyCSSCode exampleHXSep)]
    exact hNotSyn
  have hNone : certifiedSeamParitySynthesis standardThreeDefectGrammar exampleTargetL = none :=
    (certifiedSeamParitySynthesis_eq_none_iff standardThreeDefectGrammar exampleTargetL).mpr hNotSyn
  exact ⟨hNotSyn, hNotExec, hNone⟩

/-! ### 2. Two-patch `[[8, 2, 2]]` surface-code non-vacuity and failure-separation witnesses -/

/-- Two separated distance-2 planar surface-code patches (`Patch A` on qubits `0..3` and
`Patch B` on qubits `4..7`), forming a `[[8, 2, 2]]` CSS code with two logical qubits. -/
def twoPatchSurfaceCode : CSSCode (Fin 2) (Fin 4) (Fin 8) where
  hX := Matrix.of fun i q ↦
    match i with
    | ⟨0, _⟩ => if q.1 < 4 then 1 else 0
    | ⟨1, _⟩ => if 4 ≤ q.1 then 1 else 0
  hZ := Matrix.of fun j q ↦
    match j with
    | ⟨0, _⟩ => if q.1 = 0 ∨ q.1 = 1 then 1 else 0
    | ⟨1, _⟩ => if q.1 = 2 ∨ q.1 = 3 then 1 else 0
    | ⟨2, _⟩ => if q.1 = 4 ∨ q.1 = 5 then 1 else 0
    | ⟨3, _⟩ => if q.1 = 6 ∨ q.1 = 7 then 1 else 0
  orth := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Target joint logical $X_L^A \otimes X_L^B$ representative supported on the top boundaries of
Patch A (`{0, 1}`) and Patch B (`{4, 5}`). -/
@[expose] def twoPatchTargetX : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 1, 1, 0, 0]

/-- Defect-adaptive $X$-merge seam grammar on `twoPatchSurfaceCode`:
one gauge-inferred seam row `e = g_A + g_B = (bottom_A, top_B)` realized from two raw gauges
`g_A = X_2 X_3` and `g_B = X_4 X_5`, commuting with the three retained $Z$-stabilizers
(outer A, merged seam super-stabilizer `bottom_A + top_B`, outer B). -/
def twoPatchMergeGrammar : SeamGrammar (Fin 8) (Fin 1) (Fin 2) (Fin 3) (Fin 2) where
  pauliType := .X
  seamMatrix := Matrix.of fun _ q ↦ if q.1 = 2 ∨ q.1 = 3 ∨ q.1 = 4 ∨ q.1 = 5 then 1 else 0
  sepCheck := twoPatchSurfaceCode.hX
  oppCheck := Matrix.of fun j q ↦
    match j with
    | ⟨0, _⟩ => if q.1 = 0 ∨ q.1 = 1 then 1 else 0
    | ⟨1, _⟩ => if q.1 = 2 ∨ q.1 = 3 ∨ q.1 = 4 ∨ q.1 = 5 then 1 else 0
    | ⟨2, _⟩ => if q.1 = 6 ∨ q.1 = 7 then 1 else 0
  rawGaugeMatrix := Matrix.of fun r q ↦
    match r with
    | ⟨0, _⟩ => if q.1 = 2 ∨ q.1 = 3 then 1 else 0
    | ⟨1, _⟩ => if q.1 = 4 ∨ q.1 = 5 then 1 else 0
  inferMap := Matrix.of fun _ _ ↦ 1
  infer_eq := by ext i q; fin_cases i; fin_cases q <;> decide
  seam_comm_opp := by ext i j; fin_cases i; fin_cases j <;> decide

/-- Broken seam grammar on the same valid `[[8, 2, 2]]` two-patch code where only a single
half-seam check `X_2 X_4` survives, causing a parity-synthesis failure on `twoPatchTargetX`. -/
def twoPatchBrokenGrammar : SeamGrammar (Fin 8) (Fin 1) (Fin 2) (Fin 3) (Fin 1) where
  pauliType := .X
  seamMatrix := Matrix.of fun _ q ↦ if q.1 = 2 ∨ q.1 = 4 then 1 else 0
  sepCheck := twoPatchSurfaceCode.hX
  oppCheck := twoPatchMergeGrammar.oppCheck
  rawGaugeMatrix := Matrix.of fun _ q ↦ if q.1 = 2 ∨ q.1 = 4 then 1 else 0
  inferMap := 1
  infer_eq := Matrix.one_mul _
  seam_comm_opp := by ext i j; fin_cases i; fin_cases j <;> decide

/-- Explicit nonzero logical state $\psi \in \mathcal{C}_{\mathrm{sep}}$ of `twoPatchSurfaceCode`
that is a simultaneous eigenstate of `g_A = X_2 X_3` (eigenvalue `-1`, bit `1`) and
`g_B = X_4 X_5` (eigenvalue `+1`, bit `0`). -/
noncomputable def twoPatchEigenstate : QubitHilbert (Fin 8) :=
  WithLp.toLp 2 fun x : Fin 8 → ZMod 2 ↦
    if x 0 = x 1 ∧ x 2 = x 3 ∧ x 4 = x 5 ∧ x 6 = x 7 then
      ((-1 : ℂ) ^ (x 0 + x 2).val)
    else 0

private lemma twoPatch_hX_rank : twoPatchSurfaceCode.hX.rank = 2 := by
  have hle : twoPatchSurfaceCode.hX.rank ≤ 2 :=
    (twoPatchSurfaceCode.hX.rank_le_card_height).trans (by simp)
  have hli : LinearIndependent (ZMod 2) twoPatchSurfaceCode.hX.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have h0 := congrFun hg 0
      simpa [Fin.sum_univ_two, twoPatchSurfaceCode] using h0
    · have h4 := congrFun hg 4
      simpa [Fin.sum_univ_two, twoPatchSurfaceCode] using h4
  have hge : 2 ≤ twoPatchSurfaceCode.hX.rank := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli]
    simp
  omega

private lemma twoPatch_hZ_rank : twoPatchSurfaceCode.hZ.rank = 4 := by
  have hle : twoPatchSurfaceCode.hZ.rank ≤ 4 :=
    (twoPatchSurfaceCode.hZ.rank_le_card_height).trans (by simp)
  have hli : LinearIndependent (ZMod 2) twoPatchSurfaceCode.hZ.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    fin_cases j
    · have h0 := congrFun hg 0
      simpa [Fin.sum_univ_four, twoPatchSurfaceCode] using h0
    · have h2 := congrFun hg 2
      simpa [Fin.sum_univ_four, twoPatchSurfaceCode] using h2
    · have h4 := congrFun hg 4
      simpa [Fin.sum_univ_four, twoPatchSurfaceCode] using h4
    · have h6 := congrFun hg 6
      simpa [Fin.sum_univ_four, twoPatchSurfaceCode] using h6
  have hge : 4 ≤ twoPatchSurfaceCode.hZ.rank := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli]
    simp
  omega

/-- `twoPatchSurfaceCode` encodes exactly `2` logical qubits (one per separated patch). -/
theorem numLogicalQubits_twoPatchSurfaceCode :
    twoPatchSurfaceCode.toStabilizerCode.numLogicalQubits = 2 := by
  rw [twoPatchSurfaceCode.numLogicalQubits_toStabilizerCode, twoPatch_hX_rank, twoPatch_hZ_rank]
  decide

/-- `PauliOp.pauliX twoPatchTargetX` is a genuine nontrivial logical operator of
`twoPatchSurfaceCode` (it commutes with all separated stabilizers and lies outside the stabilizer
group). -/
theorem isNontrivialLogical_twoPatchTargetX :
    twoPatchSurfaceCode.toStabilizerCode.IsNontrivialLogical (PauliOp.pauliX twoPatchTargetX) := by
  rw [InformationTheory.Coding.StabilizerCode.isNontrivialLogical_def]
  constructor
  · rw [InformationTheory.Coding.StabilizerCode.mem_centralizer_iff_symplecticInner]
    intro v hv
    have hvZ := (twoPatchSurfaceCode.mem_symplecticSubspace_toStabilizerCode_iff.mp hv).2
    obtain ⟨b, hb⟩ := Matrix.mem_generatedBy_iff.mp hvZ
    have hZ0 : twoPatchSurfaceCode.hZ *ᵥ twoPatchTargetX = 0 := by
      ext j; fin_cases j <;> decide
    have hdot : (fun q ↦ (v q).2) ⬝ᵥ twoPatchTargetX = 0 := by
      rw [← hb, ← Matrix.dotProduct_mulVec, hZ0, dotProduct_zero]
    rw [PauliOp.symplecticInner_def]
    simpa [PauliOp.symplecticVec_apply, dotProduct, mul_comm] using hdot
  · intro hmem
    have hX := (twoPatchSurfaceCode.mem_symplecticSubspace_toStabilizerCode_iff.mp hmem).1
    obtain ⟨γ, hγ⟩ := Matrix.mem_generatedBy_iff.mp hX
    have h0 := congrFun hγ 0
    have h2 := congrFun hγ 2
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, twoPatchSurfaceCode, Matrix.of_apply,
      PauliOp.symplecticVec_apply, PauliOp.xVec_pauliX, twoPatchTargetX, Matrix.cons_val_zero,
      Matrix.cons_val_two] at h0 h2
    have h0' : γ 0 = 1 := by simpa using h0
    have h2' : γ 0 = 0 := by simpa using h2
    exact zero_ne_one (h2'.symm.trans h0')

private lemma toLin_pauliX_apply {n : ℕ} (x : Fin n → ZMod 2) (ψ : QubitHilbert (Fin n))
    (u : Fin n → ZMod 2) :
    ((PauliOp.pauliX x).toLin ψ).ofLp u = ψ.ofLp (u + x) := by
  rw [PauliOp.toLin_def]
  change (Matrix.mulVec (PauliOp.pauliX x).toMatrix ψ.ofLp) u = ψ.ofLp (u + x)
  rw [Matrix.mulVec, dotProduct]
  have hsingle : (∑ v : Fin n → ZMod 2, (PauliOp.pauliX x).toMatrix u v * ψ.ofLp v) =
      (PauliOp.pauliX x).toMatrix u (u + x) * ψ.ofLp (u + x) := by
    refine Finset.sum_eq_single (u + x) (fun v _ hv ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
    have hne : u ≠ v + x := by
      intro heq
      apply hv
      ext q
      have hq := congrFun heq q
      simp only [Pi.add_apply] at hq ⊢
      rw [hq, add_assoc]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      rw [h2, add_zero]
    simp [PauliOp.toMatrix_apply, hne]
  rw [hsingle, PauliOp.toMatrix_apply]
  have hu : (u = u + x + x) ↔ True := iff_true_intro (by
    ext q
    simp only [Pi.add_apply]
    rw [add_assoc]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [h2, add_zero])
  simp only [PauliOp.xVec_pauliX, hu, ↓reduceIte, PauliOp.phase_pauliX, PauliOp.zVec_pauliX,
    Pi.zero_apply, zero_mul, ZMod.val_zero, pow_zero, Finset.prod_const_one, mul_one, one_mul]

private lemma toLin_pauliZ_apply {n : ℕ} (z : Fin n → ZMod 2) (ψ : QubitHilbert (Fin n))
    (u : Fin n → ZMod 2) :
    ((PauliOp.pauliZ z).toLin ψ).ofLp u =
      (∏ q : Fin n, (-1 : ℂ) ^ (z q * u q).val) * ψ.ofLp u := by
  rw [PauliOp.toLin_def]
  change (Matrix.mulVec (PauliOp.pauliZ z).toMatrix ψ.ofLp) u = _
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [PauliOp.toMatrix_apply, Ne.symm hv])
    (fun h ↦ (h (Finset.mem_univ u)).elim)]
  simp [PauliOp.toMatrix_apply]

private lemma neg_one_pow_zmod2_pair (a b : ZMod 2) (hab : a = b) :
    ((-1 : ℂ) ^ a.val) * ((-1 : ℂ) ^ b.val) = 1 := by
  subst hab
  have hcases : a = 0 ∨ a = 1 := by revert a; decide
  rcases hcases with rfl | rfl
  · rw [ZMod.val_zero]; norm_num
  · rw [ZMod.val_one]; norm_num

private lemma twoPatchEigenstate_apply (u : Fin 8 → ZMod 2) :
    twoPatchEigenstate.ofLp u =
      if u 0 = u 1 ∧ u 2 = u 3 ∧ u 4 = u 5 ∧ u 6 = u 7 then
        ((-1 : ℂ) ^ (u 0 + u 2).val)
      else 0 := rfl

private lemma toLin_pauliX_twoPatchEigenstate (x : Fin 8 → ZMod 2)
    (h01 : x 0 = x 1) (h23 : x 2 = x 3) (h45 : x 4 = x 5) (h67 : x 6 = x 7) :
    (PauliOp.pauliX x).toLin twoPatchEigenstate =
      ((-1 : ℂ) ^ (x 0 + x 2).val) • twoPatchEigenstate := by
  ext u
  rw [toLin_pauliX_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    twoPatchEigenstate_apply, twoPatchEigenstate_apply]
  have hcond : (u 0 + x 0 = u 1 + x 1 ∧ u 2 + x 2 = u 3 + x 3 ∧
      u 4 + x 4 = u 5 + x 5 ∧ u 6 + x 6 = u 7 + x 7) ↔
      (u 0 = u 1 ∧ u 2 = u 3 ∧ u 4 = u 5 ∧ u 6 = u 7) := by
    simp [h01, h23, h45, h67]
  simp only [Pi.add_apply]
  split_ifs with h1 h2 h2
  · have hsum : (u 0 + x 0) + (u 2 + x 2) = (x 0 + x 2) + (u 0 + u 2) := by ring
    rw [hsum]
    have hpow : ∀ a b : ZMod 2,
        ((-1 : ℂ) ^ (a + b).val) = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
      intro a b
      have ha : a = 0 ∨ a = 1 := by revert a; decide
      have hb : b = 0 ∨ b = 1 := by revert b; decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rw [zero_add, ZMod.val_zero]; norm_num
      · rw [zero_add, ZMod.val_zero, ZMod.val_one]; norm_num
      · rw [add_zero, ZMod.val_zero, ZMod.val_one]; norm_num
      · rw [h11, ZMod.val_zero, ZMod.val_one]; norm_num
    exact hpow (x 0 + x 2) (u 0 + u 2)
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · simp

private lemma twoPatchEigenstate_mem_codeSubspace :
    twoPatchEigenstate ∈ twoPatchSurfaceCode.toStabilizerCode.codeSubspace := by
  rw [InformationTheory.Coding.StabilizerCode.mem_codeSubspace_iff]
  intro P hP
  rw [twoPatchSurfaceCode.stabilizer_toStabilizerCode_eq_closure] at hP
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hP
  · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · rw [toLin_pauliX_twoPatchEigenstate (twoPatchSurfaceCode.hX i)
        (by fin_cases i <;> decide) (by fin_cases i <;> decide)
        (by fin_cases i <;> decide) (by fin_cases i <;> decide)]
      have h02 : twoPatchSurfaceCode.hX i 0 + twoPatchSurfaceCode.hX i 2 = 0 := by
        fin_cases i <;> decide
      simp [h02]
    · ext u
      rw [toLin_pauliZ_apply]
      by_cases hu : u 0 = u 1 ∧ u 2 = u 3 ∧ u 4 = u 5 ∧ u 6 = u 7
      · rcases hu with ⟨h01, h23, h45, h67⟩
        have hprod1 : (∏ q : Fin 8, (-1 : ℂ) ^ (twoPatchSurfaceCode.hZ j q * u q).val) = 1 := by
          rw [Fin.prod_univ_eight]
          fin_cases j <;> simp [twoPatchSurfaceCode, neg_one_pow_zmod2_pair, h01, h23, h45, h67]
        rw [hprod1, one_mul]
      · simp [twoPatchEigenstate, hu]
  · simp [PauliOp.toLin_one]
  · intro x y _ _ hx hy
    rw [PauliOp.toLin_mul, LinearMap.comp_apply, hy, hx]
  · intro x _ hx
    have hinv : x⁻¹.toLin twoPatchEigenstate =
        x⁻¹.toLin (x.toLin twoPatchEigenstate) := by rw [hx]
    rw [hinv, ← LinearMap.comp_apply, ← PauliOp.toLin_mul, inv_mul_cancel,
      PauliOp.toLin_one, LinearMap.id_apply]

/-- **Unconditional non-degenerate joint non-vacuity witness** for Theorem 1, quantum Pauli-frame
eigenvalue extraction, and Algorithm 1 on the `[[8, 2, 2]]` two-patch surface code
(`twoPatchSurfaceCode`):
1. `twoPatchSurfaceCode` has `2` logical qubits and `twoPatchTargetX` is a nontrivial logical $X$;
2. `twoPatchTargetX` is NOT in `E_X.generatedBy` alone (the separated stabilizer $\bm{\gamma} =
   (1, 0)^\top \neq 0$ is genuinely needed);
3. `twoPatchMergeGrammar` physically executes `twoPatchTargetX`, with Algorithm 1 returning
   `out.alpha = ![1]`, `out.gamma = ![1, 0]`, `out.beta = ![1, 1]`;
4. `twoPatchEigenstate ≠ 0` lies in `twoPatchSurfaceCode.toStabilizerCode.codeSubspace` and
   satisfies the raw-gauge eigenstate condition with `sRaw = ![1, 0]`, yielding exact Pauli-frame
   eigenvalue `-1` for `PauliOp.pauliX twoPatchTargetX` via
   `SeamGrammar.toLin_pauliOp_target_of_rawGauge_eigenstate`. -/
theorem twoPatch_joint_nonvacuity :
    twoPatchSurfaceCode.toStabilizerCode.numLogicalQubits = 2 ∧
    twoPatchSurfaceCode.toStabilizerCode.IsNontrivialLogical (PauliOp.pauliX twoPatchTargetX) ∧
    twoPatchTargetX ∉ twoPatchMergeGrammar.seamMatrix.generatedBy ∧
    twoPatchMergeGrammar.IsExecutable twoPatchSurfaceCode twoPatchTargetX ∧
    (∃ out : SynthesisOutput (Fin 1) (Fin 2) (Fin 2),
      certifiedSeamParitySynthesis twoPatchMergeGrammar twoPatchTargetX = some out ∧
      out.alpha = ![1] ∧ out.gamma = ![1, 0] ∧ out.beta = ![1, 1]) ∧
    twoPatchEigenstate ≠ 0 ∧
    twoPatchEigenstate ∈ twoPatchSurfaceCode.toStabilizerCode.codeSubspace ∧
    (PauliOp.pauliX twoPatchTargetX).toLin twoPatchEigenstate =
      ((-1 : ℂ) ^ (twoPatchMergeGrammar.executableParity ![1] ![1, 0]).val) •
        twoPatchEigenstate ∧
    twoPatchMergeGrammar.executableParity ![1] ![1, 0] = 1 := by
  have hNotSeam : twoPatchTargetX ∉ twoPatchMergeGrammar.seamMatrix.generatedBy := by
    intro hmem
    obtain ⟨α, hα⟩ := Matrix.mem_generatedBy_iff.mp hmem
    have h0 := congrFun hα 0
    simp [Matrix.vecMul, dotProduct, twoPatchMergeGrammar, twoPatchTargetX] at h0
  have hEq : (![1] : Fin 1 → ZMod 2) ᵥ* twoPatchMergeGrammar.seamMatrix +
      (![1, 0] : Fin 2 → ZMod 2) ᵥ* twoPatchMergeGrammar.sepCheck = twoPatchTargetX := by
    funext q; fin_cases q <;> decide
  have hSyn : twoPatchMergeGrammar.IsSynthesizable twoPatchTargetX := by
    rw [twoPatchMergeGrammar.isSynthesizable_iff]
    exact ⟨![1], ![1, 0], hEq⟩
  have hSep : cssPauliStabilizer twoPatchSurfaceCode twoPatchMergeGrammar.pauliType =
      twoPatchMergeGrammar.sepCheck.generatedBy := by
    change cssPauliStabilizer twoPatchSurfaceCode .X = twoPatchSurfaceCode.hX.generatedBy
    exact cssPauliStabilizer_X twoPatchSurfaceCode
  have hExec : twoPatchMergeGrammar.IsExecutable twoPatchSurfaceCode twoPatchTargetX :=
    (twoPatchMergeGrammar.certified_realizability twoPatchSurfaceCode hSep twoPatchTargetX).mpr hSyn
  have hSome : (certifiedSeamParitySynthesis twoPatchMergeGrammar twoPatchTargetX).isSome :=
    (certifiedSeamParitySynthesis_isSome_iff_isSynthesizable
      twoPatchMergeGrammar twoPatchTargetX).mpr hSyn
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hSome
  have hSound := certifiedSeamParitySynthesis_sound twoPatchMergeGrammar twoPatchTargetX hout
  have hOutAlpha : out.alpha = ![1] := by
    funext i; fin_cases i
    have h4 := congrFun hSound.1 4
    have h6 := congrFun hSound.1 6
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
      twoPatchMergeGrammar, twoPatchSurfaceCode, Matrix.of_apply, twoPatchTargetX,
      Matrix.cons_val_four] at h4 h6
    have hγ1 : out.gamma 1 = 0 := by simpa using h6
    simpa [hγ1] using h4
  have hOutGamma : out.gamma = ![1, 0] := by
    funext j; fin_cases j
    · have h0 := congrFun hSound.1 0
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
        twoPatchMergeGrammar, twoPatchSurfaceCode, twoPatchTargetX] using h0
    · have h6 := congrFun hSound.1 6
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
        twoPatchMergeGrammar, twoPatchSurfaceCode, twoPatchTargetX] using h6
  have hOutBeta : out.beta = ![1, 1] := by
    rw [hSound.2.1, hOutAlpha, twoPatchMergeGrammar.rawSelector_eq]
    funext r; fin_cases r <;> decide
  have hPsiNe : twoPatchEigenstate ≠ 0 := by
    intro h0
    have hz : twoPatchEigenstate.ofLp 0 = 0 := by rw [h0]; rfl
    simp [twoPatchEigenstate] at hz
  have hHeig : ∀ r : Fin 2, twoPatchMergeGrammar.rawSelector ![1] r = 1 →
      (twoPatchMergeGrammar.pauliType.pauliOp (twoPatchMergeGrammar.rawGaugeMatrix.row r)).toLin
        twoPatchEigenstate =
      ((-1 : ℂ) ^ ((![1, 0] : Fin 2 → ZMod 2) r).val) • twoPatchEigenstate := by
    intro r _
    rw [show twoPatchMergeGrammar.pauliType = .X from rfl, PauliType.pauliOp_X,
      toLin_pauliX_twoPatchEigenstate (twoPatchMergeGrammar.rawGaugeMatrix.row r)
        (by fin_cases r <;> decide) (by fin_cases r <;> decide)
        (by fin_cases r <;> decide) (by fin_cases r <;> decide)]
    have h02 : twoPatchMergeGrammar.rawGaugeMatrix.row r 0 +
        twoPatchMergeGrammar.rawGaugeMatrix.row r 2 = (![1, 0] : Fin 2 → ZMod 2) r := by
      fin_cases r <;> decide
    rw [h02]
  have hEigTarget : (PauliOp.pauliX twoPatchTargetX).toLin twoPatchEigenstate =
      ((-1 : ℂ) ^ (twoPatchMergeGrammar.executableParity ![1] ![1, 0]).val) •
        twoPatchEigenstate := by
    have h := twoPatchMergeGrammar.toLin_pauliOp_target_of_rawGauge_eigenstate
      twoPatchSurfaceCode hSep hEq ![1, 0] twoPatchEigenstate twoPatchEigenstate_mem_codeSubspace
      hHeig
    rw [show twoPatchMergeGrammar.pauliType = .X from rfl, PauliType.pauliOp_X] at h
    exact h
  have hParVal : twoPatchMergeGrammar.executableParity ![1] ![1, 0] = 1 := by
    rw [twoPatchMergeGrammar.executableParity_eq, twoPatchMergeGrammar.rawSelector_eq]
    decide
  exact ⟨numLogicalQubits_twoPatchSurfaceCode, isNontrivialLogical_twoPatchTargetX, hNotSeam,
    hExec, ⟨out, hout, hOutAlpha, hOutGamma, hOutBeta⟩, hPsiNe,
    twoPatchEigenstate_mem_codeSubspace, hEigTarget, hParVal⟩

/-- **Table 2 failure-layer separation witness** (`\label{tab:failure_semantics}`,
`main.tex:371-375, 457-472`):
on the valid `[[8, 2, 2]]` two-patch code (`numLogicalQubits = 2`, nontrivial logical target
`twoPatchTargetX`), `twoPatchBrokenGrammar` fails parity synthesis (`¬ IsSynthesizable`,
`¬ IsExecutable`, and Algorithm 1 returns `none`), cleanly separating patch validity from
parity-synthesis failure. -/
theorem twoPatch_valid_patch_synthesis_failure :
    twoPatchSurfaceCode.toStabilizerCode.numLogicalQubits = 2 ∧
    twoPatchSurfaceCode.toStabilizerCode.IsNontrivialLogical (PauliOp.pauliX twoPatchTargetX) ∧
    ¬ twoPatchBrokenGrammar.IsSynthesizable twoPatchTargetX ∧
    ¬ twoPatchBrokenGrammar.IsExecutable twoPatchSurfaceCode twoPatchTargetX ∧
    certifiedSeamParitySynthesis twoPatchBrokenGrammar twoPatchTargetX = none := by
  have hNotSyn : ¬ twoPatchBrokenGrammar.IsSynthesizable twoPatchTargetX := by
    rw [twoPatchBrokenGrammar.isSynthesizable_iff]
    rintro ⟨α, γ, hEq⟩
    have h0 := congrFun hEq 0
    have h2 := congrFun hEq 2
    have h3 := congrFun hEq 3
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
      twoPatchBrokenGrammar, twoPatchSurfaceCode, Matrix.of_apply, twoPatchTargetX,
      Matrix.cons_val_zero, Matrix.cons_val_two] at h0 h2 h3
    have hγ0 : γ 0 = 1 := by simpa using h0
    have hγ0' : γ 0 = 0 := by simpa using h3
    exact zero_ne_one (hγ0'.symm.trans hγ0)
  have hSep : cssPauliStabilizer twoPatchSurfaceCode twoPatchBrokenGrammar.pauliType =
      twoPatchBrokenGrammar.sepCheck.generatedBy := by
    change cssPauliStabilizer twoPatchSurfaceCode .X = twoPatchSurfaceCode.hX.generatedBy
    exact cssPauliStabilizer_X twoPatchSurfaceCode
  have hNotExec : ¬ twoPatchBrokenGrammar.IsExecutable twoPatchSurfaceCode twoPatchTargetX := by
    rw [twoPatchBrokenGrammar.certified_realizability twoPatchSurfaceCode hSep]
    exact hNotSyn
  have hNone : certifiedSeamParitySynthesis twoPatchBrokenGrammar twoPatchTargetX = none :=
    (certifiedSeamParitySynthesis_eq_none_iff twoPatchBrokenGrammar twoPatchTargetX).mpr hNotSyn
  exact ⟨numLogicalQubits_twoPatchSurfaceCode, isNontrivialLogical_twoPatchTargetX,
    hNotSyn, hNotExec, hNone⟩

/-- Non-degenerate concrete witness of `ancilla_repurposing_superStabilizer_commute` (Fig. 2,
`main.tex:264-294`) on 4 qubits with weight-2 split gauges `g₁ = X_0 X_1`, `g₂ = X_2 X_3` and
weight-2 opposite-type checks `z₁ = Z_0 Z_2`, `z₂ = Z_1 Z_3`. -/
theorem ancilla_repurposing_witness :
    let g₁ : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
    let g₂ : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
    let z₁ : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
    let z₂ : Fin 4 → ZMod 2 := ![0, 1, 0, 1]
    Commute (PauliType.X.pauliOp g₁) (PauliType.Z.pauliOp (z₁ + z₂)) ∧
    Commute (PauliType.X.pauliOp g₂) (PauliType.Z.pauliOp (z₁ + z₂)) ∧
    Commute (PauliType.X.pauliOp (g₁ + g₂)) (PauliType.Z.pauliOp (z₁ + z₂)) ∧
    Commute (PauliType.X.pauliOp (g₁ + g₂)) (PauliType.Z.pauliOp z₁) ∧
    Commute (PauliType.X.pauliOp (g₁ + g₂)) (PauliType.Z.pauliOp z₂) :=
  ancilla_repurposing_superStabilizer_commute PauliType.X
    ![1, 1, 0, 0] ![0, 0, 1, 1] ![1, 0, 1, 0] ![0, 1, 0, 1]
    (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2604_25524
