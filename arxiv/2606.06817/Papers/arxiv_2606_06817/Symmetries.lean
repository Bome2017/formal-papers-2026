module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Myers, Stephen J. Curran,
   "C4-face-magic labeling on a 4x4 Klein bottle grid graph", arXiv:2606.06817,
   https://arxiv.org/abs/2606.06817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2606_06817.GridSurface
public import Papers.arxiv_2606_06817.KleinBottleTopology

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Klein Bottle Grid Symmetries, Properly Symmetrized Labelings, and Standard Labelings

This module formalizes under standard Lean axioms the symmetry and canonical-representative
reduction theory of $C_4$-face-magic labelings on the $4 \times 4$ Klein bottle grid graph
$\mathcal{K}_{4,4}$:

1. **Automorphism group $\mathit{KBLS}(4)$ and rigidity (`symE`, `symH`, `symN`, `symV`, `kbls4`,
   `forall_mem_kbls4`, `natCard_kbls4`)**: lifts $E, H, N, V$ to graph automorphisms of
   `kleinGridGraph44`, proves `kbls4` equals the full automorphism group of order $32$, and proves
   the explicit product set presentations of $\mathit{KBLS}(4)$.
2. **Homeomorphism equivalence (`IsKleinBottleHomeoIso`,
   `isKleinBottleHomeoIso_iff_kleinBottleTop`, `labelAct`, `IsKleinBottleLabelingEquiv`,
   `isC4FaceMagicK44_labelAct_iff`)**: identifies locus-preserving homeomorphism-induced
   automorphisms on `TauCeti.KleinBottle` (and equivalently `KleinBottleTop`) with `kbls4` and
   proves invariance of $C_4$-face-magic labelings under `labelAct`.
3. **Properly symmetrized labelings (`IsProperlySymmetrized`,
   `existsUnique_properlySymmetrized_equiv`, `exampleUnsymmetrizedY`)**: proves every
   $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$ is equivalent to a unique properly symmetrized
   $C_4$-face-magic labeling and verifies the concrete symmetrization witness.
4. **Extended edge sums, vertical cycle operations, and standard labelings (`edgeSumA1`,
   `edgeSumA2`, `edgeSumA3`, `elemVertCycle`, `vertCycleSeq`, `vertCycleCombo`,
   `IsVerticalCycleEquiv`, `IsStandardLabeling`, `existsUnique_standardLabeling_vertCycleEquiv`,
   `exampleStandardLabelingStart`)**: proves the alternating edge-sum equations and
   $x_{i,1} + x_{i,2} = x_{i,3} + x_{i,4}$, shows vertical cycle operations preserve proper
   symmetrization and $C_4$-face-magicness while meeting $\mathit{KBLS}(4)$ only at `1`, and proves
   existence and uniqueness of vertical-cycle-equivalent standard labelings.

## Main declarations

* `Papers.arxiv_2606_06817.symE`, `symH`, `symN`, `symV`, `kbls4`, `kbls4Param`,
  `forall_mem_kbls4`, `natCard_kbls4`, `kbls4_eq_env_set`, `kbls4_eq_ehnv_set`.
* `Papers.arxiv_2606_06817.IsKleinBottleHomeoIso`, `isKleinBottleHomeoIso_iff_kleinBottleTop`,
  `isKleinBottleHomeoIso_iff_mem_kbls4`, `labelAct`, `isC4FaceMagicK44_labelAct_iff`,
  `IsKleinBottleLabelingEquiv`.
* `Papers.arxiv_2606_06817.IsProperlySymmetrized`, `existsUnique_properlySymmetrized_equiv`,
  `exampleUnsymmetrizedY`.
* `Papers.arxiv_2606_06817.edgeSumA1`, `edgeSumA2`, `edgeSumA3`, `same_col_edge_sum`,
  `elemVertCycle`, `vertCycleSeq`, `vertCycleCombo`, `IsVerticalCycleEquiv`,
  `vertCycleSeq_eq_labelAct_imp_eq_one`, `IsStandardLabeling`,
  `existsUnique_standardLabeling_vertCycleEquiv`, `exampleStandardLabelingStart`.

## Source correspondence

* `C_4_face_magic_labelings_on_a_4x4_Klein_bottle_grid_graph.TEX`
  (`arXiv:2606.06817v1`, Section 2, lines 468–1146):
  * Definition 6: `IsKleinBottleHomeoIso`, `isKleinBottleHomeoIso_iff_kleinBottleTop`, `labelAct`,
    `IsKleinBottleLabelingEquiv`, `isKleinBottleHomeoIso_iff_mem_kbls4`,
    `isC4FaceMagicK44_labelAct_iff`.
  * Definition 7: `symE`, `symH`, `symN`, `symV`,
    `kbls4`, `forall_mem_kbls4`, `natCard_kbls4`, `kbls4_eq_env_set`, `kbls4_eq_ehnv_set`.
  * Example 8: `symV_zero`, `symV_one`, `symV_two`, `symV_three`.
  * Proposition 9 & Definition 10:
    `IsProperlySymmetrized`, `existsUnique_properlySymmetrized_equiv`.
  * Example 11 (`\label{ex:SeqTo Symmetrize}`, Figure 5): `exampleUnsymmetrizedY`,
    `isProperlySymmetrized_exampleUnsymmetrizedY_sym`.
  * Definition 12: `IsStandardLabeling`.
  * Definition 13: `elemVertCycle`, `vertCycleSeq`, `vertCycleCombo`,
    `IsVerticalCycleEquiv`, `equivalence_isVerticalCycleEquiv`.
  * Proposition 14: `edgeSumA1`,
    `edgeSumA2`, `edgeSumA3`, `even_col_edge_sum_eq_edgeSumA1`,
    `odd_col_edge_sum_eq_sub_edgeSumA1`, `even_col_mid_sum_eq_edgeSumA2`,
    `odd_col_mid_sum_eq_sub_edgeSumA2`, `even_col_wrap_sum_eq_edgeSumA3`,
    `odd_col_wrap_sum_eq_sub_edgeSumA3`, `two_mul_edgeSumA1_eq`, `same_col_edge_sum`.
  * Lemma 15: `isC4FaceMagicK44_elemVertCycle`,
    `isProperlySymmetrized_elemVertCycle`, `vertCycleSeq_eq_labelAct_imp_eq_one`,
    `vertCycleCombo_eq_labelAct_iff`.
  * Proposition 16: `existsUnique_standardLabeling_vertCycleEquiv`.
  * Example 17 (`\label{ex:StandardLabeling}`, Figure 7): `exampleStandardLabelingStart`,
    `elemVertCycle_exampleStandardLabelingStart_eq`.

## Formalization Notes

* In `arXiv:2606.06817v1`, Definition 7, Equation (6) (`\label{kbls}`, line 510), the second set
  presentation writes $\{ E^i H^j N^k V^\ell : 0 \le i \le 3,\; i, j, \ell \in \{0, 1\} \}$ with
  index condition $i, j, \ell \in \{0, 1\}$ in place of $j, k, \ell \in \{0, 1\}$. Under the
  printed condition $i \in \{0, 1\}$, $E^2 \in \mathit{KBLS}(4)$ is omitted for every
  $k \in \mathbb{N}$ (`symE_sq_not_mem_kbls4_literal_rhs`); the presentation with
  $j, k, \ell \in \{0, 1\}$ holds (`kbls4_eq_ehnv_set`).
* In `arXiv:2606.06817v1`, Lemma 15 (`\label{lem:VerticalCycleOps}`, lines 991–993), the prose
  statement asserts that no sequence of elementary vertical cycle operations is induced by any
  symmetry in $\mathit{KBLS}(4)$, without excluding sequences whose composition is the identity.
  Because each $\widehat{V}_k$ is an involution, the non-empty sequence
  $(\widehat{V}_2, \widehat{V}_2)$ acts as the identity and agrees with $I \in \mathit{KBLS}(4)$
  (`exists_nonempty_vertCycleSeq_eq_kbls4_id` on `exampleHorizontallyBalanced`). Matching the proof
  in lines 1041–1056, any agreement between a vertical cycle sequence and $\psi \in
  \mathit{KBLS}(4)$ on a properly symmetrized $C_4$-face-magic labeling forces $\psi = 1$ and
  trivial action (`vertCycleSeq_eq_labelAct_imp_eq_one`, `vertCycleCombo_eq_labelAct_iff`).
-/

public section

namespace Papers.arxiv_2606_06817

/-! ### 1. Graph Automorphisms `symE`, `symH`, `symN`, `symV` and Full Rigidity of `kbls4` -/

private lemma iso_toEquiv_mul (φ ψ : kleinGridGraph44 ≃g kleinGridGraph44) :
    (φ * ψ).toEquiv = φ.toEquiv * ψ.toEquiv := rfl

private lemma iso_toEquiv_pow (φ : kleinGridGraph44 ≃g kleinGridGraph44) (n : ℕ) :
    (φ ^ n).toEquiv = φ.toEquiv ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, iso_toEquiv_mul, ih]

/-- Horizontal glide-shift graph automorphism `E` of `kleinGridGraph44`, shifting column `i < 3`
to `i + 1` and wrapping column `3` to column `0` with vertical reversal `j ↦ j.rev`. -/
@[expose] def symE : kleinGridGraph44 ≃g kleinGridGraph44 where
  toEquiv := permE
  map_rel_iff' := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [permE_apply, permE_apply]; revert i₁ j₁ i₂ j₂; decide

/-- Definitional unfolding of `symE` on a vertex `v : Fin 4 × Fin 4`. -/
theorem symE_def (v : Fin 4 × Fin 4) :
    symE v = if h : v.1.1 < 3 then (⟨v.1.1 + 1, by omega⟩, v.2) else (0, v.2.rev) := permE_def v
@[simp, grind =] theorem symE_apply (i j : Fin 4) :
    symE (i, j) = if h : i.1 < 3 then (⟨i.1 + 1, by omega⟩, j) else (0, j.rev) := permE_apply i j
@[simp, grind =] theorem symE_symm_apply (i j : Fin 4) :
    symE.symm (i, j) = if h : 0 < i.1 then (⟨i.1 - 1, by omega⟩, j) else (3, j.rev) :=
  permE_symm_apply i j

/-- Horizontal reflection graph automorphism `H` of `kleinGridGraph44`, reversing each vertical
column via `(i, j) ↦ (i, j.rev)`. -/
@[expose] def symH : kleinGridGraph44 ≃g kleinGridGraph44 where
  toEquiv := permH
  map_rel_iff' := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [permH_apply, permH_apply]; revert i₁ j₁ i₂ j₂; decide

/-- Definitional unfolding of `symH` on a vertex `v : Fin 4 × Fin 4`. -/
theorem symH_def (v : Fin 4 × Fin 4) : symH v = (v.1, v.2.rev) := permH_def v
@[simp, grind =] theorem symH_apply (i j : Fin 4) : symH (i, j) = (i, j.rev) := permH_apply i j
@[simp, grind =] theorem symH_symm_apply (i j : Fin 4) : symH.symm (i, j) = (i, j.rev) :=
  permH_symm_apply i j
/-- `symH` equals its own inverse graph isomorphism. -/
theorem symH_symm : symH.symm = symH := RelIso.toEquiv_injective permH_symm

/-- Half-period vertical shift graph automorphism `N` of `kleinGridGraph44`, sending
`(i, j) ↦ (i, j + 2)`. -/
@[expose] def symN : kleinGridGraph44 ≃g kleinGridGraph44 where
  toEquiv := permN
  map_rel_iff' := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [permN_apply, permN_apply]; revert i₁ j₁ i₂ j₂; decide

/-- Definitional unfolding of `symN` on a vertex `v : Fin 4 × Fin 4`. -/
theorem symN_def (v : Fin 4 × Fin 4) : symN v = (v.1, v.2 + 2) := permN_def v
@[simp, grind =] theorem symN_apply (i j : Fin 4) : symN (i, j) = (i, j + 2) := permN_apply i j
@[simp, grind =] theorem symN_symm_apply (i j : Fin 4) : symN.symm (i, j) = (i, j + 2) :=
  permN_symm_apply i j
/-- `symN` equals its own inverse graph isomorphism. -/
theorem symN_symm : symN.symm = symN := RelIso.toEquiv_injective permN_symm

/-- Vertical reflection graph automorphism `V` of `kleinGridGraph44`, fixing column `0` pointwise
and sending `(i, j) ↦ (-i, j.rev)` for `i ≠ 0`. -/
@[expose] def symV : kleinGridGraph44 ≃g kleinGridGraph44 where
  toEquiv := permV
  map_rel_iff' := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [permV_apply, permV_apply]; revert i₁ j₁ i₂ j₂; decide

/-- Definitional unfolding of `symV` on a vertex `v : Fin 4 × Fin 4`. -/
theorem symV_def (v : Fin 4 × Fin 4) :
    symV v = if v.1 = 0 then (0, v.2) else (-v.1, v.2.rev) := permV_def v
@[simp, grind =] theorem symV_apply (i j : Fin 4) :
    symV (i, j) = if i = 0 then (0, j) else (-i, j.rev) := permV_apply i j
@[simp, grind =] theorem symV_symm_apply (i j : Fin 4) :
    symV.symm (i, j) = if i = 0 then (0, j) else (-i, j.rev) := permV_symm_apply i j
/-- `symV` equals its own inverse graph isomorphism. -/
theorem symV_symm : symV.symm = symV := RelIso.toEquiv_injective permV_symm
/-- Column `0` is fixed pointwise by `symV`. -/
theorem symV_zero (j : Fin 4) : symV (0, j) = (0, j) := permV_zero j
/-- Column `1` is mapped by `symV` to column `3` with vertical reversal `j.rev`. -/
theorem symV_one (j : Fin 4) : symV (1, j) = (3, j.rev) := permV_one j
/-- Column `2` is mapped by `symV` to itself with vertical reversal `j.rev`. -/
theorem symV_two (j : Fin 4) : symV (2, j) = (2, j.rev) := permV_two j
/-- Column `3` is mapped by `symV` to column `1` with vertical reversal `j.rev`. -/
theorem symV_three (j : Fin 4) : symV (3, j) = (1, j.rev) := permV_three j

/-- Four applications of the horizontal glide-shift `symE` equal the vertical reflection `symH`. -/
theorem symE_pow_four : symE ^ 4 = symH :=
  RelIso.toEquiv_injective ((iso_toEquiv_pow symE 4).trans permE_pow_four)
/-- `symH` is an involution in `kleinGridGraph44 ≃g kleinGridGraph44`. -/
@[simp, grind =] theorem symH_sq : symH ^ 2 = 1 :=
  RelIso.toEquiv_injective ((iso_toEquiv_pow symH 2).trans permH_sq)
/-- `symE` has order dividing `8` (`symE ^ 8 = 1`). -/
@[simp, grind =] theorem symE_pow_eight : symE ^ 8 = 1 :=
  RelIso.toEquiv_injective ((iso_toEquiv_pow symE 8).trans permE_pow_eight)
/-- `symN` is an involution in `kleinGridGraph44 ≃g kleinGridGraph44`. -/
@[simp, grind =] theorem symN_sq : symN ^ 2 = 1 :=
  RelIso.toEquiv_injective ((iso_toEquiv_pow symN 2).trans permN_sq)
/-- `symV` is an involution in `kleinGridGraph44 ≃g kleinGridGraph44`. -/
@[simp, grind =] theorem symV_sq : symV ^ 2 = 1 :=
  RelIso.toEquiv_injective ((iso_toEquiv_pow symV 2).trans permV_sq)
/-- `symE` and `symH` commute in `kleinGridGraph44 ≃g kleinGridGraph44`. -/
theorem symE_mul_symH : symE * symH = symH * symE := RelIso.toEquiv_injective permE_mul_permH
/-- `symE` and `symN` commute in `kleinGridGraph44 ≃g kleinGridGraph44`. -/
theorem symE_mul_symN : symE * symN = symN * symE := RelIso.toEquiv_injective permE_mul_permN
/-- `symH` and `symN` commute in `kleinGridGraph44 ≃g kleinGridGraph44`. -/
theorem symH_mul_symN : symH * symN = symN * symH := RelIso.toEquiv_injective permH_mul_permN
/-- `symN` and `symV` commute in `kleinGridGraph44 ≃g kleinGridGraph44`. -/
theorem symN_mul_symV : symN * symV = symV * symN := RelIso.toEquiv_injective permN_mul_permV
/-- `symV` and `symH` commute in `kleinGridGraph44 ≃g kleinGridGraph44`. -/
theorem symV_mul_symH : symV * symH = symH * symV := RelIso.toEquiv_injective permV_mul_permH
/-- Conjugating `symE` by `symV` inverts `symE` (`V E V = E⁻¹`). -/
theorem symV_mul_symE_mul_symV : symV * symE * symV = symE⁻¹ :=
  RelIso.toEquiv_injective permV_mul_permE_mul_permV

/-- The Klein bottle labeling symmetry subgroup $\mathit{KBLS}(4)$ of `kleinGridGraph44`, generated
by `{symE, symH, symN, symV}`. -/
@[expose] def kbls4 : Subgroup (kleinGridGraph44 ≃g kleinGridGraph44) :=
  Subgroup.closure {symE, symH, symN, symV}

/-- Definitional unfolding of `kbls4`. -/
theorem kbls4_def : kbls4 = Subgroup.closure {symE, symH, symN, symV} := rfl
/-- `symE` belongs to `kbls4`. -/
theorem symE_mem_kbls4 : symE ∈ kbls4 := Subgroup.subset_closure (by simp)
/-- `symH` belongs to `kbls4`. -/
theorem symH_mem_kbls4 : symH ∈ kbls4 := Subgroup.subset_closure (by simp)
/-- `symN` belongs to `kbls4`. -/
theorem symN_mem_kbls4 : symN ∈ kbls4 := Subgroup.subset_closure (by simp)
/-- `symV` belongs to `kbls4`. -/
theorem symV_mem_kbls4 : symV ∈ kbls4 := Subgroup.subset_closure (by simp)

/-- Normal-form 32-element parametrization `(i, bN, bV) ↦ E^i N^{bN} V^{bV}` of `kbls4`. -/
@[expose] def kbls4Param (p : Fin 8 × Bool × Bool) : kleinGridGraph44 ≃g kleinGridGraph44 :=
  symE ^ p.1.1 * (if p.2.1 then symN else 1) * (if p.2.2 then symV else 1)

/-- Definitional unfolding of `kbls4Param`. -/
theorem kbls4Param_def (p : Fin 8 × Bool × Bool) :
    kbls4Param p = symE ^ p.1.1 * (if p.2.1 then symN else 1) * (if p.2.2 then symV else 1) := rfl

/-- Every parameterized symmetry `kbls4Param p` belongs to `kbls4`. -/
theorem kbls4Param_mem (p : Fin 8 × Bool × Bool) : kbls4Param p ∈ kbls4 := by
  refine mul_mem (mul_mem (pow_mem symE_mem_kbls4 p.1.1) ?_) ?_
  · cases p.2.1 <;> [exact one_mem kbls4; exact symN_mem_kbls4]
  · cases p.2.2 <;> [exact one_mem kbls4; exact symV_mem_kbls4]

private def rawE (v : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  if h : v.1.1 < 3 then (⟨v.1.1 + 1, by omega⟩, v.2) else (0, v.2.rev)
private def rawN (v : Fin 4 × Fin 4) : Fin 4 × Fin 4 := (v.1, v.2 + 2)
private def rawV (v : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  if v.1 = 0 then (0, v.2) else (-v.1, v.2.rev)
private def rawKbls4Param (p : Fin 8 × Bool × Bool) (v : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  rawE^[p.1.1] ((if p.2.1 then rawN else id) ((if p.2.2 then rawV else id) v))

private lemma symE_pow_apply_eq_rawE (n : ℕ) (v : Fin 4 × Fin 4) :
    (symE ^ n) v = (rawE^[n]) v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ', RelIso.mul_apply, ih, Function.iterate_succ_apply', symE_def]; rfl

private lemma kbls4Param_apply_eq_raw (p : Fin 8 × Bool × Bool) (v : Fin 4 × Fin 4) :
    kbls4Param p v = rawKbls4Param p v := by
  rcases p with ⟨i, bN, bV⟩
  change (symE ^ i.1) (((if bN then symN else 1) * (if bV then symV else 1)) v) =
    rawKbls4Param (i, bN, bV) v
  rw [symE_pow_apply_eq_rawE]; dsimp only [rawKbls4Param]; congr 1
  cases bN <;> cases bV
  · rfl
  · exact symV_def v
  · exact symN_def v
  · change symN (symV v) = rawN (rawV v); rw [symV_def, symN_def]; rfl

private lemma rawKbls4Param_pair_injective :
    Function.Injective (fun p : Fin 8 × Bool × Bool ↦
      (rawKbls4Param p (0, 0), rawKbls4Param p (1, 0))) := by decide

/-- The 32-element parametrization `kbls4Param` is injective. -/
theorem injective_kbls4Param : Function.Injective kbls4Param := by
  intro p q hpq; apply rawKbls4Param_pair_injective
  have h00 := DFunLike.congr_fun hpq (0, 0); have h10 := DFunLike.congr_fun hpq (1, 0)
  rw [kbls4Param_apply_eq_raw, kbls4Param_apply_eq_raw] at h00 h10
  exact Prod.ext h00 h10

private lemma exists_en_apply_origin (v : Fin 4 × Fin 4) :
    ∃ p : Fin 8 × Bool, rawKbls4Param (p.1, p.2, false) (0, 0) = v := by revert v; decide

private lemma k44_origin_horiz_pair_unique (u w : Fin 4 × Fin 4)
    (hu : kleinGridGraph44.Adj (0, 0) u) (hw : kleinGridGraph44.Adj (0, 0) w) (huw : u ≠ w)
    (hno : ∀ z : Fin 4 × Fin 4, z ≠ (0, 0) →
      ¬ (kleinGridGraph44.Adj u z ∧ kleinGridGraph44.Adj w z)) :
    (u = (1, 0) ∧ w = (3, 3)) ∨ (u = (3, 3) ∧ w = (1, 0)) := by revert u w; decide

private lemma k44_iso_step (ψ : kleinGridGraph44 ≃g kleinGridGraph44)
    {a a' b b' c c' d d' : Fin 4 × Fin 4} (u v : Fin 4 × Fin 4)
    (ha : ψ a = a') (hb : ψ b = b') (hc : ψ c = c') (hd : ψ d = d')
    (huniq : ∀ w : Fin 4 × Fin 4,
      (((kleinGridGraph44.Adj a' w ↔ kleinGridGraph44.Adj a u) ∧
        (kleinGridGraph44.Adj b' w ↔ kleinGridGraph44.Adj b u)) ∧
       ((kleinGridGraph44.Adj c' w ↔ kleinGridGraph44.Adj c u) ∧
        (kleinGridGraph44.Adj d' w ↔ kleinGridGraph44.Adj d u))) ∧
      (((w = a' ↔ u = a) ∧ (w = b' ↔ u = b)) ∧ ((w = c' ↔ u = c) ∧ (w = d' ↔ u = d))) →
      w = v) :
    ψ u = v :=
  huniq (ψ u) ⟨⟨⟨by rw [← ha]; exact ψ.map_adj_iff, by rw [← hb]; exact ψ.map_adj_iff⟩,
    ⟨by rw [← hc]; exact ψ.map_adj_iff, by rw [← hd]; exact ψ.map_adj_iff⟩⟩,
    ⟨⟨by rw [← ha]; exact ψ.apply_eq_iff_eq, by rw [← hb]; exact ψ.apply_eq_iff_eq⟩,
     ⟨by rw [← hc]; exact ψ.apply_eq_iff_eq, by rw [← hd]; exact ψ.apply_eq_iff_eq⟩⟩⟩

private lemma k44_iso_eq_one_of_fix_anchor (ψ : kleinGridGraph44 ≃g kleinGridGraph44)
    (h00 : ψ (0, 0) = (0, 0)) (h10 : ψ (1, 0) = (1, 0)) (h33 : ψ (3, 3) = (3, 3)) :
    ψ = 1 := by
  have h01_cases : ψ (0, 1) = (0, 1) ∨ ψ (0, 1) = (0, 3) := by
    have hadj : kleinGridGraph44.Adj (0, 0) (ψ (0, 1)) := by rw [← h00, ψ.map_adj_iff]; decide
    have hne10 : ψ (0, 1) ≠ (1, 0) := by rw [← h10, ne_eq, ψ.apply_eq_iff_eq]; decide
    have hne33 : ψ (0, 1) ≠ (3, 3) := by rw [← h33, ne_eq, ψ.apply_eq_iff_eq]; decide
    revert hadj hne10 hne33; generalize ψ (0, 1) = w; revert w; decide
  have h01 : ψ (0, 1) = (0, 1) := by
    rcases h01_cases with h | hbad
    · exact h
    · exfalso
      have h32 := k44_iso_step ψ (3, 2) (3, 0) h00 h33 hbad h00 (by decide)
      have hz1 : kleinGridGraph44.Adj (1, 0) (ψ.symm (2, 0)) := by
        rw [← ψ.map_adj_iff, h10, ψ.apply_symm_apply]; decide
      have hz2 : kleinGridGraph44.Adj (3, 2) (ψ.symm (2, 0)) := by
        rw [← ψ.map_adj_iff, h32, ψ.apply_symm_apply]; decide
      have himp : ∀ w : Fin 4 × Fin 4,
          ¬ (kleinGridGraph44.Adj (1, 0) w ∧ kleinGridGraph44.Adj (3, 2) w) := by decide
      exact himp (ψ.symm (2, 0)) ⟨hz1, hz2⟩
  have h03 := k44_iso_step ψ (0, 3) (0, 3) h00 h10 h33 h01 (by decide)
  have h11 := k44_iso_step ψ (1, 1) (1, 1) h00 h10 h01 h00 (by decide)
  have h13 := k44_iso_step ψ (1, 3) (1, 3) h00 h10 h03 h00 (by decide)
  have h20 := k44_iso_step ψ (2, 0) (2, 0) h10 h00 h11 h13 (by decide)
  have h32 := k44_iso_step ψ (3, 2) (3, 2) h00 h33 h01 h00 (by decide)
  have h30 := k44_iso_step ψ (3, 0) (3, 0) h00 h33 h03 h00 (by decide)
  have h23 := k44_iso_step ψ (2, 3) (2, 3) h33 h00 h32 h30 (by decide)
  have h02 := k44_iso_step ψ (0, 2) (0, 2) h01 h00 h11 h32 (by decide)
  have h12 := k44_iso_step ψ (1, 2) (1, 2) h01 h11 h02 h01 (by decide)
  have h21 := k44_iso_step ψ (2, 1) (2, 1) h10 h11 h20 h10 (by decide)
  have h22 := k44_iso_step ψ (2, 2) (2, 2) h20 h21 h23 h20 (by decide)
  have h31 := k44_iso_step ψ (3, 1) (3, 1) h33 h30 h32 h33 (by decide)
  refine RelIso.ext fun ⟨i, j⟩ ↦ ?_
  change ψ (i, j) = (i, j)
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]

/-- The 32-element parametrization `kbls4Param` surjects onto the full graph automorphism group of
`kleinGridGraph44`. -/
theorem surjective_kbls4Param : Function.Surjective kbls4Param := by
  intro φ
  obtain ⟨⟨i, bN⟩, h_orig⟩ := exists_en_apply_origin (φ (0, 0))
  let g₁ := kbls4Param (i, bN, false)
  have hg₁_orig : g₁ (0, 0) = φ (0, 0) := by rw [kbls4Param_apply_eq_raw, h_orig]
  let ψ₁ := g₁⁻¹ * φ
  have hψ₁_00 : ψ₁ (0, 0) = (0, 0) := by
    change g₁.symm (φ (0, 0)) = (0, 0); rw [← hg₁_orig, g₁.symm_apply_apply]
  have hψ₁_10_adj : kleinGridGraph44.Adj (0, 0) (ψ₁ (1, 0)) := by
    rw [← hψ₁_00, ψ₁.map_adj_iff]; decide
  have hψ₁_33_adj : kleinGridGraph44.Adj (0, 0) (ψ₁ (3, 3)) := by
    rw [← hψ₁_00, ψ₁.map_adj_iff]; decide
  have hψ₁_ne : ψ₁ (1, 0) ≠ ψ₁ (3, 3) := by rw [ne_eq, ψ₁.apply_eq_iff_eq]; decide
  have hψ₁_no : ∀ z : Fin 4 × Fin 4, z ≠ (0, 0) →
      ¬ (kleinGridGraph44.Adj (ψ₁ (1, 0)) z ∧ kleinGridGraph44.Adj (ψ₁ (3, 3)) z) := by
    intro z hz ⟨h1, h2⟩
    have hz' : ψ₁.symm z ≠ (0, 0) := fun heq ↦
      hz (by rw [← ψ₁.apply_symm_apply z, heq, hψ₁_00])
    have h1' : kleinGridGraph44.Adj (1, 0) (ψ₁.symm z) := by
      rw [← ψ₁.map_adj_iff, ψ₁.apply_symm_apply]; exact h1
    have h2' : kleinGridGraph44.Adj (3, 3) (ψ₁.symm z) := by
      rw [← ψ₁.map_adj_iff, ψ₁.apply_symm_apply]; exact h2
    have hnone : ∀ w : Fin 4 × Fin 4, w ≠ (0, 0) →
        ¬ (kleinGridGraph44.Adj (1, 0) w ∧ kleinGridGraph44.Adj (3, 3) w) := by decide
    exact hnone (ψ₁.symm z) hz' ⟨h1', h2'⟩
  rcases k44_origin_horiz_pair_unique (ψ₁ (1, 0)) (ψ₁ (3, 3))
      hψ₁_10_adj hψ₁_33_adj hψ₁_ne hψ₁_no with ⟨h10, h33⟩ | ⟨h10, h33⟩
  · exact ⟨(i, bN, false), inv_mul_eq_one.mp (k44_iso_eq_one_of_fix_anchor ψ₁ hψ₁_00 h10 h33)⟩
  · let ψ₂ := symV * ψ₁
    have hψ₂_00 : ψ₂ (0, 0) = (0, 0) := by
      change symV (ψ₁ (0, 0)) = (0, 0); rw [hψ₁_00, symV_zero]
    have hψ₂_10 : ψ₂ (1, 0) = (1, 0) := by
      change symV (ψ₁ (1, 0)) = (1, 0); rw [h10, symV_three]; rfl
    have hψ₂_33 : ψ₂ (3, 3) = (3, 3) := by
      change symV (ψ₁ (3, 3)) = (3, 3); rw [h33, symV_one]; rfl
    have hψ₂_one : ψ₂ = 1 := k44_iso_eq_one_of_fix_anchor ψ₂ hψ₂_00 hψ₂_10 hψ₂_33
    have hsymV_inv : symV⁻¹ = symV := inv_eq_of_mul_eq_one_right (by rw [← sq, symV_sq])
    have hφ : g₁ * symV = φ := by
      have h1 : symV⁻¹ * ψ₂ = ψ₁ := by simp [ψ₂]
      rw [hψ₂_one, mul_one, hsymV_inv] at h1
      change symV = g₁⁻¹ * φ at h1
      rw [h1, mul_inv_cancel_left]
    refine ⟨(i, bN, true), ?_⟩
    simpa [kbls4Param, g₁, mul_assoc] using hφ

/-- `kbls4Param` is a bijection from `Fin 8 × Bool × Bool` onto the graph automorphism group of
`kleinGridGraph44`. -/
theorem bijective_kbls4Param : Function.Bijective kbls4Param :=
  ⟨injective_kbls4Param, surjective_kbls4Param⟩

/-- Full automorphism group rigidity: every graph automorphism of `kleinGridGraph44` lies in
`kbls4`. -/
theorem forall_mem_kbls4 (φ : kleinGridGraph44 ≃g kleinGridGraph44) : φ ∈ kbls4 := by
  obtain ⟨p, rfl⟩ := surjective_kbls4Param φ; exact kbls4Param_mem p

/-- The symmetry subgroup `kbls4` equals the full automorphism group `⊤` of `kleinGridGraph44`. -/
theorem kbls4_eq_top : kbls4 = ⊤ := by ext φ; simp [forall_mem_kbls4]

/-- Computable decidable equality on graph automorphisms of `kleinGridGraph44`. -/
instance instDecidableEqKleinGridGraph44Iso :
    DecidableEq (kleinGridGraph44 ≃g kleinGridGraph44) :=
  fun φ ψ ↦ decidable_of_iff (∀ v, φ v = ψ v) DFunLike.ext_iff.symm

/-- Computable finite enumeration of `kleinGridGraph44 ≃g kleinGridGraph44` via `kbls4Param`. -/
instance instFintypeKleinGridGraph44Iso :
    Fintype (kleinGridGraph44 ≃g kleinGridGraph44) where
  elems := Finset.univ.map ⟨kbls4Param, injective_kbls4Param⟩
  complete φ := Finset.mem_map.mpr <|
    let ⟨p, hp⟩ := surjective_kbls4Param φ; ⟨p, Finset.mem_univ p, hp⟩

/-- The graph automorphism group of `kleinGridGraph44` has cardinality `32`. -/
@[simp, grind =] theorem card_kleinGridGraph44_iso :
    Fintype.card (kleinGridGraph44 ≃g kleinGridGraph44) = 32 := by
  change (Finset.univ.map ⟨kbls4Param, injective_kbls4Param⟩).card = 32
  rw [Finset.card_map]; decide

/-- The Klein bottle labeling symmetry group `kbls4` has order `32`. -/
@[simp, grind =] theorem natCard_kbls4 : Nat.card kbls4 = 32 := by
  let e : kbls4 ≃ (kleinGridGraph44 ≃g kleinGridGraph44) :=
    ⟨Subtype.val, fun φ ↦ ⟨φ, forall_mem_kbls4 φ⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_kleinGridGraph44_iso]

/-- Three-factor normal-form set presentation of `kbls4` as
`{ E^i N^j V^k : 0 ≤ i ≤ 7, j, k ∈ {0, 1} }`. -/
theorem kbls4_eq_env_set :
    (kbls4 : Set (kleinGridGraph44 ≃g kleinGridGraph44)) =
      { symE ^ i * symN ^ j * symV ^ k |
        (i : ℕ) (j : ℕ) (k : ℕ) (_ : i ≤ 7)
        (_ : j ∈ ({0, 1} : Set ℕ)) (_ : k ∈ ({0, 1} : Set ℕ)) } := by
  ext φ; constructor
  · intro _
    obtain ⟨⟨i, bN, bV⟩, rfl⟩ := surjective_kbls4Param φ
    refine ⟨i.1, if bN then 1 else 0, if bV then 1 else 0, by omega,
      by cases bN <;> simp, by cases bV <;> simp, ?_⟩
    dsimp only [kbls4Param]; cases bN <;> cases bV <;> simp
  · rintro ⟨i, j, k, -, -, -, rfl⟩
    exact mul_mem (mul_mem (pow_mem symE_mem_kbls4 i) (pow_mem symN_mem_kbls4 j))
      (pow_mem symV_mem_kbls4 k)

/-- Four-factor set presentation of `kbls4` as
`{ E^i H^j N^k V^l : 0 ≤ i ≤ 3, j, k, l ∈ {0, 1} }`. -/
theorem kbls4_eq_ehnv_set :
    (kbls4 : Set (kleinGridGraph44 ≃g kleinGridGraph44)) =
      { symE ^ i * symH ^ j * symN ^ k * symV ^ l |
        (i : ℕ) (j : ℕ) (k : ℕ) (l : ℕ) (_ : i ≤ 3)
        (_ : j ∈ ({0, 1} : Set ℕ)) (_ : k ∈ ({0, 1} : Set ℕ))
        (_ : l ∈ ({0, 1} : Set ℕ)) } := by
  rw [kbls4_eq_env_set]; ext φ; constructor
  · rintro ⟨m, k, l, hm, hk, hl, rfl⟩
    by_cases hm3 : m ≤ 3
    · exact ⟨m, 0, k, l, hm3, by simp, hk, hl, by simp⟩
    · refine ⟨m - 4, 1, k, l, by omega, by simp, hk, hl, ?_⟩
      have hm4 : m - 4 + 4 = m := by omega
      rw [pow_one, ← symE_pow_four, ← pow_add, hm4]
  · rintro ⟨i, j, k, l, hi, hj, hk, hl, rfl⟩
    rcases hj with rfl | rfl
    · exact ⟨i, k, l, by omega, hk, hl, by simp⟩
    · refine ⟨i + 4, k, l, by omega, hk, hl, ?_⟩
      rw [pow_one, ← symE_pow_four, ← pow_add]

private lemma symN_pow_eq_one_or_symN (k : ℕ) : symN ^ k = 1 ∨ symN ^ k = symN := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with h | h
    · exact Or.inr (by rw [pow_succ, h, one_mul])
    · exact Or.inl (by rw [pow_succ, h, ← sq, symN_sq])

/-- Counterexample to the literal printed index condition `i, j, l ∈ {0, 1}` in the four-factor
presentation: `symE ^ 2 ∈ kbls4`, yet `symE ^ 2` cannot be written as
`symE ^ i * symH ^ j * symN ^ k * symV ^ l` with `i, j, l ∈ {0, 1}` for any `k : ℕ`. -/
theorem symE_sq_not_mem_kbls4_literal_rhs :
    symE ^ 2 ∈ kbls4 ∧
      symE ^ 2 ∉ { symE ^ i * symH ^ j * symN ^ k * symV ^ l |
        (i : ℕ) (j : ℕ) (k : ℕ) (l : ℕ) (_ : i ≤ 3)
        (_ : i ∈ ({0, 1} : Set ℕ)) (_ : j ∈ ({0, 1} : Set ℕ))
        (_ : l ∈ ({0, 1} : Set ℕ)) } := by
  refine ⟨pow_mem symE_mem_kbls4 2, ?_⟩
  rintro ⟨i, j, k, l, -, hi, hj, hl, heq⟩
  have heval := DFunLike.congr_fun heq (0, 0)
  have hrhs : (symE ^ 2) (0, 0) = (2, 0) := by change symE (symE (0, 0)) = (2, 0); simp
  rw [hrhs] at heval
  rcases symN_pow_eq_one_or_symN k with hk | hk <;> rw [hk] at heval <;>
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp [RelIso.mul_apply] at heval

/-! ### 2. Homeomorphism-Induced Isomorphisms and Klein Bottle Labeling Equivalence -/

/-- A graph automorphism `φ` of `kleinGridGraph44` is induced by a Klein bottle homeomorphism if
there exists a topological self-homeomorphism of `TauCeti.KleinBottle` preserving
`tauCetiKleinGridLocus` and intertwining `tauCetiKleinGridVertexEmbed` with `φ`. -/
@[expose] def IsKleinBottleHomeoIso (φ : kleinGridGraph44 ≃g kleinGridGraph44) : Prop :=
  ∃ h : TauCeti.KleinBottle ≃ₜ TauCeti.KleinBottle,
    h '' tauCetiKleinGridLocus = tauCetiKleinGridLocus ∧
    ∀ v, h (tauCetiKleinGridVertexEmbed v) = tauCetiKleinGridVertexEmbed (φ v)

/-- Definitional unfolding of `IsKleinBottleHomeoIso`. -/
theorem isKleinBottleHomeoIso_def (φ : kleinGridGraph44 ≃g kleinGridGraph44) :
    IsKleinBottleHomeoIso φ =
      (∃ h : TauCeti.KleinBottle ≃ₜ TauCeti.KleinBottle,
        h '' tauCetiKleinGridLocus = tauCetiKleinGridLocus ∧
        ∀ v, h (tauCetiKleinGridVertexEmbed v) = tauCetiKleinGridVertexEmbed (φ v)) := rfl

/-- Explicit existential characterization of `IsKleinBottleHomeoIso`. -/
theorem isKleinBottleHomeoIso_iff {φ : kleinGridGraph44 ≃g kleinGridGraph44} :
    IsKleinBottleHomeoIso φ ↔
      ∃ h : TauCeti.KleinBottle ≃ₜ TauCeti.KleinBottle,
        h '' tauCetiKleinGridLocus = tauCetiKleinGridLocus ∧
        ∀ v, h (tauCetiKleinGridVertexEmbed v) = tauCetiKleinGridVertexEmbed (φ v) := Iff.rfl

/-- Equivalence between `IsKleinBottleHomeoIso` on `TauCeti.KleinBottle` and locus-preserving
self-homeomorphisms of the flat quotient model `KleinBottleTop`, obtained by conjugating along
`kleinBottleTopHomeomorph`. -/
theorem isKleinBottleHomeoIso_iff_kleinBottleTop
    {φ : kleinGridGraph44 ≃g kleinGridGraph44} :
    IsKleinBottleHomeoIso φ ↔
      ∃ h : KleinBottleTop ≃ₜ KleinBottleTop,
        h '' kleinGridLocus = kleinGridLocus ∧
        ∀ v, h (kleinGridVertexEmbed v) = kleinGridVertexEmbed (φ v) := by
  have hsymm : kleinBottleTopHomeomorph.symm '' (kleinBottleTopHomeomorph '' kleinGridLocus) =
      kleinGridLocus := by
    rw [Set.image_image]; simp
  constructor
  · rintro ⟨h, hloc, hvert⟩
    refine ⟨kleinBottleTopHomeomorph.trans (h.trans kleinBottleTopHomeomorph.symm), ?_, fun v ↦ ?_⟩
    · change ((kleinBottleTopHomeomorph.symm ∘ h) ∘ kleinBottleTopHomeomorph) ''
        kleinGridLocus = kleinGridLocus
      rw [Set.image_comp, Set.image_comp, ← tauCetiKleinGridLocus_def, hloc,
        tauCetiKleinGridLocus_def, hsymm]
    · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, ← tauCetiKleinGridVertexEmbed_def, hvert,
        tauCetiKleinGridVertexEmbed_def, kleinBottleTopHomeomorph.symm_apply_apply]
  · rintro ⟨h, hloc, hvert⟩
    refine ⟨kleinBottleTopHomeomorph.symm.trans (h.trans kleinBottleTopHomeomorph), ?_, fun v ↦ ?_⟩
    · change ((kleinBottleTopHomeomorph ∘ h) ∘ kleinBottleTopHomeomorph.symm) ''
        tauCetiKleinGridLocus = tauCetiKleinGridLocus
      rw [tauCetiKleinGridLocus_def, Set.image_comp, Set.image_comp, hsymm, hloc]
    · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, tauCetiKleinGridVertexEmbed_def,
        kleinBottleTopHomeomorph.symm_apply_apply, hvert, ← tauCetiKleinGridVertexEmbed_def]

/-- The identity graph automorphism is induced by `Homeomorph.refl TauCeti.KleinBottle`. -/
theorem isKleinBottleHomeoIso_one : IsKleinBottleHomeoIso 1 :=
  ⟨Homeomorph.refl TauCeti.KleinBottle, Set.image_id _, fun _ ↦ rfl⟩

/-- Closure of `IsKleinBottleHomeoIso` under group multiplication. -/
theorem IsKleinBottleHomeoIso.mul {φ ψ : kleinGridGraph44 ≃g kleinGridGraph44}
    (hφ : IsKleinBottleHomeoIso φ) (hψ : IsKleinBottleHomeoIso ψ) :
    IsKleinBottleHomeoIso (φ * ψ) := by
  rcases hφ with ⟨fφ, hfφ_loc, hfφ_vert⟩
  rcases hψ with ⟨fψ, hfψ_loc, hfψ_vert⟩
  refine ⟨fψ.trans fφ, ?_, fun v ↦ ?_⟩
  · change (fφ ∘ fψ) '' tauCetiKleinGridLocus = tauCetiKleinGridLocus
    rw [Set.image_comp, hfψ_loc, hfφ_loc]
  · rw [Homeomorph.trans_apply, hfψ_vert, hfφ_vert]; rfl

/-- Closure of `IsKleinBottleHomeoIso` under group inversion. -/
theorem IsKleinBottleHomeoIso.inv {φ : kleinGridGraph44 ≃g kleinGridGraph44}
    (hφ : IsKleinBottleHomeoIso φ) : IsKleinBottleHomeoIso φ⁻¹ := by
  rcases hφ with ⟨fφ, hfφ_loc, hfφ_vert⟩
  refine ⟨fφ.symm, ?_, fun v ↦ ?_⟩
  · conv_lhs => rw [← hfφ_loc]
    rw [← Set.image_comp, Homeomorph.symm_comp_self, Set.image_id]
  · have hv := hfφ_vert (φ⁻¹ v)
    rw [RelIso.apply_inv_self φ v] at hv
    exact fφ.symm_apply_eq.mpr hv.symm

/-- `symE` is induced by the topological Klein bottle homeomorphism `tauCetiHomeoE`. -/
theorem isKleinBottleHomeoIso_symE : IsKleinBottleHomeoIso symE :=
  ⟨tauCetiHomeoE, tauCetiHomeoE_image_locus, tauCetiHomeoE_vertexEmbed⟩
/-- `symH` is induced by the topological Klein bottle homeomorphism `tauCetiHomeoH`. -/
theorem isKleinBottleHomeoIso_symH : IsKleinBottleHomeoIso symH :=
  ⟨tauCetiHomeoH, tauCetiHomeoH_image_locus, tauCetiHomeoH_vertexEmbed⟩
/-- `symN` is induced by the topological Klein bottle homeomorphism `tauCetiHomeoN`. -/
theorem isKleinBottleHomeoIso_symN : IsKleinBottleHomeoIso symN :=
  ⟨tauCetiHomeoN, tauCetiHomeoN_image_locus, tauCetiHomeoN_vertexEmbed⟩
/-- `symV` is induced by the topological Klein bottle homeomorphism `tauCetiHomeoV`. -/
theorem isKleinBottleHomeoIso_symV : IsKleinBottleHomeoIso symV :=
  ⟨tauCetiHomeoV, tauCetiHomeoV_image_locus, tauCetiHomeoV_vertexEmbed⟩

/-- A graph automorphism of `kleinGridGraph44` is induced by a locus-preserving homeomorphism of
`TauCeti.KleinBottle` if and only if it belongs to `kbls4`. -/
theorem isKleinBottleHomeoIso_iff_mem_kbls4 {φ : kleinGridGraph44 ≃g kleinGridGraph44} :
    IsKleinBottleHomeoIso φ ↔ φ ∈ kbls4 := by
  refine ⟨fun _ ↦ forall_mem_kbls4 φ, fun hφ ↦ ?_⟩
  induction hφ using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl | rfl | rfl
    exacts [isKleinBottleHomeoIso_symE, isKleinBottleHomeoIso_symH,
      isKleinBottleHomeoIso_symN, isKleinBottleHomeoIso_symV]
  | one => exact isKleinBottleHomeoIso_one
  | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | inv _ _ ih => exact ih.inv

/-- Every graph automorphism of `kleinGridGraph44` is induced by a locus-preserving homeomorphism
of `TauCeti.KleinBottle`. -/
theorem isKleinBottleHomeoIso_all (φ : kleinGridGraph44 ≃g kleinGridGraph44) :
    IsKleinBottleHomeoIso φ :=
  isKleinBottleHomeoIso_iff_mem_kbls4.mpr (forall_mem_kbls4 φ)

/-- Left action of graph automorphisms `φ : kleinGridGraph44 ≃g kleinGridGraph44` on vertex
labelings `x : Fin 4 × Fin 4 → ℕ`, defined by `(labelAct φ x) v = x (φ.symm v)`. -/
@[expose] def labelAct (φ : kleinGridGraph44 ≃g kleinGridGraph44)
    (x : Fin 4 × Fin 4 → ℕ) : Fin 4 × Fin 4 → ℕ :=
  fun v ↦ x (φ.symm v)

/-- Definitional unfolding of `labelAct`. -/
theorem labelAct_def (φ : kleinGridGraph44 ≃g kleinGridGraph44) (x : Fin 4 × Fin 4 → ℕ) :
    labelAct φ x = fun v ↦ x (φ.symm v) := rfl
@[simp, grind =] theorem labelAct_apply (φ : kleinGridGraph44 ≃g kleinGridGraph44)
    (x : Fin 4 × Fin 4 → ℕ) (v : Fin 4 × Fin 4) : labelAct φ x v = x (φ.symm v) := rfl
@[simp, grind =] theorem labelAct_one (x : Fin 4 × Fin 4 → ℕ) : labelAct 1 x = x := rfl
/-- Compatibility of `labelAct` with automorphism multiplication. -/
theorem labelAct_mul (φ ψ : kleinGridGraph44 ≃g kleinGridGraph44) (x : Fin 4 × Fin 4 → ℕ) :
    labelAct (φ * ψ) x = labelAct φ (labelAct ψ x) := rfl
@[simp, grind =] theorem labelAct_inv_self (φ : kleinGridGraph44 ≃g kleinGridGraph44)
    (x : Fin 4 × Fin 4 → ℕ) : labelAct φ⁻¹ (labelAct φ x) = x := by
  rw [← labelAct_mul, inv_mul_cancel, labelAct_one]
@[simp, grind =] theorem labelAct_self_inv (φ : kleinGridGraph44 ≃g kleinGridGraph44)
    (x : Fin 4 × Fin 4 → ℕ) : labelAct φ (labelAct φ⁻¹ x) = x := by
  rw [← labelAct_mul, mul_inv_cancel, labelAct_one]

private lemma isC4FaceMagicK44_explicit_iff {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    IsC4FaceMagicK44 x val ↔
      (Function.Injective x ∧ ∀ v, 1 ≤ x v ∧ x v ≤ 16) ∧
      (x (0, 0) + x (0, 1) + x (1, 1) + x (1, 0) = val ∧
       x (0, 1) + x (0, 2) + x (1, 2) + x (1, 1) = val ∧
       x (0, 2) + x (0, 3) + x (1, 3) + x (1, 2) = val ∧
       x (0, 3) + x (0, 0) + x (1, 0) + x (1, 3) = val) ∧
      (x (1, 0) + x (1, 1) + x (2, 1) + x (2, 0) = val ∧
       x (1, 1) + x (1, 2) + x (2, 2) + x (2, 1) = val ∧
       x (1, 2) + x (1, 3) + x (2, 3) + x (2, 2) = val ∧
       x (1, 3) + x (1, 0) + x (2, 0) + x (2, 3) = val) ∧
      (x (2, 0) + x (2, 1) + x (3, 1) + x (3, 0) = val ∧
       x (2, 1) + x (2, 2) + x (3, 2) + x (3, 1) = val ∧
       x (2, 2) + x (2, 3) + x (3, 3) + x (3, 2) = val ∧
       x (2, 3) + x (2, 0) + x (3, 0) + x (3, 3) = val) ∧
      (x (3, 0) + x (3, 1) + x (0, 2) + x (0, 3) = val ∧
       x (3, 1) + x (3, 2) + x (0, 1) + x (0, 2) = val ∧
       x (3, 2) + x (3, 3) + x (0, 0) + x (0, 1) = val ∧
       x (3, 3) + x (3, 0) + x (0, 3) + x (0, 0) = val) := by
  rw [isC4FaceMagicK44_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hi, hs⟩ ↦
    ⟨⟨hi 0 0, hi 0 1, hi 0 2, hi 0 3⟩, ⟨hi 1 0, hi 1 1, hi 1 2, hi 1 3⟩,
     ⟨hi 2 0, hi 2 1, hi 2 2, hi 2 3⟩, ⟨hs 0, hs 1, hs 2, hs 3⟩⟩, ?_⟩
  rintro ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩, ⟨h20, h21, h22, h23⟩, ⟨s0, s1, s2, s3⟩⟩
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23]
  · fin_cases j; exacts [s0, s1, s2, s3]

private lemma rev0 : (0 : Fin 4).rev = 3 := rfl
private lemma rev1 : (1 : Fin 4).rev = 2 := rfl
private lemma rev2 : (2 : Fin 4).rev = 1 := rfl
private lemma rev3 : (3 : Fin 4).rev = 0 := rfl
private lemma symE_symm_0 (j : Fin 4) : symE.symm (0, j) = (3, j.rev) := by simp
private lemma symE_symm_1 (j : Fin 4) : symE.symm (1, j) = (0, j) := by simp
private lemma symE_symm_2 (j : Fin 4) : symE.symm (2, j) = (1, j) := by simp
private lemma symE_symm_3 (j : Fin 4) : symE.symm (3, j) = (2, j) := by simp
private lemma symN_symm_0 (i : Fin 4) : symN.symm (i, 0) = (i, 2) := by simp
private lemma symN_symm_1 (i : Fin 4) : symN.symm (i, 1) = (i, 3) := by simp
private lemma symN_symm_2 (i : Fin 4) : symN.symm (i, 2) = (i, 0) := by simp
private lemma symN_symm_3 (i : Fin 4) : symN.symm (i, 3) = (i, 1) := by simp
private lemma symV_symm_0 (j : Fin 4) : symV.symm (0, j) = (0, j) := by simp
private lemma symV_symm_1 (j : Fin 4) : symV.symm (1, j) = (3, j.rev) := by
  rw [symV_symm_apply]; rfl
private lemma symV_symm_2 (j : Fin 4) : symV.symm (2, j) = (2, j.rev) := by
  rw [symV_symm_apply]; rfl
private lemma symV_symm_3 (j : Fin 4) : symV.symm (3, j) = (1, j.rev) := by
  rw [symV_symm_apply]; rfl

private lemma isC4FaceMagicK44_labelAct_symE {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) : IsC4FaceMagicK44 (labelAct symE x) val := by
  obtain ⟨⟨hinj, hbdd⟩, h0, h1, h2, hs⟩ := isC4FaceMagicK44_explicit_iff.mp hx
  refine isC4FaceMagicK44_explicit_iff.mpr
    ⟨⟨hinj.comp symE.symm.injective, fun v ↦ hbdd (symE.symm v)⟩, ?_⟩
  simp only [labelAct_apply, symE_symm_0, symE_symm_1, symE_symm_2, symE_symm_3,
    rev0, rev1, rev2, rev3]; omega

private lemma isC4FaceMagicK44_labelAct_symN {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) : IsC4FaceMagicK44 (labelAct symN x) val := by
  obtain ⟨⟨hinj, hbdd⟩, h0, h1, h2, hs⟩ := isC4FaceMagicK44_explicit_iff.mp hx
  refine isC4FaceMagicK44_explicit_iff.mpr
    ⟨⟨hinj.comp symN.symm.injective, fun v ↦ hbdd (symN.symm v)⟩, ?_⟩
  simp only [labelAct_apply, symN_symm_0, symN_symm_1, symN_symm_2, symN_symm_3]; omega

private lemma isC4FaceMagicK44_labelAct_symV {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) : IsC4FaceMagicK44 (labelAct symV x) val := by
  obtain ⟨⟨hinj, hbdd⟩, h0, h1, h2, hs⟩ := isC4FaceMagicK44_explicit_iff.mp hx
  refine isC4FaceMagicK44_explicit_iff.mpr
    ⟨⟨hinj.comp symV.symm.injective, fun v ↦ hbdd (symV.symm v)⟩, ?_⟩
  simp only [labelAct_apply, symV_symm_0, symV_symm_1, symV_symm_2, symV_symm_3,
    rev0, rev1, rev2, rev3]; omega

private lemma isC4FaceMagicK44_labelAct_of_mem {φ : kleinGridGraph44 ≃g kleinGridGraph44}
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (hx : IsC4FaceMagicK44 x val) :
    IsC4FaceMagicK44 (labelAct φ x) val := by
  have hmem : φ ∈ (kbls4 : Set (kleinGridGraph44 ≃g kleinGridGraph44)) := forall_mem_kbls4 φ
  rw [kbls4_eq_env_set] at hmem
  rcases hmem with ⟨i, j, k, -, -, -, rfl⟩
  have hpow : ∀ {g : kleinGridGraph44 ≃g kleinGridGraph44},
      (∀ {z : Fin 4 × Fin 4 → ℕ}, IsC4FaceMagicK44 z val → IsC4FaceMagicK44 (labelAct g z) val) →
      ∀ (n : ℕ) {z : Fin 4 × Fin 4 → ℕ},
        IsC4FaceMagicK44 z val → IsC4FaceMagicK44 (labelAct (g ^ n) z) val := by
    intro g hg n; induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih => intro z hz; rw [pow_succ', labelAct_mul]; exact hg (ih hz)
  rw [labelAct_mul, labelAct_mul]
  exact hpow isC4FaceMagicK44_labelAct_symE i
    (hpow isC4FaceMagicK44_labelAct_symN j (hpow isC4FaceMagicK44_labelAct_symV k hx))

/-- Every graph automorphism of `kleinGridGraph44` preserves $C_4$-face-magic labelings and their
face-magic value. -/
@[simp, grind =] theorem isC4FaceMagicK44_labelAct_iff (φ : kleinGridGraph44 ≃g kleinGridGraph44)
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    IsC4FaceMagicK44 (labelAct φ x) val ↔ IsC4FaceMagicK44 x val :=
  ⟨fun h ↦ by simpa using isC4FaceMagicK44_labelAct_of_mem (φ := φ⁻¹) h,
   isC4FaceMagicK44_labelAct_of_mem⟩

/-- Two vertex labelings `x` and `y` on `kleinGridGraph44` are Klein bottle labeling equivalent if
there exists a graph automorphism `φ` induced by a Klein bottle homeomorphism such that
`x v = y (φ v)` for all `v`. -/
@[expose] def IsKleinBottleLabelingEquiv (x y : Fin 4 × Fin 4 → ℕ) : Prop :=
  ∃ φ : kleinGridGraph44 ≃g kleinGridGraph44,
    IsKleinBottleHomeoIso φ ∧ ∀ v, x v = y (φ v)

/-- Definitional unfolding of `IsKleinBottleLabelingEquiv`. -/
theorem isKleinBottleLabelingEquiv_def (x y : Fin 4 × Fin 4 → ℕ) :
    IsKleinBottleLabelingEquiv x y =
      (∃ φ : kleinGridGraph44 ≃g kleinGridGraph44,
        IsKleinBottleHomeoIso φ ∧ ∀ v, x v = y (φ v)) := rfl

/-- Explicit existential characterization of `IsKleinBottleLabelingEquiv`. -/
theorem isKleinBottleLabelingEquiv_iff {x y : Fin 4 × Fin 4 → ℕ} :
    IsKleinBottleLabelingEquiv x y ↔
      ∃ φ : kleinGridGraph44 ≃g kleinGridGraph44,
        IsKleinBottleHomeoIso φ ∧ ∀ v, x v = y (φ v) := Iff.rfl

/-- Characterization of Klein bottle labeling equivalence via the `kbls4` orbit action
`labelAct`. -/
theorem isKleinBottleLabelingEquiv_iff_exists_kbls4 {x y : Fin 4 × Fin 4 → ℕ} :
    IsKleinBottleLabelingEquiv x y ↔ ∃ φ ∈ kbls4, y = labelAct φ x := by
  constructor
  · rintro ⟨φ, hφ, hxy⟩
    refine ⟨φ, isKleinBottleHomeoIso_iff_mem_kbls4.mp hφ, funext fun u ↦ ?_⟩
    have hu := hxy (φ.symm u); rw [φ.apply_symm_apply] at hu; exact hu.symm
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, isKleinBottleHomeoIso_iff_mem_kbls4.mpr hφ, fun v ↦ by simp⟩

/-- `IsKleinBottleLabelingEquiv` is an equivalence relation on labelings `Fin 4 × Fin 4 → ℕ`. -/
theorem equivalence_isKleinBottleLabelingEquiv : Equivalence IsKleinBottleLabelingEquiv where
  refl _ := isKleinBottleLabelingEquiv_iff_exists_kbls4.mpr ⟨1, one_mem kbls4, rfl⟩
  symm hxy := by
    obtain ⟨φ, hφ, rfl⟩ := isKleinBottleLabelingEquiv_iff_exists_kbls4.mp hxy
    exact isKleinBottleLabelingEquiv_iff_exists_kbls4.mpr
      ⟨φ⁻¹, inv_mem hφ, (labelAct_inv_self φ _).symm⟩
  trans hxy hyz := by
    obtain ⟨φ, hφ, rfl⟩ := isKleinBottleLabelingEquiv_iff_exists_kbls4.mp hxy
    obtain ⟨ψ, hψ, rfl⟩ := isKleinBottleLabelingEquiv_iff_exists_kbls4.mp hyz
    exact isKleinBottleLabelingEquiv_iff_exists_kbls4.mpr
      ⟨ψ * φ, mul_mem hψ hφ, (labelAct_mul ψ φ _).symm⟩

/-! ### 3. Properly Symmetrized Labelings, Orbit Uniqueness, and Concrete Symmetrization -/

/-- A labeling `y : Fin 4 × Fin 4 → ℕ` is properly symmetrized if `y (0, 0) = 1` and
`min (y (1, 1)) (y (1, 2)) < min (y (3, 1)) (y (3, 2))`. -/
@[expose] def IsProperlySymmetrized (y : Fin 4 × Fin 4 → ℕ) : Prop :=
  y (0, 0) = 1 ∧ min (y (1, 1)) (y (1, 2)) < min (y (3, 1)) (y (3, 2))

/-- Definitional unfolding of `IsProperlySymmetrized`. -/
theorem isProperlySymmetrized_def (y : Fin 4 × Fin 4 → ℕ) :
    IsProperlySymmetrized y =
      (y (0, 0) = 1 ∧ min (y (1, 1)) (y (1, 2)) < min (y (3, 1)) (y (3, 2))) := rfl
@[simp, grind =] theorem isProperlySymmetrized_iff {y : Fin 4 × Fin 4 → ℕ} :
    IsProperlySymmetrized y ↔
      y (0, 0) = 1 ∧ min (y (1, 1)) (y (1, 2)) < min (y (3, 1)) (y (3, 2)) := Iff.rfl

/-- `kbls4` acts freely via `labelAct` on injective labelings `Fin 4 × Fin 4 → ℕ`. -/
theorem labelAct_injective_of_injective {x : Fin 4 × Fin 4 → ℕ} (hx : Function.Injective x) :
    Function.Injective (fun φ : kleinGridGraph44 ≃g kleinGridGraph44 ↦ labelAct φ x) :=
  fun _ _ h ↦ RelIso.symm_bijective.injective (RelIso.ext fun v ↦ hx (congr_fun h v))

private lemma rawKbls4Param_origin_eq_iff (p : Fin 8 × Bool × Bool) :
    rawKbls4Param p (0, 0) = (0, 0) ↔ p = (0, false, false) ∨ p = (0, false, true) := by
  revert p; decide

private lemma iso_apply_origin_eq_iff (ψ : kleinGridGraph44 ≃g kleinGridGraph44) :
    ψ (0, 0) = (0, 0) ↔ ψ = 1 ∨ ψ = symV := by
  obtain ⟨p, rfl⟩ := surjective_kbls4Param ψ
  rw [kbls4Param_apply_eq_raw, rawKbls4Param_origin_eq_iff]; refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · exact Or.inl (by simp [kbls4Param])
    · exact Or.inr (by simp [kbls4Param])
  · rintro (h | h)
    · exact Or.inl (injective_kbls4Param (h.trans (by simp [kbls4Param])))
    · exact Or.inr (injective_kbls4Param (h.trans (by simp [kbls4Param])))

private lemma min_col1_ne_min_col3_of_injective {w : Fin 4 × Fin 4 → ℕ}
    (hw : Function.Injective w) :
    min (w (1, 1)) (w (1, 2)) ≠ min (w (3, 1)) (w (3, 2)) := by
  rcases min_choice (w (1, 1)) (w (1, 2)) with h₁ | h₁ <;>
    rcases min_choice (w (3, 1)) (w (3, 2)) with h₂ | h₂ <;>
    rw [h₁, h₂] <;> intro heq <;> have hv := hw heq <;> revert hv <;> decide

/-- Every $C_4$-face-magic labeling on `kleinGridGraph44` with face-magic value `34` is Klein
bottle labeling equivalent to a unique properly symmetrized $C_4$-face-magic labeling. -/
theorem existsUnique_properlySymmetrized_equiv {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsC4FaceMagicK44 x 34) :
    ∃! y : Fin 4 × Fin 4 → ℕ,
      IsC4FaceMagicK44 y 34 ∧ IsKleinBottleLabelingEquiv x y ∧ IsProperlySymmetrized y := by
  obtain ⟨hbij, -⟩ := isCnFaceMagicLabeling_iff.mp hx
  have hcard : Nat.card kleinGridEmbedding44.toSurfaceModel.graph.V = 16 := by
    change Nat.card (Fin 4 × Fin 4) = 16; rw [Nat.card_prod, Nat.card_fin]
  have h1mem : (1 : ℕ) ∈ Set.Icc 1 (Nat.card kleinGridEmbedding44.toSurfaceModel.graph.V) := by
    rw [hcard]; exact ⟨le_rfl, by decide⟩
  obtain ⟨v₀, -, hv₀⟩ := hbij.surjOn h1mem
  change x v₀ = 1 at hv₀
  obtain ⟨⟨i₀, bN₀⟩, hparam₀⟩ := exists_en_apply_origin v₀
  let φ₀ : kleinGridGraph44 ≃g kleinGridGraph44 := (kbls4Param (i₀, bN₀, false))⁻¹
  have hφ₀_symm : φ₀.symm (0, 0) = v₀ := by
    change kbls4Param (i₀, bN₀, false) (0, 0) = v₀; rw [kbls4Param_apply_eq_raw, hparam₀]
  let w := labelAct φ₀ x
  have hw_magic : IsC4FaceMagicK44 w 34 := (isC4FaceMagicK44_labelAct_iff φ₀).mpr hx
  have hw_inj : Function.Injective w := (isC4FaceMagicK44_iff.mp hw_magic).1.1
  have hw00 : w (0, 0) = 1 := by change x (φ₀.symm (0, 0)) = 1; rw [hφ₀_symm, hv₀]
  have hV_00 : labelAct symV w (0, 0) = 1 := by change w (symV.symm (0, 0)) = 1; simpa using hw00
  have hV_min1 : min (labelAct symV w (1, 1)) (labelAct symV w (1, 2)) =
      min (w (3, 1)) (w (3, 2)) := by
    simp only [labelAct_apply, symV_symm_1, rev1, rev2]; exact min_comm (w (3, 2)) (w (3, 1))
  have hV_min3 : min (labelAct symV w (3, 1)) (labelAct symV w (3, 2)) =
      min (w (1, 1)) (w (1, 2)) := by
    simp only [labelAct_apply, symV_symm_3, rev1, rev2]; exact min_comm (w (1, 2)) (w (1, 1))
  have huniq_step : ∀ y' : Fin 4 × Fin 4 → ℕ,
      IsKleinBottleLabelingEquiv x y' → y' (0, 0) = 1 → y' = w ∨ y' = labelAct symV w := by
    intro y' heqv hy'00
    obtain ⟨φ, -, rfl⟩ := isKleinBottleLabelingEquiv_iff_exists_kbls4.mp heqv
    let ψ := φ * φ₀⁻¹
    have hy'_eq : labelAct φ x = labelAct ψ w := by
      dsimp only [ψ, w]; rw [labelAct_mul, labelAct_inv_self]
    rw [hy'_eq] at hy'00 ⊢
    have hψ_symm : ψ.symm (0, 0) = (0, 0) := hw_inj (hy'00.trans hw00.symm)
    have hψ_00 : ψ (0, 0) = (0, 0) := by
      conv_lhs => rw [← hψ_symm]
      exact ψ.apply_symm_apply (0, 0)
    rcases (iso_apply_origin_eq_iff ψ).mp hψ_00 with hψ1 | hψV
    · exact Or.inl (by rw [hψ1, labelAct_one])
    · exact Or.inr (by rw [hψV])
  rcases lt_or_gt_of_ne (min_col1_ne_min_col3_of_injective hw_inj) with hlt | hgt
  · refine ⟨w, ⟨hw_magic, isKleinBottleLabelingEquiv_iff_exists_kbls4.mpr
      ⟨φ₀, forall_mem_kbls4 φ₀, rfl⟩, hw00, hlt⟩, ?_⟩
    rintro y' ⟨-, heqv, hy'00, hy'min⟩
    rcases huniq_step y' heqv hy'00 with rfl | rfl
    · rfl
    · rw [hV_min1, hV_min3] at hy'min; exact absurd hlt (not_lt_of_gt hy'min)
  · refine ⟨labelAct symV w, ⟨(isC4FaceMagicK44_labelAct_iff symV).mpr hw_magic,
      isKleinBottleLabelingEquiv_iff_exists_kbls4.mpr
        ⟨symV * φ₀, forall_mem_kbls4 _, (labelAct_mul symV φ₀ x).symm⟩,
      hV_00, by rw [hV_min1, hV_min3]; exact hgt⟩, ?_⟩
    rintro y' ⟨-, heqv, hy'00, hy'min⟩
    rcases huniq_step y' heqv hy'00 with rfl | rfl
    · exact absurd hgt (not_lt_of_gt hy'min)
    · rfl

/-- Concrete unsymmetrized $C_4$-face-magic labeling on `kleinGridGraph44` with columns
`[8, 1, 7, 2]`, `[11, 14, 12, 13]`, `[6, 3, 5, 4]`, and `[9, 16, 10, 15]`. -/
@[expose] def exampleUnsymmetrizedY : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 8  | (0, 1) => 1  | (0, 2) => 7  | (0, 3) => 2
  | (1, 0) => 11 | (1, 1) => 14 | (1, 2) => 12 | (1, 3) => 13
  | (2, 0) => 6  | (2, 1) => 3  | (2, 2) => 5  | (2, 3) => 4
  | (3, 0) => 9  | (3, 1) => 16 | (3, 2) => 10 | (3, 3) => 15

private def exampleUnsymmetrizedYInv : ℕ → Fin 4 × Fin 4
  | 1  => (0, 1) | 2  => (0, 3) | 3  => (2, 1) | 4  => (2, 3)
  | 5  => (2, 2) | 6  => (2, 0) | 7  => (0, 2) | 8  => (0, 0)
  | 9  => (3, 0) | 10 => (3, 2) | 11 => (1, 0) | 12 => (1, 2)
  | 13 => (1, 3) | 14 => (1, 1) | 15 => (3, 3) | _  => (3, 1)

/-- `exampleUnsymmetrizedY` is a $C_4$-face-magic labeling on `kleinGridGraph44` with magic value
`34`. -/
theorem isC4FaceMagicK44_exampleUnsymmetrizedY : IsC4FaceMagicK44 exampleUnsymmetrizedY 34 := by
  rw [isC4FaceMagicK44_iff]
  have hleft : Function.LeftInverse exampleUnsymmetrizedYInv exampleUnsymmetrizedY := by
    rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  exact ⟨⟨hleft.injective, by decide⟩, by decide, by decide⟩

/-- `exampleUnsymmetrizedY` is not properly symmetrized (`exampleUnsymmetrizedY (0, 0) = 8 ≠ 1`). -/
theorem not_isProperlySymmetrized_exampleUnsymmetrizedY :
    ¬ IsProperlySymmetrized exampleUnsymmetrizedY := by rw [isProperlySymmetrized_iff]; decide

/-- Applying `symV * symH * symN` via `labelAct` transforms `exampleUnsymmetrizedY` into its
properly symmetrized representative. -/
theorem isProperlySymmetrized_exampleUnsymmetrizedY_sym :
    IsProperlySymmetrized (labelAct (symV * symH * symN) exampleUnsymmetrizedY) := by
  rw [isProperlySymmetrized_iff, labelAct_mul, labelAct_mul]
  simp only [labelAct_apply, symV_symm_0, symV_symm_1, symV_symm_3, symH_symm_apply,
    symN_symm_1, symN_symm_2, symN_symm_3, rev0, rev1, rev2]
  decide

/-- `labelAct (symV * symH * symN) exampleUnsymmetrizedY` is $C_4$-face-magic with magic value
`34` and Klein bottle labeling equivalent to `exampleUnsymmetrizedY`. -/
theorem isC4FaceMagicK44_exampleUnsymmetrizedY_sym :
    IsC4FaceMagicK44 (labelAct (symV * symH * symN) exampleUnsymmetrizedY) 34 ∧
      IsKleinBottleLabelingEquiv exampleUnsymmetrizedY
        (labelAct (symV * symH * symN) exampleUnsymmetrizedY) :=
  ⟨(isC4FaceMagicK44_labelAct_iff _).mpr isC4FaceMagicK44_exampleUnsymmetrizedY,
   isKleinBottleLabelingEquiv_iff_exists_kbls4.mpr ⟨_, forall_mem_kbls4 _, rfl⟩⟩

/-! ### 4. Standard Labelings, Vertical Cycle Operations, and Extended Edge Sums -/

/-- A labeling `y : Fin 4 × Fin 4 → ℕ` is a standard labeling if it is properly symmetrized and
satisfies `y (1, 0) > y (1, 3)`, `y (2, 0) < y (2, 3)`, and `y (3, 0) > y (3, 3)`. -/
@[expose] def IsStandardLabeling (y : Fin 4 × Fin 4 → ℕ) : Prop :=
  IsProperlySymmetrized y ∧ y (1, 0) > y (1, 3) ∧ y (2, 0) < y (2, 3) ∧ y (3, 0) > y (3, 3)

/-- Definitional unfolding of `IsStandardLabeling`. -/
theorem isStandardLabeling_def (y : Fin 4 × Fin 4 → ℕ) :
    IsStandardLabeling y =
      (IsProperlySymmetrized y ∧
        y (1, 0) > y (1, 3) ∧ y (2, 0) < y (2, 3) ∧ y (3, 0) > y (3, 3)) := rfl
@[simp, grind =] theorem isStandardLabeling_iff {y : Fin 4 × Fin 4 → ℕ} :
    IsStandardLabeling y ↔
      IsProperlySymmetrized y ∧
        y (1, 0) > y (1, 3) ∧ y (2, 0) < y (2, 3) ∧ y (3, 0) > y (3, 3) := Iff.rfl

/-- Elementary vertical cycle operation $\widehat{V}_k$ on column `k : Fin 4`, reversing column `k`
via `(k, j) ↦ (k, j.rev)` while leaving all other columns unchanged. -/
@[expose] def elemVertCycle (k : Fin 4) (x : Fin 4 × Fin 4 → ℕ) : Fin 4 × Fin 4 → ℕ :=
  fun v ↦ if v.1 = k then x (v.1, v.2.rev) else x v

/-- Definitional unfolding of `elemVertCycle`. -/
theorem elemVertCycle_def (k : Fin 4) (x : Fin 4 × Fin 4 → ℕ) :
    elemVertCycle k x = fun v ↦ if v.1 = k then x (v.1, v.2.rev) else x v := rfl
@[simp, grind =] theorem elemVertCycle_apply (k : Fin 4) (x : Fin 4 × Fin 4 → ℕ)
    (v : Fin 4 × Fin 4) :
    elemVertCycle k x v = if v.1 = k then x (v.1, v.2.rev) else x v := rfl

/-- Each elementary vertical cycle operation `elemVertCycle k` is an involution. -/
@[simp, grind =] theorem elemVertCycle_involutive (k : Fin 4) (x : Fin 4 × Fin 4 → ℕ) :
    elemVertCycle k (elemVertCycle k x) = x := by
  ext ⟨i, j⟩; simp only [elemVertCycle_apply]; split_ifs with hik <;> simp [hik, Fin.rev_rev]

/-- Elementary vertical cycle operations on arbitrary columns commute. -/
theorem elemVertCycle_comm (k₁ k₂ : Fin 4) (x : Fin 4 × Fin 4 → ℕ) :
    elemVertCycle k₁ (elemVertCycle k₂ x) = elemVertCycle k₂ (elemVertCycle k₁ x) := by
  ext ⟨i, j⟩; simp only [elemVertCycle_apply]; split_ifs <;> rfl

/-- Composition of a sequence `ks` of elementary vertical cycle operations on non-zero columns
`{k : Fin 4 // k ≠ 0}` (corresponding to 1-based columns `{2, 3, 4}`). -/
@[expose] def vertCycleSeq (ks : List {k : Fin 4 // k ≠ 0})
    (x : Fin 4 × Fin 4 → ℕ) : Fin 4 × Fin 4 → ℕ :=
  ks.foldr (fun k acc ↦ elemVertCycle k.1 acc) x

/-- Definitional unfolding of `vertCycleSeq`. -/
theorem vertCycleSeq_def (ks : List {k : Fin 4 // k ≠ 0}) (x : Fin 4 × Fin 4 → ℕ) :
    vertCycleSeq ks x = ks.foldr (fun k acc ↦ elemVertCycle k.1 acc) x := rfl
@[simp, grind =] theorem vertCycleSeq_nil (x : Fin 4 × Fin 4 → ℕ) : vertCycleSeq [] x = x := rfl
@[simp, grind =] theorem vertCycleSeq_cons (k : {k : Fin 4 // k ≠ 0})
    (ks : List {k : Fin 4 // k ≠ 0}) (x : Fin 4 × Fin 4 → ℕ) :
    vertCycleSeq (k :: ks) x = elemVertCycle k.1 (vertCycleSeq ks x) := rfl
/-- `vertCycleSeq` converts list concatenation into composition. -/
theorem vertCycleSeq_append (ks₁ ks₂ : List {k : Fin 4 // k ≠ 0}) (x : Fin 4 × Fin 4 → ℕ) :
    vertCycleSeq (ks₁ ++ ks₂) x = vertCycleSeq ks₁ (vertCycleSeq ks₂ x) := List.foldr_append

/-- Applying the reversed sequence `ks.reverse` inverts `vertCycleSeq ks`. -/
@[simp, grind =] theorem vertCycleSeq_reverse_comp (ks : List {k : Fin 4 // k ≠ 0})
    (x : Fin 4 × Fin 4 → ℕ) : vertCycleSeq ks.reverse (vertCycleSeq ks x) = x := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.reverse_cons, vertCycleSeq_append, vertCycleSeq_cons, vertCycleSeq_nil,
      vertCycleSeq_cons, elemVertCycle_involutive, ih]

/-- Two labelings `x` and `y` are vertical cycle equivalent if some sequence of elementary vertical
cycle operations on columns `{1, 2, 3}` (1-based `{2, 3, 4}`) transforms `x` into `y`. -/
@[expose] def IsVerticalCycleEquiv (x y : Fin 4 × Fin 4 → ℕ) : Prop :=
  ∃ ks : List {k : Fin 4 // k ≠ 0}, vertCycleSeq ks x = y

/-- Definitional unfolding of `IsVerticalCycleEquiv`. -/
theorem isVerticalCycleEquiv_def (x y : Fin 4 × Fin 4 → ℕ) :
    IsVerticalCycleEquiv x y = (∃ ks : List {k : Fin 4 // k ≠ 0}, vertCycleSeq ks x = y) := rfl
/-- Explicit existential characterization of `IsVerticalCycleEquiv`. -/
theorem isVerticalCycleEquiv_iff {x y : Fin 4 × Fin 4 → ℕ} :
    IsVerticalCycleEquiv x y ↔ ∃ ks : List {k : Fin 4 // k ≠ 0}, vertCycleSeq ks x = y := Iff.rfl

/-- `IsVerticalCycleEquiv` is an equivalence relation on labelings `Fin 4 × Fin 4 → ℕ`. -/
theorem equivalence_isVerticalCycleEquiv : Equivalence IsVerticalCycleEquiv where
  refl _ := ⟨[], rfl⟩
  symm := fun ⟨ks, h⟩ ↦ ⟨ks.reverse, h ▸ vertCycleSeq_reverse_comp ks _⟩
  trans := fun ⟨ks₁, h₁⟩ ⟨ks₂, h₂⟩ ↦ ⟨ks₂ ++ ks₁, by rw [vertCycleSeq_append, h₁, h₂]⟩

/-- Canonical 8-element combination of elementary vertical cycle operations on columns `1, 2, 3`
indexed by `b : Bool × Bool × Bool`. -/
@[expose] def vertCycleCombo (b : Bool × Bool × Bool)
    (x : Fin 4 × Fin 4 → ℕ) : Fin 4 × Fin 4 → ℕ :=
  (if b.1 then elemVertCycle 1 else id)
    ((if b.2.1 then elemVertCycle 2 else id) ((if b.2.2 then elemVertCycle 3 else id) x))

/-- Definitional unfolding of `vertCycleCombo`. -/
theorem vertCycleCombo_def (b : Bool × Bool × Bool) (x : Fin 4 × Fin 4 → ℕ) :
    vertCycleCombo b x =
      (if b.1 then elemVertCycle 1 else id)
        ((if b.2.1 then elemVertCycle 2 else id) ((if b.2.2 then elemVertCycle 3 else id) x)) := rfl

@[simp, grind =] theorem vertCycleCombo_zero (b : Bool × Bool × Bool) (x : Fin 4 × Fin 4 → ℕ)
    (j : Fin 4) : vertCycleCombo b x (0, j) = x (0, j) := by
  rcases b with ⟨b₁, b₂, b₃⟩; cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
@[simp, grind =] theorem vertCycleCombo_one (b : Bool × Bool × Bool) (x : Fin 4 × Fin 4 → ℕ)
    (j : Fin 4) : vertCycleCombo b x (1, j) = if b.1 then x (1, j.rev) else x (1, j) := by
  rcases b with ⟨b₁, b₂, b₃⟩; cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
@[simp, grind =] theorem vertCycleCombo_two (b : Bool × Bool × Bool) (x : Fin 4 × Fin 4 → ℕ)
    (j : Fin 4) : vertCycleCombo b x (2, j) = if b.2.1 then x (2, j.rev) else x (2, j) := by
  rcases b with ⟨b₁, b₂, b₃⟩; cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
@[simp, grind =] theorem vertCycleCombo_three (b : Bool × Bool × Bool) (x : Fin 4 × Fin 4 → ℕ)
    (j : Fin 4) : vertCycleCombo b x (3, j) = if b.2.2 then x (3, j.rev) else x (3, j) := by
  rcases b with ⟨b₁, b₂, b₃⟩; cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
/-- Evaluating `vertCycleCombo` at `(false, false, false)` returns `x` unchanged. -/
theorem vertCycleCombo_false (x : Fin 4 × Fin 4 → ℕ) :
    vertCycleCombo (false, false, false) x = x := rfl

private def vertCycleComboToList (b : Bool × Bool × Bool) : List {k : Fin 4 // k ≠ 0} :=
  (if b.1 then [⟨1, by decide⟩] else []) ++
    (if b.2.1 then [⟨2, by decide⟩] else []) ++ (if b.2.2 then [⟨3, by decide⟩] else [])

private lemma vertCycleSeq_toList_eq_combo (b : Bool × Bool × Bool) (x : Fin 4 × Fin 4 → ℕ) :
    vertCycleSeq (vertCycleComboToList b) x = vertCycleCombo b x := by
  rcases b with ⟨b₁, b₂, b₃⟩; cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

private def toggleCombo (k : {k : Fin 4 // k ≠ 0}) (b : Bool × Bool × Bool) :
    Bool × Bool × Bool :=
  if k.1 = 1 then (!b.1, b.2.1, b.2.2)
  else if k.1 = 2 then (b.1, !b.2.1, b.2.2) else (b.1, b.2.1, !b.2.2)

private lemma elemVertCycle_vertCycleCombo (k : {k : Fin 4 // k ≠ 0}) (b : Bool × Bool × Bool)
    (x : Fin 4 × Fin 4 → ℕ) :
    elemVertCycle k.1 (vertCycleCombo b x) = vertCycleCombo (toggleCombo k b) x := by
  rcases k with ⟨k, hk⟩; rcases b with ⟨b₁, b₂, b₃⟩; ext ⟨i, j⟩
  fin_cases k
  · exact absurd rfl hk
  · fin_cases i <;> cases b₁ <;> simp [toggleCombo, Fin.rev_rev]
  · fin_cases i <;> cases b₂ <;> simp [toggleCombo, Fin.rev_rev]
  · fin_cases i <;> cases b₃ <;> simp [toggleCombo, Fin.rev_rev]

private lemma exists_combo_of_vertCycleSeq (ks : List {k : Fin 4 // k ≠ 0})
    (x : Fin 4 × Fin 4 → ℕ) :
    ∃ b : Bool × Bool × Bool, vertCycleSeq ks x = vertCycleCombo b x := by
  induction ks with
  | nil => exact ⟨(false, false, false), rfl⟩
  | cons k ks ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨toggleCombo k b, by rw [vertCycleSeq_cons, hb, elemVertCycle_vertCycleCombo]⟩

/-- Vertical cycle equivalence is generated by the 8 commuting combinations `vertCycleCombo b`. -/
theorem isVerticalCycleEquiv_iff_exists_combo {x y : Fin 4 × Fin 4 → ℕ} :
    IsVerticalCycleEquiv x y ↔ ∃ b : Bool × Bool × Bool, vertCycleCombo b x = y := by
  refine ⟨fun ⟨ks, h⟩ ↦ ?_, fun ⟨b, h⟩ ↦ ⟨vertCycleComboToList b,
    (vertCycleSeq_toList_eq_combo b x).trans h⟩⟩
  obtain ⟨b, hb⟩ := exists_combo_of_vertCycleSeq ks x
  exact ⟨b, hb.symm.trans h⟩

/-- First column-0 vertical edge sum $a_1 = x_{1,1} + x_{1,2}$ (`x (0, 0) + x (0, 1)`). -/
@[expose] def edgeSumA1 (x : Fin 4 × Fin 4 → ℕ) : ℕ := x (0, 0) + x (0, 1)
/-- Second column-0 vertical edge sum $a_2 = x_{1,2} + x_{1,3}$ (`x (0, 1) + x (0, 2)`). -/
@[expose] def edgeSumA2 (x : Fin 4 × Fin 4 → ℕ) : ℕ := x (0, 1) + x (0, 2)
/-- Third column-0 vertical edge sum $a_3 = x_{1,4} + x_{1,1}$ (`x (0, 3) + x (0, 0)`). -/
@[expose] def edgeSumA3 (x : Fin 4 × Fin 4 → ℕ) : ℕ := x (0, 3) + x (0, 0)

/-- Definitional unfolding of `edgeSumA1`. -/
theorem edgeSumA1_def (x : Fin 4 × Fin 4 → ℕ) : edgeSumA1 x = x (0, 0) + x (0, 1) := rfl
/-- Definitional unfolding of `edgeSumA2`. -/
theorem edgeSumA2_def (x : Fin 4 × Fin 4 → ℕ) : edgeSumA2 x = x (0, 1) + x (0, 2) := rfl
/-- Definitional unfolding of `edgeSumA3`. -/
theorem edgeSumA3_def (x : Fin 4 × Fin 4 → ℕ) : edgeSumA3 x = x (0, 3) + x (0, 0) := rfl

/-- Upper bound `edgeSumA1 x ≤ val` for any $C_4$-face-magic labeling `x` with value `val`. -/
theorem edgeSumA1_le {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (hx : IsC4FaceMagicK44 x val) :
    edgeSumA1 x ≤ val := by
  have h := (isC4FaceMagicK44_explicit_iff.mp hx).2.1.1; rw [edgeSumA1_def]; omega
/-- Upper bound `edgeSumA2 x ≤ val` for any $C_4$-face-magic labeling `x` with value `val`. -/
theorem edgeSumA2_le {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (hx : IsC4FaceMagicK44 x val) :
    edgeSumA2 x ≤ val := by
  have h := (isC4FaceMagicK44_explicit_iff.mp hx).2.1.2.1; rw [edgeSumA2_def]; omega
/-- Upper bound `edgeSumA3 x ≤ val` for any $C_4$-face-magic labeling `x` with value `val`. -/
theorem edgeSumA3_le {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (hx : IsC4FaceMagicK44 x val) :
    edgeSumA3 x ≤ val := by
  have h := (isC4FaceMagicK44_explicit_iff.mp hx).2.1.2.2.2; rw [edgeSumA3_def]; omega

/-- Even-column (0-based columns `0, 2`) vertical pair sums equal `edgeSumA1 x`. -/
theorem even_col_edge_sum_eq_edgeSumA1 {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (i j : Fin 2) :
    x (⟨2 * i.1, by omega⟩, ⟨2 * j.1, by omega⟩) +
      x (⟨2 * i.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) = edgeSumA1 x := by
  obtain ⟨-, h0, h1, h2, hs⟩ := isC4FaceMagicK44_explicit_iff.mp hx
  rw [edgeSumA1_def]; fin_cases i <;> fin_cases j
  · change x (0, 0) + x (0, 1) = x (0, 0) + x (0, 1); rfl
  · change x (0, 2) + x (0, 3) = x (0, 0) + x (0, 1); omega
  · change x (2, 0) + x (2, 1) = x (0, 0) + x (0, 1); omega
  · change x (2, 2) + x (2, 3) = x (0, 0) + x (0, 1); omega

/-- Non-truncated additive form of the odd-column (0-based columns `1, 3`) vertical pair sums for
`edgeSumA1 x`. -/
theorem odd_col_edge_sum_add_edgeSumA1_eq {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (i j : Fin 2) :
    x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1, by omega⟩) +
      x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) + edgeSumA1 x = val := by
  obtain ⟨-, h0, h1, h2, hs⟩ := isC4FaceMagicK44_explicit_iff.mp hx
  rw [edgeSumA1_def]; fin_cases i <;> fin_cases j
  · change x (1, 0) + x (1, 1) + (x (0, 0) + x (0, 1)) = val; omega
  · change x (1, 2) + x (1, 3) + (x (0, 0) + x (0, 1)) = val; omega
  · change x (3, 0) + x (3, 1) + (x (0, 0) + x (0, 1)) = val; omega
  · change x (3, 2) + x (3, 3) + (x (0, 0) + x (0, 1)) = val; omega

/-- Odd-column (0-based columns `1, 3`) vertical pair sums equal `val - edgeSumA1 x`. -/
theorem odd_col_edge_sum_eq_sub_edgeSumA1 {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (i j : Fin 2) :
    x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1, by omega⟩) +
      x (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) = val - edgeSumA1 x := by
  have h := odd_col_edge_sum_add_edgeSumA1_eq hx i j; omega

/-- Even-column middle vertical edge sums `(2i, 1) + (2i, 2)` equal `edgeSumA2 x`. -/
theorem even_col_mid_sum_eq_edgeSumA2 {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (i : Fin 2) :
    x (⟨2 * i.1, by omega⟩, 1) + x (⟨2 * i.1, by omega⟩, 2) = edgeSumA2 x := by
  obtain ⟨-, h0, h1, -, -⟩ := isC4FaceMagicK44_explicit_iff.mp hx
  rw [edgeSumA2_def]; fin_cases i
  · change x (0, 1) + x (0, 2) = x (0, 1) + x (0, 2); rfl
  · change x (2, 1) + x (2, 2) = x (0, 1) + x (0, 2); omega

/-- Non-truncated additive form of the odd-column middle vertical edge sums
`(2i + 1, 1) + (2i + 1, 2)`. -/
theorem odd_col_mid_sum_add_edgeSumA2_eq {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (i : Fin 2) :
    x (⟨2 * i.1 + 1, by omega⟩, 1) + x (⟨2 * i.1 + 1, by omega⟩, 2) + edgeSumA2 x = val := by
  obtain ⟨-, h0, h1, h2, -⟩ := isC4FaceMagicK44_explicit_iff.mp hx
  rw [edgeSumA2_def]; fin_cases i
  · change x (1, 1) + x (1, 2) + (x (0, 1) + x (0, 2)) = val; omega
  · change x (3, 1) + x (3, 2) + (x (0, 1) + x (0, 2)) = val; omega

/-- Odd-column middle vertical edge sums `(2i + 1, 1) + (2i + 1, 2)` equal `val - edgeSumA2 x`. -/
theorem odd_col_mid_sum_eq_sub_edgeSumA2 {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (i : Fin 2) :
    x (⟨2 * i.1 + 1, by omega⟩, 1) + x (⟨2 * i.1 + 1, by omega⟩, 2) = val - edgeSumA2 x := by
  have h := odd_col_mid_sum_add_edgeSumA2_eq hx i; omega

/-- Even-column wraparound vertical edge sums `(2i, 3) + (2i, 0)` equal `edgeSumA3 x`. -/
theorem even_col_wrap_sum_eq_edgeSumA3 {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (i : Fin 2) :
    x (⟨2 * i.1, by omega⟩, 3) + x (⟨2 * i.1, by omega⟩, 0) = edgeSumA3 x := by
  obtain ⟨-, h0, h1, -, -⟩ := isC4FaceMagicK44_explicit_iff.mp hx
  rw [edgeSumA3_def]; fin_cases i
  · change x (0, 3) + x (0, 0) = x (0, 3) + x (0, 0); rfl
  · change x (2, 3) + x (2, 0) = x (0, 3) + x (0, 0); omega

/-- Non-truncated additive form of the odd-column wraparound vertical edge sums
`(2i + 1, 3) + (2i + 1, 0)`. -/
theorem odd_col_wrap_sum_add_edgeSumA3_eq {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (i : Fin 2) :
    x (⟨2 * i.1 + 1, by omega⟩, 3) + x (⟨2 * i.1 + 1, by omega⟩, 0) + edgeSumA3 x = val := by
  obtain ⟨-, h0, h1, h2, -⟩ := isC4FaceMagicK44_explicit_iff.mp hx
  rw [edgeSumA3_def]; fin_cases i
  · change x (1, 3) + x (1, 0) + (x (0, 3) + x (0, 0)) = val; omega
  · change x (3, 3) + x (3, 0) + (x (0, 3) + x (0, 0)) = val; omega

/-- Odd-column wraparound vertical edge sums `(2i + 1, 3) + (2i + 1, 0)` equal
`val - edgeSumA3 x`. -/
theorem odd_col_wrap_sum_eq_sub_edgeSumA3 {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (i : Fin 2) :
    x (⟨2 * i.1 + 1, by omega⟩, 3) + x (⟨2 * i.1 + 1, by omega⟩, 0) = val - edgeSumA3 x := by
  have h := odd_col_wrap_sum_add_edgeSumA3_eq hx i; omega

/-- Linear relation `2 * edgeSumA1 x = edgeSumA2 x + edgeSumA3 x` among the three column-0
reference edge sums. -/
theorem two_mul_edgeSumA1_eq {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (hx : IsC4FaceMagicK44 x val) :
    2 * edgeSumA1 x = edgeSumA2 x + edgeSumA3 x := by
  have h01 : x (0, 2) + x (0, 3) = edgeSumA1 x := even_col_edge_sum_eq_edgeSumA1 hx 0 1
  rw [edgeSumA1_def] at h01 ⊢; rw [edgeSumA2_def, edgeSumA3_def]; omega

/-- In every column `i : Fin 4` of a $C_4$-face-magic labeling on `kleinGridGraph44`, the bottom
vertical edge sum equals the top vertical edge sum: `x (i, 0) + x (i, 1) = x (i, 2) + x (i, 3)`. -/
theorem same_col_edge_sum {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (i : Fin 4) :
    x (i, 0) + x (i, 1) = x (i, 2) + x (i, 3) := by
  fin_cases i
  · exact (even_col_edge_sum_eq_edgeSumA1 hx 0 0).trans (even_col_edge_sum_eq_edgeSumA1 hx 0 1).symm
  · exact (odd_col_edge_sum_eq_sub_edgeSumA1 hx 0 0).trans
      (odd_col_edge_sum_eq_sub_edgeSumA1 hx 0 1).symm
  · exact (even_col_edge_sum_eq_edgeSumA1 hx 1 0).trans (even_col_edge_sum_eq_edgeSumA1 hx 1 1).symm
  · exact (odd_col_edge_sum_eq_sub_edgeSumA1 hx 1 0).trans
      (odd_col_edge_sum_eq_sub_edgeSumA1 hx 1 1).symm

/-! ### 5. Preservation, $\mathit{KBLS}(4)$ Disjointness, and Unique Standard Labelings -/

private lemma elemVertCycle_adj_sum_eq {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) (k c j : Fin 4) :
    elemVertCycle k x (c, j) + elemVertCycle k x (c, j + 1) = x (c, j) + x (c, j + 1) := by
  simp only [elemVertCycle_apply]
  by_cases hck : c = k
  · simp only [hck, ↓reduceIte]
    have hsame := same_col_edge_sum hx k
    fin_cases j
    · change x (k, 3) + x (k, 2) = x (k, 0) + x (k, 1); omega
    · change x (k, 2) + x (k, 1) = x (k, 1) + x (k, 2); omega
    · change x (k, 1) + x (k, 0) = x (k, 2) + x (k, 3); omega
    · change x (k, 0) + x (k, 3) = x (k, 3) + x (k, 0); omega
  · simp [hck]

/-- Every elementary vertical cycle operation `elemVertCycle k` preserves $C_4$-face-magicness and
the face-magic value `val`. -/
theorem isC4FaceMagicK44_elemVertCycle {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (k : Fin 4)
    (hx : IsC4FaceMagicK44 x val) : IsC4FaceMagicK44 (elemVertCycle k x) val := by
  obtain ⟨⟨hinj, hbdd⟩, hint, hseam⟩ := isC4FaceMagicK44_iff.mp hx
  let f : Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun v ↦ if v.1 = k then (v.1, v.2.rev) else v
  have hf_inv : Function.Involutive f := fun ⟨i, j⟩ ↦ by
    dsimp only [f]; split_ifs with hik <;> simp [hik, Fin.rev_rev]
  have hcomp : elemVertCycle k x = x ∘ f := by
    ext v; dsimp only [elemVertCycle, f, Function.comp_apply]; split_ifs <;> rfl
  refine isC4FaceMagicK44_iff.mpr ⟨?_, fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [hcomp]; exact ⟨hinj.comp hf_inv.injective, fun v ↦ hbdd (f v)⟩
  · have h1 := elemVertCycle_adj_sum_eq hx k ⟨i.1, by omega⟩ j
    have h2 := elemVertCycle_adj_sum_eq hx k ⟨i.1 + 1, by omega⟩ j
    have hi := hint i j; omega
  · have h1 := elemVertCycle_adj_sum_eq hx k 3 j
    have hs := hseam j
    have h0 : elemVertCycle k x (0, (j + 1).rev) + elemVertCycle k x (0, j.rev) =
        x (0, (j + 1).rev) + x (0, j.rev) := by
      fin_cases j
      · simpa [add_comm] using elemVertCycle_adj_sum_eq hx k 0 2
      · simpa [add_comm] using elemVertCycle_adj_sum_eq hx k 0 1
      · simpa [add_comm] using elemVertCycle_adj_sum_eq hx k 0 0
      · simpa [add_comm] using elemVertCycle_adj_sum_eq hx k 0 3
    omega

/-- For any column `k ≠ 0` (1-based `k ∈ {2, 3, 4}`), `elemVertCycle k` preserves proper
symmetrization. -/
theorem isProperlySymmetrized_elemVertCycle {x : Fin 4 × Fin 4 → ℕ} {k : Fin 4} (hk : k ≠ 0)
    (hps : IsProperlySymmetrized x) : IsProperlySymmetrized (elemVertCycle k x) := by
  obtain ⟨h00, hmin⟩ := isProperlySymmetrized_iff.mp hps
  refine isProperlySymmetrized_iff.mpr ⟨by simp [elemVertCycle_apply, hk.symm, h00], ?_⟩
  have hcol : ∀ c : Fin 4,
      min (elemVertCycle k x (c, 1)) (elemVertCycle k x (c, 2)) = min (x (c, 1)) (x (c, 2)) := by
    intro c; simp only [elemVertCycle_apply]; split_ifs
    · exact min_comm (x (c, 2)) (x (c, 1))
    · rfl
  rw [hcol 1, hcol 3]; exact hmin

/-- Any sequence of elementary vertical cycle operations on non-zero columns preserves
$C_4$-face-magicness. -/
theorem isC4FaceMagicK44_vertCycleSeq {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (ks : List {k : Fin 4 // k ≠ 0}) (hx : IsC4FaceMagicK44 x val) :
    IsC4FaceMagicK44 (vertCycleSeq ks x) val := by
  induction ks with
  | nil => exact hx
  | cons k _ ih => exact isC4FaceMagicK44_elemVertCycle k.1 ih

/-- Any sequence of elementary vertical cycle operations on non-zero columns preserves proper
symmetrization. -/
theorem isProperlySymmetrized_vertCycleSeq {x : Fin 4 × Fin 4 → ℕ}
    (ks : List {k : Fin 4 // k ≠ 0}) (hps : IsProperlySymmetrized x) :
    IsProperlySymmetrized (vertCycleSeq ks x) := by
  induction ks with
  | nil => exact hps
  | cons k _ ih => exact isProperlySymmetrized_elemVertCycle k.2 ih

/-- Every combination `vertCycleCombo b` preserves $C_4$-face-magicness. -/
theorem isC4FaceMagicK44_vertCycleCombo {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (b : Bool × Bool × Bool) (hx : IsC4FaceMagicK44 x val) :
    IsC4FaceMagicK44 (vertCycleCombo b x) val := by
  rw [← vertCycleSeq_toList_eq_combo]; exact isC4FaceMagicK44_vertCycleSeq _ hx

/-- Every combination `vertCycleCombo b` preserves proper symmetrization. -/
theorem isProperlySymmetrized_vertCycleCombo {x : Fin 4 × Fin 4 → ℕ}
    (b : Bool × Bool × Bool) (hps : IsProperlySymmetrized x) :
    IsProperlySymmetrized (vertCycleCombo b x) := by
  rw [← vertCycleSeq_toList_eq_combo]; exact isProperlySymmetrized_vertCycleSeq _ hps

/-- Sharp $\mathit{KBLS}(4)$ disjointness for vertical cycle sequences: if a sequence `ks` of
elementary vertical cycle operations on non-zero columns agrees with `labelAct ψ` for some
`ψ ∈ kbls4` on a properly symmetrized $C_4$-face-magic labeling `x`, then `ψ = 1` and
`vertCycleSeq ks x = x`. -/
theorem vertCycleSeq_eq_labelAct_imp_eq_one {x : Fin 4 × Fin 4 → ℕ}
    {ks : List {k : Fin 4 // k ≠ 0}} {ψ : kleinGridGraph44 ≃g kleinGridGraph44}
    (hx : IsC4FaceMagicK44 x 34) (hxps : IsProperlySymmetrized x) (hψ : ψ ∈ kbls4)
    (heq : vertCycleSeq ks x = labelAct ψ x) :
    ψ = 1 ∧ vertCycleSeq ks x = x := by
  have hps_act : IsProperlySymmetrized (labelAct ψ x) :=
    heq ▸ isProperlySymmetrized_vertCycleSeq ks hxps
  have hmagic_act : IsC4FaceMagicK44 (labelAct ψ x) 34 :=
    (isC4FaceMagicK44_labelAct_iff ψ).mpr hx
  have hequiv_act : IsKleinBottleLabelingEquiv x (labelAct ψ x) :=
    isKleinBottleLabelingEquiv_iff_exists_kbls4.mpr ⟨ψ, hψ, rfl⟩
  have hequiv_self : IsKleinBottleLabelingEquiv x x :=
    equivalence_isKleinBottleLabelingEquiv.refl x
  have hact_eq_x : labelAct ψ x = x :=
    (existsUnique_properlySymmetrized_equiv hx).unique
      ⟨hmagic_act, hequiv_act, hps_act⟩ ⟨hx, hequiv_self, hxps⟩
  have hx_inj : Function.Injective x := (isC4FaceMagicK44_iff.mp hx).1.1
  exact ⟨labelAct_injective_of_injective hx_inj hact_eq_x, heq.trans hact_eq_x⟩

/-- `vertCycleCombo` acts freely on injective labelings `Fin 4 × Fin 4 → ℕ`. -/
theorem vertCycleCombo_injective_of_injective {x : Fin 4 × Fin 4 → ℕ}
    (hx : Function.Injective x) :
    Function.Injective (fun b : Bool × Bool × Bool ↦ vertCycleCombo b x) := by
  rintro ⟨b₁, b₂, b₃⟩ ⟨c₁, c₂, c₃⟩ heq
  have h1 := congr_fun heq (1, 0); have h2 := congr_fun heq (2, 0); have h3 := congr_fun heq (3, 0)
  simp only [vertCycleCombo_one, vertCycleCombo_two, vertCycleCombo_three, rev0] at h1 h2 h3
  have hb1 : b₁ = c₁ := by
    cases b₁ <;> cases c₁ <;> first | rfl | exact absurd (hx h1) (by decide)
  have hb2 : b₂ = c₂ := by
    cases b₂ <;> cases c₂ <;> first | rfl | exact absurd (hx h2) (by decide)
  have hb3 : b₃ = c₃ := by
    cases b₃ <;> cases c₃ <;> first | rfl | exact absurd (hx h3) (by decide)
  exact Prod.ext hb1 (Prod.ext hb2 hb3)

/-- Exact intersection criterion between the 8 vertical-cycle combinations `vertCycleCombo b` and
the `kbls4` orbit action `labelAct ψ` on a properly symmetrized $C_4$-face-magic labeling. -/
theorem vertCycleCombo_eq_labelAct_iff {x : Fin 4 × Fin 4 → ℕ}
    {b : Bool × Bool × Bool} {ψ : kleinGridGraph44 ≃g kleinGridGraph44}
    (hx : IsC4FaceMagicK44 x 34) (hxps : IsProperlySymmetrized x) (hψ : ψ ∈ kbls4) :
    vertCycleCombo b x = labelAct ψ x ↔ b = (false, false, false) ∧ ψ = 1 := by
  refine ⟨fun heq ↦ ?_, fun ⟨hb, hψ1⟩ ↦ by subst hb hψ1; rfl⟩
  have hseq := (vertCycleSeq_toList_eq_combo b x).trans heq
  obtain ⟨hψ1, hcomb_eq⟩ := vertCycleSeq_eq_labelAct_imp_eq_one hx hxps hψ hseq
  rw [vertCycleSeq_toList_eq_combo] at hcomb_eq
  exact ⟨vertCycleCombo_injective_of_injective (isC4FaceMagicK44_iff.mp hx).1.1 hcomb_eq, hψ1⟩

/-- `exampleHorizontallyBalanced` is properly symmetrized. -/
theorem isProperlySymmetrized_exampleHorizontallyBalanced :
    IsProperlySymmetrized exampleHorizontallyBalanced := by
  rw [isProperlySymmetrized_iff]; decide

/-- Counterexample to the unrestricted prose wording on vertical cycle sequences: on the properly
symmetrized $C_4$-face-magic labeling `exampleHorizontallyBalanced`, the non-empty sequence
`[⟨1, _⟩, ⟨1, _⟩]` (`\widehat{V}_2 \circ \widehat{V}_2`) coincides with `labelAct 1` for the
identity symmetry `1 ∈ kbls4`. -/
theorem exists_nonempty_vertCycleSeq_eq_kbls4_id :
    IsC4FaceMagicK44 exampleHorizontallyBalanced 34 ∧
      IsProperlySymmetrized exampleHorizontallyBalanced ∧
      ∃ (ks : List {k : Fin 4 // k ≠ 0}) (ψ : kleinGridGraph44 ≃g kleinGridGraph44),
        ks ≠ [] ∧ ψ ∈ kbls4 ∧
          vertCycleSeq ks exampleHorizontallyBalanced =
            labelAct ψ exampleHorizontallyBalanced :=
  ⟨isC4FaceMagicK44_exampleHorizontallyBalanced, isProperlySymmetrized_exampleHorizontallyBalanced,
    [⟨1, by decide⟩, ⟨1, by decide⟩], 1, by simp, one_mem kbls4, by simp⟩

private lemma standard_col_iff {a b : ℕ} (hne : a ≠ b) (c : Bool) :
    (if c then b else a) > (if c then a else b) ↔ c = decide (a < b) := by
  cases c <;> by_cases h : a < b
  · rw [decide_eq_true h]; exact ⟨fun hgt : a > b ↦ by omega, fun hb ↦ nomatch hb⟩
  · rw [decide_eq_false h]; exact ⟨fun _ ↦ rfl, fun _ ↦ (by omega : a > b)⟩
  · rw [decide_eq_true h]; exact ⟨fun _ ↦ rfl, fun _ ↦ h⟩
  · rw [decide_eq_false h]; exact ⟨fun hgt : b > a ↦ by omega, fun hb ↦ nomatch hb⟩

/-- Every properly symmetrized $C_4$-face-magic labeling on `kleinGridGraph44` with magic value
`34` is vertical cycle equivalent to a unique standard $C_4$-face-magic labeling. -/
theorem existsUnique_standardLabeling_vertCycleEquiv {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsC4FaceMagicK44 x 34) (hps : IsProperlySymmetrized x) :
    ∃! y : Fin 4 × Fin 4 → ℕ,
      IsC4FaceMagicK44 y 34 ∧ IsStandardLabeling y ∧ IsVerticalCycleEquiv x y := by
  have hx_inj : Function.Injective x := (isC4FaceMagicK44_iff.mp hx).1.1
  have hne1 : x (1, 0) ≠ x (1, 3) := fun h ↦ absurd (hx_inj h) (by decide)
  have hne2 : x (2, 3) ≠ x (2, 0) := fun h ↦ absurd (hx_inj h) (by decide)
  have hne3 : x (3, 0) ≠ x (3, 3) := fun h ↦ absurd (hx_inj h) (by decide)
  let b₀ : Bool × Bool × Bool :=
    (decide (x (1, 0) < x (1, 3)), decide (x (2, 3) < x (2, 0)), decide (x (3, 0) < x (3, 3)))
  have hstd_iff : ∀ b : Bool × Bool × Bool,
      IsStandardLabeling (vertCycleCombo b x) ↔ b = b₀ := by
    rintro ⟨b₁, b₂, b₃⟩
    rw [isStandardLabeling_iff]
    simp only [isProperlySymmetrized_vertCycleCombo (b₁, b₂, b₃) hps, true_and,
      vertCycleCombo_one, vertCycleCombo_two, vertCycleCombo_three, rev0, rev3]
    change ((if b₁ then x (1, 3) else x (1, 0)) > (if b₁ then x (1, 0) else x (1, 3)) ∧
        (if b₂ then x (2, 0) else x (2, 3)) > (if b₂ then x (2, 3) else x (2, 0)) ∧
        (if b₃ then x (3, 3) else x (3, 0)) > (if b₃ then x (3, 0) else x (3, 3))) ↔
      (b₁, b₂, b₃) = b₀
    rw [standard_col_iff hne1 b₁, standard_col_iff hne2 b₂, standard_col_iff hne3 b₃]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ Prod.ext h1 (Prod.ext h2 h3),
      fun h ↦ ⟨congrArg Prod.fst h, congrArg (fun p ↦ p.2.1) h, congrArg (fun p ↦ p.2.2) h⟩⟩
  refine ⟨vertCycleCombo b₀ x,
    ⟨isC4FaceMagicK44_vertCycleCombo b₀ hx, (hstd_iff b₀).mpr rfl,
      isVerticalCycleEquiv_iff_exists_combo.mpr ⟨b₀, rfl⟩⟩, ?_⟩
  rintro y' ⟨-, hstd', heqv'⟩
  obtain ⟨b, rfl⟩ := isVerticalCycleEquiv_iff_exists_combo.mp heqv'
  rw [(hstd_iff b).mp hstd']

/-- Concrete properly symmetrized non-standard $C_4$-face-magic labeling on `kleinGridGraph44`
with columns `[1, 8, 2, 7]`, `[10, 15, 9, 16]`, `[3, 6, 4, 5]`, and `[12, 13, 11, 14]`. -/
@[expose] def exampleStandardLabelingStart : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 8  | (0, 2) => 2  | (0, 3) => 7
  | (1, 0) => 10 | (1, 1) => 15 | (1, 2) => 9  | (1, 3) => 16
  | (2, 0) => 3  | (2, 1) => 6  | (2, 2) => 4  | (2, 3) => 5
  | (3, 0) => 12 | (3, 1) => 13 | (3, 2) => 11 | (3, 3) => 14

/-- `exampleHorizontallyBalanced` is a standard $C_4$-face-magic labeling. -/
theorem isStandardLabeling_exampleHorizontallyBalanced :
    IsStandardLabeling exampleHorizontallyBalanced := by
  rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide

/-- Applying `elemVertCycle 1` followed by `elemVertCycle 3` transforms
`exampleStandardLabelingStart` into `exampleHorizontallyBalanced`. -/
theorem elemVertCycle_exampleStandardLabelingStart_eq :
    elemVertCycle 3 (elemVertCycle 1 exampleStandardLabelingStart) =
      exampleHorizontallyBalanced := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

/-- `exampleStandardLabelingStart` is properly symmetrized and $C_4$-face-magic with magic value
`34`, is not itself standard, and is vertical cycle equivalent to the standard labeling
`exampleHorizontallyBalanced`. -/
theorem isC4FaceMagicK44_exampleStandardLabelingStart :
    IsC4FaceMagicK44 exampleStandardLabelingStart 34 ∧
      IsProperlySymmetrized exampleStandardLabelingStart ∧
      ¬ IsStandardLabeling exampleStandardLabelingStart ∧
      IsVerticalCycleEquiv exampleStandardLabelingStart exampleHorizontallyBalanced := by
  have heq : exampleStandardLabelingStart =
      elemVertCycle 1 (elemVertCycle 3 exampleHorizontallyBalanced) := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact isC4FaceMagicK44_elemVertCycle 1
      (isC4FaceMagicK44_elemVertCycle 3 isC4FaceMagicK44_exampleHorizontallyBalanced)
  · rw [heq]
    exact isProperlySymmetrized_elemVertCycle (by decide)
      (isProperlySymmetrized_elemVertCycle (by decide)
        isProperlySymmetrized_exampleHorizontallyBalanced)
  · rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide
  · exact ⟨[⟨3, by decide⟩, ⟨1, by decide⟩], elemVertCycle_exampleStandardLabelingStart_eq⟩

end Papers.arxiv_2606_06817
