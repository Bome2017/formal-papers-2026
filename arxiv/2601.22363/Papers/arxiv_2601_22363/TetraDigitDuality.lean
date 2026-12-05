module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.FractonDistance
public import Papers.arxiv_2601_22363.TetraDigitCodes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lattice Duality Between `(p, q, 0)` QBP Codes and `[p - q - 1, p - q, p - q + 1, p]` TD Codes

Formalizes the exact CSS lattice duality isomorphism between the `(p, q, 0)` QBP code of `p`
copies of `rep1DCode L` and the dual `[p - q - 1, p - q, p - q + 1, p]` tetra-digit (TD) CSS
code on the `p`-dimensional periodic hypercubic lattice (`arXiv:2601.22363v1`,
`QBP20260129.tex:182, 250-266, 1253-1266`) under standard Lean axioms (see
`ToricTDParameters.lean` for the `[D - 2, D - 1, D, D]` toric TD code specialization):

1. **General `(p, q, 0)` QBP code (`qbpPQ0Code`)**:
   explicit `hX` and `hZ` parity-check matrix formulas and exact agreement with `fractonQBPCode` at
   `q = p - 1`.
2. **Exact CSS lattice duality (`1 ≤ q < p`, `[NeZero L]`)**:
   explicit coordinate inversion bijections `tdDualQubitEquiv` and `tdDualXCheckEquiv` establishing
   exact `hX` matrix agreement, exact `zStabilizerCode` / `zNormalizerCode` / `xNormalizerCode` /
   `xStabilizerCode` pullback equalities, and invariance of `hX.rank`, `hZ.rank`, `logicalDim`,
   `zDistENat`, `xDistENat`, `distENat`, `zDist`, `xDist`, and `dist`.
3. **Parameters of `[0, 1, 2, p]` fracton TD codes (`2 ≤ p`) and X-cube / `[0, 1, 2, 4]`**:
   proves `[[p * L ^ p, p * (L ^ (p - 1) - (L - 1) ^ (p - 1)), L]]`, `Θ(L ^ (p - 2))` and
   `Θ(n ^ (1 - 2 / p))` rate bounds, X-cube `[0, 1, 2, 3]` (`k = 6 * L - 3` for `1 ≤ L`,
   `d = L`), and `[0, 1, 2, 4]`.

## Main declarations

* `Papers.«arxiv-2601.22363».qbpPQ0Code`, `qbpPQ0Code_commutes`, `qbpPQ0Code_fractonQBPCode_eq`,
  `qbpPQ0Code_hX_apply`, `qbpPQ0Code_hZ_apply`.
* `Papers.«arxiv-2601.22363».tdDualQubitEquiv`, `tdDualXCheckEquiv`, `tdDualPullback`,
  `qbpPQ0Code_hX_eq_tdCode_hX`, `tdCode_zNormalizerCode_eq_map`, `tdCode_zStabilizerCode_eq_map`,
  `tdCode_xNormalizerCode_eq_map`, `tdCode_xStabilizerCode_eq_map`,
  `tdCode_logicalDim_eq_qbpPQ0Code`, `tdCode_dist_eq_qbpPQ0Code`.
* `Papers.«arxiv-2601.22363».td012_commutes`, `td012_card_qubits`, `td012_logicalDim`,
  `td012_dist`, `td012_logicalDim_pow_bounds`, `xcubeTDCode_logicalDim`, `xcubeTDCode_dist`,
  `td0124_params`.

## Source correspondence

* `QBP20260129.tex:182, 250-266, 1253-1266`: `(p, q, 0)` QBP ↔ dual `[p-q-1, p-q, p-q+1, p]` TD
  duality, `[0, 1, 2, p]` scaling `[[p L^p, Θ(L^(p-2)), L]]`, X-cube `[0, 1, 2, 3]`, and
  `[0, 1, 2, 4]`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Matrix Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### 1. General `(p, q, 0)` QBP CSS Code and Matrix Entries -/

section PQ0Code

private lemma coe_sectorBasis_equivFun_symm_single {p : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (S : Finset (Fin p))
    [DecidableEq (SectorBasisIdx Bit Check S)] (x : SectorBasisIdx Bit Check S) :
    ((sectorBasis (Bit := Bit) (Check := Check) S).equivFun.symm (Pi.single x 1) :
      GlobalSpace Bit Check) = globalBasis x.1 := by
  rw [Basis.equivFun_symm_single, coe_sectorBasis_apply]

/-- The `(p, q, 0)` QBP CSS code constructed from `p` copies of `rep1DCode L`. -/
noncomputable def qbpPQ0Code (p q L : ℕ) [NeZero L] :
    CSSCode (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q)
      (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) 0)
      (Σ l : FractonBranchIdx p q,
        SectorBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)
          (fractonBranches p q l).support) :=
  (fractonQBPComplex (q := q) (fun _ : Fin p ↦ rep1DCode L)).toCSSCode

/-- Definitional unfolding of `qbpPQ0Code`. -/
theorem qbpPQ0Code_def (p q L : ℕ) [NeZero L] :
    qbpPQ0Code p q L =
      (fractonQBPComplex (q := q) (fun _ : Fin p ↦ rep1DCode L)).toCSSCode :=
  (rfl)

/-- For all `p, q` and `[NeZero L]`, `qbpPQ0Code p q L` commutes. -/
theorem qbpPQ0Code_commutes (p q L : ℕ) [NeZero L] : (qbpPQ0Code p q L).Commutes :=
  fractonQBPComplex_commutes _

/-- At `q = p - 1`, `qbpPQ0Code p (p - 1) L` coincides with `fractonQBPCode p L`. -/
theorem qbpPQ0Code_fractonQBPCode_eq (p L : ℕ) [NeZero L] :
    qbpPQ0Code p (p - 1) L = fractonQBPCode p L := by
  rw [qbpPQ0Code_def, fractonQBPCode_def]

/-- Entrywise `X`-check matrix formula for `qbpPQ0Code p q L`. -/
theorem qbpPQ0Code_hX_apply (p q L : ℕ) [NeZero L]
    (c : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) 0)
    (q' : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) :
    (qbpPQ0Code p q L).hX c q' =
      (globalBasis (Bit := fun _ : Fin p ↦ Fin L) (Check := fun _ : Fin p ↦ Fin L)).repr
        (polyRep (fun _ : Fin p ↦ rep1DCode L) (qbpBoundary1Poly p q 0)
          (globalBasis q'.1)) c.1 := by
  classical
  rw [qbpPQ0Code_def, ForkComplex.toCSSCode_def, BinaryCSSComplex.toCSSCode_def]
  dsimp only
  rw [ForkComplex.toBinaryCSSComplex_d1, BinaryCSSComplex.linToMatrix_apply,
    fractonQBPComplex_d1, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, ← tpChainGroupEquiv_def,
    ← tpChainGroupEquiv_def, tpChainGroupEquiv_apply, coe_qbpBoundary1_apply,
    coe_tpChainGroupEquiv_symm_single]

/-- Entrywise `Z`-check matrix formula for `qbpPQ0Code p q L`. -/
theorem qbpPQ0Code_hZ_apply (p q L : ℕ) [NeZero L]
    (l : FractonBranchIdx p q)
    (z : SectorBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)
      (fractonBranches p q l).support)
    (q' : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) :
    (qbpPQ0Code p q L).hZ ⟨l, z⟩ q' =
      (globalBasis (Bit := fun _ : Fin p ↦ Fin L) (Check := fun _ : Fin p ↦ Fin L)).repr
        (polyRep (fun _ : Fin p ↦ rep1DCode L) (fractonBranches p q l).poly
          (globalBasis z.1)) q'.1 := by
  classical
  rw [qbpPQ0Code_def, ForkComplex.toCSSCode_def, BinaryCSSComplex.toCSSCode_def]
  dsimp only
  rw [ForkComplex.toBinaryCSSComplex_d2, Matrix.transpose_apply, BinaryCSSComplex.linToMatrix_apply,
    ForkComplex.combinedD2_apply, Finset.sum_eq_single l]
  · have hfun : (fun b : SectorBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)
          (fractonBranches p q l).support ↦
          (Pi.single (⟨l, z⟩ : Σ l' : FractonBranchIdx p q,
            SectorBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)
              (fractonBranches p q l').support) (1 : ZMod 2) :
            (Σ l' : FractonBranchIdx p q, SectorBasisIdx (fun _ : Fin p ↦ Fin L)
              (fun _ : Fin p ↦ Fin L) (fractonBranches p q l').support) → ZMod 2) ⟨l, b⟩) =
        Pi.single z 1 := by
      ext b; simp [Pi.single_apply, Sigma.mk.injEq]
    rw [hfun, fractonQBPComplex_d2, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, ← tpChainGroupEquiv_def,
      tpChainGroupEquiv_apply, BootstrapBranch.coe_branchMap_apply,
      coe_sectorBasis_equivFun_symm_single]
  · intro l' _ hl'
    conv_lhs => arg 2; ext b; simp [Pi.single_apply, hl']
    exact map_zero _
  · intro h; exact absurd (Finset.mem_univ l) h

end PQ0Code

/-! ### 2. Exact Lattice Duality Isomorphism (`(p, q, 0)` ↔ `[p - q - 1, p - q, p - q + 1, p]`) -/

section DualityIsomorphism

private lemma repr_monomialOp_globalBasis {p : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    [∀ i, DecidableEq (Bit i)] [∀ i, DecidableEq (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S : Finset (Fin p)) (x y : Π i : Fin p, Bit i ⊕ Check i) :
    (globalBasis (Bit := Bit) (Check := Check)).repr
        (monomialOp C S (globalBasis x)) y =
      ∏ i : Fin p, if i ∈ S then
        (match x i, y i with | .inl b, .inr c => (C i).δ (Pi.single b 1) c | _, _ => 0)
      else if x i = y i then 1 else 0 := by
  classical
  rw [globalBasis_apply, monomialOp_tprod, globalBasis_repr_tprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi]
    cases x i <;> cases y i <;>
      simp [extDiff_apply, localSpaceBasis_repr_apply]
  · simp only [ite_eq_right hi, Basis.repr_self, Finsupp.single_apply]

private lemma rep1D_δ_neg_single {L : ℕ} [NeZero L] (a b : Fin L) :
    (rep1DCode L).δ (Pi.single (-a) 1) (-b) = (rep1DCode L).δ (Pi.single b 1) a := by
  rw [rep1DCode_δ_single, rep1DCode_δ_single]
  have h1 : (-b = -a) ↔ (a = b) := by rw [neg_inj, eq_comm]
  have h2 : (-b = -a + 1) ↔ (a = b + 1) := by
    rw [neg_eq_iff_eq_neg, neg_add, neg_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  simp only [h1, h2]

/-- Coordinate-inversion bijection from dual-lattice `(p - q)`-cells `TDCellIdx p L d_s` to
`(p, q, 0)` QBP qubits `TPBasisIdx ... q` (`d_s = p - q`, `q ≤ p`). -/
def tdDualQubitEquiv (p q L d_s : ℕ) (hqp : q ≤ p) (hd_s : d_s = p - q) :
    TDCellIdx p L d_s ≃ TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q where
  toFun q_td :=
    ⟨fun i ↦ if i ∈ q_td.1.1ᶜ then .inl (-q_td.2 i) else .inr (-q_td.2 i), by
      have hbs : bitSupport (fun i ↦ if i ∈ q_td.1.1ᶜ then
          (.inl (-q_td.2 i) : Fin L ⊕ Fin L) else .inr (-q_td.2 i)) = q_td.1.1ᶜ := by
        ext i; rw [mem_bitSupport_iff]; by_cases hi : i ∈ q_td.1.1ᶜ <;> simp [hi]
      rw [hbs, Finset.card_compl, Fintype.card_fin, q_td.1.2, hd_s]
      omega⟩
  invFun q' :=
    (⟨(bitSupport q'.1)ᶜ, by rw [Finset.card_compl, Fintype.card_fin, q'.2, hd_s]⟩,
      fun i ↦ -(q'.1 i).elim id id)
  left_inv := fun ⟨⟨S, hS⟩, x⟩ ↦ by
    have hbs : bitSupport (fun i ↦ if i ∈ Sᶜ then
        (.inl (-x i) : Fin L ⊕ Fin L) else .inr (-x i)) = Sᶜ := by
      ext i; rw [mem_bitSupport_iff]; by_cases hi : i ∈ Sᶜ <;> simp [hi]
    refine Prod.ext (Subtype.ext ?_) (funext fun i ↦ ?_)
    · dsimp only; rw [hbs, compl_compl]
    · dsimp only; by_cases hi : i ∈ Sᶜ <;> simp [hi]
  right_inv q' := Subtype.ext (funext fun i ↦ by
    dsimp only
    cases hq : q'.1 i with
    | inl b =>
      have hi : i ∈ (bitSupport q'.1)ᶜᶜ := by
        rw [compl_compl, mem_bitSupport_iff]; exact ⟨b, hq⟩
      rw [ite_eq_left hi]; simp
    | inr c =>
      have hi : i ∉ (bitSupport q'.1)ᶜᶜ := by
        rw [compl_compl, mem_bitSupport_iff]; rintro ⟨_, hc⟩; rw [hq] at hc; cases hc
      rw [ite_eq_right hi]; simp)

@[simp]
theorem tdDualQubitEquiv_apply (p q L d_s : ℕ) (hqp : q ≤ p) (hd_s : d_s = p - q)
    (q_td : TDCellIdx p L d_s) (i : Fin p) :
    (tdDualQubitEquiv p q L d_s hqp hd_s q_td).1 i =
      if i ∈ q_td.1.1ᶜ then .inl (-q_td.2 i) else .inr (-q_td.2 i) := (rfl)

/-- Coordinate-inversion bijection from TD `X`-check vertices `(Fin p → Fin L)` to
`(p, q, 0)` QBP `X`-checks `TPBasisIdx ... 0`. -/
def tdDualXCheckEquiv (p L : ℕ) :
    (Fin p → Fin L) ≃ TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) 0 where
  toFun c := ⟨fun i ↦ .inr (-c i), by
    have hbs : bitSupport (fun i ↦ (.inr (-c i) : Fin L ⊕ Fin L)) = ∅ := by
      ext i; simp [mem_bitSupport_iff]
    rw [hbs, Finset.card_empty]⟩
  invFun c' i := -(c'.1 i).elim id id
  left_inv c := funext fun i ↦ by simp
  right_inv c' := Subtype.ext (funext fun i ↦ by
    have h0 : bitSupport c'.1 = ∅ := Finset.card_eq_zero.mp c'.2
    cases hc : c'.1 i with
    | inl b =>
      have hi : i ∈ bitSupport c'.1 := (mem_bitSupport_iff c'.1 i).mpr ⟨b, hc⟩
      rw [h0] at hi; exact absurd hi (Finset.notMem_empty i)
    | inr u => simp [hc])

@[simp]
theorem tdDualXCheckEquiv_apply (p L : ℕ) (c : Fin p → Fin L) (i : Fin p) :
    (tdDualXCheckEquiv p L c).1 i = .inr (-c i) := (rfl)

/-- Linear pullback equivalence `(TPBasisIdx ... q → ZMod 2) ≃ₗ (TDCellIdx p L d_s → ZMod 2)`
induced by `tdDualQubitEquiv`. -/
def tdDualPullback (p q L d_s : ℕ) (hqp : q ≤ p) (hd_s : d_s = p - q) :
    (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q → ZMod 2) ≃ₗ[ZMod 2]
      (TDCellIdx p L d_s → ZMod 2) where
  toFun v q_td := v (tdDualQubitEquiv p q L d_s hqp hd_s q_td)
  invFun v q' := v ((tdDualQubitEquiv p q L d_s hqp hd_s).symm q')
  left_inv v := funext fun q' ↦ by simp
  right_inv v := funext fun q_td ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem tdDualPullback_apply (p q L d_s : ℕ) (hqp : q ≤ p) (hd_s : d_s = p - q)
    (v : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q → ZMod 2)
    (q_td : TDCellIdx p L d_s) :
    tdDualPullback p q L d_s hqp hd_s v q_td =
      v (tdDualQubitEquiv p q L d_s hqp hd_s q_td) := (rfl)

@[simp]
theorem tdDualPullback_symm_apply (p q L d_s : ℕ) (hqp : q ≤ p) (hd_s : d_s = p - q)
    (v : TDCellIdx p L d_s → ZMod 2)
    (q' : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) :
    (tdDualPullback p q L d_s hqp hd_s).symm v q' =
      v ((tdDualQubitEquiv p q L d_s hqp hd_s).symm q') := (rfl)

private lemma tdDualPullback_dotProduct {p q L d_s : ℕ} (hqp : q ≤ p) (hd_s : d_s = p - q)
    (u v : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q → ZMod 2) :
    tdDualPullback p q L d_s hqp hd_s u ⬝ᵥ tdDualPullback p q L d_s hqp hd_s v = u ⬝ᵥ v :=
  Fintype.sum_equiv (tdDualQubitEquiv p q L d_s hqp hd_s) _ _ fun _ ↦ rfl

private lemma tdDualPullback_hammingNorm {p q L d_s : ℕ} (hqp : q ≤ p) (hd_s : d_s = p - q)
    (v : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q → ZMod 2) :
    hammingNorm (tdDualPullback p q L d_s hqp hd_s v) = hammingNorm v := by
  classical
  simp only [hammingNorm, tdDualPullback_apply]
  refine Finset.card_bij (fun q_td _ ↦ tdDualQubitEquiv p q L d_s hqp hd_s q_td)
    (fun q_td hq ↦ by simpa using hq)
    (fun _ _ _ _ h ↦ (tdDualQubitEquiv p q L d_s hqp hd_s).injective h)
    (fun q' hq' ↦ ⟨(tdDualQubitEquiv p q L d_s hqp hd_s).symm q', by simpa using hq', by simp⟩)

/-- Exact entrywise `X`-check matrix equality under dual lattice inversion (`q ≤ p`). -/
theorem qbpPQ0Code_hX_eq_tdCode_hX (p q L d_n d_s d_l : ℕ) [NeZero L]
    (hqp : q ≤ p) (hd_s : d_s = p - q)
    (c : Fin p → Fin L) (q_td : TDCellIdx p L d_s) :
    (qbpPQ0Code p q L).hX (tdDualXCheckEquiv p L c) (tdDualQubitEquiv p q L d_s hqp hd_s q_td) =
      (tdCode p L d_n d_s d_l).hX c q_td := by
  classical
  rcases q_td with ⟨⟨S, hS⟩, x⟩
  let q' := tdDualQubitEquiv p q L d_s hqp hd_s ⟨⟨S, hS⟩, x⟩
  let c' := tdDualXCheckEquiv p L c
  change (qbpPQ0Code p q L).hX c' q' = _
  rw [qbpPQ0Code_hX_apply, qbpBoundary1Poly_def, Nat.sub_zero, elemSym_def,
    map_sum, LinearMap.sum_apply, map_sum, ← Finsupp.lapply_apply (R := ZMod 2) c'.1, map_sum]
  simp_rw [Finsupp.lapply_apply]
  have hS_card : Sᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, hS, hd_s]; omega
  have hS_mem : Sᶜ ∈ (Finset.univ : Finset (Fin p)).powersetCard q :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩
  rw [Finset.sum_eq_single (Sᶜ)]
  · rw [polyRep_monomial, repr_monomialOp_globalBasis, ← Finset.prod_mul_prod_compl (Sᶜ),
      compl_compl, mul_comm, tdCode_def]
    dsimp only
    rw [tdHXMatrix_apply]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_not : i ∉ Sᶜ := fun h ↦ (Finset.mem_compl.mp h) hi
      simp only [ite_eq_right hi_not, q', tdDualQubitEquiv_apply, c',
        tdDualXCheckEquiv_apply, Sum.inr.injEq, neg_inj]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [ite_eq_left hi, q', tdDualQubitEquiv_apply, c',
        tdDualXCheckEquiv_apply, rep1D_δ_neg_single]
  · intro T hT hTS
    have hT_card : T.card = q := (Finset.mem_powersetCard.mp hT).2
    have hnot : ¬ T ⊆ Sᶜ := fun hsub ↦
      hTS (Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, hT_card]))
    obtain ⟨i₀, hi₀T, hi₀S⟩ := Finset.not_subset.mp hnot
    rw [polyRep_monomial, repr_monomialOp_globalBasis]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [ite_eq_left hi₀T, q', tdDualQubitEquiv_apply, ite_eq_right hi₀S, c',
      tdDualXCheckEquiv_apply]
  · intro h; exact absurd hS_mem h

private lemma card_sdiff_eq_two_of_subset {p d_n : ℕ} {N P : Finset (Fin p)}
    (hNP : N ⊆ P) (hN : N.card = d_n) (hP : P.card = d_n + 2) :
    (P \ N).card = 2 := by
  rw [Finset.card_sdiff_of_subset hNP, hN, hP]; omega

private lemma tdHZMatrix_eq_repr_delta_add {p q L d_n d_s d_l : ℕ} [NeZero L]
    (hqp : q < p) (hd_n : d_n = p - q - 1) (hd_s : d_s = p - q) (hd_l : d_l = p - q + 1)
    {I : Finset (Fin p)} (hI : I.card = q + 1) {a b : Fin p} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≠ b) (v : Fin p → Fin L) (q_td : TDCellIdx p L d_s) :
    let z : TDZCheckIdx p L d_n d_l := ⟨⟨(Iᶜ, Iᶜ ∪ {a, b}),
      by rw [Finset.card_compl, Fintype.card_fin, hI, hd_n]; omega,
      by
        have hdisj : Disjoint (Iᶜ) ({a, b} : Finset (Fin p)) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦
            Finset.mem_compl.mp hx1 (by rcases Finset.mem_insert.mp hx2 with rfl | h <;>
              [exact ha; exact (Finset.mem_singleton.mp h) ▸ hb])
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_compl, Fintype.card_fin, hI,
          Finset.card_pair hab, hd_l]
        omega,
      Finset.subset_union_left⟩, v⟩
    let s : SectorBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) I :=
      ⟨fun i ↦ if i ∈ I then .inl (-v i) else .inr (-v i), by
        ext i; rw [mem_bitSupport_iff]; by_cases hi : i ∈ I <;> simp [hi]⟩
    (tdCode p L d_n d_s d_l).hZ z q_td =
      (globalBasis (Bit := fun _ : Fin p ↦ Fin L) (Check := fun _ : Fin p ↦ Fin L)).repr
        (polyRep (fun _ : Fin p ↦ rep1DCode L) (delta p a + delta p b) (globalBasis s.1))
        (tdDualQubitEquiv p q L d_s hqp.le hd_s q_td).1 := by
  intro z s
  rcases q_td with ⟨⟨S, hS⟩, x⟩
  let q' := tdDualQubitEquiv p q L d_s hqp.le hd_s ⟨⟨S, hS⟩, x⟩
  have hS_card : Sᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, hS, hd_s]; omega
  rw [map_add, LinearMap.add_apply, map_add, Finsupp.add_apply, ← monomial_singleton,
    ← monomial_singleton, polyRep_monomial, polyRep_monomial]
  have hterm : ∀ k ∈ I,
      (globalBasis (Bit := fun _ : Fin p ↦ Fin L) (Check := fun _ : Fin p ↦ Fin L)).repr
        (monomialOp (fun _ : Fin p ↦ rep1DCode L) {k} (globalBasis s.1)) q'.1 =
      if Sᶜ = I.erase k then
        (∏ i ∈ ({k} : Finset (Fin p))ᶜ, if x i = v i then (1 : ZMod 2) else 0) *
          (rep1DCode L).δ (Pi.single (x k) 1) (v k)
      else 0 := fun k hkI ↦ by
    rw [repr_monomialOp_globalBasis]
    by_cases hSk : Sᶜ = I.erase k
    · rw [ite_eq_left hSk, ← Finset.prod_mul_prod_compl ({k} : Finset (Fin p))ᶜ,
        compl_compl, Finset.prod_singleton]
      have hkS : k ∉ Sᶜ := by rw [hSk]; exact Finset.notMem_erase k I
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi_not : i ∉ ({k} : Finset (Fin p)) := Finset.mem_compl.mp hi
        have hik : i ≠ k := fun h ↦ hi_not (Finset.mem_singleton.mpr h)
        rw [ite_eq_right hi_not]
        have hi_iff : i ∈ Sᶜ ↔ i ∈ I := by
          rw [hSk]; exact Finset.mem_erase.trans (and_iff_right hik)
        by_cases hiI : i ∈ I
        · have hiS : i ∈ Sᶜ := hi_iff.mpr hiI
          simp [s, q', hiI, hiS, eq_comm]
        · have hiS : i ∉ Sᶜ := fun h ↦ hiI (hi_iff.mp h)
          simp [s, q', hiI, hiS, eq_comm]
      · simp only [ite_eq_left (Finset.mem_singleton_self k), s, q', tdDualQubitEquiv_apply,
          ite_eq_left hkI, ite_eq_right hkS, rep1D_δ_neg_single]
    · rw [ite_eq_right hSk]
      by_cases hkS : k ∈ Sᶜ
      · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp [s, q', hkI, hkS]
      · have hex : ∃ i₀ : Fin p, i₀ ≠ k ∧ (i₀ ∈ Sᶜ ↔ i₀ ∉ I) := by
          by_contra hnone; push Not at hnone
          apply hSk; ext i
          by_cases hik : i = k
          · subst hik; simp [hkS]
          · simp only [Finset.mem_erase, hik, ne_eq, not_false_eq_true, true_and]
            rcases hnone i hik with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact iff_of_true h1 h2
            · exact iff_of_false h1 h2
        obtain ⟨i₀, hi₀k, hi₀⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hi₀_not : i₀ ∉ ({k} : Finset (Fin p)) := fun h ↦ hi₀k (Finset.mem_singleton.mp h)
        rw [ite_eq_right hi₀_not]
        by_cases hi₀S : i₀ ∈ Sᶜ
        · have hi₀I : i₀ ∉ I := hi₀.mp hi₀S
          simp [s, q', hi₀I, hi₀S]
        · have hi₀I : i₀ ∈ I := by_contra fun h ↦ hi₀S (hi₀.mpr h)
          simp [s, q', hi₀I, hi₀S]
  dsimp only [q'] at hterm
  rw [hterm a ha, hterm b hb]
  rw [tdCode_def]
  dsimp only
  rw [tdHZMatrix_apply]
  have hsub_iff : (Iᶜ ⊆ S ∧ S ⊆ Iᶜ ∪ {a, b}) ↔ (Sᶜ = I.erase a ∨ Sᶜ = I.erase b) := by
    constructor
    · rintro ⟨h1, h2⟩
      have hSc_I : Sᶜ ⊆ I := fun x hx ↦
        by_contra fun hxI ↦ Finset.mem_compl.mp hx (h1 (Finset.mem_compl.mpr hxI))
      have hdiff_sub : I \ Sᶜ ⊆ {a, b} := fun x hx ↦ by
        rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxS⟩
        have hxU : x ∈ Iᶜ ∪ {a, b} := h2 (Finset.notMem_compl.mp hxS)
        exact (Finset.mem_union.mp hxU).elim (fun h ↦ absurd hxI (Finset.mem_compl.mp h)) id
      obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hSc_I, hI, hS_card]; omega : (I \ Sᶜ).card = 1)
      have hk_in : k ∈ I \ Sᶜ := hk_eq ▸ Finset.mem_singleton_self k
      have hk_ab : k = a ∨ k = b := by
        simpa using hdiff_sub hk_in
      have h1' := Finset.sdiff_sdiff_eq_self hSc_I
      rw [hk_eq, Finset.sdiff_singleton_eq_erase] at h1'
      have hSc_eq : Sᶜ = I.erase k := h1'.symm
      rcases hk_ab with rfl | rfl <;> [exact Or.inl hSc_eq; exact Or.inr hSc_eq]
    · rintro (hSk | hSk)
      · refine ⟨fun x hx ↦ by_contra fun hxS ↦ Finset.mem_compl.mp hx
            (Finset.erase_subset a I (hSk ▸ Finset.mem_compl.mpr hxS)), fun x hxS ↦ ?_⟩
        by_cases hxI : x ∈ I
        · have hx_not : x ∉ Sᶜ := fun h ↦ Finset.mem_compl.mp h hxS
          have hxa : x = a :=
            by_contra fun hne ↦ hx_not (hSk ▸ Finset.mem_erase.mpr ⟨hne, hxI⟩)
          rw [hxa]
          exact Finset.mem_union_right _ (Finset.mem_insert_self a {b})
        · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hxI)
      · refine ⟨fun x hx ↦ by_contra fun hxS ↦ Finset.mem_compl.mp hx
            (Finset.erase_subset b I (hSk ▸ Finset.mem_compl.mpr hxS)), fun x hxS ↦ ?_⟩
        by_cases hxI : x ∈ I
        · have hx_not : x ∉ Sᶜ := fun h ↦ Finset.mem_compl.mp h hxS
          have hxb : x = b :=
            by_contra fun hne ↦ hx_not (hSk ▸ Finset.mem_erase.mpr ⟨hne, hxI⟩)
          rw [hxb]
          exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hxI)
  by_cases hsub : Iᶜ ⊆ S ∧ S ⊆ Iᶜ ∪ {a, b}
  · rw [ite_eq_left hsub]
    rcases hsub_iff.mp hsub with hSa | hSb
    · have hnb : Sᶜ ≠ I.erase b := fun heq ↦
        Finset.notMem_erase a I (hSa ▸ heq ▸ Finset.mem_erase.mpr ⟨hab, ha⟩)
      have hSN : S \ Iᶜ = {a} := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_compl, not_not, Finset.mem_singleton]
        constructor
        · rintro ⟨hiS, hiI⟩
          by_contra hia
          exact Finset.mem_compl.mp (hSa ▸ Finset.mem_erase.mpr ⟨hia, hiI⟩) hiS
        · intro hi_eq; rw [hi_eq]
          exact ⟨Finset.notMem_compl.mp (hSa ▸ Finset.notMem_erase a I), ha⟩
      rw [ite_eq_left hSa, ite_eq_right hnb, add_zero, hSN, Finset.prod_singleton, mul_comm]
    · have hna : Sᶜ ≠ I.erase a := fun heq ↦
        Finset.notMem_erase b I (hSb ▸ heq ▸ Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
      have hSN : S \ Iᶜ = {b} := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_compl, not_not, Finset.mem_singleton]
        constructor
        · rintro ⟨hiS, hiI⟩
          by_contra hib
          exact Finset.mem_compl.mp (hSb ▸ Finset.mem_erase.mpr ⟨hib, hiI⟩) hiS
        · intro hi_eq; rw [hi_eq]
          exact ⟨Finset.notMem_compl.mp (hSb ▸ Finset.notMem_erase b I), hb⟩
      rw [ite_eq_right hna, ite_eq_left hSb, zero_add, hSN, Finset.prod_singleton, mul_comm]
  · have hno := hsub_iff.not.mp hsub
    push Not at hno
    rw [ite_eq_right hsub, ite_eq_right hno.1, ite_eq_right hno.2, add_zero]

/-- Exact `Z`-normalizer equality under dual lattice pullback (`q ≤ p`). -/
theorem tdCode_zNormalizerCode_eq_map (p q L d_n d_s d_l : ℕ) [NeZero L]
    (hqp : q ≤ p) (hd_s : d_s = p - q) :
    (tdCode p L d_n d_s d_l).zNormalizerCode =
      (qbpPQ0Code p q L).zNormalizerCode.map
        (tdDualPullback p q L d_s hqp hd_s).toLinearMap := by
  ext v
  simp only [CSSCode.mem_zNormalizerCode_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · intro hv
    refine ⟨(tdDualPullback p q L d_s hqp hd_s).symm v, funext fun c' ↦ ?_,
      (tdDualPullback p q L d_s hqp hd_s).apply_symm_apply v⟩
    let c := (tdDualXCheckEquiv p L).symm c'
    have hc_eq : tdDualXCheckEquiv p L c = c' := (tdDualXCheckEquiv p L).apply_symm_apply c'
    rw [← hc_eq, Matrix.mulVec_apply, dotProduct, Pi.zero_apply]
    simp_rw [Matrix.row_apply]
    have hsum : ∑ q' : TPBasisIdx _ _ q, (qbpPQ0Code p q L).hX (tdDualXCheckEquiv p L c) q' *
        ((tdDualPullback p q L d_s hqp hd_s).symm v) q' =
        ∑ q_td : TDCellIdx p L d_s, (tdCode p L d_n d_s d_l).hX c q_td * v q_td := by
      refine (Fintype.sum_equiv (tdDualQubitEquiv p q L d_s hqp hd_s) _ _ fun q_td ↦ ?_).symm
      rw [← qbpPQ0Code_hX_eq_tdCode_hX p q L d_n d_s d_l hqp hd_s]
      congr 1
      exact congrFun ((tdDualPullback p q L d_s hqp hd_s).apply_symm_apply v).symm q_td
    rw [hsum]
    have hvc := congrFun hv c
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply] at hvc
    exact hvc
  · rintro ⟨w, hw, rfl⟩
    ext c
    rw [Matrix.mulVec_apply, dotProduct, Pi.zero_apply]
    simp_rw [Matrix.row_apply]
    have hsum : ∑ q_td : TDCellIdx p L d_s, (tdCode p L d_n d_s d_l).hX c q_td *
        tdDualPullback p q L d_s hqp hd_s w q_td =
        ∑ q' : TPBasisIdx _ _ q, (qbpPQ0Code p q L).hX (tdDualXCheckEquiv p L c) q' * w q' := by
      refine Fintype.sum_equiv (tdDualQubitEquiv p q L d_s hqp hd_s) _ _ fun q_td ↦ ?_
      rw [← qbpPQ0Code_hX_eq_tdCode_hX p q L d_n d_s d_l hqp hd_s, tdDualPullback_apply]
    rw [hsum]
    have hwc := congrFun hw (tdDualXCheckEquiv p L c)
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply] at hwc
    exact hwc

/-- Exact `X`-stabilizer equality under dual lattice pullback (`q ≤ p`). -/
theorem tdCode_xStabilizerCode_eq_map (p q L d_n d_s d_l : ℕ) [NeZero L]
    (hqp : q ≤ p) (hd_s : d_s = p - q) :
    (tdCode p L d_n d_s d_l).xStabilizerCode =
      (qbpPQ0Code p q L).xStabilizerCode.map
        (tdDualPullback p q L d_s hqp hd_s).toLinearMap := by
  ext v
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, CSSCode.mem_xStabilizerCode_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨(tdDualPullback p q L d_s hqp hd_s).symm v,
      ⟨a ∘ (tdDualXCheckEquiv p L).symm, ?_⟩,
      (tdDualPullback p q L d_s hqp hd_s).apply_symm_apply v⟩,
    fun ⟨y, ⟨b, hb⟩, hv⟩ ↦ ⟨b ∘ tdDualXCheckEquiv p L, ?_⟩⟩
  · ext q'
    simp only [Matrix.vecMul, dotProduct, Function.comp_apply]
    refine Eq.trans (Fintype.sum_equiv (tdDualXCheckEquiv p L).symm _ _ fun c' ↦ ?_)
      (congrFun ha ((tdDualQubitEquiv p q L d_s hqp hd_s).symm q'))
    have hc' := (tdDualXCheckEquiv p L).apply_symm_apply c'
    have hq' := (tdDualQubitEquiv p q L d_s hqp hd_s).apply_symm_apply q'
    dsimp only
    conv_lhs => arg 2; rw [← hc', ← hq', qbpPQ0Code_hX_eq_tdCode_hX p q L d_n d_s d_l hqp hd_s]
  · rw [← hv]
    ext q_td
    simp only [Matrix.vecMul, dotProduct, Function.comp_apply, tdDualPullback_apply]
    refine Eq.trans (Fintype.sum_equiv (tdDualXCheckEquiv p L) _ _ fun c ↦ ?_)
      (congrFun hb (tdDualQubitEquiv p q L d_s hqp hd_s q_td))
    dsimp only
    rw [qbpPQ0Code_hX_eq_tdCode_hX p q L d_n d_s d_l hqp hd_s]

/-- Exact `Z`-stabilizer equality under dual lattice pullback (`1 ≤ q`, `q < p`). -/
theorem tdCode_zStabilizerCode_eq_map (p q L d_n d_s d_l : ℕ) [NeZero L]
    (_hq1 : 1 ≤ q) (hqp : q < p)
    (hd_n : d_n = p - q - 1) (hd_s : d_s = p - q) (hd_l : d_l = p - q + 1) :
    (tdCode p L d_n d_s d_l).zStabilizerCode =
      (qbpPQ0Code p q L).zStabilizerCode.map
        (tdDualPullback p q L d_s hqp.le hd_s).toLinearMap := by
  classical
  let pb := tdDualPullback p q L d_s hqp.le hd_s
  apply le_antisymm
  · rw [CSSCode.zStabilizerCode_def, Matrix.generatedBy_eq_span_rows, Submodule.span_le]
    rintro _ ⟨z_td, rfl⟩
    change (tdCode p L d_n d_s d_l).hZ.row z_td ∈
      (qbpPQ0Code p q L).zStabilizerCode.map pb.toLinearMap
    rw [Submodule.mem_map]
    refine ⟨pb.symm ((tdCode p L d_n d_s d_l).hZ.row z_td), ?_, pb.apply_symm_apply _⟩
    rcases z_td with ⟨⟨⟨N, P⟩, hN, hP, hNP⟩, v⟩
    let I := Nᶜ
    have hI : I.card = q + 1 := by rw [Finset.card_compl, Fintype.card_fin, hN, hd_n]; omega
    have hP_card : P.card = d_n + 2 := by rw [hP, hd_n, hd_l]; omega
    obtain ⟨a, b, hab, hPN⟩ := Finset.card_eq_two.mp (card_sdiff_eq_two_of_subset hNP hN hP_card)
    have haI : a ∈ I := by
      have hm : a ∈ P \ N := hPN ▸ Finset.mem_insert_self a {b}
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hm).2
    have hbI : b ∈ I := by
      have hm : b ∈ P \ N := hPN ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hm).2
    let br := branchOfSol (by omega : q < I.card) (fractonBranch_mem_solSpace hI haI hbI)
    let s' : SectorBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) br.support :=
      ⟨fun i ↦ if i ∈ I then .inl (-v i) else .inr (-v i), by
        rw [branchOfSol_support]
        ext i; rw [mem_bitSupport_iff]; by_cases hi : i ∈ I <;> simp [hi]⟩
    have hs_mem : (globalBasis (Bit := fun _ : Fin p ↦ Fin L)
          (Check := fun _ : Fin p ↦ Fin L) s'.1 :
        GlobalSpace _ _) ∈ br.domain _ _ := by
      rw [BootstrapBranch.domain_def, sectorSubmodule_def]
      exact Submodule.subset_span ⟨s', rfl⟩
    refine solSpace_image_le_zStabilizerCode_fractonQBPComplex (fun _ : Fin p ↦ rep1DCode L)
      (by omega : q < I.card) (fractonBranch_mem_solSpace hI haI hbI)
      ⟨br.branchMap _ ⟨globalBasis s'.1, hs_mem⟩, ⟨_, rfl⟩, ?_⟩
    ext q'
    have hq_td := (tdDualQubitEquiv p q L d_s hqp.le hd_s).apply_symm_apply q'
    have hmat := tdHZMatrix_eq_repr_delta_add hqp hd_n hd_s hd_l hI haI hbI hab v
      ((tdDualQubitEquiv p q L d_s hqp.le hd_s).symm q')
    rw [hq_td] at hmat
    have hNP_eq : Iᶜ = N := compl_compl N
    have hP_eq : Iᶜ ∪ {a, b} = P := by
      rw [hNP_eq, ← hPN, Finset.union_sdiff_of_subset hNP]
    have hz_eq : (⟨⟨(Iᶜ, Iᶜ ∪ {a, b}), by rw [hNP_eq]; exact hN, by rw [hP_eq]; exact hP,
        Finset.subset_union_left⟩, v⟩ : TDZCheckIdx p L d_n d_l) =
        ⟨⟨(N, P), hN, hP, hNP⟩, v⟩ := by
      congr 1; exact Subtype.ext (Prod.ext hNP_eq hP_eq)
    rw [LinearEquiv.coe_toLinearMap, ← tpChainGroupEquiv_def, tpChainGroupEquiv_apply,
      tdDualPullback_symm_apply, Matrix.row_apply, BootstrapBranch.coe_branchMap_apply,
      branchOfSol_poly, fractonBranch_poly, ← hz_eq, hmat]
  · rw [Submodule.map_le_iff_le_comap, CSSCode.zStabilizerCode_def, Matrix.generatedBy_eq_span_rows,
      Submodule.span_le]
    rintro _ ⟨⟨⟨⟨I, hI⟩, j⟩, s⟩, rfl⟩
    change pb ((qbpPQ0Code p q L).hZ.row ⟨⟨⟨I, hI⟩, j⟩, s⟩) ∈
      (tdCode p L d_n d_s d_l).zStabilizerCode
    let a := fractonPivot hI
    let b := j.1
    have haI : a ∈ I := fractonPivot_mem hI
    have hbI : b ∈ I := (Finset.mem_sdiff.mp j.2).1
    have hab : a ≠ b := fun h ↦
      (Finset.mem_sdiff.mp j.2).2 (Finset.mem_singleton.mpr h.symm)
    let v : Fin p → Fin L := fun i ↦ -(s.1 i).elim id id
    let z_td : TDZCheckIdx p L d_n d_l := ⟨⟨(Iᶜ, Iᶜ ∪ {a, b}),
      by rw [Finset.card_compl, Fintype.card_fin, hI, hd_n]; omega,
      by
        have hdisj : Disjoint (Iᶜ) ({a, b} : Finset (Fin p)) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦
            Finset.mem_compl.mp hx1 (by rcases Finset.mem_insert.mp hx2 with rfl | h <;>
              [exact haI; exact (Finset.mem_singleton.mp h) ▸ hbI])
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_compl, Fintype.card_fin, hI,
          Finset.card_pair hab, hd_l]
        omega,
      Finset.subset_union_left⟩, v⟩
    have hs2 : bitSupport s.1 = I := s.2.trans (fractonBranches_support p q _)
    have hs_eq : (fun i ↦ if i ∈ I then (.inl (-v i) : Fin L ⊕ Fin L) else .inr (-v i)) = s.1 := by
      ext i
      cases hsi : s.1 i with
      | inl u =>
        have hiI : i ∈ I := by rw [← hs2, mem_bitSupport_iff]; exact ⟨u, hsi⟩
        simp [v, hsi, hiI]
      | inr w =>
        have hiI : i ∉ I := fun h ↦ by
          rw [← hs2, mem_bitSupport_iff] at h
          obtain ⟨_, hc⟩ := h; rw [hsi] at hc; cases hc
        simp [v, hsi, hiI]
    have hrow : pb ((qbpPQ0Code p q L).hZ.row ⟨⟨⟨I, hI⟩, j⟩, s⟩) =
        (tdCode p L d_n d_s d_l).hZ.row z_td := by
      ext q_td
      rw [tdDualPullback_apply, Matrix.row_apply, Matrix.row_apply, qbpPQ0Code_hZ_apply,
        fractonBranches_poly]
      have hmat := tdHZMatrix_eq_repr_delta_add hqp hd_n hd_s hd_l hI haI hbI hab v q_td
      dsimp only at hmat
      have hgs : globalBasis (Bit := fun _ : Fin p ↦ Fin L) (Check := fun _ : Fin p ↦ Fin L)
          (fun i ↦ if i ∈ I then .inl (-v i) else .inr (-v i)) = globalBasis s.1 :=
        congrArg globalBasis hs_eq
      rw [hgs] at hmat
      exact hmat.symm
    rw [hrow, CSSCode.zStabilizerCode_def]
    exact Matrix.row_mem_generatedBy _ _

/-- Exact `X`-normalizer equality under dual lattice pullback (`1 ≤ q`, `q < p`). -/
theorem tdCode_xNormalizerCode_eq_map (p q L d_n d_s d_l : ℕ) [NeZero L]
    (hq1 : 1 ≤ q) (hqp : q < p)
    (hd_n : d_n = p - q - 1) (hd_s : d_s = p - q) (hd_l : d_l = p - q + 1) :
    (tdCode p L d_n d_s d_l).xNormalizerCode =
      (qbpPQ0Code p q L).xNormalizerCode.map
        (tdDualPullback p q L d_s hqp.le hd_s).toLinearMap := by
  let pb := tdDualPullback p q L d_s hqp.le hd_s
  rw [CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode,
    CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode,
    tdCode_zStabilizerCode_eq_map p q L d_n d_s d_l hq1 hqp hd_n hd_s hd_l]
  ext x
  simp only [Submodule.mem_euclideanDual, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  refine ⟨fun hx ↦ ⟨pb.symm x, fun y hy ↦ ?_, pb.apply_symm_apply x⟩, ?_⟩
  · have hdot := tdDualPullback_dotProduct hqp.le hd_s y (pb.symm x)
    rw [pb.apply_symm_apply x] at hdot
    exact hdot ▸ hx (pb y) ⟨y, hy, rfl⟩
  · rintro ⟨w, hw, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (tdDualPullback_dotProduct hqp.le hd_s y w).trans (hw y hy)

/-- Dual `[p - q - 1, p - q, p - q + 1, p]` TD code commutes for `1 ≤ q < p`. -/
theorem tdCode_dual_commutes (p q L d_n d_s d_l : ℕ) [NeZero L]
    (_hq1 : 1 ≤ q) (hqp : q < p)
    (hd_n : d_n = p - q - 1) (hd_s : d_s = p - q) (hd_l : d_l = p - q + 1) :
    (tdCode p L d_n d_s d_l).Commutes := by
  subst hd_n; subst hd_s; subst hd_l
  exact tdCode_commutes_of_even_choose p L (p - q - 1) (p - q) (p - q + 1) (by omega)
    (by rw [show p - q + 1 - (p - q - 1) = 2 by omega,
      show p - q - (p - q - 1) = 1 by omega]; decide)

/-- Exact equality of `hX.rank` between `[p - q - 1, p - q, p - q + 1, p]` TD code and
`qbpPQ0Code p q L`. -/
theorem tdCode_rank_hX_eq_qbpPQ0Code (p q L d_n d_s d_l : ℕ) [NeZero L]
    (hqp : q ≤ p) (hd_s : d_s = p - q) :
    (tdCode p L d_n d_s d_l).hX.rank = (qbpPQ0Code p q L).hX.rank := by
  rw [← Matrix.finrank_generatedBy, ← CSSCode.xStabilizerCode_def,
    ← Matrix.finrank_generatedBy, ← CSSCode.xStabilizerCode_def,
    tdCode_xStabilizerCode_eq_map p q L d_n d_s d_l hqp hd_s]
  exact (Submodule.equivMapOfInjective (tdDualPullback p q L d_s hqp hd_s).toLinearMap
    (LinearEquiv.injective _) _).finrank_eq.symm

/-- Exact equality of `hZ.rank` between `[p - q - 1, p - q, p - q + 1, p]` TD code and
`qbpPQ0Code p q L`. -/
theorem tdCode_rank_hZ_eq_qbpPQ0Code (p q L d_n d_s d_l : ℕ) [NeZero L]
    (hq1 : 1 ≤ q) (hqp : q < p)
    (hd_n : d_n = p - q - 1) (hd_s : d_s = p - q) (hd_l : d_l = p - q + 1) :
    (tdCode p L d_n d_s d_l).hZ.rank = (qbpPQ0Code p q L).hZ.rank := by
  rw [← Matrix.finrank_generatedBy, ← CSSCode.zStabilizerCode_def,
    ← Matrix.finrank_generatedBy, ← CSSCode.zStabilizerCode_def,
    tdCode_zStabilizerCode_eq_map p q L d_n d_s d_l hq1 hqp hd_n hd_s hd_l]
  exact (Submodule.equivMapOfInjective (tdDualPullback p q L d_s hqp.le hd_s).toLinearMap
    (LinearEquiv.injective _) _).finrank_eq.symm

/-- Exact equality of logical dimension `k` between `[p - q - 1, p - q, p - q + 1, p]` TD code
and `qbpPQ0Code p q L` (`QBP20260129.tex:265`). -/
theorem tdCode_logicalDim_eq_qbpPQ0Code (p q L d_n d_s d_l : ℕ) [NeZero L]
    (hq1 : 1 ≤ q) (hqp : q < p)
    (hd_n : d_n = p - q - 1) (hd_s : d_s = p - q) (hd_l : d_l = p - q + 1) :
    (tdCode p L d_n d_s d_l).logicalDim = (qbpPQ0Code p q L).logicalDim := by
  rw [CSSCode.logicalDim_def, CSSCode.logicalDim_def,
    Fintype.card_congr (tdDualQubitEquiv p q L d_s hqp.le hd_s),
    tdCode_rank_hX_eq_qbpPQ0Code p q L d_n d_s d_l hqp.le hd_s,
    tdCode_rank_hZ_eq_qbpPQ0Code p q L d_n d_s d_l hq1 hqp hd_n hd_s hd_l]

/-- Exact equality of `zDistENat` between `[p - q - 1, p - q, p - q + 1, p]` TD code and
`qbpPQ0Code p q L`. -/
theorem tdCode_zDistENat_eq_qbpPQ0Code (p q L d_n d_s d_l : ℕ) [NeZero L]
    (hq1 : 1 ≤ q) (hqp : q < p)
    (hd_n : d_n = p - q - 1) (hd_s : d_s = p - q) (hd_l : d_l = p - q + 1) :
    (tdCode p L d_n d_s d_l).zDistENat = (qbpPQ0Code p q L).zDistENat := by
  let pb := tdDualPullback p q L d_s hqp.le hd_s
  rw [CSSCode.zDistENat_def, CSSCode.zDistENat_def]
  congr 1
  ext d
  simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe,
    tdCode_zNormalizerCode_eq_map p q L d_n d_s d_l hqp.le hd_s,
    tdCode_zStabilizerCode_eq_map p q L d_n d_s d_l hq1 hqp hd_n hd_s hd_l,
    Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  refine ⟨fun ⟨_, ⟨⟨u, huN, rfl⟩, hns⟩, hd⟩ ↦ ⟨u, ⟨huN, fun h ↦ hns ⟨u, h, rfl⟩⟩, ?_⟩,
    fun ⟨u, ⟨huN, huS⟩, hd⟩ ↦ ⟨pb u, ⟨⟨u, huN, rfl⟩, ?_⟩, ?_⟩⟩
  · rw [← hd]; exact_mod_cast (tdDualPullback_hammingNorm hqp.le hd_s u).symm
  · rintro ⟨w, hw, hweq⟩; exact huS (pb.injective hweq ▸ hw)
  · rw [← hd]; exact_mod_cast tdDualPullback_hammingNorm hqp.le hd_s u

/-- Exact equality of `xDistENat` between `[p - q - 1, p - q, p - q + 1, p]` TD code and
`qbpPQ0Code p q L`. -/
theorem tdCode_xDistENat_eq_qbpPQ0Code (p q L d_n d_s d_l : ℕ) [NeZero L]
    (hq1 : 1 ≤ q) (hqp : q < p)
    (hd_n : d_n = p - q - 1) (hd_s : d_s = p - q) (hd_l : d_l = p - q + 1) :
    (tdCode p L d_n d_s d_l).xDistENat = (qbpPQ0Code p q L).xDistENat := by
  let pb := tdDualPullback p q L d_s hqp.le hd_s
  rw [CSSCode.xDistENat_def, CSSCode.xDistENat_def]
  congr 1
  ext d
  simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe,
    tdCode_xNormalizerCode_eq_map p q L d_n d_s d_l hq1 hqp hd_n hd_s hd_l,
    tdCode_xStabilizerCode_eq_map p q L d_n d_s d_l hqp.le hd_s,
    Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  refine ⟨fun ⟨_, ⟨⟨u, huN, rfl⟩, hns⟩, hd⟩ ↦ ⟨u, ⟨huN, fun h ↦ hns ⟨u, h, rfl⟩⟩, ?_⟩,
    fun ⟨u, ⟨huN, huS⟩, hd⟩ ↦ ⟨pb u, ⟨⟨u, huN, rfl⟩, ?_⟩, ?_⟩⟩
  · rw [← hd]; exact_mod_cast (tdDualPullback_hammingNorm hqp.le hd_s u).symm
  · rintro ⟨w, hw, hweq⟩; exact huS (pb.injective hweq ▸ hw)
  · rw [← hd]; exact_mod_cast tdDualPullback_hammingNorm hqp.le hd_s u

/-- Exact equality of `zDist`, `xDist`, and `dist` between `[p - q - 1, p - q, p - q + 1, p]` TD
code and `qbpPQ0Code p q L`. -/
theorem tdCode_dist_eq_qbpPQ0Code (p q L d_n d_s d_l : ℕ) [NeZero L]
    (hq1 : 1 ≤ q) (hqp : q < p)
    (hd_n : d_n = p - q - 1) (hd_s : d_s = p - q) (hd_l : d_l = p - q + 1) :
    (tdCode p L d_n d_s d_l).zDist = (qbpPQ0Code p q L).zDist ∧
      (tdCode p L d_n d_s d_l).xDist = (qbpPQ0Code p q L).xDist ∧
      (tdCode p L d_n d_s d_l).dist = (qbpPQ0Code p q L).dist := by
  have hz := tdCode_zDistENat_eq_qbpPQ0Code p q L d_n d_s d_l hq1 hqp hd_n hd_s hd_l
  have hx := tdCode_xDistENat_eq_qbpPQ0Code p q L d_n d_s d_l hq1 hqp hd_n hd_s hd_l
  have hz' : (tdCode p L d_n d_s d_l).zDist = (qbpPQ0Code p q L).zDist := by
    rw [CSSCode.zDist_def, CSSCode.zDist_def, hz]
  have hx' : (tdCode p L d_n d_s d_l).xDist = (qbpPQ0Code p q L).xDist := by
    rw [CSSCode.xDist_def, CSSCode.xDist_def, hx]
  refine ⟨hz', hx', ?_⟩
  rw [CSSCode.dist_def, CSSCode.dist_def, hx', hz']

end DualityIsomorphism

/-! ### 3. Parameters of `[0, 1, 2, p]` Fracton TD Codes and X-Cube `[0, 1, 2, 3]` -/

section TD012Parameters

/-- `[0, 1, 2, p]` TD code commutes for all `p` and `[NeZero L]`. -/
theorem td012_commutes (p L : ℕ) [NeZero L] : (tdCode p L 0 1 2).Commutes :=
  tdCode_commutes_of_step_one p L 0

/-- Physical qubit count of `[0, 1, 2, p]` TD code: `p * L ^ p`. -/
theorem td012_card_qubits (p L : ℕ) :
    Fintype.card (TDCellIdx p L 1) = p * L ^ p := by
  rw [tdCode_card_qubits p L 0 1 2, Nat.choose_one_right]

/-- Exact logical dimension of `[0, 1, 2, p]` TD code (`2 ≤ p`):
`p * (L ^ (p - 1) - (L - 1) ^ (p - 1))`. -/
theorem td012_logicalDim (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (tdCode p L 0 1 2).logicalDim = p * (L ^ (p - 1) - (L - 1) ^ (p - 1)) := by
  rw [tdCode_logicalDim_eq_qbpPQ0Code p (p - 1) L 0 1 2
      (by omega) (by omega) (by omega) (by omega) (by omega),
    qbpPQ0Code_fractonQBPCode_eq]
  exact fractonQBPCode_logicalDim p L hp

/-- Exact distances `zDist = xDist = dist = L` of `[0, 1, 2, p]` TD code (`2 ≤ p`). -/
theorem td012_dist (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (tdCode p L 0 1 2).zDist = L ∧
      (tdCode p L 0 1 2).xDist = L ∧
      (tdCode p L 0 1 2).dist = L := by
  have h := tdCode_dist_eq_qbpPQ0Code p (p - 1) L 0 1 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [qbpPQ0Code_fractonQBPCode_eq] at h
  exact ⟨h.1.trans (fractonQBPCode_zDist p L hp), h.2.1.trans (fractonQBPCode_xDist p L hp),
    h.2.2.trans (fractonQBPCode_dist p L hp)⟩

/-- Polynomial `Θ(L ^ (p - 2))` and `Θ(n ^ (1 - 2 / p))` logical-dimension bounds for
`[0, 1, 2, p]` TD codes (`2 ≤ p`, `NeZero L`, `QBP20260129.tex:182, 265, 1266`). -/
theorem td012_logicalDim_pow_bounds (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    p * L ^ (p - 2) ≤ (tdCode p L 0 1 2).logicalDim ∧
      (tdCode p L 0 1 2).logicalDim ≤ p * (p - 1) * L ^ (p - 2) ∧
      ((tdCode p L 0 1 2).logicalDim : ℝ) ^ p ≤
        (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) ^ p *
          (Fintype.card (TDCellIdx p L 1) : ℝ) ^ (p - 2) ∧
      (p : ℝ) ^ 2 * (Fintype.card (TDCellIdx p L 1) : ℝ) ^ (p - 2) ≤
        ((tdCode p L 0 1 2).logicalDim : ℝ) ^ p := by
  have h1 := td012_logicalDim p L hp
  have h2 := fractonQBPCode_logicalDim p L hp
  have hge := fractonQBPCode_logicalDim_ge p L hp
  have hle := fractonQBPCode_logicalDim_le p L hp
  have hpow := fractonQBPCode_logicalDim_pow_bounds p L hp
  rw [h2, ← h1] at hge hle hpow
  have hcard : Fintype.card (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) =
      Fintype.card (TDCellIdx p L 1) := by
    rw [card_fractonQBPCode_qubits p L hp, td012_card_qubits p L]
  rw [hcard] at hpow
  refine ⟨hge, hle, ?_, ?_⟩
  · exact_mod_cast hpow.2
  · exact_mod_cast hpow.1

/-- X-cube TD code `[0, 1, 2, 3]` physical qubit count `3 * L ^ 3`. -/
theorem xcubeTDCode_card_qubits (L : ℕ) :
    Fintype.card (TDCellIdx 3 L 1) = 3 * L ^ 3 :=
  td012_card_qubits 3 L

/-- Exact logical dimension of X-cube TD code `[0, 1, 2, 3]`: `3 * (L ^ 2 - (L - 1) ^ 2)`
(`= 6 * L - 3`). -/
theorem xcubeTDCode_logicalDim (L : ℕ) [NeZero L] :
    (xcubeTDCode L).logicalDim = 3 * (L ^ 2 - (L - 1) ^ 2) ∧
      (xcubeTDCode L).logicalDim = 6 * L - 3 := by
  have hdim : (xcubeTDCode L).logicalDim = 3 * (L ^ 2 - (L - 1) ^ 2) := by
    rw [xcubeTDCode_def]; simpa using td012_logicalDim 3 L (by decide)
  refine ⟨hdim, ?_⟩
  rw [hdim]
  have hL : 1 ≤ L := NeZero.one_le
  have h1 : (L - 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (Nat.sub_le L 1) 2
  have h2 : 3 ≤ 6 * L := by omega
  zify [hL, h1, h2]
  ring

/-- Exact distance `dist = zDist = xDist = L` of X-cube TD code `[0, 1, 2, 3]`. -/
theorem xcubeTDCode_dist (L : ℕ) [NeZero L] :
    (xcubeTDCode L).zDist = L ∧ (xcubeTDCode L).xDist = L ∧ (xcubeTDCode L).dist = L := by
  rw [xcubeTDCode_def]; exact td012_dist 3 L (by decide)

/-- `[0, 1, 2, 4]` TD code parameters: `[[4 * L ^ 4, 4 * (L ^ 3 - (L - 1) ^ 3), L]]`
(`QBP20260129.tex:269`, Fig. 4). -/
theorem td0124_params (L : ℕ) [NeZero L] :
    (tdCode 4 L 0 1 2).Commutes ∧
      Fintype.card (TDCellIdx 4 L 1) = 4 * L ^ 4 ∧
      (tdCode 4 L 0 1 2).logicalDim = 4 * (L ^ 3 - (L - 1) ^ 3) ∧
      (tdCode 4 L 0 1 2).dist = L :=
  ⟨td012_commutes 4 L, td012_card_qubits 4 L, by simpa using td012_logicalDim 4 L (by decide),
    (td012_dist 4 L (by decide)).2.2⟩

end TD012Parameters

end Papers.arxiv_2601_22363
