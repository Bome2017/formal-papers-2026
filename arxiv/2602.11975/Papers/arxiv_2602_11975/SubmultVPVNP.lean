module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.SubmultGrid
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.MainTheorem
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `(F^2)^{⊗ d}` submultiplicativity barriers (`thm:submultiplicativity-vp-vnp`)

This module formalizes Theorem 1.2 (`main.tex:280-284, 1169-1172`) with explicit sequences
`T_d, U_d ∈ (F^2)^{⊗ d}` of polynomial circuit complexity (`≤ 2 d^2 + 3 d`):

* `rowOneHotTensor`, `colOneHotTensor`: explicit row- and column-one-hot tensors in `(F^2)^{⊗ d}`.
* `isProjection_permTensor_rowColKron`: `per_n` is a projection of `T_{n^2} ⊗ U_{n^2}`.
* `thm_submultiplicativity_perm_mem_VP`: over any `CommSemiring F`, polynomial submultiplicativity
  on `(T_d, U_d)` places `Cslib.Circuits.Arithmetic.permFamily F ∈ VP F`.
* `thm_not_submult_two_tensors`: unconditionally over every field `F` of characteristic `≠ 2`,
  polynomial submultiplicativity fails on `(T_d, U_d)` via
  `Cslib.Circuits.Arithmetic.size_gt_of_charP`.
* `thm_submultiplicativity_vp_vnp`: Theorem 1.2 verbatim (`→ VP F = VNP F`).
-/

public section

namespace Papers.arxiv_2602_11975

open Finset MvPolynomial

/-- Helper: embed a pair `(i, j) : Fin (Nat.sqrt d) × Fin (Nat.sqrt d)` into `Fin d`. -/
def sqrtEmbed {d : ℕ} (i j : Fin (Nat.sqrt d)) : Fin d :=
  ⟨(finProdFinEquiv (i, j)).1, lt_of_lt_of_le (finProdFinEquiv (i, j)).2 (Nat.sqrt_le d)⟩

/-- Explicit row-one-hot tensor `T_d ∈ (F^2)^{⊗ d}`: letting `n = ⌊√d⌋`, `T_d` is the indicator of
Boolean assignments having exactly one `1` in each of the `n` rows of the `n × n` prefix and `0` on
all remaining `d - n^2` modes. -/
noncomputable def rowOneHotTensor (F : Type*) [CommSemiring F] (d : ℕ) :
    UniformTensor F d 2 := by
  classical
  exact fun a =>
    if (∀ i : Fin (Nat.sqrt d), ∃! j : Fin (Nat.sqrt d), a (sqrtEmbed i j) = 1) ∧
        (∀ k : Fin d, Nat.sqrt d * Nat.sqrt d ≤ k.1 → a k = 0)
    then 1 else 0

/-- Explicit column-one-hot tensor `U_d ∈ (F^2)^{⊗ d}`: transpose of `rowOneHotTensor F d` on the
`n × n` prefix (`n = ⌊√d⌋`). -/
noncomputable def colOneHotTensor (F : Type*) [CommSemiring F] (d : ℕ) :
    UniformTensor F d 2 := by
  classical
  exact fun a =>
    if (∀ j : Fin (Nat.sqrt d), ∃! i : Fin (Nat.sqrt d), a (sqrtEmbed i j) = 1) ∧
        (∀ k : Fin d, Nat.sqrt d * Nat.sqrt d ≤ k.1 → a k = 0)
    then 1 else 0

/-- Polynomial expansion of `rowOneHotTensor F d`. -/
private theorem toMvPolynomial_rowOneHotTensor (F : Type*) [CommSemiring F] (d : ℕ) :
    (rowOneHotTensor F d).toMvPolynomial =
      (∏ i : Fin (Nat.sqrt d), ∑ j : Fin (Nat.sqrt d),
        ∏ j' : Fin (Nat.sqrt d),
          MvPolynomial.X (R := F)
            (⟨sqrtEmbed i j', if j' = j then 1 else 0⟩ : Σ _ : Fin d, Fin 2)) *
      ∏ k : {k : Fin d // Nat.sqrt d * Nat.sqrt d ≤ k.1},
        MvPolynomial.X (R := F) (⟨k.1, 0⟩ : Σ _ : Fin d, Fin 2) := by
  classical
  let n := Nat.sqrt d
  have hnn : n * n ≤ d := Nat.sqrt_le d
  let idxOf (f : Fin n → Fin n) : Fin d → Fin 2 := fun k =>
    if hk : k.1 < n * n then
      let p := finProdFinEquiv.symm ⟨k.1, hk⟩
      if p.2 = f p.1 then 1 else 0
    else 0
  have hidx_embed : ∀ (f : Fin n → Fin n) (i j : Fin n),
      idxOf f (sqrtEmbed i j) = if j = f i then 1 else 0 := by
    intro f i j
    dsimp only [idxOf, sqrtEmbed]
    have hk : (finProdFinEquiv (i, j)).1 < n * n := (finProdFinEquiv (i, j)).2
    simp only [hk, ↓reduceDIte]
    have hfin : (⟨(finProdFinEquiv (i, j)).1, hk⟩ : Fin (n * n)) = finProdFinEquiv (i, j) :=
      Fin.ext rfl
    rw [hfin, Equiv.symm_apply_apply]
  have hidx_inj : Function.Injective idxOf := by
    intro f₁ f₂ h
    funext i
    have hval := congrFun h (sqrtEmbed i (f₁ i))
    rw [hidx_embed, hidx_embed] at hval
    simp only [↓reduceIte] at hval
    split_ifs at hval with heq
    · exact heq
    · exact absurd hval (by decide)
  let tailType := {k : Fin d // n * n ≤ k.1}
  let ePart : (Fin n × Fin n) ⊕ tailType ≃ Fin d :=
    { toFun := fun s => match s with
        | .inl p => sqrtEmbed p.1 p.2
        | .inr k => k.1
      invFun := fun k =>
        if hk : k.1 < n * n then .inl (finProdFinEquiv.symm ⟨k.1, hk⟩)
        else .inr ⟨k, by omega⟩
      left_inv := fun s => by
        rcases s with ⟨i, j⟩ | ⟨k, hk⟩
        · dsimp only [sqrtEmbed]
          have hlt : (finProdFinEquiv (i, j)).1 < n * n := (finProdFinEquiv (i, j)).2
          simp only [hlt, ↓reduceDIte]
          have hfin : (⟨(finProdFinEquiv (i, j)).1, hlt⟩ : Fin (n * n)) =
              finProdFinEquiv (i, j) := Fin.ext rfl
          rw [hfin, Equiv.symm_apply_apply]
        · have hnot : ¬ k.1 < n * n := by omega
          simp [hnot]
      right_inv := fun k => by
        by_cases hk : k.1 < n * n
        · simp only [hk, ↓reduceDIte, sqrtEmbed]
          apply Fin.ext; dsimp only
          exact congrArg Fin.val (Equiv.apply_symm_apply finProdFinEquiv ⟨k.1, hk⟩)
        · simp [hk] }
  rw [Fintype.prod_sum, Finset.sum_mul, Tensor.toMvPolynomial_eq_sum]
  let good : Finset (Fin d → Fin 2) := Finset.univ.image idxOf
  rw [← Finset.sum_subset (Finset.subset_univ good)]
  · rw [Finset.sum_image (fun f₁ _ f₂ _ h => hidx_inj h)]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hgood : rowOneHotTensor F d (idxOf f) = 1 := by
      unfold rowOneHotTensor
      refine ite_eq_left_iff.mpr fun hnot => absurd ?_ hnot
      refine ⟨fun i => ⟨f i, ?_, fun j hj => ?_⟩, fun k hk => ?_⟩
      · dsimp only; rw [hidx_embed]; simp
      · dsimp only at hj; rw [hidx_embed] at hj
        split_ifs at hj with heq
        · exact heq
        · exact absurd hj (by simp)
      · have hnotlt : ¬ k.1 < n * n := Nat.not_lt.mpr hk
        simp [idxOf, hnotlt]
    rw [hgood, map_one, one_mul]
    have hpe := (Fintype.prod_equiv ePart
      (fun s => MvPolynomial.X (R := F) (⟨ePart s, idxOf f (ePart s)⟩ : Σ _ : Fin d, Fin 2))
      (fun k => MvPolynomial.X (R := F) (⟨k, idxOf f k⟩ : Σ _ : Fin d, Fin 2))
      (fun _ => rfl)).symm
    rw [hpe, Fintype.prod_sum_type, Fintype.prod_prod_type]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j' _ => ?_
      dsimp only [ePart]
      exact congrArg (MvPolynomial.X (R := F)) (Sigma.ext rfl (heq_of_eq (hidx_embed f i j')))
    · refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ => ?_
      dsimp only [ePart]
      have hnot : ¬ k.1 < n * n := Nat.not_lt.mpr hk
      have hidx0 : idxOf f k = 0 := by simp [idxOf, hnot]
      exact congrArg (MvPolynomial.X (R := F)) (Sigma.ext rfl (heq_of_eq hidx0))
  · intro a _ ha
    have hnot : ¬ ((∀ i : Fin n, ∃! j : Fin n, a (sqrtEmbed i j) = 1) ∧
        (∀ k : Fin d, n * n ≤ k.1 → a k = 0)) := by
      rintro ⟨hrow, htail⟩
      choose f hfAll using hrow
      apply ha
      refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
      funext k
      by_cases hk : k.1 < n * n
      · let p := finProdFinEquiv.symm ⟨k.1, hk⟩
        have hkEq : sqrtEmbed p.1 p.2 = k := by
          apply Fin.ext; dsimp only [sqrtEmbed, p]
          exact congrArg Fin.val (Equiv.apply_symm_apply finProdFinEquiv ⟨k.1, hk⟩)
        rw [← hkEq, hidx_embed]
        split_ifs with heq
        · rw [heq]; exact ((hfAll p.1).1).symm
        · have hne1 : a (sqrtEmbed p.1 p.2) ≠ 1 := fun h1 => heq ((hfAll p.1).2 p.2 h1)
          have hlt2 := (a (sqrtEmbed p.1 p.2)).2
          have hne1' : (a (sqrtEmbed p.1 p.2)).1 ≠ 1 := fun h => hne1 (Fin.ext h)
          exact (Fin.ext (by omega)).symm
      · have h0 : idxOf f k = 0 := by simp [idxOf, hk]
        rw [h0]
        exact (htail k (by omega)).symm
    have hval : rowOneHotTensor F d a = 0 := by
      unfold rowOneHotTensor; exact ite_eq_right_iff.mpr fun h => absurd h hnot
    rw [hval, map_zero, zero_mul]

/-- Explicit polynomial-size circuit bound for `rowOneHotTensor F d`:
`C(T_d) ≤ 2 * d ^ 2 + 3 * d`. -/
theorem circuitComplexity_rowOneHotTensor_le (F : Type*) [CommSemiring F] (d : ℕ) :
    circuitComplexity (rowOneHotTensor F d) ≤ 2 * d ^ 2 + 3 * d := by
  classical
  let n := Nat.sqrt d
  have hnn : n * n ≤ d := Nat.sqrt_le d
  let tailType := {k : Fin d // n * n ≤ k.1}
  let r := Fintype.card tailType
  have hr : r ≤ d := by
    calc r = Fintype.card tailType := rfl
      _ ≤ Fintype.card (Fin d) := Fintype.card_subtype_le _
      _ = d := Fintype.card_fin d
  let eTail : tailType ≃ Fin r := Fintype.equivFin tailType
  let varOf (p : Fin d × Fin 2) : Σ _ : Fin d, Fin 2 := ⟨p.1, p.2⟩
  let eVar : Fin d × Fin 2 ≃ Fin (2 * d) :=
    (Equiv.prodComm (Fin d) (Fin 2)).trans finProdFinEquiv
  let b0 := 2 * d
  let b1 := 2 * d + n * n
  let b2 := 2 * d + n * n + n
  let eNN : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let C : ArithCircuit F (Σ _ : Fin d, Fin 2) :=
    { numGates := b2 + 1
      gates := fun g =>
        if h0 : g.1 < b0 then
          .input (varOf (eVar.symm ⟨g.1, h0⟩))
        else if h1 : g.1 < b1 then
          let p := eNN.symm ⟨g.1 - b0, by omega⟩
          .mul ((List.finRange n).map fun j' =>
            let bit : Fin 2 := if j' = p.2 then 1 else 0
            (⟨(eVar (sqrtEmbed p.1 j', bit)).1,
              by have := (eVar (sqrtEmbed p.1 j', bit)).2; omega⟩, 1))
        else if h2 : g.1 < b2 then
          let i : Fin n := ⟨g.1 - b1, by omega⟩
          .add ((List.finRange n).map fun j =>
            (⟨b0 + (eNN (i, j)).1, by have := (eNN (i, j)).2; omega⟩, 1))
        else
          .mul (((List.finRange n).map fun i => (⟨b1 + i.1, by omega⟩, 1)) ++
            ((List.finRange r).map fun t =>
              (⟨(eVar ((eTail.symm t).1, 0)).1,
                by have := (eVar ((eTail.symm t).1, 0)).2; omega⟩, 1)))
      output := ⟨b2, by omega⟩ }
  have hnum : C.numGates = b2 + 1 := rfl
  have hout : C.output.1 = b2 := rfl
  have heval0 : ∀ (k : Fin d) (bit : Fin 2),
      C.evalGate ⟨(eVar (k, bit)).1, by have := (eVar (k, bit)).2; omega⟩ =
        MvPolynomial.X ⟨k, bit⟩ := by
    intro k bit
    have hlt : (eVar (k, bit)).1 < b0 := (eVar (k, bit)).2
    refine C.evalGate_input _ ?_
    simp [C, hlt, varOf]
  have heval1 : ∀ (i j : Fin n),
      C.evalGate ⟨b0 + (eNN (i, j)).1, by have := (eNN (i, j)).2; omega⟩ =
        ∏ j' : Fin n, MvPolynomial.X (R := F)
          (⟨sqrtEmbed i j', if j' = j then 1 else 0⟩ : Σ _ : Fin d, Fin 2) := by
    intro i j
    have h0 : ¬ b0 + (eNN (i, j)).1 < b0 := by omega
    have h1 : b0 + (eNN (i, j)).1 < b1 := by have := (eNN (i, j)).2; omega
    have hpair : eNN.symm ⟨b0 + (eNN (i, j)).1 - b0, by omega⟩ = (i, j) := by
      have hfin : (⟨b0 + (eNN (i, j)).1 - b0, by omega⟩ : Fin (n * n)) = eNN (i, j) :=
        Fin.ext (by dsimp; omega)
      rw [hfin, Equiv.symm_apply_apply]
    have hgate : C.gates ⟨b0 + (eNN (i, j)).1, by omega⟩ =
        .mul ((List.finRange n).map fun j' =>
          (⟨(eVar (sqrtEmbed i j', if j' = j then 1 else 0)).1,
            by have := (eVar (sqrtEmbed i j', if j' = j then 1 else 0)).2; dsimp; omega⟩, 1)) := by
      dsimp only [C]
      simp only [h0, ↓reduceDIte, h1]
      congr 1
      refine List.map_congr_left fun j' _ => ?_
      have hp1 : (eNN.symm ⟨b0 + (eNN (i, j)).1 - b0, by omega⟩).1 = i := congrArg Prod.fst hpair
      have hp2 : (eNN.symm ⟨b0 + (eNN (i, j)).1 - b0, by omega⟩).2 = j := congrArg Prod.snd hpair
      refine Prod.ext (Fin.ext ?_) rfl
      dsimp only
      rw [hp1, hp2]
    rw [C.evalGate_mul _ hgate]
    simp only [List.map_map, Function.comp_def, map_one, one_mul]
    rw [← Fin.prod_univ_def]
    exact Finset.prod_congr rfl fun j' _ => heval0 _ _
  have heval2 : ∀ i : Fin n,
      C.evalGate ⟨b1 + i.1, by omega⟩ =
        ∑ j : Fin n, ∏ j' : Fin n, MvPolynomial.X (R := F)
          (⟨sqrtEmbed i j', if j' = j then 1 else 0⟩ : Σ _ : Fin d, Fin 2) := by
    intro i
    have h0 : ¬ b1 + i.1 < b0 := by omega
    have h1 : ¬ b1 + i.1 < b1 := by omega
    have h2 : b1 + i.1 < b2 := by omega
    have hgate : C.gates ⟨b1 + i.1, by omega⟩ =
        .add ((List.finRange n).map fun j =>
          (⟨b0 + (eNN (i, j)).1, by have := (eNN (i, j)).2; dsimp; omega⟩, 1)) := by
      simp [C, h0, h1, h2]
    rw [C.evalGate_add _ hgate]
    simp only [List.map_map, Function.comp_def, map_one, one_mul]
    rw [← Fin.sum_univ_def]
    exact Finset.sum_congr rfl fun j _ => heval1 i j
  have hCeval : C.eval = (rowOneHotTensor F d).toMvPolynomial := by
    rw [toMvPolynomial_rowOneHotTensor, ArithCircuit.eval_eq_evalGate]
    have h0 : ¬ b2 < b0 := by omega
    have h1 : ¬ b2 < b1 := by omega
    have hgate : C.gates C.output =
        .mul (((List.finRange n).map fun i => (⟨b1 + i.1, by omega⟩, 1)) ++
          ((List.finRange r).map fun t =>
            (⟨(eVar ((eTail.symm t).1, 0)).1,
              by have := (eVar ((eTail.symm t).1, 0)).2; omega⟩, 1))) := by
      simp [C, h0, h1]
    rw [C.evalGate_mul C.output hgate]
    simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def, map_one,
      one_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← Fin.prod_univ_def]
      exact Finset.prod_congr rfl fun i _ => heval2 i
    · rw [← Fin.prod_univ_def]
      exact Fintype.prod_equiv eTail.symm _ _ fun t => heval0 (eTail.symm t).1 0
  have hCsize : C.size ≤ 2 * d ^ 2 + 3 * d := by
    have hbound : ∀ g : Fin (b2 + 1), (C.gates g).wireCount =
        if g.1 < b0 then 0
        else if g.1 < b1 then n
        else if g.1 < b2 then n
        else n + r := by
      intro g
      dsimp only [C]
      split_ifs with h0 h1 h2 <;>
        simp [List.length_append, List.length_map, List.length_finRange]
    rw [ArithCircuit.size_eq_sum]
    simp_rw [hbound]
    have hsplit : (∑ g : Fin (b2 + 1),
        if g.1 < b0 then 0 else if g.1 < b1 then n else if g.1 < b2 then n else n + r) =
        (∑ g : Fin (b2 + 1), if b0 ≤ g.1 ∧ g.1 < b2 then n else 0) +
        (∑ g : Fin (b2 + 1), if g.1 = b2 then n + r else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by split_ifs <;> omega
    rw [hsplit]
    have hc1 : (Finset.univ.filter fun g : Fin (b2 + 1) => b0 ≤ g.1 ∧ g.1 < b2).card =
        n * n + n := by
      let e1 : Fin (n * n + n) ≃ {g : Fin (b2 + 1) // b0 ≤ g.1 ∧ g.1 < b2} :=
        { toFun := fun i => ⟨⟨b0 + i.1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
          invFun := fun ⟨g, h1, h2⟩ => ⟨g.1 - b0, by omega⟩
          left_inv := fun i => Fin.ext (by simp)
          right_inv := fun ⟨g, h1, h2⟩ => Subtype.ext (Fin.ext (by dsimp; omega)) }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e1, Fintype.card_fin]
    have hc2 : (Finset.univ.filter fun g : Fin (b2 + 1) => g.1 = b2).card = 1 := by
      have hset : (Finset.univ.filter fun g : Fin (b2 + 1) => g.1 = b2) = {⟨b2, by omega⟩} := by
        ext g; simp [Fin.ext_iff]
      rw [hset, Finset.card_singleton]
    have hs1 : (∑ g : Fin (b2 + 1), if b0 ≤ g.1 ∧ g.1 < b2 then n else 0) = (n * n + n) * n := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hc1]
    have hs2 : (∑ g : Fin (b2 + 1), if g.1 = b2 then n + r else 0) = n + r := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hc2,
        one_mul]
    rw [hs1, hs2]
    have hnd : n ≤ d := Nat.sqrt_le_self d
    have hnnn : n * n * n ≤ d * d := by nlinarith
    nlinarith
  exact (Nat.sInf_le (s := {s | ∃ C' : ArithCircuit F _, C'.eval = _ ∧ C'.size = s})
    ⟨C, hCeval, rfl⟩).trans hCsize

/-- `colOneHotTensor F d` is equivalent to `rowOneHotTensor F d` by transposing the `n × n`
prefix. -/
theorem isEquiv_colOneHotTensor_rowOneHotTensor (F : Type*) [CommSemiring F] (d : ℕ) :
    IsEquiv (colOneHotTensor F d) (rowOneHotTensor F d) := by
  classical
  let n := Nat.sqrt d
  have hnn : n * n ≤ d := Nat.sqrt_le d
  let swapIdx (k : Fin d) : Fin d :=
    if hk : k.1 < n * n then
      let p := finProdFinEquiv.symm ⟨k.1, hk⟩
      sqrtEmbed p.2 p.1
    else k
  have hswap_pt : ∀ i j : Fin n, swapIdx (sqrtEmbed i j) = sqrtEmbed j i := by
    intro i j
    dsimp only [swapIdx, sqrtEmbed]
    have hlt : (finProdFinEquiv (i, j)).1 < n * n := (finProdFinEquiv (i, j)).2
    simp only [hlt, ↓reduceDIte]
    have hfin : (⟨(finProdFinEquiv (i, j)).1, hlt⟩ : Fin (n * n)) = finProdFinEquiv (i, j) :=
      Fin.ext rfl
    rw [hfin, Equiv.symm_apply_apply]
  have hswap_tail : ∀ k : Fin d, n * n ≤ k.1 → swapIdx k = k := by
    intro k hk
    have hnot : ¬ k.1 < n * n := by omega
    simp [swapIdx, hnot]
  have hswap_inv : Function.Involutive swapIdx := by
    intro k
    by_cases hk : k.1 < n * n
    · let p := finProdFinEquiv.symm ⟨k.1, hk⟩
      have hkEq : sqrtEmbed p.1 p.2 = k := by
        apply Fin.ext; dsimp only [sqrtEmbed, p]
        exact congrArg Fin.val (Equiv.apply_symm_apply finProdFinEquiv ⟨k.1, hk⟩)
      rw [← hkEq, hswap_pt, hswap_pt]
    · rw [hswap_tail k (by omega), hswap_tail k (by omega)]
  let e : Fin d ≃ Fin d := hswap_inv.toPerm
  refine ⟨e, fun _ => Equiv.refl (Fin 2), fun a => ?_⟩
  unfold colOneHotTensor rowOneHotTensor
  refine if_congr ?_ rfl rfl
  have he_pt : ∀ i j : Fin n, e (sqrtEmbed i j) = sqrtEmbed j i := hswap_pt
  have he_tail : ∀ k : Fin d, n * n ≤ k.1 → e k = k := hswap_tail
  constructor
  · rintro ⟨hcol, htail⟩
    refine ⟨fun i => ?_, fun k hk => by dsimp only; rw [he_tail k hk]; exact htail k hk⟩
    rcases hcol i with ⟨j, hj, hju⟩
    refine ⟨j, ?_, fun j' hj' => hju j' ?_⟩
    · dsimp only; rw [he_pt i j]; exact hj
    · dsimp only at hj'; rw [he_pt i j'] at hj'; exact hj'
  · rintro ⟨hrow, htail⟩
    refine ⟨fun j => ?_, fun k hk => ?_⟩
    · rcases hrow j with ⟨i, hi, hiu⟩
      refine ⟨i, ?_, fun i' hi' => hiu i' ?_⟩
      · dsimp only at hi; rw [he_pt j i] at hi; exact hi
      · dsimp only; rw [he_pt j i']; exact hi'
    · have h := htail k hk; dsimp only at h; rwa [he_tail k hk] at h

/-- Explicit polynomial-size circuit bound for `colOneHotTensor F d`:
`C(U_d) ≤ 2 * d ^ 2 + 3 * d`. -/
theorem circuitComplexity_colOneHotTensor_le (F : Type*) [CommSemiring F] (d : ℕ) :
    circuitComplexity (colOneHotTensor F d) ≤ 2 * d ^ 2 + 3 * d := by
  rw [circuitComplexity_eq_of_isEquiv (isEquiv_colOneHotTensor_rowOneHotTensor F d)]
  exact circuitComplexity_rowOneHotTensor_le F d

/-- The `n × n` permanent tensor `per_n` is a projection of
`rowOneHotTensor F (n * n) ⊗ colOneHotTensor F (n * n)`. -/
theorem isProjection_permTensor_rowColKron (F : Type*) [CommSemiring F] (n : ℕ) :
    IsProjection (permTensor F n)
      ((rowOneHotTensor F (n * n)).kron (colOneHotTensor F (n * n))) := by
  classical
  have hsqrt : Nat.sqrt (n * n) = n := Nat.sqrt_eq n
  let eSq : Fin (Nat.sqrt (n * n)) ≃ Fin n := finCongr hsqrt
  have hEmbed : ∀ (i j : Fin (Nat.sqrt (n * n))),
      sqrtEmbed (d := n * n) i j = finProdFinEquiv (eSq i, eSq j) := by
    intro i j
    apply Fin.ext
    simp [sqrtEmbed, finProdFinEquiv, eSq, hsqrt]
  let σ : SimpleSub F (fun _ : Fin n => Fin n) (fun _ : Fin (n * n) => Fin 2 × Fin 2) :=
    fun ⟨k, (a, b)⟩ =>
      if a = 0 ∧ b = 0 then Sum.inl (1 : F)
      else if a = 1 ∧ b = 1 then
        let p := finProdFinEquiv.symm k
        Sum.inr ⟨p.1, p.2⟩
      else Sum.inl (0 : F)
  refine ⟨σ, fun k x₁ x₂ i₁ y₁ i₂ y₂ h₁ h₂ => ?_, ?_⟩
  · have hfst : ∀ (x : Fin 2 × Fin 2) (i y : Fin n),
        σ ⟨k, x⟩ = Sum.inr ⟨i, y⟩ → i = (finProdFinEquiv.symm k).1 := by
      intro ⟨a, b⟩ i y h
      dsimp only [σ] at h
      split_ifs at h
      cases h
      rfl
    exact (hfst x₁ i₁ y₁ h₁).trans (hfst x₂ i₂ y₂ h₂).symm
  rw [toMvPolynomial_permTensor, Tensor.toMvPolynomial_eq_sum, applySimpleSub_eq_eval₂,
    MvPolynomial.eval₂_sum]
  let idxOfPerm (π : Equiv.Perm (Fin n)) : Fin (n * n) → Fin 2 × Fin 2 := fun k =>
    let p := finProdFinEquiv.symm k
    if p.2 = π p.1 then (1, 1) else (0, 0)
  have hidx_inj : Function.Injective idxOfPerm := by
    intro π₁ π₂ h
    ext i
    have hval := congrFun h (finProdFinEquiv (i, π₁ i))
    simp only [idxOfPerm, Equiv.symm_apply_apply, ↓reduceIte] at hval
    split_ifs at hval with heq
    · exact congrArg Fin.val heq
    · exact absurd (congrArg Prod.fst hval) (by decide)
  let good : Finset (Fin (n * n) → Fin 2 × Fin 2) := Finset.univ.image idxOfPerm
  rw [← Finset.sum_subset (Finset.subset_univ good)]
  · rw [Finset.sum_image (fun π₁ _ π₂ _ h => hidx_inj h)]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hcoef : ((rowOneHotTensor F (n * n)).kron (colOneHotTensor F (n * n)))
        (idxOfPerm π) = 1 := by
      simp only [Tensor.kron_apply]
      have htail_vac : ∀ k : Fin (n * n), ¬ Nat.sqrt (n * n) * Nat.sqrt (n * n) ≤ k.1 := by
        intro k; rw [hsqrt]; exact not_le.mpr k.2
      have h1 : rowOneHotTensor F (n * n) (fun k => (idxOfPerm π k).1) = 1 := by
        unfold rowOneHotTensor
        refine ite_eq_left_iff.mpr fun hnot => absurd ?_ hnot
        refine ⟨fun i => ⟨eSq.symm (π (eSq i)), ?_, fun j hj => ?_⟩,
          fun k hk => absurd hk (htail_vac k)⟩
        · dsimp only; rw [hEmbed]
          simp only [idxOfPerm, Equiv.symm_apply_apply, Equiv.apply_symm_apply, ↓reduceIte]
        · dsimp only at hj; rw [hEmbed] at hj
          simp only [idxOfPerm, Equiv.symm_apply_apply] at hj
          split_ifs at hj with heq
          · exact eSq.injective (by rw [heq, Equiv.apply_symm_apply])
          · exact absurd hj (by simp)
      have h2 : colOneHotTensor F (n * n) (fun k => (idxOfPerm π k).2) = 1 := by
        unfold colOneHotTensor
        refine ite_eq_left_iff.mpr fun hnot => absurd ?_ hnot
        refine ⟨fun j => ⟨eSq.symm (π.symm (eSq j)), ?_, fun i hi => ?_⟩,
          fun k hk => absurd hk (htail_vac k)⟩
        · dsimp only; rw [hEmbed]
          simp only [idxOfPerm, Equiv.symm_apply_apply, Equiv.apply_symm_apply, ↓reduceIte]
        · dsimp only at hi; rw [hEmbed] at hi
          simp only [idxOfPerm, Equiv.symm_apply_apply] at hi
          split_ifs at hi with heq
          · exact eSq.injective (by rw [Equiv.apply_symm_apply, heq, Equiv.symm_apply_apply])
          · exact absurd hi (by simp)
      rw [h1, h2, mul_one]
    rw [hcoef, map_one, one_mul, MvPolynomial.eval₂_prod]
    have hterm : ∀ k : Fin (n * n),
        MvPolynomial.eval₂ MvPolynomial.C
          (fun v => Sum.elim MvPolynomial.C MvPolynomial.X (σ v))
          (MvPolynomial.X ⟨k, idxOfPerm π k⟩) =
        let p := finProdFinEquiv.symm k
        if p.2 = π p.1 then MvPolynomial.X ⟨p.1, p.2⟩ else 1 := by
      intro k
      rw [MvPolynomial.eval₂_X]
      dsimp only [idxOfPerm]
      split_ifs with heq
      · dsimp only [σ]
        have hnot0 : ¬ ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0) := by decide
        simp only [hnot0, and_self, ↓reduceIte, Sum.elim_inr]
      · dsimp only [σ]
        simp only [and_self, ↓reduceIte, Sum.elim_inl, map_one]
    simp_rw [hterm]
    let gP (p : Fin n × Fin n) : MvPolynomial (Σ _ : Fin n, Fin n) F :=
      if p.2 = π p.1 then MvPolynomial.X (R := F) (⟨p.1, p.2⟩ : Σ _ : Fin n, Fin n) else 1
    rw [Fintype.prod_equiv finProdFinEquiv.symm (fun k => gP (finProdFinEquiv.symm k)) gP
      (fun _ => rfl)]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [gP]
    rw [Finset.prod_ite_eq']
    simp
  · intro a _ ha
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    by_cases hzero : ((rowOneHotTensor F (n * n)).kron (colOneHotTensor F (n * n))) a = 0
    · rw [hzero, map_zero, zero_mul]
    · have h1_nz : rowOneHotTensor F (n * n) (fun k => (a k).1) ≠ 0 := fun h =>
        hzero (by simp [Tensor.kron_apply, h])
      have h2_nz : colOneHotTensor F (n * n) (fun k => (a k).2) ≠ 0 := fun h =>
        hzero (by simp [Tensor.kron_apply, h])
      have hex_ne : ∃ k : Fin (n * n), (a k).1 ≠ (a k).2 := by
        by_contra hall
        push Not at hall
        have hrow : ∀ i : Fin (Nat.sqrt (n * n)), ∃! j : Fin (Nat.sqrt (n * n)),
            (a (sqrtEmbed i j)).1 = 1 := by
          unfold rowOneHotTensor at h1_nz
          split_ifs at h1_nz with hc
          · exact hc.1
          · exact absurd rfl h1_nz
        have hcol : ∀ j : Fin (Nat.sqrt (n * n)), ∃! i : Fin (Nat.sqrt (n * n)),
            (a (sqrtEmbed i j)).2 = 1 := by
          unfold colOneHotTensor at h2_nz
          split_ifs at h2_nz with hc
          · exact hc.1
          · exact absurd rfl h2_nz
        have hr' : ∀ i : Fin n, ∃! j : Fin n, (a (finProdFinEquiv (i, j))).1 = 1 := by
          intro i
          rcases hrow (eSq.symm i) with ⟨j, hj, hju⟩
          refine ⟨eSq j, ?_, fun j' hj' => ?_⟩
          · rw [hEmbed, Equiv.apply_symm_apply] at hj; exact hj
          · have h1 : (a (sqrtEmbed (eSq.symm i) (eSq.symm j'))).1 = 1 := by
              rw [hEmbed, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hj'
            have h2 := hju (eSq.symm j') h1
            exact (eSq.apply_symm_apply j').symm.trans (congrArg eSq h2)
        have hc' : ∀ j : Fin n, ∃! i : Fin n, (a (finProdFinEquiv (i, j))).1 = 1 := by
          intro j
          rcases hcol (eSq.symm j) with ⟨i, hi, hiu⟩
          refine ⟨eSq i, ?_, fun i' hi' => ?_⟩
          · rw [hEmbed, Equiv.apply_symm_apply] at hi
            rw [hall]; exact hi
          · have h1 : (a (sqrtEmbed (eSq.symm i') (eSq.symm j))).2 = 1 := by
              rw [hEmbed, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hall]; exact hi'
            have h2 := hiu (eSq.symm i') h1
            exact (eSq.apply_symm_apply i').symm.trans (congrArg eSq h2)
        choose rF hrAll using hr'
        choose cF hcAll using hc'
        let π : Equiv.Perm (Fin n) :=
          { toFun := rF
            invFun := cF
            left_inv := fun i => ((hcAll (rF i)).2 i (hrAll i).1).symm
            right_inv := fun j => ((hrAll (cF j)).2 j (hcAll j).1).symm }
        apply ha
        refine Finset.mem_image.mpr ⟨π, Finset.mem_univ π, ?_⟩
        funext k
        dsimp only [idxOfPerm]
        set p := finProdFinEquiv.symm k
        have hk : finProdFinEquiv (p.1, p.2) = k := by
          rw [Prod.mk.eta]; exact Equiv.apply_symm_apply finProdFinEquiv k
        have heq12 : (a k).1 = (a k).2 := hall k
        split_ifs with heq
        · have h1 : (a k).1 = 1 := by rw [← hk, heq]; exact (hrAll p.1).1
          exact Prod.ext h1.symm (heq12.symm.trans h1).symm
        · have hne1 : (a k).1 ≠ 1 := fun h1 => heq ((hrAll p.1).2 p.2 (by dsimp only; rwa [hk]))
          have hlt := (a k).1.2
          have hne1' : (a k).1.1 ≠ 1 := fun h => hne1 (Fin.ext h)
          have h0 : (a k).1 = 0 := Fin.ext (by omega)
          exact Prod.ext h0.symm (heq12.symm.trans h0).symm
      rcases hex_ne with ⟨k, hk⟩
      rw [MvPolynomial.eval₂_prod]
      have hprod0 : (∏ k' : Fin (n * n), MvPolynomial.eval₂ MvPolynomial.C
          (fun v => Sum.elim MvPolynomial.C MvPolynomial.X (σ v))
          (MvPolynomial.X ⟨k', a k'⟩)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [MvPolynomial.eval₂_X]
        dsimp only [σ]
        have hnot0 : ¬ ((a k).1 = 0 ∧ (a k).2 = 0) := fun ⟨h1, h2⟩ => hk (h1.trans h2.symm)
        have hnot1 : ¬ ((a k).1 = 1 ∧ (a k).2 = 1) := fun ⟨h1, h2⟩ => hk (h1.trans h2.symm)
        simp only [hnot0, hnot1, ↓reduceIte, Sum.elim_inl, map_zero]
      rw [hprod0, mul_zero]

/-- Constructive form of Theorem 1.2 (`thm:submultiplicativity-vp-vnp`, valid over EVERY
commutative ring `F`, including characteristic `2`): polynomial submultiplicativity on
`(rowOneHotTensor F d, colOneHotTensor F d)` places `permFamily F` inside `VP F`. -/
theorem thm_submultiplicativity_perm_mem_VP (F : Type*) [CommRing F]
    (hPoly : ∃ C k : ℕ, ∀ d : ℕ,
      circuitComplexity ((rowOneHotTensor F d).kron (colOneHotTensor F d)) ≤
        C * (d + circuitComplexity (rowOneHotTensor F d) +
          circuitComplexity (colOneHotTensor F d) + 1) ^ k) :
    Cslib.Circuits.Arithmetic.permFamily F ∈ Cslib.Circuits.Arithmetic.VP F := by
  rcases hPoly with ⟨C, k, hCk⟩
  have hPB : Cslib.PolynomiallyBounded (fun n => 5 * circuitComplexity (permTensor F n) + 2) := by
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨5 * C * 12 ^ k + 2, 4 * k, fun n => ?_⟩
    have hproj := circuitComplexity_le_of_isProjection (isProjection_permTensor_rowColKron F n)
    have hsub := hCk (n * n)
    have hT := circuitComplexity_rowOneHotTensor_le F (n * n)
    have hU := circuitComplexity_colOneHotTensor_le F (n * n)
    have hbase : n * n + circuitComplexity (rowOneHotTensor F (n * n)) +
        circuitComplexity (colOneHotTensor F (n * n)) + 1 ≤ 12 * (n + 1) ^ 4 := by
      have hnn : n * n ≤ (n + 1) ^ 2 := by
        have : n ≤ n + 1 := Nat.le_succ n
        calc n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul this this
          _ = (n + 1) ^ 2 := (sq _).symm
      have h1 : (n * n) ^ 2 ≤ (n + 1) ^ 4 := by
        calc (n * n) ^ 2 ≤ ((n + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hnn 2
          _ = (n + 1) ^ 4 := by rw [← pow_mul]
      have h2 : n * n ≤ (n + 1) ^ 4 := by
        calc n * n ≤ (n + 1) ^ 2 := hnn
          _ = (n + 1) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (n + 1) ^ 2 * (n + 1) ^ 2 := Nat.mul_le_mul_left _ (one_le_pow₀ (Nat.succ_pos n))
          _ = (n + 1) ^ 4 := by rw [← pow_add]
      have h3 : 1 ≤ (n + 1) ^ 4 := one_le_pow₀ (Nat.succ_pos n)
      have hTU : 2 * (n * n) ^ 2 + 3 * (n * n) ≤ 5 * (n + 1) ^ 4 := by
        calc 2 * (n * n) ^ 2 + 3 * (n * n)
            ≤ 2 * (n + 1) ^ 4 + 3 * (n + 1) ^ 4 :=
              Nat.add_le_add (Nat.mul_le_mul_left 2 h1) (Nat.mul_le_mul_left 3 h2)
          _ = 5 * (n + 1) ^ 4 := by rw [← add_mul]
      have hT' : circuitComplexity (rowOneHotTensor F (n * n)) ≤ 5 * (n + 1) ^ 4 := hT.trans hTU
      have hU' : circuitComplexity (colOneHotTensor F (n * n)) ≤ 5 * (n + 1) ^ 4 := hU.trans hTU
      calc n * n + circuitComplexity (rowOneHotTensor F (n * n)) +
            circuitComplexity (colOneHotTensor F (n * n)) + 1
          ≤ (n + 1) ^ 4 + 5 * (n + 1) ^ 4 + 5 * (n + 1) ^ 4 + (n + 1) ^ 4 :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 hT') hU') h3
        _ = 12 * (n + 1) ^ 4 := by ring
    have hpow : (n * n + circuitComplexity (rowOneHotTensor F (n * n)) +
        circuitComplexity (colOneHotTensor F (n * n)) + 1) ^ k ≤
        12 ^ k * (n + 1) ^ (4 * k) := by
      calc _ ≤ (12 * (n + 1) ^ 4) ^ k := Nat.pow_le_pow_left hbase k
        _ = 12 ^ k * ((n + 1) ^ 4) ^ k := mul_pow _ _ _
        _ = 12 ^ k * (n + 1) ^ (4 * k) := by rw [← pow_mul]
    have hone : 1 ≤ (n + 1) ^ (4 * k) := one_le_pow₀ (Nat.succ_pos n)
    have hmul : circuitComplexity (permTensor F n) ≤ C * 12 ^ k * (n + 1) ^ (4 * k) := by
      calc circuitComplexity (permTensor F n)
          ≤ C * (n * n + circuitComplexity (rowOneHotTensor F (n * n)) +
              circuitComplexity (colOneHotTensor F (n * n)) + 1) ^ k := hproj.trans hsub
        _ ≤ C * (12 ^ k * (n + 1) ^ (4 * k)) := Nat.mul_le_mul_left C hpow
        _ = C * 12 ^ k * (n + 1) ^ (4 * k) := (mul_assoc _ _ _).symm
    calc 5 * circuitComplexity (permTensor F n) + 2
        ≤ 5 * (C * 12 ^ k * (n + 1) ^ (4 * k)) + 2 * (n + 1) ^ (4 * k) :=
          Nat.add_le_add (Nat.mul_le_mul_left 5 hmul) (Nat.le_mul_of_pos_right 2 hone)
      _ = (5 * C * 12 ^ k + 2) * (n + 1) ^ (4 * k) := by rw [← mul_assoc, ← mul_assoc, ← add_mul]
  exact Cslib.Circuits.Arithmetic.mem_VP_iff.mpr
    ⟨Cslib.Circuits.Arithmetic.isPFamily_permFamily (K := F),
      fun n => 5 * circuitComplexity (permTensor F n) + 2, hPB,
      fun n => computedWithin_permFamily_of_circuitComplexity F n⟩

/-- Unconditional refutation of polynomial submultiplicativity on
`(rowOneHotTensor, colOneHotTensor)` over every field `F` of characteristic `≠ 2`, using the
permanent lower bound `Cslib.Circuits.Arithmetic.size_gt_of_charP`. -/
theorem thm_not_submult_two_tensors (F : Type*) [Field F] (hchar : ringChar F ≠ 2) :
    ¬ (∃ C k : ℕ, ∀ d : ℕ,
      circuitComplexity ((rowOneHotTensor F d).kron (colOneHotTensor F d)) ≤
        C * (d + circuitComplexity (rowOneHotTensor F d) +
          circuitComplexity (colOneHotTensor F d) + 1) ^ k) := by
  intro hPoly
  have hVP : Cslib.Circuits.Arithmetic.permFamily F ∈ Cslib.Circuits.Arithmetic.VP F :=
    thm_submultiplicativity_perm_mem_VP F hPoly
  obtain ⟨p, _⟩ := CharP.exists F
  have hp_ne2 : p ≠ 2 := by rw [← ringChar.eq F p]; exact hchar
  obtain ⟨m₀, hm₀⟩ := Cslib.Circuits.Arithmetic.size_gt_of_charP p
    (CharP.char_is_prime_or_zero F p).symm
  exact Cslib.Circuits.Arithmetic.PolynomialFamily.not_mem_VP_of_rpow_lt
    (fun m hm s hs => (hm₀ F m hm s).2 hp_ne2 hs) hVP

/-- Theorem 1.2 (`thm:submultiplicativity-vp-vnp`, `main.tex:280-284, 1169-1172`): there exist
explicit tensors `T_d, U_d ∈ (F^2)^{⊗ d}` of polynomial circuit complexity (`≤ 2 d^2 + 3 d`) such
that polynomial submultiplicativity `C(T_d ⊗ U_d) ≤ poly(d, C(T_d), C(U_d))` implies
`VP F = VNP F` over any field `F` of characteristic `≠ 2` (in particular over `ℂ`). -/
theorem thm_submultiplicativity_vp_vnp (F : Type*) [Field F] (hchar : ringChar F ≠ 2) :
    ∃ T U : ∀ d : ℕ, UniformTensor F d 2,
      (∀ d, circuitComplexity (T d) ≤ 2 * d ^ 2 + 3 * d) ∧
      (∀ d, circuitComplexity (U d) ≤ 2 * d ^ 2 + 3 * d) ∧
      ((∃ C k : ℕ, ∀ d : ℕ,
        circuitComplexity ((T d).kron (U d)) ≤
          C * (d + circuitComplexity (T d) + circuitComplexity (U d) + 1) ^ k) →
        Cslib.Circuits.Arithmetic.VP F = Cslib.Circuits.Arithmetic.VNP F) :=
  ⟨rowOneHotTensor F, colOneHotTensor F,
    circuitComplexity_rowOneHotTensor_le F,
    circuitComplexity_colOneHotTensor_le F,
    fun hPoly => absurd hPoly (thm_not_submult_two_tensors F hchar)⟩

end Papers.arxiv_2602_11975
