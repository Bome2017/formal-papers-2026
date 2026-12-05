module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayman Badawi, "On the $m$-graph of a finite
   Abelian Group", arXiv:2601.10830, https://arxiv.org/abs/2601.10830. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10830.ProductAbelian
public import Papers.arxiv_2601_10830.TreeRealization

import Mathlib.Algebra.BigOperators.Fin

/-!
# Section 4 Examples, Corollary 3.5(1), and Concrete Hypothesis Checks

Formalization of Corollary 3.5 part (1), the three non-cyclic abelian group
examples at the end of Section 4 (`ZMod 4 × ZMod 8 × ZMod 72` at `k = 6`, `ZMod 8 × ZMod 16`
at `k = 2`, and `ZMod 4 × ZMod 128` at `k = 4`), and concrete non-vacuity instantiations of the
tree-realization theorems from Ayman Badawi, *On the $m$-graph of a finite Abelian Group*
(`arXiv:2601.10830`).

## Main declarations

* `ZMod.two_le_degree_mGraph_zero`, `AddGroup.two_le_degree_mGraph_zero_of_isAddCyclic`:
  Corollary 3.5, part (1) (`k > 2 → deg(0) = k - 1 ≥ 2`).
* `AddCommGroup.example_zmod_4_8_72_k_6`, `AddCommGroup.example_zmod_8_16_k_2`,
  `AddCommGroup.example_zmod_4_128_k_4`: Section 4 examples verified via `\label{T5}`, and
  `\label{NCDIM}`.
* `SimpleGraph.tree1_example_zmod_9`, `SimpleGraph.tree2_example_zmod_32`,
  `SimpleGraph.noTree_example_fin_24`: concrete non-vacuity witnesses instantiating
  `isTree_iso_mGraph_of_degree_eq`, `isTree_iso_mGraph_two_mul_sq`, and the `\label{NoTree}`
  non-realizability theorems (`not_exists_iso_mGraph_zero_of_degree_two_pow_sub_one` and
  `not_exists_iso_mGraph_of_three_le_of_no_deg_sub_three`).

## Source correspondence (`Badawi_m_graph_finite_abelian_group.tex`)

* `\label{C2}` part (1): `ZMod.two_le_degree_mGraph_zero`,
  `AddGroup.two_le_degree_mGraph_zero_of_isAddCyclic`.
* Section 4 examples: `AddCommGroup.example_zmod_4_8_72_k_6`,
  `AddCommGroup.example_zmod_8_16_k_2`, `AddCommGroup.example_zmod_4_128_k_4`.

## Formalization notes

* In the third Section 4 example (`H = Z_4 ⊕ Z_128, k = 4`), the paper writes `≠ 2w_3` where
  `≠ 2w_2` is meant (`i = 2`).
-/

@[expose] public section

namespace Papers.arxiv_2601_10830

/-! ### Zero-vertex degree lower bound for `k > 2` (`\label{C2}` part (1)) -/

namespace ZMod

open _root_.ZMod

/-- When `n ≠ 0` and `2 < Nat.gcd m n`, the root `0` in `m-G(ZMod n)` satisfies
`deg(0) = Nat.gcd m n - 1` and `2 ≤ deg(0)`. -/
theorem two_le_degree_mGraph_zero {m n : ℕ} [NeZero n] (hk : 2 < _root_.Nat.gcd m n) :
    (AddGroup.mGraph (ZMod n) m).degree 0 = _root_.Nat.gcd m n - 1 ∧
      2 ≤ (AddGroup.mGraph (ZMod n) m).degree 0 :=
  ⟨degree_mGraph_zero, by rw [degree_mGraph_zero]; omega⟩

end ZMod

namespace AddGroup

open _root_.AddGroup

/-- For a finite cyclic additive group `H` with `1 < Fintype.card H` and
`2 < Nat.gcd m (Fintype.card H)`, the identity vertex `0` in `m-G(H)` satisfies
`deg(0) = Nat.gcd m (Fintype.card H) - 1` and `2 ≤ deg(0)`. -/
theorem two_le_degree_mGraph_zero_of_isAddCyclic {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] [IsAddCyclic H] {m : ℕ} (hcard : 1 < Fintype.card H)
    (hk : 2 < _root_.Nat.gcd m (Fintype.card H)) :
    (mGraph H m).degree 0 = _root_.Nat.gcd m (Fintype.card H) - 1 ∧
      2 ≤ (mGraph H m).degree 0 :=
  ⟨degree_mGraph_zero_of_isAddCyclic hcard, by rw [degree_mGraph_zero_of_isAddCyclic hcard]; omega⟩

end AddGroup

/-! ### Section 4 non-cyclic abelian group examples -/

namespace AddCommGroup

open _root_.AddCommGroup

private lemma prime_dvd_two_or_three_of_dvd_72 {p : ℕ} (hp : p.Prime) (h : p ∣ 72) :
    p = 2 ∨ p = 3 := by
  have hle : p ≤ 72 := _root_.Nat.le_of_dvd (by decide) h
  interval_cases p <;> first | (exfalso; revert hp h; decide) | simp

private lemma transfer_degree_zero_and_count {H H' : Type*} [AddCommGroup H] [AddCommGroup H']
    [Fintype H] [Fintype H'] [DecidableEq H] [DecidableEq H'] (e : H ≃+ H') (m target : ℕ) :
    (AddGroup.mGraph H m).degree 0 = (AddGroup.mGraph H' m).degree 0 ∧
      (Finset.univ.filter fun a : H ↦ (AddGroup.mGraph H m).degree a = target).card =
        (Finset.univ.filter fun b : H' ↦ (AddGroup.mGraph H' m).degree b = target).card := by
  let g := AddGroup.AddEquiv.mGraphIso e m
  refine ⟨by rw [← g.degree_eq 0, AddGroup.AddEquiv.mGraphIso_apply, map_zero], ?_⟩
  refine Finset.card_equiv e.toEquiv fun a ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hdeg := g.degree_eq a
  rw [AddGroup.AddEquiv.mGraphIso_apply] at hdeg
  change (AddGroup.mGraph H m).degree a = target ↔ (AddGroup.mGraph H' m).degree (e a) = target
  rw [hdeg]

private lemma prod_fin_three_eq (f : Fin 3 → ℕ) : (∏ j : Fin 3, f j) = f 0 * f 1 * f 2 :=
  Fin.prod_univ_three f

private lemma prod_fin_two_eq (f : Fin 2 → ℕ) : (∏ j : Fin 2, f j) = f 0 * f 1 :=
  Fin.prod_univ_two f

private lemma mGraph_pi_diam_eq_prodMGraph_diam {r : ℕ} {n : Fin r → ℕ} (hn_pos : ∀ j, 0 < n j)
    {m : ℕ} (hm_pos : 0 < m) (hprime : ∀ p : ℕ, p.Prime → p ∣ (∏ j, n j) → p ∣ m) :
    (AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m).diam =
      (prodMGraph n (fun j ↦ _root_.Nat.gcd m (n j))).diam := by
  have hex : ∀ j : Fin r, ∃ e : ZMod (n j) ≃ ZMod (n j),
      e 0 = 0 ∧ ∀ x : ZMod (n j), e (_root_.Nat.gcd m (n j) • x) = m • e x := fun j ↦
    ZMod.exists_equiv_nsmul_gcd_comm hm_pos (hn_pos j)
      (fun p hp hpn ↦ hprime p hp (hpn.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))))
  let Φ : (∀ j : Fin r, ZMod (n j)) ≃ (∀ j : Fin r, ZMod (n j)) :=
    Equiv.piCongrRight fun j ↦ (hex j).choose
  have hΦ : ∀ x : ∀ j : Fin r, ZMod (n j),
      Φ (fun j ↦ _root_.Nat.gcd m (n j) • x j) = m • Φ x :=
    fun x ↦ funext fun j ↦ (hex j).choose_spec.2 (x j)
  have iso : prodMGraph n (fun j ↦ _root_.Nat.gcd m (n j)) ≃g
      AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m := by
    rw [prodMGraph_def, AddGroup.mGraph_def]; exact SimpleGraph.Equiv.orbitGraphIso Φ hΦ
  exact SimpleGraph.Iso.diam_eq iso

private lemma example_pi_two_summary {a b m : ℕ} [NeZero a] [NeZero b] (ha1 : 1 < a)
    (hab : a ∣ b) (hm : 1 < m) (hprime : ∀ p : ℕ, p.Prime → p ∣ a * b → p ∣ m) :
    let n : Fin 2 → ℕ := ![a, b]
    let d : Fin 2 → ℕ := fun j ↦ _root_.Nat.gcd m (n j)
    (AddGroup.mGraph (ZMod a × ZMod b) m).Connected ∧
      (AddGroup.mGraph (ZMod a × ZMod b) m).IsTree ∧
      (AddGroup.mGraph (ZMod a × ZMod b) m).diam = (prodMGraph n d).diam ∧
      (AddGroup.mGraph (ZMod a × ZMod b) m).degree (0, 0) = (∏ j : Fin 2, d j) - 1 ∧
      (Finset.univ.filter fun x : ZMod a × ZMod b ↦
        (AddGroup.mGraph (ZMod a × ZMod b) m).degree x = (∏ j : Fin 2, d j) + 1).card =
        (∏ j : Fin 2, n j / d j) - 1 := by
  intro n d
  let e : (ZMod a × ZMod b) ≃+ ∀ j : Fin 2, ZMod (n j) :=
    { toFun := fun p j ↦ match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ by fin_cases j <;> rfl
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ funext fun j ↦ by fin_cases j <;> rfl }
  have hne : ∀ j : Fin 2, NeZero (n j) := fun j ↦ by
    fin_cases j
    · exact inferInstanceAs (NeZero a)
    · exact inferInstanceAs (NeZero b)
  have hn_pos : ∀ j : Fin 2, 0 < n j := fun j ↦ NeZero.pos (n j)
  have hgcd : ∀ i j : Fin 2, i ≠ j → _root_.Nat.gcd (n i) (n j) ≠ 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change _root_.Nat.gcd a b ≠ 1; rw [_root_.Nat.gcd_eq_left hab]; omega
    · change _root_.Nat.gcd b a ≠ 1; rw [_root_.Nat.gcd_eq_right hab]; omega
    · exact (hij rfl).elim
  have hprime_pi : ∀ p : ℕ, p.Prime → p ∣ (∏ j : Fin 2, n j) → p ∣ m := by
    rw [prod_fin_two_eq]; exact hprime
  have hconn_pi := connected_mGraph_pi_zmod hprime_pi
  have hdeg0_pi := (degree_mGraph_pi_zmod_zero (by decide : 2 ≤ 2) hgcd hprime_pi).1
  have hcard_pi := card_degree_eq_succ_prod_pi_zmod (by decide : 2 ≤ 2) hgcd hprime_pi
  have htr := transfer_degree_zero_and_count e m ((∏ j : Fin 2, d j) + 1)
  have hconn_H : (AddGroup.mGraph (ZMod a × ZMod b) m).Connected :=
    ((AddGroup.AddEquiv.mGraphIso e m).connected_iff).mpr hconn_pi
  have hdiam : (AddGroup.mGraph (ZMod a × ZMod b) m).diam = (prodMGraph n d).diam :=
    (SimpleGraph.Iso.diam_eq (AddGroup.AddEquiv.mGraphIso e m).symm).trans
      (mGraph_pi_diam_eq_prodMGraph_diam hn_pos (zero_lt_one.trans hm) hprime_pi)
  exact ⟨hconn_H, AddGroup.isTree_mGraph_of_connected hconn_H, hdiam,
    htr.1.trans hdeg0_pi, htr.2.trans hcard_pi⟩

/-- For `H := ZMod 4 × ZMod 8 × ZMod 72` and `k = 6`, `invariantFactors H = [4, 8, 72]`,
`6-G(H)` is connected and a tree, `d = ![2, 2, 6]`, `w = ![2, 3, 3]`,
`diam(6-G(ZMod 72)) = 5 ≠ 2 * 3`, `diam(6-G(H)) = diam(![2, 2, 6]-PG) = 6`,
`deg((0, 0, 0)) = 23`, and there are `95` vertices of degree `25`. -/
theorem example_zmod_4_8_72_k_6 :
    let H := ZMod 4 × ZMod 8 × ZMod 72
    let d : Fin 3 → ℕ := ![2, 2, 6]
    invariantFactors H = [4, 8, 72] ∧
      (AddGroup.mGraph H 6).Connected ∧
      (AddGroup.mGraph H 6).IsTree ∧
      (∀ j : Fin 3, _root_.Nat.gcd 6 (![4, 8, 72] j) = d j) ∧
      powNilIndex 4 2 = 2 ∧ powNilIndex 8 2 = 3 ∧ powNilIndex 72 6 = 3 ∧
      (AddGroup.mGraph (ZMod 72) 6).diam = 5 ∧ (AddGroup.mGraph (ZMod 72) 6).diam ≠ 2 * 3 ∧
      (AddGroup.mGraph H 6).diam = 6 ∧
      (prodMGraph ![4, 8, 72] d).diam = 6 ∧
      (AddGroup.mGraph H 6).degree (0, 0, 0) = 23 ∧
      (Finset.univ.filter fun a : H ↦ (AddGroup.mGraph H 6).degree a = 25).card = 95 := by
  intro H d
  let n : Fin 3 → ℕ := ![4, 8, 72]
  have hne : ∀ j : Fin 3, NeZero (n j) := fun j ↦ by fin_cases j <;> exact ⟨by decide⟩
  have hn_pos : ∀ j : Fin 3, 0 < n j := fun j ↦ NeZero.pos (n j)
  let e : H ≃+ ∀ j : Fin 3, ZMod (n j) :=
    { toFun := fun p j ↦ match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
      invFun := fun f ↦ (f 0, f 1, f 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ by fin_cases j <;> rfl
      map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ funext fun j ↦ by fin_cases j <;> rfl }
  have hchain_list : IsInvariantFactorChain [4, 8, 72] := by
    rw [isInvariantFactorChain_cons_cons_iff, isInvariantFactorChain_cons_cons_iff,
      isInvariantFactorChain_singleton_iff]
    decide
  let e_fin : H ≃+ ∀ i : Fin ([4, 8, 72] : List ℕ).length, ZMod [4, 8, 72][i] :=
    e.trans
      { toFun := fun f j ↦ match j with | ⟨0, _⟩ => f 0 | ⟨1, _⟩ => f 1 | ⟨2, _⟩ => f 2
        invFun := fun g j ↦ match j with
          | ⟨0, _⟩ => g ⟨0, by decide⟩
          | ⟨1, _⟩ => g ⟨1, by decide⟩
          | ⟨2, _⟩ => g ⟨2, by decide⟩
        left_inv := fun f ↦ funext fun j ↦ by fin_cases j <;> rfl
        right_inv := fun g ↦ funext fun j ↦ by fin_cases j <;> rfl
        map_add' := fun f g ↦ funext fun j ↦ by fin_cases j <;> rfl }
  have hinv : invariantFactors H = [4, 8, 72] :=
    invariantFactors_eq_iff.mpr ⟨hchain_list, ⟨e_fin⟩⟩
  have hd_eq : ∀ j : Fin 3, _root_.Nat.gcd 6 (n j) = d j := fun j ↦ by fin_cases j <;> decide
  have hgcd : ∀ i j : Fin 3, i ≠ j → _root_.Nat.gcd (n i) (n j) ≠ 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hprime_prod : ∀ p : ℕ, p.Prime → p ∣ (∏ j : Fin 3, n j) → p ∣ 6 := fun p hp h ↦ by
    rw [prod_fin_three_eq] at h
    have h1 : p ∣ (4 * 8) * 72 := by simpa [n] using h
    rcases hp.dvd_mul.mp h1 with h32 | h72
    · exact (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 5 by exact h32)).trans (by decide)
    · rcases prime_dvd_two_or_three_of_dvd_72 hp h72 with rfl | rfl <;> decide
  have hconn_pi := connected_mGraph_pi_zmod hprime_prod
  have hconn_H : (AddGroup.mGraph H 6).Connected :=
    ((AddGroup.AddEquiv.mGraphIso e 6).connected_iff).mpr hconn_pi
  have htree_H : (AddGroup.mGraph H 6).IsTree := AddGroup.isTree_mGraph_of_connected hconn_H
  have hw1 : powNilIndex 4 2 = 2 := by rw [powNilIndex_eq_iff (by decide) (by decide)]; decide
  have hw2 : powNilIndex 8 2 = 3 := by rw [powNilIndex_eq_iff (by decide) (by decide)]; decide
  have hw3 : powNilIndex 72 6 = 3 := by rw [powNilIndex_eq_iff (by decide) (by decide)]; decide
  have hdiam72 : (AddGroup.mGraph (ZMod 72) 6).diam = 5 :=
    ZMod.diam_mGraph_zmod_72_values.2.2.2.2.2
  have hn1 : ∀ j : Fin 3, 1 < n j := fun j ↦ by fin_cases j <;> decide
  have hchain : ∀ i j : Fin 3, i ≤ j → n i ∣ n j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  have hpg_raw := (diam_prodMGraph (by decide : 2 ≤ 3) hn1 hchain hprime_prod).1 (Or.inl (by
    change powNilIndex 8 (_root_.Nat.gcd 6 8) = powNilIndex 72 (_root_.Nat.gcd 6 72)
    rw [show _root_.Nat.gcd 6 8 = 2 by decide, show _root_.Nat.gcd 6 72 = 6 by decide, hw2, hw3]))
  have hpg_eq : (prodMGraph n (fun j ↦ _root_.Nat.gcd 6 (n j))).diam = (prodMGraph n d).diam :=
    congrArg (fun f ↦ (prodMGraph n f).diam) (funext hd_eq)
  have hpg_6 : (prodMGraph n d).diam = 6 := by
    rw [← hpg_eq, hpg_raw]
    change 2 * powNilIndex 72 (_root_.Nat.gcd 6 72) = 6
    rw [show _root_.Nat.gcd 6 72 = 6 by decide, hw3]
  have hdiam_H : (AddGroup.mGraph H 6).diam = 6 := by
    have hdiam_pi := mGraph_pi_diam_eq_prodMGraph_diam hn_pos (by decide : 0 < 6) hprime_prod
    exact (SimpleGraph.Iso.diam_eq (AddGroup.AddEquiv.mGraphIso e 6).symm).trans
      (hdiam_pi.trans (hpg_eq.trans hpg_6))
  have hdeg0_pi : (AddGroup.mGraph (∀ j : Fin 3, ZMod (n j)) 6).degree 0 = 23 := by
    have hpi := (degree_mGraph_pi_zmod_zero (by decide : 2 ≤ 3) hgcd hprime_prod).1
    have hprod : (∏ j : Fin 3, _root_.Nat.gcd 6 (n j)) - 1 = 23 := by
      rw [prod_fin_three_eq]
      change _root_.Nat.gcd 6 4 * _root_.Nat.gcd 6 8 * _root_.Nat.gcd 6 72 - 1 = 23
      decide
    exact hpi.trans hprod
  have hdeg0 : (AddGroup.mGraph H 6).degree (0, 0, 0) = 23 := by
    have h := (AddGroup.AddEquiv.mGraphIso e 6).degree_eq (0, 0, 0)
    have he0 : e (0, 0, 0) = 0 := map_zero e
    rw [AddGroup.AddEquiv.mGraphIso_apply, he0] at h
    exact h.symm.trans hdeg0_pi
  have hcard25_pi :
      (Finset.univ.filter fun b : ∀ j : Fin 3, ZMod (n j) ↦
        (AddGroup.mGraph (∀ j : Fin 3, ZMod (n j)) 6).degree b = 25).card = 95 := by
    have hpi := card_degree_eq_succ_prod_pi_zmod (by decide : 2 ≤ 3) hgcd hprime_prod
    have hprod25 : (∏ j : Fin 3, _root_.Nat.gcd 6 (n j)) + 1 = 25 := by
      rw [prod_fin_three_eq]
      change _root_.Nat.gcd 6 4 * _root_.Nat.gcd 6 8 * _root_.Nat.gcd 6 72 + 1 = 25
      decide
    have hprod95 : (∏ j : Fin 3, n j / _root_.Nat.gcd 6 (n j)) - 1 = 95 := by
      rw [prod_fin_three_eq]
      change (4 / _root_.Nat.gcd 6 4) * (8 / _root_.Nat.gcd 6 8) *
        (72 / _root_.Nat.gcd 6 72) - 1 = 95
      decide
    rwa [hprod25, hprod95] at hpi
  have hcard25 :
      (Finset.univ.filter fun a : H ↦ (AddGroup.mGraph H 6).degree a = 25).card = 95 := by
    have hbij : (Finset.univ.filter fun a : H ↦ (AddGroup.mGraph H 6).degree a = 25).card =
        (Finset.univ.filter fun b : ∀ j : Fin 3, ZMod (n j) ↦
          (AddGroup.mGraph (∀ j : Fin 3, ZMod (n j)) 6).degree b = 25).card := by
      refine Finset.card_equiv e.toEquiv fun a ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdeg := (AddGroup.AddEquiv.mGraphIso e 6).degree_eq a
      rw [AddGroup.AddEquiv.mGraphIso_apply] at hdeg
      change (AddGroup.mGraph H 6).degree a = 25 ↔
        (AddGroup.mGraph (∀ j : Fin 3, ZMod (n j)) 6).degree (e a) = 25
      rw [hdeg]
    exact hbij.trans hcard25_pi
  exact ⟨hinv, hconn_H, htree_H, hd_eq, hw1, hw2, hw3, hdiam72, by rw [hdiam72]; decide,
    hdiam_H, hpg_6, hdeg0, hcard25⟩

/-- For `H := ZMod 8 × ZMod 16` and `k = 2`, `invariantFactors H = [8, 16]`, `2-G(H)` is
connected and a tree, `d = ![2, 2]`, `w = ![3, 4]`, `diam(2-G(ZMod 16)) = 6 ≠ 2 * 4`,
`diam(2-G(H)) = diam(![2, 2]-PG) = 7`, `deg((0, 0)) = 3`, and there are `31` vertices of degree
`5`. -/
theorem example_zmod_8_16_k_2 :
    let H := ZMod 8 × ZMod 16
    let d : Fin 2 → ℕ := ![2, 2]
    invariantFactors H = [8, 16] ∧
      (AddGroup.mGraph H 2).Connected ∧
      (AddGroup.mGraph H 2).IsTree ∧
      (∀ j : Fin 2, _root_.Nat.gcd 2 (![8, 16] j) = d j) ∧
      powNilIndex 8 2 = 3 ∧ powNilIndex 16 2 = 4 ∧
      (AddGroup.mGraph (ZMod 16) 2).diam = 6 ∧ (AddGroup.mGraph (ZMod 16) 2).diam ≠ 2 * 4 ∧
      (AddGroup.mGraph H 2).diam = 7 ∧
      (prodMGraph ![8, 16] d).diam = 7 ∧
      (AddGroup.mGraph H 2).degree (0, 0) = 3 ∧
      (Finset.univ.filter fun a : H ↦ (AddGroup.mGraph H 2).degree a = 5).card = 31 := by
  intro H d
  have hinv := invariantFactors_zmod_prod_zmod_of_one_lt_gcd (a := 8) (b := 16) (by decide)
  rw [show _root_.Nat.gcd 8 16 = 8 by decide, show _root_.Nat.lcm 8 16 = 16 by decide] at hinv
  have hprime16 : ∀ p : ℕ, p.Prime → p ∣ 16 → p ∣ 2 := fun p hp h16 ↦
    hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by exact h16)
  have hprime128 : ∀ p : ℕ, p.Prime → p ∣ 8 * 16 → p ∣ 2 := fun p hp h128 ↦
    hp.dvd_of_dvd_pow (show p ∣ 2 ^ 7 by exact h128)
  have hsum := example_pi_two_summary (a := 8) (b := 16) (m := 2) (by decide)
    (by decide) (by decide) hprime128
  have hd_eq : ∀ j : Fin 2, _root_.Nat.gcd 2 (![8, 16] j) = d j := fun j ↦ by fin_cases j <;> decide
  have hw1 : powNilIndex 8 2 = 3 := by rw [powNilIndex_eq_iff (by decide) (by decide)]; decide
  have hw2 : powNilIndex 16 2 = 4 := by rw [powNilIndex_eq_iff (by decide) (by decide)]; decide
  have hdiam16 : (AddGroup.mGraph (ZMod 16) 2).diam = 6 := by
    have hres := (ZMod.diam_mGraph_of_gcd_eq_two (m := 2) (n := 16) (by decide) (by decide)
      hprime16 (by decide) (by decide)).2.1
    rw [show _root_.Nat.gcd 2 16 = 2 by decide, hw2] at hres; exact hres
  have hn1 : ∀ j : Fin 2, 1 < ![8, 16] j := fun j ↦ by fin_cases j <;> decide
  have hchain : ∀ i j : Fin 2, i ≤ j → ![8, 16] i ∣ ![8, 16] j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  have hne : ∀ j : Fin 2, NeZero (![8, 16] j) := fun j ↦ by fin_cases j <;> exact ⟨by decide⟩
  have hprime_pi : ∀ p : ℕ, p.Prime → p ∣ (∏ j : Fin 2, ![8, 16] j) → p ∣ 2 := by
    rw [prod_fin_two_eq]; exact hprime128
  have hpg_raw := (diam_prodMGraph (by decide : 2 ≤ 2) hn1 hchain hprime_pi).2.2.1 ⟨by
    change powNilIndex 8 (_root_.Nat.gcd 2 8) = powNilIndex 16 (_root_.Nat.gcd 2 16) - 1
    rw [show _root_.Nat.gcd 2 8 = 2 by decide, show _root_.Nat.gcd 2 16 = 2 by decide, hw1, hw2], by
    change (AddGroup.mGraph (ZMod 16) 2).diam ≠ 2 * powNilIndex 16 (_root_.Nat.gcd 2 16)
    rw [show _root_.Nat.gcd 2 16 = 2 by decide, hw2, hdiam16]; decide⟩
  have hpg_eq : (prodMGraph ![8, 16] (fun j ↦ _root_.Nat.gcd 2 (![8, 16] j))).diam =
      (prodMGraph ![8, 16] d).diam :=
    congrArg (fun f ↦ (prodMGraph ![8, 16] f).diam) (funext hd_eq)
  have hpg_7 : (prodMGraph ![8, 16] d).diam = 7 := by
    rw [← hpg_eq, hpg_raw]
    change 2 * powNilIndex 16 (_root_.Nat.gcd 2 16) - 1 = 7
    rw [show _root_.Nat.gcd 2 16 = 2 by decide, hw2]
  have hdiam_H : (AddGroup.mGraph H 2).diam = 7 := hsum.2.2.1.trans (hpg_eq.trans hpg_7)
  have hdeg0 : (AddGroup.mGraph H 2).degree (0, 0) = 3 := by
    have h0 := hsum.2.2.2.1
    rw [prod_fin_two_eq] at h0; simpa [H] using h0
  have hcard5 : (Finset.univ.filter fun a : H ↦ (AddGroup.mGraph H 2).degree a = 5).card = 31 := by
    have hc := hsum.2.2.2.2
    rw [prod_fin_two_eq, prod_fin_two_eq] at hc
    simpa [H, show _root_.Nat.gcd 2 8 = 2 by decide,
      show _root_.Nat.gcd 2 16 = 2 by decide] using hc
  exact ⟨hinv, hsum.1, hsum.2.1, hd_eq, hw1, hw2, hdiam16, by rw [hdiam16]; decide,
    hdiam_H, hpg_7, hdeg0, hcard5⟩

/-- For `H := ZMod 4 × ZMod 128` and `k = 4`, `invariantFactors H = [4, 128]`, `4-G(H)` is
connected and a tree, `d = ![4, 4]`, `w = ![1, 4]`, `diam(4-G(ZMod 128)) = 7 ≠ 2 * 4`,
`diam(4-G(H)) = diam(![4, 4]-PG) = 7`, `deg((0, 0)) = 15`, and there are `31` vertices of degree
`17`. -/
theorem example_zmod_4_128_k_4 :
    let H := ZMod 4 × ZMod 128
    let d : Fin 2 → ℕ := ![4, 4]
    invariantFactors H = [4, 128] ∧
      (AddGroup.mGraph H 4).Connected ∧
      (AddGroup.mGraph H 4).IsTree ∧
      (∀ j : Fin 2, _root_.Nat.gcd 4 (![4, 128] j) = d j) ∧
      powNilIndex 4 4 = 1 ∧ powNilIndex 128 4 = 4 ∧
      (AddGroup.mGraph (ZMod 128) 4).diam = 7 ∧ (AddGroup.mGraph (ZMod 128) 4).diam ≠ 2 * 4 ∧
      (AddGroup.mGraph H 4).diam = 7 ∧
      (prodMGraph ![4, 128] d).diam = 7 ∧
      (AddGroup.mGraph H 4).degree (0, 0) = 15 ∧
      (Finset.univ.filter fun a : H ↦ (AddGroup.mGraph H 4).degree a = 17).card = 31 := by
  intro H d
  have hinv := invariantFactors_zmod_prod_zmod_of_one_lt_gcd (a := 4) (b := 128) (by decide)
  rw [show _root_.Nat.gcd 4 128 = 4 by decide, show _root_.Nat.lcm 4 128 = 128 by decide] at hinv
  have hprime128 : ∀ p : ℕ, p.Prime → p ∣ 128 → p ∣ 4 := fun p hp h128 ↦
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 7 by exact h128)).trans (by decide)
  have hprime512 : ∀ p : ℕ, p.Prime → p ∣ 4 * 128 → p ∣ 4 := fun p hp h512 ↦
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 9 by exact h512)).trans (by decide)
  have hsum := example_pi_two_summary (a := 4) (b := 128) (m := 4) (by decide)
    (by decide) (by decide) hprime512
  have hd_eq : ∀ j : Fin 2, _root_.Nat.gcd 4 (![4, 128] j) = d j :=
    fun j ↦ by fin_cases j <;> decide
  have hw1 : powNilIndex 4 4 = 1 := by rw [powNilIndex_eq_iff (by decide) (by decide)]; decide
  have hw2 : powNilIndex 128 4 = 4 := by rw [powNilIndex_eq_iff (by decide) (by decide)]; decide
  have hdiam128 : (AddGroup.mGraph (ZMod 128) 4).diam = 7 :=
    ((ZMod.diam_mGraph_of_greatest_pow_dvd (n := 128) (k := 4) (i := 3) (q := 2)
      (by decide) (by decide) hprime128 (by decide) (by decide) (by decide)
      (by decide)).2.2.1 rfl).2
  have hn1 : ∀ j : Fin 2, 1 < ![4, 128] j := fun j ↦ by fin_cases j <;> decide
  have hchain : ∀ i j : Fin 2, i ≤ j → ![4, 128] i ∣ ![4, 128] j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  have hne : ∀ j : Fin 2, NeZero (![4, 128] j) := fun j ↦ by fin_cases j <;> exact ⟨by decide⟩
  have hprime_pi : ∀ p : ℕ, p.Prime → p ∣ (∏ j : Fin 2, ![4, 128] j) → p ∣ 4 := by
    rw [prod_fin_two_eq]; exact hprime512
  have hpg_raw := (diam_prodMGraph (by decide : 2 ≤ 2) hn1 hchain hprime_pi).2.2.2 (by
    change powNilIndex 4 (_root_.Nat.gcd 4 4) + 2 ≤ powNilIndex 128 (_root_.Nat.gcd 4 128)
    rw [show _root_.Nat.gcd 4 4 = 4 by decide,
      show _root_.Nat.gcd 4 128 = 4 by decide, hw1, hw2]; decide)
  have hpg_eq : (prodMGraph ![4, 128] (fun j ↦ _root_.Nat.gcd 4 (![4, 128] j))).diam =
      (prodMGraph ![4, 128] d).diam :=
    congrArg (fun f ↦ (prodMGraph ![4, 128] f).diam) (funext hd_eq)
  have hpg_7 : (prodMGraph ![4, 128] d).diam = 7 := by
    rw [← hpg_eq, hpg_raw]
    change (AddGroup.mGraph (ZMod 128) (_root_.Nat.gcd 4 128)).diam = 7
    rw [show _root_.Nat.gcd 4 128 = 4 by decide, hdiam128]
  have hdiam_H : (AddGroup.mGraph H 4).diam = 7 := hsum.2.2.1.trans (hpg_eq.trans hpg_7)
  have hdeg0 : (AddGroup.mGraph H 4).degree (0, 0) = 15 := by
    have h0 := hsum.2.2.2.1
    rw [prod_fin_two_eq] at h0; simpa [H] using h0
  have hcard17 :
      (Finset.univ.filter fun a : H ↦ (AddGroup.mGraph H 4).degree a = 17).card = 31 := by
    have hc := hsum.2.2.2.2
    rw [prod_fin_two_eq, prod_fin_two_eq] at hc
    simpa [H, show _root_.Nat.gcd 4 4 = 4 by decide,
      show _root_.Nat.gcd 4 128 = 4 by decide] using hc
  exact ⟨hinv, hsum.1, hsum.2.1, hd_eq, hw1, hw2, hdiam128, by rw [hdiam128]; decide,
    hdiam_H, hpg_7, hdeg0, hcard17⟩

end AddCommGroup

/-! ### Non-vacuity checks for repaired tree-realization theorems -/

namespace SimpleGraph

open _root_.SimpleGraph

/-- Concrete instantiation of `isTree_iso_mGraph_of_degree_eq` at `d = 2` on `3-G(ZMod 9)`,
confirming order `9`, self-isomorphism with `3-G(ZMod 9)`, and diameter `4`. -/
theorem tree1_example_zmod_9 :
    let T := AddGroup.mGraph (ZMod 9) 3
    Fintype.card (ZMod 9) = (2 + 1) ^ 2 ∧
      Nonempty (T ≃g AddGroup.mGraph (ZMod ((2 + 1) ^ 2)) (2 + 1)) ∧
      T.diam = 4 := by
  intro T
  have hT : T.IsTree := AddGroup.isTree_mGraph_of_connected
    (ZMod.connected_mGraph_of_forall_prime_dvd fun p hp h9 ↦ hp.dvd_of_dvd_pow
      (show p ∣ 3 ^ 2 by exact h9))
  have hres := isTree_iso_mGraph_of_degree_eq hT (d := 2) (by decide) (v₀ := (0 : ZMod 9))
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hres.1, hres.2.1, hres.2.2.2 (by decide)⟩

/-- Concrete instantiation of `isTree_iso_mGraph_two_mul_sq` at `k = 4` on `4-G(ZMod 32)`,
confirming order `32`, self-isomorphism with `4-G(ZMod 32)`, and diameter `5`. -/
theorem tree2_example_zmod_32 :
    let T := AddGroup.mGraph (ZMod 32) 4
    Fintype.card (ZMod 32) = 2 * 4 ^ 2 ∧
      Nonempty (T ≃g AddGroup.mGraph (ZMod (2 * 4 ^ 2)) 4) ∧
      T.diam = 5 := by
  intro T
  have hT : T.IsTree := AddGroup.isTree_mGraph_of_connected
    (ZMod.connected_mGraph_of_forall_prime_dvd fun p hp h32 ↦ (hp.dvd_of_dvd_pow
      (show p ∣ 2 ^ 5 by exact h32)).trans (by decide))
  exact isTree_iso_mGraph_two_mul_sq hT (k := 4) ⟨2, rfl⟩ (by decide) (v₀ := (0 : ZMod 32))
    (by decide) (by decide) ⟨(16 : ZMod 32), by decide, by decide, by decide⟩
    (by decide) (by decide)

/-- Explicit orbit map on `Fin 24` whose orbit tree has root `0` of degree `7 = 2 ^ 3 - 1`,
`1` of degree `17`, and `22` leaves, so no vertex has degree `5 = 2 ^ 3 - 3`. -/
def noTreeMap (x : Fin 24) : Fin 24 := if x.1 ≤ 7 then 0 else 1

/-- Definitional expansion of `SimpleGraph.noTreeMap`. -/
lemma noTreeMap_def (x : Fin 24) :
    noTreeMap x = if x.1 ≤ 7 then 0 else 1 := rfl

/-- Joint-hypothesis non-vacuity witness for `\label{NoTree}`
(`not_exists_iso_mGraph_zero_of_degree_two_pow_sub_one` and
`not_exists_iso_mGraph_of_three_le_of_no_deg_sub_three`): `orbitGraph noTreeMap` is a tree on
`24 = 2 ^ 3 * 3` vertices with `degree 0 = 2 ^ 3 - 1` and no vertex of degree `2 ^ 3 - 3`, hence
not isomorphic to `m-G(H)` for any finite cyclic group `H` and `m : ℕ`. -/
theorem noTree_example_fin_24 :
    let T := orbitGraph noTreeMap
    T.IsTree ∧
      Fintype.card (Fin 24) = 2 ^ 3 * 3 ∧
      3 ≤ 3 ∧ Odd 3 ∧
      T.degree (0 : Fin 24) = 2 ^ 3 - 1 ∧
      (∀ u : Fin 24, T.degree u ≠ 2 ^ 3 - 3) ∧
      (∀ (H : Type) [AddCommGroup H] [Finite H] [IsAddCyclic H] (m : ℕ),
        IsEmpty (T ≃g AddGroup.mGraph H m)) := by
  intro T
  have hT : T.IsTree := orbitGraph_isTree_of_forall_iterate noTreeMap 0
    (fun x ↦ ⟨2, by fin_cases x <;> rfl⟩) rfl
  have hcard : Fintype.card (Fin 24) = 2 ^ 3 * 3 := by decide
  have hdeg0 : T.degree (0 : Fin 24) = 2 ^ 3 - 1 := by decide
  have hno : ∀ u : Fin 24, T.degree u ≠ 2 ^ 3 - 3 := by decide
  exact ⟨hT, hcard, le_rfl, ⟨1, rfl⟩, hdeg0, hno, fun H _ _ _ m ↦
    not_exists_iso_mGraph_of_three_le_of_no_deg_sub_three hT (d := 3) (b := 3) le_rfl
      ⟨1, rfl⟩ le_rfl hcard (0 : Fin 24) hdeg0 hno H m⟩

end SimpleGraph

end Papers.arxiv_2601_10830
