module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, António Girão,
   Bertille Granet, Gal Kronenberg, "On $2$-factors of Hamiltonian graphs", arXiv:2605.11288,
   https://arxiv.org/abs/2605.11288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_11288.Defs

import Papers.arxiv_2605_11288.Thomassen

/-!
# Preserving Selected Edges via Thomassen's Second Hamilton Cycle Lemma

Formalization of Section 4.2 Corollary 4 (`lem:thomassen_new`) of Alberto Espuny Díaz, António
Girão, Bertille Granet, and Gal Kronenberg, *"On $2$-factors of Hamiltonian graphs"*
(`arXiv:2605.11288`), inside `namespace Papers.arxiv_2605_11288` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2605_11288.thomassen_preserve_edges_adj`: strengthened Corollary 4 producing a
  Hamilton cycle $C' \le G \sqcup C$ with $C' \ne C$, $E \subseteq E(C')$, and identical
  adjacencies to $C$ on every vertex of $B \cup V(E)$.
- `Papers.arxiv_2605_11288.thomassen_preserve_edges`: exact statement of Corollary 4.
- `Papers.arxiv_2605_11288.thomassen_preserve_edges_degree`: degree-formulation helper for
  graphs equipped with `[DecidableRel G.Adj]`.

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 4.2, Corollary 4 (`lem:thomassen_new`, `main.tex:667-691`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_11288

open Set SimpleGraph

/-! ### Finite Counting and Analytic Helpers -/

section Helpers

private lemma card_filter_forall_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℕ) [NeZero M] (T : Finset α) :
    (Finset.univ.filter fun f : α → Fin M ↦ ∀ x ∈ T, f x = 0).card =
      M ^ (Fintype.card α - T.card) := by
  let e : { f : α → Fin M // ∀ x ∈ T, f x = 0 } ≃ ({ x : α // x ∉ T } → Fin M) :=
    { toFun := fun f x ↦ f.1 x.1
      invFun := fun g ↦
        ⟨fun a ↦ if ha : a ∈ T then 0 else g ⟨a, ha⟩, fun x hx ↦ by simp [hx]⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun a ↦ by
        by_cases ha : a ∈ T
        · simp [ha, f.2 a ha]
        · simp [ha]
      right_inv := fun g ↦ funext fun x ↦ by simp [x.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_coe]

private lemma card_filter_forall_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℕ) [NeZero M] (D : Finset α) :
    (Finset.univ.filter fun f : α → Fin M ↦ ∀ x ∈ D, f x ≠ 0).card =
      (M - 1) ^ D.card * M ^ (Fintype.card α - D.card) := by
  let e : { f : α → Fin M // ∀ x ∈ D, f x ≠ 0 } ≃
      (D → { c : Fin M // c ≠ 0 }) × ({ x : α // x ∉ D } → Fin M) :=
    { toFun := fun f ↦ (fun x ↦ ⟨f.1 x.1, f.2 x.1 x.2⟩, fun x ↦ f.1 x.1)
      invFun := fun p ↦
        ⟨fun a ↦ if ha : a ∈ D then (p.1 ⟨a, ha⟩).1 else p.2 ⟨a, ha⟩, fun x hx ↦ by
          dsimp only
          simp only [hx, ↓reduceDIte]
          exact (p.1 ⟨x, hx⟩).2⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun a ↦ by
        by_cases ha : a ∈ D <;> simp [ha]
      right_inv := fun p ↦ Prod.ext
        (funext fun x ↦ Subtype.ext (by simp [x.2]))
        (funext fun x ↦ by simp [x.2]) }
  have hne0 : Fintype.card { c : Fin M // c ≠ 0 } = M - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h0 : Fintype.card { c : Fin M // c = 0 } = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨0, rfl⟩, fun ⟨c, hc⟩ ↦ Subtype.ext hc⟩
    rw [h0]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, hne0, Fintype.card_coe, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_coe]

private lemma cast_pow_sub_two {M k : ℕ} (hM : 1 ≤ M) (hk : 2 ≤ k) :
    ((M ^ (k - 2) : ℕ) : ℝ) = (1 / (M : ℝ) ^ 2) * (M : ℝ) ^ k := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hk' : k = (k - 2) + 2 := by omega
  rw [Nat.cast_pow]
  conv_rhs => rw [hk', pow_add, mul_comm ((M : ℝ) ^ (k - 2))]
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hM_ne), one_mul]

private lemma cast_sub_pow_mul_pow {M d k : ℕ} (hM : 1 ≤ M) (hd : d ≤ k) :
    (((M - 1) ^ d * M ^ (k - d) : ℕ) : ℝ) = (1 - 1 / (M : ℝ)) ^ d * (M : ℝ) ^ k := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hk : k = d + (k - d) := by omega
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hM, Nat.cast_one]
  conv_rhs => rw [hk, pow_add]
  have h1m : (1 - 1 / (M : ℝ)) * (M : ℝ) = (M : ℝ) - 1 := by
    rw [sub_mul, one_mul, one_div_mul_cancel hM_ne]
  rw [← h1m, mul_pow, mul_assoc]

private lemma card_sdiff_neighbor_inter_ge {V : Type*} [Fintype V]
    (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (hregC : C.IsRegularOfDegree 2) (B' : Set V) (Afin : Finset V)
    (hAfin : ∀ w, w ∈ Afin ↔ w ∉ B' ∪ setNeighborSet C B') {v : V}
    (hdeg : Real.sqrt (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 +
      3 * (B'.ncard : ℝ) + 2 ≤ ((G.neighborSet v).ncard : ℝ)) :
    Real.sqrt (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 ≤
      (((Finset.univ.filter fun u : Afin ↦ (G \ C).Adj v u.1).card : ℕ) : ℝ) := by
  classical
  let K : Set V := B' ∪ setNeighborSet C B'
  let Kfin : Finset V := K.toFinset
  let D : Finset Afin := Finset.univ.filter fun u : Afin ↦ (G \ C).Adj v u.1
  have hK_le : Kfin.card ≤ 3 * B'.ncard := by
    have h1 : K.ncard ≤ B'.ncard + (setNeighborSet C B').ncard :=
      Set.ncard_union_le B' (setNeighborSet C B')
    have h2 : (setNeighborSet C B').ncard ≤ 2 * B'.ncard :=
      ncard_setNeighborSet_le_mul_of_isRegularOfDegree hregC B'
    rw [← Set.ncard_eq_toFinset_card' K]
    omega
  have hsub : G.neighborFinset v ⊆ C.neighborFinset v ∪ Kfin ∪ D.image Subtype.val := by
    intro w hw
    rw [mem_neighborFinset] at hw
    by_cases hC : C.Adj v w
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_neighborFinset C v w).mpr hC))
    · by_cases hK : w ∈ K
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Set.mem_toFinset.mpr hK))
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
        have hwA : w ∈ Afin := (hAfin w).mpr hK
        exact ⟨⟨w, hwA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hC⟩, rfl⟩
  have hcard_le : (G.neighborSet v).ncard ≤ 2 + 3 * B'.ncard + D.card := by
    have hG : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
      rw [SimpleGraph.ncard_neighborSet, SimpleGraph.card_neighborFinset_eq_degree]
    have hC : (C.neighborFinset v).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hregC v]
    have hle := Finset.card_le_card hsub
    have hu1 : (C.neighborFinset v ∪ Kfin ∪ D.image Subtype.val).card ≤
        (C.neighborFinset v ∪ Kfin).card + (D.image Subtype.val).card := Finset.card_union_le _ _
    have hu2 : (C.neighborFinset v ∪ Kfin).card ≤ (C.neighborFinset v).card + Kfin.card :=
      Finset.card_union_le _ _
    have himg : (D.image Subtype.val).card ≤ D.card := Finset.card_image_le
    omega
  have hreal : ((G.neighborSet v).ncard : ℝ) ≤ 2 + 3 * (B'.ncard : ℝ) + (D.card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

private lemma real_exp_sixteen_bounds {n M : ℕ} (hn : Real.exp 16 ≤ (n : ℝ))
    (hM : M = Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) :
    17 ≤ n ∧ 4 ≤ M ∧ 2 * (n : ℝ) / (M : ℝ) ^ 2 ≤ 1 / 8 ∧
      ∀ d : ℕ, Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (d : ℝ) →
        (1 - 1 / (M : ℝ)) ^ d ≤ (n : ℝ)⁻¹ * (1 / 17 : ℝ) := by
  subst hM
  have hexp17 : (17 : ℝ) ≤ Real.exp 16 := by
    have h := Real.add_one_le_exp (16 : ℝ)
    linarith
  have hn17_real : (17 : ℝ) ≤ (n : ℝ) := hexp17.trans hn
  have hn17 : 17 ≤ n := by exact_mod_cast hn17_real
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog16 : (16 : ℝ) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 16) hn
    rwa [Real.log_exp] at h
  have hsqrt_n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_log : (4 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hprod_ge4 : 4 ≤ Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    calc (4 : ℝ) = 1 * 4 := by ring
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by gcongr
  have hM_ge4 : 4 ≤ Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
    have h := hprod_ge4.trans (Nat.le_ceil _)
    exact_mod_cast h
  have hM_real4 :
      (4 : ℝ) ≤ (Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) : ℝ) := by
    exact_mod_cast hM_ge4
  have hM_pos : (0 : ℝ) < (Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) : ℝ) := by
    linarith
  have hM_ge_prod : Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
      (Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) : ℝ) :=
    Nat.le_ceil _
  have hM_sq : (n : ℝ) * Real.log (n : ℝ) ≤
      (Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) : ℝ) ^ 2 := by
    calc (n : ℝ) * Real.log (n : ℝ)
        = (Real.sqrt (n : ℝ)) ^ 2 * (Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) ^ 2 := by ring
      _ ≤ (Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) : ℝ) ^ 2 := by gcongr
  have hfirst : 2 * (n : ℝ) /
      (Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) : ℝ) ^ 2 ≤ 1 / 8 := by
    have h16n : 16 * (n : ℝ) ≤
        (Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) : ℝ) ^ 2 := by
      calc 16 * (n : ℝ) = (n : ℝ) * 16 := by ring
        _ ≤ (n : ℝ) * Real.log (n : ℝ) := by gcongr
        _ ≤ _ := hM_sq
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hM_le_two : (Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) : ℝ) ≤
      2 * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) by positivity)
    linarith
  refine ⟨hn17, hM_ge4, hfirst, fun d hd_ge ↦ ?_⟩
  let M : ℕ := Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))
  have hbase_nonneg : 0 ≤ 1 - 1 / (M : ℝ) := by
    have : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hbase_exp : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / (M : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (M : ℝ)))
    linarith
  have hpow : (1 - 1 / (M : ℝ)) ^ d ≤ Real.exp (-((d : ℝ) / (M : ℝ))) := by
    calc (1 - 1 / (M : ℝ)) ^ d
        ≤ (Real.exp (-(1 / (M : ℝ)))) ^ d := pow_le_pow_left₀ hbase_nonneg hbase_exp d
      _ = Real.exp ((d : ℝ) * -(1 / (M : ℝ))) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp (-((d : ℝ) / (M : ℝ))) := by ring_nf
  have hmul : 2 * Real.log (n : ℝ) * (M : ℝ) ≤ (d : ℝ) := by
    calc 2 * Real.log (n : ℝ) * (M : ℝ)
        ≤ 2 * Real.log (n : ℝ) * (2 * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hM_le_two (by positivity)
      _ = Real.sqrt (n : ℝ) * Real.log (n : ℝ) * (4 * Real.sqrt (Real.log (n : ℝ))) := by ring
      _ ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) *
          (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by gcongr
      _ = Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
          rw [Real.mul_self_sqrt (by linarith)]
          ring
      _ ≤ (d : ℝ) := hd_ge
  have hdiv : 2 * Real.log (n : ℝ) ≤ (d : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr hmul
  have hexp_le : Real.exp (-((d : ℝ) / (M : ℝ))) ≤ Real.exp (-Real.log (n : ℝ) + -16) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hexp_log_inv : Real.exp (-Real.log (n : ℝ)) = (n : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hn_pos]
  have hexp16_inv : Real.exp (-16) ≤ (1 / 17 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp17
  calc (1 - 1 / (M : ℝ)) ^ d
      ≤ Real.exp (-((d : ℝ) / (M : ℝ))) := hpow
    _ ≤ Real.exp (-Real.log (n : ℝ) + -16) := hexp_le
    _ = Real.exp (-Real.log (n : ℝ)) * Real.exp (-16) := Real.exp_add _ _
    _ = (n : ℝ)⁻¹ * Real.exp (-16) := by rw [hexp_log_inv]
    _ ≤ (n : ℝ)⁻¹ * (1 / 17 : ℝ) := by gcongr

private lemma exists_good_coloring {V : Type*} [Fintype V]
    (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (hregC : C.IsRegularOfDegree 2) (B' : Set V) (Afin : Finset V) (M : ℕ) [NeZero M]
    (hM4 : 4 ≤ M) (hn_pos : 0 < Fintype.card V)
    (hfirst : 2 * (Fintype.card V : ℝ) / (M : ℝ) ^ 2 ≤ 1 / 8)
    (hsecond : ∀ v ∉ B',
      (1 - 1 / (M : ℝ)) ^ (Finset.univ.filter fun u : Afin ↦ (G \ C).Adj v u.1).card ≤
        (Fintype.card V : ℝ)⁻¹ * (1 / 17 : ℝ)) :
    ∃ ω : Afin → Fin M,
      C.IsIndepSet {x : V | ∃ hx : x ∈ Afin, ω ⟨x, hx⟩ = 0} ∧
      ∀ v ∉ B', ∃ u : Afin, (G \ C).Adj v u.1 ∧ ω u = 0 := by
  classical
  let n : ℕ := Fintype.card V
  let k : ℕ := Fintype.card Afin
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let IndepPairs : Finset (Afin × Afin) := Finset.univ.filter fun p ↦ C.Adj p.1.1 p.2.1
  let BadIndep : Finset (Afin → Fin M) :=
    IndepPairs.biUnion fun p ↦ Finset.univ.filter fun ω ↦ ω p.1 = 0 ∧ ω p.2 = 0
  let B'cFin : Finset V := Finset.univ.filter fun v : V ↦ v ∉ B'
  let D : V → Finset Afin := fun v ↦ Finset.univ.filter fun u : Afin ↦ (G \ C).Adj v u.1
  let BadDom : Finset (Afin → Fin M) :=
    B'cFin.biUnion fun v ↦ Finset.univ.filter fun ω ↦ ∀ u ∈ D v, ω u ≠ 0
  have hIndepPairs_card : IndepPairs.card ≤ 2 * n := by
    let AdjOf : Afin → Finset Afin := fun u ↦ Finset.univ.filter fun v : Afin ↦ C.Adj u.1 v.1
    have hsub_pairs : IndepPairs ⊆
        (Finset.univ : Finset Afin).biUnion fun u ↦
          (AdjOf u).map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_biUnion]
      refine ⟨p.1, Finset.mem_univ _, Finset.mem_map.mpr ?_⟩
      exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩
    have hcard_u : ∀ u : Afin, (AdjOf u).card ≤ 2 := by
      intro u
      have hsub_nb : (AdjOf u).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          C.neighborFinset u.1 := by
        intro w hw
        rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv
        exact (mem_neighborFinset C u.1 v.1).mpr hv.2
      calc (AdjOf u).card
          = ((AdjOf u).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
            (Finset.card_map _).symm
        _ ≤ (C.neighborFinset u.1).card := Finset.card_le_card hsub_nb
        _ = 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hregC u.1]
    have hcard_A : Fintype.card Afin ≤ n := by
      rw [Fintype.card_coe]
      exact Finset.card_le_univ Afin
    calc IndepPairs.card
        ≤ ((Finset.univ : Finset Afin).biUnion fun u ↦
            (AdjOf u).map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card :=
          Finset.card_le_card hsub_pairs
      _ ≤ ∑ u : Afin, ((AdjOf u).map
            ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card := Finset.card_biUnion_le
      _ = ∑ u : Afin, (AdjOf u).card := by simp
      _ ≤ ∑ _u : Afin, 2 := Finset.sum_le_sum fun u _ ↦ hcard_u u
      _ = 2 * Fintype.card Afin := by simp [Nat.mul_comm]
      _ ≤ 2 * n := by omega
  have hBadIndep_real : (BadIndep.card : ℝ) ≤ (1 / 8 : ℝ) * (M : ℝ) ^ k := by
    have hterm : ∀ p ∈ IndepPairs,
        ((Finset.univ.filter fun ω : Afin → Fin M ↦ ω p.1 = 0 ∧ ω p.2 = 0).card : ℝ) =
          (1 / (M : ℝ) ^ 2) * (M : ℝ) ^ k := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hne_val : p.1.1 ≠ p.2.1 := C.ne_of_adj hp.2
      have hne : p.1 ≠ p.2 := fun h ↦ hne_val (congrArg Subtype.val h)
      let T : Finset Afin := {p.1, p.2}
      have hT_card : T.card = 2 := Finset.card_pair hne
      have hT_le : 2 ≤ k := by
        rw [← hT_card]
        exact Finset.card_le_univ T
      have hfilt : (Finset.univ.filter fun ω : Afin → Fin M ↦ ω p.1 = 0 ∧ ω p.2 = 0) =
          Finset.univ.filter fun ω : Afin → Fin M ↦ ∀ x ∈ T, ω x = 0 := by
        ext ω
        simp [T]
      rw [hfilt, card_filter_forall_eq_zero M T, hT_card]
      exact cast_pow_sub_two hM1 hT_le
    have hsum_card : BadIndep.card ≤
        ∑ p ∈ IndepPairs, (Finset.univ.filter fun ω : Afin → Fin M ↦
          ω p.1 = 0 ∧ ω p.2 = 0).card := Finset.card_biUnion_le
    have hsum_real : (BadIndep.card : ℝ) ≤
        ∑ p ∈ IndepPairs, ((Finset.univ.filter fun ω : Afin → Fin M ↦
          ω p.1 = 0 ∧ ω p.2 = 0).card : ℝ) := by
      exact_mod_cast hsum_card
    calc (BadIndep.card : ℝ)
        ≤ ∑ _p ∈ IndepPairs, (1 / (M : ℝ) ^ 2) * (M : ℝ) ^ k := by
          refine hsum_real.trans (Finset.sum_le_sum fun p hp ↦ (hterm p hp).le)
      _ = (IndepPairs.card : ℝ) * (1 / (M : ℝ) ^ 2) * (M : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (2 * (n : ℝ)) * (1 / (M : ℝ) ^ 2) * (M : ℝ) ^ k := by
          have hIP : (IndepPairs.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hIndepPairs_card
          gcongr
      _ = (2 * (n : ℝ) / (M : ℝ) ^ 2) * (M : ℝ) ^ k := by ring
      _ ≤ (1 / 8 : ℝ) * (M : ℝ) ^ k := by gcongr
  have hBadDom_real : (BadDom.card : ℝ) ≤ (1 / 17 : ℝ) * (M : ℝ) ^ k := by
    have hterm : ∀ v ∈ B'cFin,
        ((Finset.univ.filter fun ω : Afin → Fin M ↦ ∀ u ∈ D v, ω u ≠ 0).card : ℝ) ≤
          ((n : ℝ)⁻¹ * (1 / 17 : ℝ)) * (M : ℝ) ^ k := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hd_le_k : (D v).card ≤ k := Finset.card_le_univ (D v)
      rw [card_filter_forall_ne_zero M (D v), cast_sub_pow_mul_pow hM1 hd_le_k]
      have hexp_bound := hsecond v hv.2
      gcongr
    have hsum_card : BadDom.card ≤
        ∑ v ∈ B'cFin, (Finset.univ.filter fun ω : Afin → Fin M ↦ ∀ u ∈ D v, ω u ≠ 0).card :=
      Finset.card_biUnion_le
    have hsum_real : (BadDom.card : ℝ) ≤
        ∑ v ∈ B'cFin, ((Finset.univ.filter fun ω : Afin → Fin M ↦
          ∀ u ∈ D v, ω u ≠ 0).card : ℝ) := by
      exact_mod_cast hsum_card
    have hB'c_le : (B'cFin.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ B'cFin)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    calc (BadDom.card : ℝ)
        ≤ ∑ _v ∈ B'cFin, ((n : ℝ)⁻¹ * (1 / 17 : ℝ)) * (M : ℝ) ^ k :=
          hsum_real.trans (Finset.sum_le_sum hterm)
      _ = (B'cFin.card : ℝ) * ((n : ℝ)⁻¹ * (1 / 17 : ℝ)) * (M : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (n : ℝ) * ((n : ℝ)⁻¹ * (1 / 17 : ℝ)) * (M : ℝ) ^ k := by gcongr
      _ = (1 / 17 : ℝ) * (M : ℝ) ^ k := by
          rw [← mul_assoc (n : ℝ), mul_inv_cancel₀ hn_ne, one_mul]
  have hlt_total : (BadIndep ∪ BadDom).card < (Finset.univ : Finset (Afin → Fin M)).card := by
    have hMk_pos : (0 : ℝ) < (M : ℝ) ^ k := by positivity
    have hreal_lt : ((BadIndep ∪ BadDom).card : ℝ) <
        ((Finset.univ : Finset (Afin → Fin M)).card : ℝ) := by
      have hunion_le :
          ((BadIndep ∪ BadDom).card : ℝ) ≤ (BadIndep.card : ℝ) + (BadDom.card : ℝ) := by
        exact_mod_cast (Finset.card_union_le BadIndep BadDom)
      have huniv_eq : ((Finset.univ : Finset (Afin → Fin M)).card : ℝ) = (M : ℝ) ^ k := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        push_cast
        rfl
      calc ((BadIndep ∪ BadDom).card : ℝ)
          ≤ (BadIndep.card : ℝ) + (BadDom.card : ℝ) := hunion_le
        _ ≤ (1 / 8 : ℝ) * (M : ℝ) ^ k + (1 / 17 : ℝ) * (M : ℝ) ^ k :=
          add_le_add hBadIndep_real hBadDom_real
        _ = (25 / 136 : ℝ) * (M : ℝ) ^ k := by ring
        _ < 1 * (M : ℝ) ^ k := by linarith
        _ = ((Finset.univ : Finset (Afin → Fin M)).card : ℝ) := by rw [one_mul, huniv_eq]
    exact_mod_cast hreal_lt
  have hex_good : ∃ ω : Afin → Fin M, ω ∉ BadIndep ∧ ω ∉ BadDom := by
    by_contra! hbad
    have hsub : (Finset.univ : Finset (Afin → Fin M)) ⊆ BadIndep ∪ BadDom := by
      intro ω _
      by_cases h1 : ω ∈ BadIndep
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (hbad ω h1)
    have hle := Finset.card_le_card hsub
    omega
  rcases hex_good with ⟨ω, hω_indep, hω_dom⟩
  refine ⟨ω, ?_, ?_⟩
  · intro x hx y hy _ hadj
    rcases hx with ⟨hxA, hωx⟩
    rcases hy with ⟨hyA, hωy⟩
    apply hω_indep
    rw [Finset.mem_biUnion]
    refine ⟨(⟨x, hxA⟩, ⟨y, hyA⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hωx, hωy⟩
  · intro v hv
    have hv_mem : v ∈ B'cFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hnot : ¬ ∀ u ∈ D v, ω u ≠ 0 := by
      intro hall
      apply hω_dom
      rw [Finset.mem_biUnion]
      exact ⟨v, hv_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
    push Not at hnot
    rcases hnot with ⟨u, huD, hωu⟩
    rw [Finset.mem_filter] at huD
    exact ⟨u, huD.2, hωu⟩

end Helpers

/-! ### Corollary 4 (`lem:thomassen_new`): Preserving Edges in a New Hamilton Cycle -/

section CorollaryFour

/-- For sufficiently large `|V|`, given a Hamilton cycle `C` on `V`, edge set `E ⊆ E(C)`, and
vertex set `B` with `B ∪ V(E) ≠ V` such that every vertex outside `B ∪ V(E)` has `G`-degree at
least `√n (log n)^2 + 3|B ∪ V(E)| + 2`, the union `G ⊔ C` contains a second Hamilton cycle
`C' ≠ C` containing `E` and preserving all `C`-adjacencies of vertices in `B ∪ V(E)`. -/
theorem thomassen_preserve_edges_adj :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V]
      (G C : SimpleGraph V) (E : Set (Sym2 V)) (B : Set V),
      n₀ ≤ Fintype.card V →
      IsHamiltonCycleOn C →
      E ⊆ C.edgeSet →
      B ∪ edgeVerts E ≠ Set.univ →
      (∀ v ∉ B ∪ edgeVerts E,
        Real.sqrt (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 +
          3 * ((B ∪ edgeVerts E).ncard : ℝ) + 2 ≤ ((G.neighborSet v).ncard : ℝ)) →
      ∃ C' : SimpleGraph V,
        IsHamiltonCycle (G ⊔ C) C' ∧ C' ≠ C ∧ E ⊆ C'.edgeSet ∧
          ∀ v ∈ B ∪ edgeVerts E, ∀ u : V, C'.Adj v u ↔ C.Adj v u := by
  refine ⟨Nat.ceil (Real.exp 16), ?_⟩
  intro V _ G C E B hn hC hEC hBne hdeg
  classical
  let n : ℕ := Fintype.card V
  have hn_exp : Real.exp 16 ≤ (n : ℝ) :=
    (Nat.le_ceil (Real.exp 16)).trans (Nat.cast_le.mpr hn)
  let M : ℕ := Nat.ceil (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))
  obtain ⟨hn17, hM_ge4, hfirst, hdom_exp⟩ := real_exp_sixteen_bounds hn_exp (rfl : M = _)
  have : NeZero M := ⟨by omega⟩
  have hn_pos : 0 < Fintype.card V := by omega
  have hregC : C.IsRegularOfDegree 2 := (isHamiltonCycleOn_iff_isRegularOfDegree.mp hC).2
  let B' : Set V := B ∪ edgeVerts E
  let Afin : Finset V := (B' ∪ setNeighborSet C B')ᶜ.toFinset
  have hAfin : ∀ w, w ∈ Afin ↔ w ∉ B' ∪ setNeighborSet C B' := fun w ↦ by
    simp [Afin]
  have hsecond : ∀ v ∉ B',
      (1 - 1 / (M : ℝ)) ^ (Finset.univ.filter fun u : Afin ↦ (G \ C).Adj v u.1).card ≤
        (Fintype.card V : ℝ)⁻¹ * (1 / 17 : ℝ) := by
    intro v hv
    exact hdom_exp _ (card_sdiff_neighbor_inter_ge G C hregC B' Afin hAfin (hdeg v hv))
  obtain ⟨ω, hS_indep, hω_dom⟩ :=
    exists_good_coloring G C hregC B' Afin M hM_ge4 hn_pos hfirst hsecond
  let S : Set V := {x : V | ∃ hx : x ∈ Afin, ω ⟨x, hx⟩ = 0}
  have hS_sub : S ⊆ (B' ∪ setNeighborSet C B')ᶜ := by
    intro x ⟨hx, _⟩
    exact (hAfin x).mp hx
  have hdom_B'c : DominatesIn ((G ⊔ C) \ C) S B'ᶜ := by
    intro v hv
    rcases hω_dom v hv with ⟨u, hadj, hωu⟩
    exact ⟨u.1, ⟨u.2, hωu⟩, Or.inl hadj.1, hadj.2⟩
  have hB'c_ne : B'ᶜ.Nonempty := by
    by_contra hmt
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hmt
    exact hBne hmt
  have hS_ne : S.Nonempty := hdom_B'c.nonempty_of_nonempty hB'c_ne
  have hnbS_sub : setNeighborSet C S ⊆ B'ᶜ := by
    intro u hu hvB'
    rcases mem_setNeighborSet_iff.mp hu with ⟨s, hsS, hadj⟩
    exact (hS_sub hsS) (.inr (mem_setNeighborSet_iff.mpr ⟨u, hvB', hadj.symm⟩))
  have hdom_nbS : DominatesIn ((G ⊔ C) \ C) S (setNeighborSet C S) :=
    hdom_B'c.anti_target hnbS_sub
  rcases thomassen_second_hamilton_cycle_adj (G := G ⊔ C) (C := C) ⟨le_sup_right, hC⟩
      hS_ne hS_indep hdom_nbS hS_sub with
    ⟨C', hC', hne, _, hadj_eq⟩
  refine ⟨C', hC', hne, ?_, hadj_eq⟩
  intro e he
  induction e using Sym2.ind with | _ x y =>
  have hxB' : x ∈ B' := Or.inr (mem_edgeVerts_iff.mpr ⟨s(x, y), he, Sym2.mem_mk_left x y⟩)
  have hCxy : C.Adj x y := C.mem_edgeSet.mp (hEC he)
  exact C'.mem_edgeSet.mpr ((hadj_eq x hxB' y).mpr hCxy)

/-- For sufficiently large `|V|`, given a Hamilton cycle `C` on `V`, edge set `E ⊆ E(C)`, and
vertex set `B` with `B ∪ V(E) ≠ V` such that every vertex outside `B ∪ V(E)` has `G`-degree at
least `√n (log n)^2 + 3|B ∪ V(E)| + 2`, the union `G ⊔ C` contains a Hamilton cycle `C' ≠ C`
containing `E`. -/
theorem thomassen_preserve_edges :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V]
      (G C : SimpleGraph V) (E : Set (Sym2 V)) (B : Set V),
      n₀ ≤ Fintype.card V →
      IsHamiltonCycleOn C →
      E ⊆ C.edgeSet →
      B ∪ edgeVerts E ≠ Set.univ →
      (∀ v ∉ B ∪ edgeVerts E,
        Real.sqrt (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 +
          3 * ((B ∪ edgeVerts E).ncard : ℝ) + 2 ≤ ((G.neighborSet v).ncard : ℝ)) →
      ∃ C' : SimpleGraph V,
        IsHamiltonCycle (G ⊔ C) C' ∧ C' ≠ C ∧ E ⊆ C'.edgeSet := by
  rcases thomassen_preserve_edges_adj with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun G C E B hn hC hEC hBne hdeg ↦ ?_⟩
  rcases hn₀ G C E B hn hC hEC hBne hdeg with ⟨C', hC', hne, hE, _⟩
  exact ⟨C', hC', hne, hE⟩

/-- Degree-formulation helper for `thomassen_preserve_edges_adj` when `[DecidableRel G.Adj]` is
available. -/
theorem thomassen_preserve_edges_degree :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V]
      (G C : SimpleGraph V) [DecidableRel G.Adj] (E : Set (Sym2 V)) (B : Set V),
      n₀ ≤ Fintype.card V →
      IsHamiltonCycleOn C →
      E ⊆ C.edgeSet →
      B ∪ edgeVerts E ≠ Set.univ →
      (∀ v ∉ B ∪ edgeVerts E,
        Real.sqrt (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 +
          3 * ((B ∪ edgeVerts E).ncard : ℝ) + 2 ≤ (G.degree v : ℝ)) →
      ∃ C' : SimpleGraph V,
        IsHamiltonCycle (G ⊔ C) C' ∧ C' ≠ C ∧ E ⊆ C'.edgeSet ∧
          ∀ v ∈ B ∪ edgeVerts E, ∀ u : V, C'.Adj v u ↔ C.Adj v u := by
  rcases thomassen_preserve_edges_adj with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun G C _ E B hn hC hEC hBne hdeg ↦ ?_⟩
  refine hn₀ G C E B hn hC hEC hBne fun v hv ↦ ?_
  rw [SimpleGraph.ncard_neighborSet]
  exact hdeg v hv

end CorollaryFour

end Papers.arxiv_2605_11288
