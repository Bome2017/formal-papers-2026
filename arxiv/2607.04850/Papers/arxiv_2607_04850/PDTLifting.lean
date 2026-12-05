module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjan Cornelissen, Nikhil S. Mande, Nithish
   Raja, "Subcube Stifling", arXiv:2607.04850, https://arxiv.org/abs/2607.04850. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04850.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic
import Papers.arxiv_2607_04850.PivotLemma

/-!
# Parity Decision Tree Depth Lifting via Stifling (Theorem 1.1)

This module formalizes Theorem 1.1 (`thm: pdt depth lifting`, Chattopadhyay–Mande–Sanyal–Sherif
2023, Theorem 4) of Arjan Cornelissen, Nikhil S. Mande, and Nithish Raja, *Subcube Stifling*
(`arXiv:2607.04850`): if a gadget `g : {0, 1}^m → {0, 1}` is `k`-stifled and
`f ⊆ {0, 1}^n × R` is a relation, then every parity decision tree computing `f ∘ g` has depth at
least `DT(f) · k`.

## Main definitions

* `Papers.arxiv_2607_04850.DecisionTree`: deterministic decision tree on `BitString n` with
  leaf outputs in `R`.
* `Papers.arxiv_2607_04850.ParityDecisionTree`: parity decision tree on `BitString N` querying
  `𝔽₂`-linear parities of input bits.
* `Papers.arxiv_2607_04850.composeRel`: composed relation `f ∘ g` on `BitString (n * m)`.
* `Papers.arxiv_2607_04850.dtRelComplexity`, `Papers.arxiv_2607_04850.pdtRelComplexity`:
  minimum decision tree and parity decision tree depths for a relation.

## Main results

* `Papers.arxiv_2607_04850.exists_decisionTree_of_parityDecisionTree`: given a `k`-stifled
  gadget `g` and a parity decision tree `P` computing `f ∘ g`, constructs a decision tree `D`
  computing `f` with `D.depth * k ≤ P.depth`.
* `Papers.arxiv_2607_04850.dtRelComplexity_mul_le_pdtRelComplexity`: Theorem 1.1
  (`thm: pdt depth lifting`), `DT(f) · k ≤ PDT(f ∘ g)`.
* `Papers.arxiv_2607_04850.isStifled_booleanMaj_three`: concrete non-vacuity witness showing
  `booleanMaj 3` is `1`-stifled.
-/

public section

namespace Papers.arxiv_2607_04850

open Cslib Cslib.BitString Finset

/-! ### Decision trees and parity decision trees for relations -/

/-- A deterministic decision tree over `n`-bit inputs outputting values in `R`. -/
inductive DecisionTree (n : ℕ) (R : Type*) where
  /-- Leaf returning output `out`. -/
  | leaf (out : R) : DecisionTree n R
  /-- Query coordinate `i`; branch to `left` if `x i = false` and `right` if `x i = true`. -/
  | branch (i : Fin n) (left right : DecisionTree n R) : DecisionTree n R

/-- Evaluate a decision tree on `x : BitString n`. -/
@[expose] def DecisionTree.eval {n : ℕ} {R : Type*} : DecisionTree n R → BitString n → R
  | .leaf out, _ => out
  | .branch i l r, x => if x i then r.eval x else l.eval x

/-- Depth (worst-case query count) of a decision tree. -/
@[expose] def DecisionTree.depth {n : ℕ} {R : Type*} : DecisionTree n R → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

/-- A decision tree computes relation `rel : BitString n → Set R` if `T.eval x ∈ rel x` for all
`x`. -/
@[expose] def DecisionTree.ComputesRel {n : ℕ} {R : Type*} (T : DecisionTree n R)
    (rel : BitString n → Set R) : Prop :=
  ∀ x : BitString n, T.eval x ∈ rel x

/-- A parity decision tree over `N`-bit inputs outputting values in `R`. Each internal node queries
the `𝔽₂`-inner product `⟨mask, x⟩` and branches to `left` on `0` and `right` on `1`. -/
inductive ParityDecisionTree (N : ℕ) (R : Type*) where
  /-- Leaf returning output `out`. -/
  | leaf (out : R) : ParityDecisionTree N R
  /-- Query `dotProduct mask (bitStringEquivZMod2 x)`; branch `left` on `0`, `right` on `1`. -/
  | branch (mask : Fin N → ZMod 2) (left right : ParityDecisionTree N R) :
      ParityDecisionTree N R

/-- Evaluate a parity decision tree on `x : BitString N`. -/
@[expose] def ParityDecisionTree.eval {N : ℕ} {R : Type*} : ParityDecisionTree N R → BitString N → R
  | .leaf out, _ => out
  | .branch mask l r, x =>
      if dotProduct mask (bitStringEquivZMod2 N x) = 0 then l.eval x else r.eval x

/-- Evaluation of a branching parity decision tree node. -/
theorem ParityDecisionTree.eval_branch {N : ℕ} {R : Type*}
    (mask : Fin N → ZMod 2) (l r : ParityDecisionTree N R) (x : BitString N) :
    (ParityDecisionTree.branch mask l r).eval x =
      if dotProduct mask (bitStringEquivZMod2 N x) = 0 then l.eval x else r.eval x := by
  rfl

/-- Depth (worst-case parity query count) of a parity decision tree. -/
@[expose] def ParityDecisionTree.depth {N : ℕ} {R : Type*} : ParityDecisionTree N R → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

/-- A parity decision tree computes relation `rel : BitString N → Set R` if `P.eval x ∈ rel x` for
all `x`. -/
@[expose] def ParityDecisionTree.ComputesRel {N : ℕ} {R : Type*} (P : ParityDecisionTree N R)
    (rel : BitString N → Set R) : Prop :=
  ∀ x : BitString N, P.eval x ∈ rel x

/-- Composed relation `f ∘ g` on `BitString (n * m)` for `f : BitString n → Set R` and
`g : BooleanFunction m`. -/
@[expose] def composeRel {n m : ℕ} {R : Type*} (rel : BitString n → Set R) (g : BooleanFunction m) :
    BitString (n * m) → Set R :=
  fun x => rel (fun i => g (unflatten x i))

/-- Pointwise evaluation of `composeRel`. -/
theorem composeRel_apply {n m : ℕ} {R : Type*} (rel : BitString n → Set R) (g : BooleanFunction m)
    (x : BitString (n * m)) :
    composeRel rel g x = rel (fun i => g (unflatten x i)) := by
  rfl

/-- Deterministic decision tree complexity `DT(f)` of a relation `f`. -/
noncomputable def dtRelComplexity {n : ℕ} {R : Type*} (rel : BitString n → Set R) : ℕ :=
  sInf {d : ℕ | ∃ T : DecisionTree n R, T.ComputesRel rel ∧ T.depth ≤ d}

/-- Parity decision tree complexity `PDT(f)` of a relation `f`. -/
noncomputable def pdtRelComplexity {N : ℕ} {R : Type*} (rel : BitString N → Set R) : ℕ :=
  sInf {d : ℕ | ∃ P : ParityDecisionTree N R, P.ComputesRel rel ∧ P.depth ≤ d}

/-! ### Main PDT-to-DT simulation (Theorem 1.1) -/

/-- Partial state of the PDT-to-DT simulator:
- `F : Finset (Fin n)`: already-queried (fixed) blocks, with live blocks `U = Fᶜ`.
- `xF : F → BitString m`: fixed assignments on `F`.
- `V : Submodule (ZMod 2) (Fin (n * m) → ZMod 2)`: parity constraints supported on `U = Fᶜ`.
- `c : V →ₗ[ZMod 2] ZMod 2`: prescribed parity outcomes on `V`. -/
private structure SimState (n m : ℕ) where
  F : Finset (Fin n)
  xF : F → BitString m
  V : Submodule (ZMod 2) (Fin (n * m) → ZMod 2)
  hV_supp : ∀ v ∈ V, ∀ p : Fin (n * m), blockOf p ∈ F → v p = 0
  c : V →ₗ[ZMod 2] ZMod 2

/-- An input `x : BitString (n * m)` is consistent with `st : SimState n m` if it agrees with
`st.xF` on `st.F` and satisfies `⟨v, x⟩ = st.c v` for all `v ∈ st.V`. -/
private def SimState.Consistent {n m : ℕ} (st : SimState n m) (x : BitString (n * m)) : Prop :=
  (∀ i : st.F, unflatten x i.1 = st.xF i) ∧
  ∀ v : st.V, dotProduct v.1 (bitStringEquivZMod2 (n * m) x) = st.c v

/-- Core inductive simulation for Theorem 1.1: if `st` satisfies the strict rank invariant
`∀ S ⊆ st.Fᶜ, S.Nonempty → dim(st.V ∩ supp(S)) < k · |S|` and `P` computes `composeRel rel g` on
every input consistent with `st`, then there is a decision tree `D` computing `rel` on every outer
string `y` agreeing with `g ∘ st.xF` on `st.F`, with `D.depth * k ≤ P.depth + dim(st.V)`. -/
private theorem sim_pdt_to_dt {n m k : ℕ} {R : Type*} {g : BooleanFunction m}
    (_hk : 1 ≤ k) (hg : IsStifled g k) (rel : BitString n → Set R)
    (P : ParityDecisionTree (n * m) R) :
    ∀ (st : SimState n m),
      (∀ S : Finset (Fin n), S ⊆ st.Fᶜ → S.Nonempty →
        Module.finrank (ZMod 2) (flatSuppBlocks st.V S) < k * #S) →
      (∀ x : BitString (n * m), st.Consistent x → P.eval x ∈ composeRel rel g x) →
      ∃ D : DecisionTree n R,
        (∀ y : BitString n, (∀ i : st.F, y i.1 = g (st.xF i)) → D.eval y ∈ rel y) ∧
        D.depth * k ≤ P.depth + Module.finrank (ZMod 2) st.V := by
  classical
  induction P with
  | leaf out =>
    intro st hinv hcomp
    refine ⟨.leaf out, fun y hy => ?_, by simp [DecisionTree.depth]⟩
    have hV_supp' : ∀ w ∈ st.V, ∀ p : Fin (n * m), blockOf p ∉ st.Fᶜ → w p = 0 :=
      fun w hw p hp => st.hV_supp w hw p (by simpa using hp)
    have hV_dim : ∀ S ⊆ st.Fᶜ, Module.finrank (ZMod 2) (flatSuppBlocks st.V S) ≤ k * #S := by
      intro S hS
      rcases S.eq_empty_or_nonempty with rfl | hne
      · have hbot : flatSuppBlocks st.V ∅ = ⊥ := by
          ext v; simp only [mem_flatSuppBlocks, notMem_empty, not_false_eq_true, forall_const,
            Submodule.mem_bot]
          exact ⟨fun h => funext h.2,
            fun h => by subst h; exact ⟨Submodule.zero_mem _, fun _ => rfl⟩⟩
        rw [hbot, finrank_bot]; simp
      · exact (hinv S hS hne).le
    obtain ⟨xU, hxU_g, hxU_dot⟩ := exists_stifled_block_solution hg st.Fᶜ st.V hV_supp' hV_dim
      st.c (fun i => y i.1)
    let x : BitString (n * m) := flatten fun i : Fin n =>
      if hi : i ∈ st.F then st.xF ⟨i, hi⟩ else xU ⟨i, Finset.mem_compl.mpr hi⟩
    have hx_unf : ∀ i : Fin n, unflatten x i =
        if hi : i ∈ st.F then st.xF ⟨i, hi⟩ else xU ⟨i, Finset.mem_compl.mpr hi⟩ := fun i => by
      funext j
      simp [x, unflatten_apply, flatten_apply]
    have hx_cons : st.Consistent x := by
      refine ⟨fun i => by simp [hx_unf i.1, i.2], fun v => ?_⟩
      rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hsum_F : ∑ i : Fin n, ∑ j : Fin m,
          v.1 (finProdFinEquiv (i, j)) * bitStringEquivZMod2 (n * m) x (finProdFinEquiv (i, j)) =
          ∑ i ∈ st.Fᶜ, ∑ j : Fin m,
            v.1 (finProdFinEquiv (i, j)) * bitStringEquivZMod2 m (unflatten x i) j := by
        rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ st.Fᶜ)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ st.Fᶜ), ∑ j : Fin m,
            v.1 (finProdFinEquiv (i, j)) *
              bitStringEquivZMod2 (n * m) x (finProdFinEquiv (i, j)) = 0 := by
          refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
          have hiF : i ∈ st.F := by simpa using (mem_filter.mp hi).2
          have hv0 := st.hV_supp v.1 v.2 (finProdFinEquiv (i, j)) (by rw [blockOf_pair]; exact hiF)
          rw [hv0, zero_mul]
        rw [h0, add_zero]
        refine Finset.sum_congr (by ext i; simp) fun i _ => sum_congr rfl fun j _ => ?_
        simp [bitStringEquivZMod2_apply, unflatten_apply]
      rw [hsum_F, ← Finset.sum_coe_sort st.Fᶜ]
      have hrew : ∀ i : ↑(st.Fᶜ), ∑ j : Fin m,
          v.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (unflatten x i.1) j =
          ∑ j : Fin m, v.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (xU i) j := by
        intro i
        have hnotF : i.1 ∉ st.F := Finset.mem_compl.mp i.2
        simp [hx_unf i.1, hnotF]
      simpa [hrew] using hxU_dot v
    have hmem := hcomp x hx_cons
    have hgy : (fun i : Fin n => g (unflatten x i)) = y := by
      funext i
      by_cases hi : i ∈ st.F
      · simp [hx_unf i, hi, hy ⟨i, hi⟩]
      · simp [hx_unf i, hi, hxU_g ⟨i, Finset.mem_compl.mpr hi⟩]
    simpa [DecisionTree.eval, ParityDecisionTree.eval, composeRel, hgy] using hmem
  | branch mask l r ihl ihr =>
    intro st hinv hcomp
    let maskF : Fin (n * m) → ZMod 2 := fun p =>
      if blockOf p ∈ st.F then mask p else 0
    let maskU : Fin (n * m) → ZMod 2 := fun p =>
      if blockOf p ∈ st.F then 0 else mask p
    have hmask_add : mask = maskF + maskU := by
      funext p; dsimp [maskF, maskU]; split_ifs <;> simp
    let cF : ZMod 2 := ∑ i : st.F, ∑ j : Fin m,
      mask (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (st.xF i) j
    have hdot_F : ∀ x : BitString (n * m), st.Consistent x →
        dotProduct maskF (bitStringEquivZMod2 (n * m) x) = cF := by
      intro x hx
      rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ st.F)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ st.F), ∑ j : Fin m,
          maskF (finProdFinEquiv (i, j)) *
            bitStringEquivZMod2 (n * m) x (finProdFinEquiv (i, j)) = 0 := by
        refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
        have hnotF : i ∉ st.F := (mem_filter.mp hi).2
        simp [maskF, blockOf_pair, hnotF]
      rw [h0, add_zero]
      have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ st.F) = st.F := by ext i; simp
      rw [hfilt, ← Finset.sum_coe_sort st.F]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have hxi : bitStringEquivZMod2 (n * m) x (finProdFinEquiv (i.1, j)) =
          bitStringEquivZMod2 m (st.xF i) j := by
        have := congrFun (hx.1 i) j
        simpa [bitStringEquivZMod2_apply, unflatten_apply] using
          congrArg (fun b => if b then (1 : ZMod 2) else 0) this
      simp [maskF, blockOf_pair, i.2, hxi]
    by_cases hmemV : maskU ∈ st.V
    · by_cases hout : cF + st.c ⟨maskU, hmemV⟩ = 0
      · obtain ⟨D, hD_comp, hD_depth⟩ := ihl st hinv fun x hx => by
          have hdot : dotProduct mask (bitStringEquivZMod2 (n * m) x) = 0 := by
            rw [hmask_add, add_dotProduct, hdot_F x hx, hx.2 ⟨maskU, hmemV⟩, hout]
          have := hcomp x hx
          simpa [ParityDecisionTree.eval, hdot] using this
        refine ⟨D, hD_comp, hD_depth.trans ?_⟩
        simp only [ParityDecisionTree.depth]; omega
      · obtain ⟨D, hD_comp, hD_depth⟩ := ihr st hinv fun x hx => by
          have hdot : dotProduct mask (bitStringEquivZMod2 (n * m) x) ≠ 0 := by
            rw [hmask_add, add_dotProduct, hdot_F x hx, hx.2 ⟨maskU, hmemV⟩]
            exact hout
          have := hcomp x hx
          simpa [ParityDecisionTree.eval, hdot] using this
        refine ⟨D, hD_comp, hD_depth.trans ?_⟩
        simp only [ParityDecisionTree.depth]; omega
    · let V' : Submodule (ZMod 2) (Fin (n * m) → ZMod 2) :=
        st.V ⊔ Submodule.span (ZMod 2) {maskU}
      have hV'_supp : ∀ v ∈ V', ∀ p : Fin (n * m), blockOf p ∈ st.F → v p = 0 := by
        intro v hv p hp
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
        simp [st.hV_supp v₁ hv₁ p hp, maskU, hp]
      have hdimV' : Module.finrank (ZMod 2) V' = Module.finrank (ZMod 2) st.V + 1 := by
        have hdisj : st.V ⊓ Submodule.span (ZMod 2) {maskU} = ⊥ := by
          ext v; simp only [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_bot]
          constructor
          · rintro ⟨hvV, a, rfl⟩
            by_cases ha : a = 0
            · simp [ha]
            · have ha1 : a = 1 := by
                have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
                exact this a ha
              rw [ha1, one_smul] at hvV
              exact (hmemV hvV).elim
          · rintro rfl; exact ⟨Submodule.zero_mem _, 0, zero_smul _ _⟩
        have hne0 : maskU ≠ 0 := fun h0 => hmemV (h0 ▸ Submodule.zero_mem _)
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq st.V (Submodule.span (ZMod 2) {maskU})
        rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hne0] at h1
        exact h1
      let Lspan := Submodule.span (ZMod 2) ({maskU} : Set (Fin (n * m) → ZMod 2))
      have hcompl : st.V ⊓ Lspan = ⊥ := by
        ext v; simp only [Submodule.mem_inf, Lspan, Submodule.mem_span_singleton, Submodule.mem_bot]
        constructor
        · rintro ⟨hvV, a, rfl⟩
          by_cases ha : a = 0
          · simp [ha]
          · have ha1 : a = 1 := by
              have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
              exact this a ha
            rw [ha1, one_smul] at hvV
            exact (hmemV hvV).elim
        · rintro rfl; exact ⟨Submodule.zero_mem _, 0, zero_smul _ _⟩
      have huniq : ∀ v ∈ V', ∃! p : st.V × ZMod 2, v = p.1.1 + p.2 • maskU := by
        intro v hv
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
        refine ⟨(⟨v₁, hv₁⟩, a), rfl, ?_⟩
        rintro ⟨⟨v₁', hv₁'⟩, a'⟩ heq
        have hdiff : v₁ - v₁' = (a' - a) • maskU := by
          have : v₁ + a • maskU = v₁' + a' • maskU := heq
          calc v₁ - v₁' = (v₁ + a • maskU) - (v₁' + a • maskU) := by abel
            _ = (v₁' + a' • maskU) - (v₁' + a • maskU) := by rw [this]
            _ = (a' - a) • maskU := by rw [sub_smul]; abel
        have hmem_inf : v₁ - v₁' ∈ st.V ⊓ Lspan :=
          ⟨Submodule.sub_mem _ hv₁ hv₁', hdiff ▸ Submodule.mem_span_singleton.mpr ⟨a' - a, rfl⟩⟩
        rw [hcompl, Submodule.mem_bot] at hmem_inf
        have hv_eq : v₁ = v₁' := sub_eq_zero.mp hmem_inf
        have ha_eq : a' - a = 0 := by
          rw [hmem_inf] at hdiff
          by_contra hnz
          have h1 : a' - a = 1 := by
            have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
            exact this (a' - a) hnz
          rw [h1, one_smul] at hdiff
          exact hmemV (hdiff.symm ▸ Submodule.zero_mem _)
        exact Prod.ext (Subtype.ext hv_eq.symm) (sub_eq_zero.mp ha_eq)
      let c' : V' →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun v =>
            let p := (huniq v.1 v.2).choose
            st.c p.1 + p.2 * cF
          map_add' := fun u v => by
            let pu := (huniq u.1 u.2).choose
            let pv := (huniq v.1 v.2).choose
            have hpu : u.1 = pu.1.1 + pu.2 • maskU := (huniq u.1 u.2).choose_spec.1
            have hpv : v.1 = pv.1.1 + pv.2 • maskU := (huniq v.1 v.2).choose_spec.1
            have hsum : (u + v).1 = (pu.1 + pv.1).1 + (pu.2 + pv.2) • maskU := by
              change u.1 + v.1 = (pu.1.1 + pv.1.1) + (pu.2 + pv.2) • maskU
              rw [hpu, hpv, add_smul]; abel
            have heq := (huniq (u + v).1 (u + v).2).choose_spec.2 (pu.1 + pv.1, pu.2 + pv.2) hsum
            dsimp only
            rw [← heq]
            simp only [map_add, add_mul]
            ring
          map_smul' := fun a u => by
            let pu := (huniq u.1 u.2).choose
            have hpu : u.1 = pu.1.1 + pu.2 • maskU := (huniq u.1 u.2).choose_spec.1
            have hsm : (a • u).1 = (a • pu.1).1 + (a * pu.2) • maskU := by
              change a • u.1 = a • pu.1.1 + (a * pu.2) • maskU
              rw [hpu, smul_add, mul_smul]
            have heq := (huniq (a • u).1 (a • u).2).choose_spec.2 (a • pu.1, a * pu.2) hsm
            dsimp only
            rw [← heq]
            simp only [map_smul, smul_eq_mul, RingHom.id_apply]
            ring }
      have hc'_V : ∀ v : st.V, c' ⟨v.1, Submodule.mem_sup_left v.2⟩ = st.c v := fun v => by
        have heq := (huniq v.1 (Submodule.mem_sup_left v.2)).choose_spec.2 (v, 0) (by simp)
        dsimp only [c', LinearMap.coe_mk, AddHom.coe_mk]
        rw [← heq]; simp
      have hc'_maskU : c' ⟨maskU, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩ =
          cF := by
        have hmem' : maskU ∈ V' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
        have heq := (huniq maskU hmem').choose_spec.2 (0, 1) (by simp)
        dsimp only [c', LinearMap.coe_mk, AddHom.coe_mk]
        rw [← heq]; simp
      have hV'_le : ∀ S ⊆ st.Fᶜ,
          Module.finrank (ZMod 2) (flatSuppBlocks V' S) ≤ k * #S := by
        intro S hS
        rcases S.eq_empty_or_nonempty with rfl | hne
        · have hbot : flatSuppBlocks V' ∅ = ⊥ := by
            ext v; simp only [mem_flatSuppBlocks, notMem_empty, not_false_eq_true, forall_const,
              Submodule.mem_bot]
            exact ⟨fun h => funext h.2,
              fun h => by subst h; exact ⟨Submodule.zero_mem _, fun _ => rfl⟩⟩
          rw [hbot, finrank_bot]; simp
        · have hstep : Module.finrank (ZMod 2) (flatSuppBlocks V' S) ≤
              Module.finrank (ZMod 2) (flatSuppBlocks st.V S) + 1 := by
            let quot : flatSuppBlocks V' S →ₗ[ZMod 2] ZMod 2 :=
              { toFun := fun v => (huniq v.1 (mem_flatSuppBlocks.mp v.2).1).choose.2
                map_add' := fun u v => by
                  let pu := (huniq u.1 (mem_flatSuppBlocks.mp u.2).1).choose
                  let pv := (huniq v.1 (mem_flatSuppBlocks.mp v.2).1).choose
                  have hpu := (huniq u.1 (mem_flatSuppBlocks.mp u.2).1).choose_spec.1
                  have hpv := (huniq v.1 (mem_flatSuppBlocks.mp v.2).1).choose_spec.1
                  have hsum : (u + v).1 = (pu.1 + pv.1).1 + (pu.2 + pv.2) • maskU := by
                    change u.1 + v.1 = (pu.1.1 + pv.1.1) + (pu.2 + pv.2) • maskU
                    rw [hpu, hpv, add_smul]; abel
                  have heq := (huniq (u + v).1 (mem_flatSuppBlocks.mp (u + v).2).1).choose_spec.2
                    (pu.1 + pv.1, pu.2 + pv.2) hsum
                  exact congrArg Prod.snd heq.symm
                map_smul' := fun a u => by
                  let pu := (huniq u.1 (mem_flatSuppBlocks.mp u.2).1).choose
                  have hpu := (huniq u.1 (mem_flatSuppBlocks.mp u.2).1).choose_spec.1
                  have hsm : (a • u).1 = (a • pu.1).1 + (a * pu.2) • maskU := by
                    change a • u.1 = a • pu.1.1 + (a * pu.2) • maskU
                    rw [hpu, smul_add, mul_smul]
                  have heq := (huniq (a • u).1 (mem_flatSuppBlocks.mp (a • u).2).1).choose_spec.2
                    (a • pu.1, a * pu.2) hsm
                  exact congrArg Prod.snd heq.symm }
            have hrn := LinearMap.finrank_range_add_finrank_ker quot
            have hrng : Module.finrank (ZMod 2) (LinearMap.range quot) ≤ 1 := by
              calc Module.finrank (ZMod 2) (LinearMap.range quot)
                  ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
                _ = 1 := Module.finrank_self _
            have hker : Module.finrank (ZMod 2) (LinearMap.ker quot) ≤
                Module.finrank (ZMod 2) (flatSuppBlocks st.V S) := by
              let ι : LinearMap.ker quot →ₗ[ZMod 2] flatSuppBlocks st.V S :=
                { toFun := fun v => ⟨v.1.1, by
                    have hv := mem_flatSuppBlocks.mp v.1.2
                    have hspec : v.1.1 = (huniq v.1.1 hv.1).choose.1.1 +
                        (huniq v.1.1 hv.1).choose.2 • maskU :=
                      (huniq v.1.1 hv.1).choose_spec.1
                    have h0 : (huniq v.1.1 hv.1).choose.2 = 0 := v.2
                    rw [h0, zero_smul, add_zero] at hspec
                    exact mem_flatSuppBlocks.mpr ⟨hspec ▸ (huniq v.1.1 hv.1).choose.1.2, hv.2⟩⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              exact LinearMap.finrank_le_finrank_of_injective (f := ι) fun a b h =>
                Subtype.ext (Subtype.ext (congrArg (fun u : flatSuppBlocks st.V S => u.1) h))
            omega
          have hlt := hinv S hS hne
          omega
      let st' : SimState n m := ⟨st.F, st.xF, V', hV'_supp, c'⟩
      have hst'_comp : ∀ x : BitString (n * m),
          st'.Consistent x → l.eval x ∈ composeRel rel g x := by
        intro x hx
        have hx_old : st.Consistent x :=
          ⟨hx.1, fun v => by simpa only [st', hc'_V v] using hx.2 ⟨v.1, Submodule.mem_sup_left v.2⟩⟩
        have hdot : dotProduct mask (bitStringEquivZMod2 (n * m) x) = 0 := by
          have h1 := hdot_F x hx_old
          have h2 := hx.2 ⟨maskU, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
          change dotProduct maskU (bitStringEquivZMod2 (n * m) x) =
            c' ⟨maskU, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩ at h2
          rw [hc'_maskU] at h2
          rw [hmask_add, add_dotProduct, h1, h2]
          have : ∀ z : ZMod 2, z + z = 0 := by decide
          exact this cF
        have h := hcomp x hx_old
        simpa [ParityDecisionTree.eval, hdot] using h
      let tightSets : Finset (Finset (Fin n)) :=
        (st.Fᶜ.powerset).filter fun S =>
          S.Nonempty ∧ Module.finrank (ZMod 2) (flatSuppBlocks V' S) = k * #S
      by_cases htight : tightSets.Nonempty
      · obtain ⟨Tstar, hTstar_mem, hTstar_max⟩ :=
          Finset.exists_max_image tightSets Finset.card htight
        have hTstar_sub : Tstar ⊆ st.Fᶜ := mem_powerset.mp (mem_filter.mp hTstar_mem).1
        have hTstar_ne : Tstar.Nonempty := (mem_filter.mp hTstar_mem).2.1
        have hTstar_dim : Module.finrank (ZMod 2) (flatSuppBlocks V' Tstar) = k * #Tstar :=
          (mem_filter.mp hTstar_mem).2.2
        have hbranch : ∀ a : Tstar → Bool, ∃ D_a : DecisionTree n R,
            (∀ y : BitString n, (∀ i : st.F, y i.1 = g (st.xF i)) →
              (∀ i : Tstar, y i.1 = a i) → D_a.eval y ∈ rel y) ∧
            D_a.depth * k ≤ l.depth + (Module.finrank (ZMod 2) V' - k * #Tstar) := by
          intro a
          let WT := flatSuppBlocks V' Tstar
          have hWT_supp : ∀ w ∈ WT, ∀ p : Fin (n * m), blockOf p ∉ Tstar → w p = 0 :=
            fun w hw => (mem_flatSuppBlocks.mp hw).2
          have hWT_dim : ∀ S ⊆ Tstar, Module.finrank (ZMod 2) (flatSuppBlocks WT S) ≤ k * #S := by
            intro S hS
            have hle : flatSuppBlocks WT S ≤ flatSuppBlocks V' S := fun v hv =>
              mem_flatSuppBlocks.mpr
                ⟨(mem_flatSuppBlocks.mp (mem_flatSuppBlocks.mp hv).1).1,
                  (mem_flatSuppBlocks.mp hv).2⟩
            exact (Submodule.finrank_mono hle).trans (hV'_le S (hS.trans hTstar_sub))
          let cT : WT →ₗ[ZMod 2] ZMod 2 :=
            c'.comp (Submodule.inclusion (fun v hv => (mem_flatSuppBlocks.mp hv).1))
          obtain ⟨xT, hxT_g, hxT_dot⟩ :=
            exists_stifled_block_solution hg Tstar WT hWT_supp hWT_dim cT a
          let F'' : Finset (Fin n) := st.F ∪ Tstar
          have hdisj_FT : Disjoint st.F Tstar := Finset.disjoint_left.mpr fun i hiF hiT =>
            (Finset.mem_compl.mp (hTstar_sub hiT)) hiF
          let projU : (Fin (n * m) → ZMod 2) →ₗ[ZMod 2] (Fin (n * m) → ZMod 2) :=
            { toFun := fun v p => if blockOf p ∈ F'' then 0 else v p
              map_add' := fun u v => by funext p; by_cases hp : blockOf p ∈ F'' <;> simp [hp]
              map_smul' := fun r u => by funext p; by_cases hp : blockOf p ∈ F'' <;> simp [hp] }
          let V'' : Submodule (ZMod 2) (Fin (n * m) → ZMod 2) := V'.map projU
          have hV''_supp : ∀ v ∈ V'', ∀ p : Fin (n * m), blockOf p ∈ F'' → v p = 0 := by
            rintro _ ⟨v, _, rfl⟩ p hp; simp [projU, hp]
          let projV' : V' →ₗ[ZMod 2] V'' :=
            { toFun := fun v => ⟨projU v.1, ⟨v.1, v.2, rfl⟩⟩
              map_add' := fun u v => Subtype.ext (map_add projU u.1 v.1)
              map_smul' := fun r u => Subtype.ext (map_smul projU r u.1) }
          have hprojV'_surj : Function.Surjective projV' := by
            rintro ⟨_, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
          have hker_projV' : ∀ v : V', projV' v = 0 ↔ v.1 ∈ WT := by
            intro v
            constructor
            · intro h0
              refine mem_flatSuppBlocks.mpr ⟨v.2, fun p hp => ?_⟩
              by_cases hpF : blockOf p ∈ st.F
              · exact hV'_supp v.1 v.2 p hpF
              · have hpnot : blockOf p ∉ F'' := by simp [F'', hpF, hp]
                have := congrFun (congrArg Subtype.val h0) p
                simpa [projV', projU, hpnot] using this
            · intro hWT
              apply Subtype.ext; funext p
              dsimp [projV', projU]
              split_ifs with hp
              · rfl
              · have hpnotT : blockOf p ∉ Tstar := fun h => hp (mem_union_right _ h)
                exact (mem_flatSuppBlocks.mp hWT).2 p hpnotT
          have hdim_V'' : Module.finrank (ZMod 2) V'' =
              Module.finrank (ZMod 2) V' - k * #Tstar := by
            have hrn := LinearMap.finrank_range_add_finrank_ker projV'
            rw [LinearMap.range_eq_top.mpr hprojV'_surj, finrank_top] at hrn
            have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker projV') =
                Module.finrank (ZMod 2) WT := by
              let e : LinearMap.ker projV' ≃ₗ[ZMod 2] WT :=
                { toFun := fun v => ⟨v.1.1, (hker_projV' v.1).mp v.2⟩
                  invFun := fun w => ⟨⟨w.1, (mem_flatSuppBlocks.mp w.2).1⟩,
                    (hker_projV' _).mpr w.2⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              exact LinearEquiv.finrank_eq e
            rw [hker_dim, hTstar_dim] at hrn
            omega
          let cAdj : V' →ₗ[ZMod 2] ZMod 2 :=
            { toFun := fun v => c' v - ∑ i : Tstar, ∑ j : Fin m,
                v.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (xT i) j
              map_add' := fun u v => by
                simp only [map_add, Submodule.coe_add, Pi.add_apply, add_mul, sum_add_distrib]
                ring
              map_smul' := fun r u => by
                simp only [map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
                  ← mul_sum, RingHom.id_apply]
                ring }
          have hcAdj_ker : ∀ v : V', projV' v = 0 → cAdj v = 0 := by
            intro v hv
            have hWT : v.1 ∈ WT := (hker_projV' v).mp hv
            have hdot := hxT_dot ⟨v.1, hWT⟩
            change c' v - ∑ i : Tstar, ∑ j : Fin m,
              v.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (xT i) j = 0
            rw [show (∑ i : Tstar, ∑ j : Fin m,
                v.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (xT i) j) =
                cT ⟨v.1, hWT⟩ from hdot]
            change c' v - c' v = 0
            exact sub_self _
          let c'' : V'' →ₗ[ZMod 2] ZMod 2 :=
            { toFun := fun w => cAdj (hprojV'_surj w).choose
              map_add' := fun u v => by
                let pu := (hprojV'_surj u).choose
                let pv := (hprojV'_surj v).choose
                let puv := (hprojV'_surj (u + v)).choose
                have hdiff : projV' (puv - (pu + pv)) = 0 := by
                  rw [map_sub, map_add, (hprojV'_surj (u + v)).choose_spec,
                    (hprojV'_surj u).choose_spec, (hprojV'_surj v).choose_spec, sub_self]
                have h0 := hcAdj_ker _ hdiff
                rw [map_sub, map_add] at h0
                exact sub_eq_zero.mp h0
              map_smul' := fun r u => by
                let pu := (hprojV'_surj u).choose
                let pru := (hprojV'_surj (r • u)).choose
                have hdiff : projV' (pru - r • pu) = 0 := by
                  rw [map_sub, map_smul, (hprojV'_surj (r • u)).choose_spec,
                    (hprojV'_surj u).choose_spec, sub_self]
                have h0 := hcAdj_ker _ hdiff
                rw [map_sub, map_smul] at h0
                exact sub_eq_zero.mp h0 }
          have hc''_apply : ∀ v : V', c'' (projV' v) = cAdj v := fun v => by
            let p := (hprojV'_surj (projV' v)).choose
            have hdiff : projV' (p - v) = 0 := by
              rw [map_sub, (hprojV'_surj (projV' v)).choose_spec, sub_self]
            change cAdj p = cAdj v
            exact sub_eq_zero.mp (by simpa [map_sub] using hcAdj_ker _ hdiff)
          let xF'' : F'' → BitString m := fun i =>
            if hi : i.1 ∈ st.F then st.xF ⟨i.1, hi⟩
            else xT ⟨i.1, (mem_union.mp i.2).resolve_left hi⟩
          let st'' : SimState n m := ⟨F'', xF'', V'', hV''_supp, c''⟩
          have hinv'' : ∀ S : Finset (Fin n), S ⊆ st''.Fᶜ → S.Nonempty →
              Module.finrank (ZMod 2) (flatSuppBlocks st''.V S) < k * #S := by
            intro S hS hSne
            have hS_sub_Fc : S ⊆ st.Fᶜ := fun i hi =>
              Finset.mem_compl.mpr fun hiF =>
                (Finset.mem_compl.mp (hS hi)) (mem_union_left _ hiF)
            have hdisj_ST : Disjoint Tstar S := Finset.disjoint_left.mpr fun i hiT hiS =>
              (Finset.mem_compl.mp (hS hiS)) (mem_union_right _ hiT)
            let U := Tstar ∪ S
            have hU_sub : U ⊆ st.Fᶜ := union_subset hTstar_sub hS_sub_Fc
            have hU_card : #U = #Tstar + #S := card_union_of_disjoint hdisj_ST
            have hU_lt : Module.finrank (ZMod 2) (flatSuppBlocks V' U) < k * #U := by
              have hle := hV'_le U hU_sub
              by_contra hnot
              have heq : Module.finrank (ZMod 2) (flatSuppBlocks V' U) = k * #U := by omega
              have hU_mem : U ∈ tightSets := mem_filter.mpr
                ⟨mem_powerset.mpr hU_sub, hTstar_ne.mono subset_union_left, heq⟩
              have hmax := hTstar_max U hU_mem
              have hS_pos : 0 < #S := card_pos.mpr hSne
              omega
            let ψ : flatSuppBlocks V' U →ₗ[ZMod 2] flatSuppBlocks V'' S :=
              { toFun := fun v => ⟨projU v.1, mem_flatSuppBlocks.mpr
                  ⟨⟨v.1, (mem_flatSuppBlocks.mp v.2).1, rfl⟩, fun p hp => by
                    dsimp [projU]
                    split_ifs with hpF
                    · rfl
                    · have hpnotU : blockOf p ∉ U := fun hU => by
                        rcases mem_union.mp hU with hT | hS'
                        · exact hpF (mem_union_right _ hT)
                        · exact hp hS'
                      exact (mem_flatSuppBlocks.mp v.2).2 p hpnotU⟩⟩
                map_add' := fun u v => Subtype.ext (map_add projU u.1 v.1)
                map_smul' := fun r u => Subtype.ext (map_smul projU r u.1) }
            have hψ_surj : Function.Surjective ψ := by
              rintro ⟨w, hw⟩
              obtain ⟨⟨v, hv, rfl⟩, hsupp⟩ := mem_flatSuppBlocks.mp hw
              have hvU : v ∈ flatSuppBlocks V' U := by
                refine mem_flatSuppBlocks.mpr ⟨hv, fun p hpU => ?_⟩
                by_cases hpF : blockOf p ∈ st.F
                · exact hV'_supp v hv p hpF
                · have hpnotF'' : blockOf p ∉ F'' := fun h => by
                    rcases mem_union.mp h with hF | hT
                    · exact hpF hF
                    · exact hpU (mem_union_left _ hT)
                  have hpnotS : blockOf p ∉ S := fun h => hpU (mem_union_right _ h)
                  have h0 := hsupp p hpnotS
                  simpa [projU, hpnotF''] using h0
              exact ⟨⟨v, hvU⟩, rfl⟩
            have hψ_ker : Module.finrank (ZMod 2) (LinearMap.ker ψ) = k * #Tstar := by
              let e : LinearMap.ker ψ ≃ₗ[ZMod 2] WT :=
                { toFun := fun v => ⟨v.1.1, by
                    refine mem_flatSuppBlocks.mpr ⟨(mem_flatSuppBlocks.mp v.1.2).1, fun p hpT => ?_⟩
                    by_cases hpF : blockOf p ∈ st.F
                    · exact hV'_supp v.1.1 (mem_flatSuppBlocks.mp v.1.2).1 p hpF
                    · have hpnotF'' : blockOf p ∉ F'' := by simp [F'', hpF, hpT]
                      have hv0 : ψ v.1 = 0 := v.2
                      have h0 := congrFun (congrArg (fun u : flatSuppBlocks V'' S => u.1) hv0) p
                      change (if blockOf p ∈ F'' then 0 else v.1.1 p) = 0 at h0
                      simpa [hpnotF''] using h0⟩
                  invFun := fun w => ⟨⟨w.1, mem_flatSuppBlocks.mpr
                    ⟨(mem_flatSuppBlocks.mp w.2).1, fun p hpU =>
                      (mem_flatSuppBlocks.mp w.2).2 p (fun hT => hpU (mem_union_left _ hT))⟩⟩, by
                    apply Subtype.ext; funext p
                    dsimp [ψ, projU]
                    split_ifs with hpF
                    · rfl
                    · exact (mem_flatSuppBlocks.mp w.2).2 p (fun hT => hpF (mem_union_right _ hT))⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [LinearEquiv.finrank_eq e, hTstar_dim]
            have hrn := LinearMap.finrank_range_add_finrank_ker ψ
            rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, hψ_ker] at hrn
            rw [hU_card, Nat.mul_add] at hU_lt
            change Module.finrank (ZMod 2) (flatSuppBlocks V'' S) < k * #S
            omega
          have hcomp'' : ∀ x : BitString (n * m), st''.Consistent x →
              l.eval x ∈ composeRel rel g x := by
            intro x hx
            apply hst'_comp x
            refine ⟨fun i => by
              have h := hx.1 ⟨i.1, mem_union_left _ i.2⟩
              simpa [st'', xF'', i.2] using h, fun v => ?_⟩
            have hproj := hx.2 (projV' v)
            change dotProduct (projU v.1) (bitStringEquivZMod2 (n * m) x) = c'' (projV' v) at hproj
            rw [hc''_apply v] at hproj
            have hdot_split : dotProduct v.1 (bitStringEquivZMod2 (n * m) x) =
                dotProduct (projU v.1) (bitStringEquivZMod2 (n * m) x) +
                ∑ i : Tstar, ∑ j : Fin m,
                  v.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (xT i) j := by
              rw [dotProduct, dotProduct, ← Equiv.sum_comp finProdFinEquiv,
                ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fintype.sum_prod_type]
              rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ F'')]
              have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ F''), ∑ j : Fin m,
                  v.1 (finProdFinEquiv (i, j)) *
                    bitStringEquivZMod2 (n * m) x (finProdFinEquiv (i, j)) =
                  ∑ i : Fin n, ∑ j : Fin m,
                    projU v.1 (finProdFinEquiv (i, j)) *
                      bitStringEquivZMod2 (n * m) x (finProdFinEquiv (i, j)) := by
                symm
                rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ F'')]
                have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F''), ∑ j : Fin m,
                    projU v.1 (finProdFinEquiv (i, j)) *
                      bitStringEquivZMod2 (n * m) x (finProdFinEquiv (i, j)) = 0 := by
                  refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
                  simp [projU, blockOf_pair, (mem_filter.mp hi).2]
                rw [h0, zero_add]
                refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
                simp [projU, blockOf_pair, (mem_filter.mp hi).2]
              have hpartF'' : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F''), ∑ j : Fin m,
                  v.1 (finProdFinEquiv (i, j)) *
                    bitStringEquivZMod2 (n * m) x (finProdFinEquiv (i, j)) =
                  ∑ i : Tstar, ∑ j : Fin m,
                    v.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (xT i) j := by
                have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ F'') = st.F ∪ Tstar := by
                  ext i; simp [F'']
                rw [hfilt, Finset.sum_union hdisj_FT]
                have h0 : ∑ i ∈ st.F, ∑ j : Fin m,
                    v.1 (finProdFinEquiv (i, j)) *
                      bitStringEquivZMod2 (n * m) x (finProdFinEquiv (i, j)) = 0 := by
                  refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
                  have hv0 := hV'_supp v.1 v.2 (finProdFinEquiv (i, j))
                    (by rw [blockOf_pair]; exact hi)
                  rw [hv0, zero_mul]
                rw [h0, zero_add, ← Finset.sum_coe_sort Tstar]
                refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
                have hnotF : i.1 ∉ st.F := Finset.mem_compl.mp (hTstar_sub i.2)
                have hxi := hx.1 ⟨i.1, mem_union_right _ i.2⟩
                simp only [st'', xF'', hnotF, ↓reduceDIte] at hxi
                have hbit := congrFun hxi j
                have hz := congrArg (fun b => if b then (1 : ZMod 2) else 0) hbit
                simpa [bitStringEquivZMod2_apply, unflatten_apply] using
                  congrArg (v.1 (finProdFinEquiv (i.1, j)) * ·) hz
              rw [hrest, hpartF'', add_comm]
            rw [hdot_split, hproj]
            change (c' v - ∑ i : Tstar, ∑ j : Fin m,
                v.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (xT i) j) +
              ∑ i : Tstar, ∑ j : Fin m,
                v.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (xT i) j = c' v
            ring
          obtain ⟨D_a, hDa_comp, hDa_depth⟩ := ihl st'' hinv'' hcomp''
          refine ⟨D_a, fun y hyF hyT => hDa_comp y fun i => ?_, ?_⟩
          · by_cases hi : i.1 ∈ st.F
            · simp only [st'', xF'', hi, ↓reduceDIte]
              exact hyF ⟨i.1, hi⟩
            · have hiT : i.1 ∈ Tstar := (mem_union.mp i.2).resolve_left hi
              simp only [st'', xF'', hi, ↓reduceDIte, hxT_g ⟨i.1, hiT⟩]
              exact hyT ⟨i.1, hiT⟩
          · simpa [st'', hdim_V''] using hDa_depth
        choose D_a hDa_comp hDa_depth using hbranch
        have hbuild : ∀ (L : List (Fin n)), L.Nodup → (∀ i ∈ L, i ∈ Tstar) →
            ∀ (partialA : ∀ i : Tstar, i.1 ∉ L → Bool),
            ∃ D : DecisionTree n R,
              (∀ y : BitString n, (∀ i : st.F, y i.1 = g (st.xF i)) →
                (∀ (i : Tstar) (hi : i.1 ∉ L), y i.1 = partialA i hi) → D.eval y ∈ rel y) ∧
              D.depth ≤ L.length + (Finset.univ.sup fun a : Tstar → Bool => (D_a a).depth) := by
          intro L
          induction L with
          | nil =>
            intro _ _ pA
            let a : Tstar → Bool := fun i => pA i (by simp)
            refine ⟨D_a a, fun y hyF hyT => hDa_comp a y hyF fun i => hyT i (by simp), ?_⟩
            simpa using Finset.le_sup (f := fun a : Tstar → Bool => (D_a a).depth) (mem_univ a)
          | cons hd tl ih =>
            intro hnodup hsub pA
            have htl_nodup : tl.Nodup := (List.nodup_cons.mp hnodup).2
            have htl_sub : ∀ i ∈ tl, i ∈ Tstar := fun i hi => hsub i (List.mem_cons_of_mem hd hi)
            let pA_false : ∀ i : Tstar, i.1 ∉ tl → Bool := fun i hi =>
              if h : i.1 = hd then false
              else pA i (fun hc => by
                rcases List.mem_cons.mp hc with rfl | ht; exacts [h rfl, hi ht])
            let pA_true : ∀ i : Tstar, i.1 ∉ tl → Bool := fun i hi =>
              if h : i.1 = hd then true
              else pA i (fun hc => by
                rcases List.mem_cons.mp hc with rfl | ht; exacts [h rfl, hi ht])
            obtain ⟨Dl, hDl_comp, hDl_depth⟩ := ih htl_nodup htl_sub pA_false
            obtain ⟨Dr, hDr_comp, hDr_depth⟩ := ih htl_nodup htl_sub pA_true
            refine ⟨.branch hd Dl Dr, fun y hyF hyT => ?_, ?_⟩
            · dsimp [DecisionTree.eval]
              cases yhd : y hd
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine hDl_comp y hyF fun i hi => ?_
                dsimp [pA_false]
                split_ifs with h
                · rw [h, yhd]
                · exact hyT i (fun hc => by
                    rcases List.mem_cons.mp hc with rfl | ht; exacts [h rfl, hi ht])
              · simp only [↓reduceIte]
                refine hDr_comp y hyF fun i hi => ?_
                dsimp [pA_true]
                split_ifs with h
                · rw [h, yhd]
                · exact hyT i (fun hc => by
                    rcases List.mem_cons.mp hc with rfl | ht; exacts [h rfl, hi ht])
            · simp only [DecisionTree.depth, List.length_cons]
              omega
        let L := Tstar.toList
        have hL_nodup : L.Nodup := Finset.nodup_toList Tstar
        have hL_sub : ∀ i ∈ L, i ∈ Tstar := fun i hi => (Finset.mem_toList).mp hi
        have hL_len : L.length = #Tstar := Finset.length_toList Tstar
        obtain ⟨D, hD_comp, hD_depth⟩ := hbuild L hL_nodup hL_sub
          (fun i hi => False.elim (hi ((Finset.mem_toList).mpr i.2)))
        refine ⟨D, fun y hyF => hD_comp y hyF (fun i hi => False.elim
          (hi ((Finset.mem_toList).mpr i.2))), ?_⟩
        have hsup_le : (Finset.univ.sup fun a : Tstar → Bool => (D_a a).depth) * k ≤
            l.depth + (Module.finrank (ZMod 2) V' - k * #Tstar) := by
          obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup Finset.univ
            (Finset.univ_nonempty (α := Tstar → Bool)) (fun a => (D_a a).depth)
          rw [ha₀]
          exact hDa_depth a₀
        have hkT_le : k * #Tstar ≤ Module.finrank (ZMod 2) V' := by
          rw [← hTstar_dim]
          exact Submodule.finrank_mono (fun v hv => (mem_flatSuppBlocks.mp hv).1)
        have h1 : D.depth * k ≤ #Tstar * k +
            (Finset.univ.sup fun a : Tstar → Bool => (D_a a).depth) * k := by
          rw [← Nat.add_mul, ← hL_len]
          exact Nat.mul_le_mul_right k hD_depth
        have h2 : #Tstar * k = k * #Tstar := Nat.mul_comm _ _
        simp only [ParityDecisionTree.depth]
        omega
      · have hinv' : ∀ S : Finset (Fin n), S ⊆ st'.Fᶜ → S.Nonempty →
            Module.finrank (ZMod 2) (flatSuppBlocks st'.V S) < k * #S := by
          intro S hS hSne
          have hle := hV'_le S hS
          by_contra hnot
          dsimp only [st'] at hnot
          have heq : Module.finrank (ZMod 2) (flatSuppBlocks V' S) = k * #S := by omega
          exact htight ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hS, hSne, heq⟩⟩
        obtain ⟨D, hD_comp, hD_depth⟩ := ihl st' hinv' hst'_comp
        refine ⟨D, hD_comp, ?_⟩
        simp only [st', hdimV', ParityDecisionTree.depth] at hD_depth ⊢
        omega

/-- **Constructive Theorem 1.1 (`thm: pdt depth lifting`, Chattopadhyay–Mande–Sanyal–Sherif 2023,
Theorem 4)**: if `g : {0, 1}^m → {0, 1}` is `k`-stifled and `P` is a parity decision tree
computing `f ∘ g`, then there exists a deterministic decision tree `D` computing `f` with
`D.depth * k ≤ P.depth`. -/
theorem exists_decisionTree_of_parityDecisionTree {n m k : ℕ} {R : Type*}
    {g : BooleanFunction m} (hg : IsStifled g k) (rel : BitString n → Set R)
    (P : ParityDecisionTree (n * m) R) (hP : P.ComputesRel (composeRel rel g)) :
    ∃ D : DecisionTree n R, D.ComputesRel rel ∧ D.depth * k ≤ P.depth := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hst0 : ∀ b : Bool, ∃ z : BitString m, g z = b := by
      intro b
      obtain ⟨c, hc⟩ := hg ∅ (by simp) b
      refine ⟨patchString ∅ (fun i => False.elim (Finset.notMem_empty i.1 i.2)) c, ?_⟩
      simpa [restrictOutside_apply] using hc (fun i => False.elim (Finset.notMem_empty i.1 i.2))
    choose z hz using hst0
    let evalFun : BitString n → R := fun y => P.eval (flatten fun i => z (y i))
    have heval_mem : ∀ y : BitString n, evalFun y ∈ rel y := by
      intro y
      have h1 := hP (flatten fun i => z (y i))
      have h2 : (fun i : Fin n => g (unflatten (flatten fun i => z (y i)) i)) = y := by
        funext i
        have hu : unflatten (flatten fun i => z (y i)) i = z (y i) := by
          funext j; simp [unflatten_apply, flatten_apply]
        rw [hu, hz]
      simpa [evalFun, composeRel, h2] using h1
    have htree : ∀ (d : ℕ) (hd : d ≤ n) (pref : Fin (n - d) → Bool),
        ∃ D : DecisionTree n R, ∀ y : BitString n,
          (∀ j : Fin (n - d), y ⟨j.1, by omega⟩ = pref j) → D.eval y = evalFun y := by
      intro d
      induction d with
      | zero =>
        intro _ pref
        refine ⟨.leaf (evalFun fun i => pref ⟨i.1, by omega⟩), fun y hy => ?_⟩
        have hy_eq : y = fun i => pref ⟨i.1, by omega⟩ := funext fun i => hy ⟨i.1, by omega⟩
        simp [DecisionTree.eval, hy_eq]
      | succ d ih =>
        intro hd pref
        let t := n - (d + 1)
        have ht_lt : t < n := by dsimp [t]; omega
        have ht_succ : n - d = t + 1 := by dsimp [t]; omega
        let prefL : Fin (n - d) → Bool := fun j =>
          if h : j.1 < t then pref ⟨j.1, h⟩ else false
        let prefR : Fin (n - d) → Bool := fun j =>
          if h : j.1 < t then pref ⟨j.1, h⟩ else true
        obtain ⟨Dl, hDl⟩ := ih (by omega) prefL
        obtain ⟨Dr, hDr⟩ := ih (by omega) prefR
        refine ⟨.branch ⟨t, ht_lt⟩ Dl Dr, fun y hy => ?_⟩
        dsimp [DecisionTree.eval]
        cases hyt : y ⟨t, ht_lt⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine hDl y fun j => ?_
          dsimp [prefL]
          by_cases hj : j.1 < t
          · simp only [hj, ↓reduceDIte]; exact hy ⟨j.1, hj⟩
          · have hjt : j.1 = t := by omega
            simp only [hj, ↓reduceDIte]
            have : (⟨j.1, by omega⟩ : Fin n) = ⟨t, ht_lt⟩ := Fin.ext hjt
            rw [this, hyt]
        · simp only [↓reduceIte]
          refine hDr y fun j => ?_
          dsimp [prefR]
          by_cases hj : j.1 < t
          · simp only [hj, ↓reduceDIte]; exact hy ⟨j.1, hj⟩
          · have hjt : j.1 = t := by omega
            simp only [hj, ↓reduceDIte]
            have : (⟨j.1, by omega⟩ : Fin n) = ⟨t, ht_lt⟩ := Fin.ext hjt
            rw [this, hyt]
    obtain ⟨D, hD⟩ := htree n le_rfl (fun j => False.elim (by have := j.isLt; omega))
    refine ⟨D, fun y => ?_, by simp⟩
    rw [hD y (fun j => False.elim (by have := j.isLt; omega))]
    exact heval_mem y
  · let st₀ : SimState n m :=
      ⟨∅, fun i => False.elim (Finset.notMem_empty i.1 i.2), ⊥,
        fun _ hv _ _ => by rw [(Submodule.mem_bot (R := ZMod 2)).mp hv]; rfl, 0⟩
    have hinv₀ : ∀ S : Finset (Fin n), S ⊆ st₀.Fᶜ → S.Nonempty →
        Module.finrank (ZMod 2) (flatSuppBlocks st₀.V S) < k * #S := by
      intro S _ hSne
      have hbot : flatSuppBlocks (⊥ : Submodule (ZMod 2) (Fin (n * m) → ZMod 2)) S = ⊥ := by
        ext v
        simp only [mem_flatSuppBlocks, Submodule.mem_bot]
        exact ⟨fun h => h.1, fun h => ⟨h, fun p _ => by simp [h]⟩⟩
      change Module.finrank (ZMod 2) (flatSuppBlocks ⊥ S) < k * #S
      rw [hbot, finrank_bot]
      exact Nat.mul_pos hk (card_pos.mpr hSne)
    obtain ⟨D, hD_comp, hD_depth⟩ := sim_pdt_to_dt hk hg rel P st₀ hinv₀ (fun x _ => hP x)
    refine ⟨D, fun y => hD_comp y (fun i => False.elim (Finset.notMem_empty i.1 i.2)), ?_⟩
    simpa [st₀] using hD_depth

/-- **Theorem 1.1 (`thm: pdt depth lifting`, Chattopadhyay–Mande–Sanyal–Sherif 2023, Theorem 4)**:
if `g : {0, 1}^m → {0, 1}` is `k`-stifled and `f ⊆ {0, 1}^n × R` is a relation computable by some
parity decision tree for `f ∘ g`, then `DT(f) · k ≤ PDT(f ∘ g)`. -/
theorem dtRelComplexity_mul_le_pdtRelComplexity {n m k : ℕ} {R : Type*}
    {g : BooleanFunction m} (hg : IsStifled g k) (rel : BitString n → Set R)
    (hcomp : ∃ P : ParityDecisionTree (n * m) R, P.ComputesRel (composeRel rel g)) :
    dtRelComplexity rel * k ≤ pdtRelComplexity (composeRel rel g) := by
  let S_pdt := {d : ℕ | ∃ P : ParityDecisionTree (n * m) R,
    P.ComputesRel (composeRel rel g) ∧ P.depth ≤ d}
  have hne : S_pdt.Nonempty := by
    obtain ⟨P, hP⟩ := hcomp; exact ⟨P.depth, P, hP, le_rfl⟩
  obtain ⟨P, hP, hP_le⟩ := Nat.sInf_mem hne
  obtain ⟨D, hD, hD_le⟩ := exists_decisionTree_of_parityDecisionTree hg rel P hP
  have hdt_le : dtRelComplexity rel ≤ D.depth :=
    Nat.sInf_le ⟨D, hD, le_rfl⟩
  calc dtRelComplexity rel * k ≤ D.depth * k := Nat.mul_le_mul_right k hdt_le
    _ ≤ P.depth := hD_le
    _ ≤ pdtRelComplexity (composeRel rel g) := hP_le

/-! ### Non-vacuity witness for `IsStifled` -/

/-- Non-degenerate witness: `booleanMaj 3` is `1`-stifled. -/
theorem isStifled_booleanMaj_three : IsStifled (booleanMaj 3) 1 := by
  intro S hS b
  refine ⟨fun _ => b, fun y => ?_⟩
  have hSc : #Sᶜ ≥ 2 := by
    have := Finset.card_compl S
    simp only [Fintype.card_fin] at this
    omega
  rw [restrictOutside_apply]
  have hcnt : #(Finset.univ.filter fun i : Fin 3 =>
      patchString S y (fun _ => b) i = b) ≥ 2 := by
    have hsub : Sᶜ ⊆ Finset.univ.filter (fun i : Fin 3 => patchString S y (fun _ => b) i = b) := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ i, ?_⟩
      exact patchString_of_notMem (Finset.mem_compl.mp hi)
    exact hSc.trans (Finset.card_le_card hsub)
  cases b
  · have hcomp : #(Finset.univ.filter fun i : Fin 3 =>
        patchString S y (fun _ => false) i = true) ≤ 1 := by
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin 3 => patchString S y (fun _ => false) i = true)
          (Finset.univ.filter fun i : Fin 3 => patchString S y (fun _ => false) i = false) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have a := (mem_filter.mp h1).2
        have b' := (mem_filter.mp h2).2
        rw [a] at b'; exact Bool.noConfusion b'
      have hcard := Finset.card_le_univ
        ((Finset.univ.filter fun i : Fin 3 => patchString S y (fun _ => false) i = true) ∪
         (Finset.univ.filter fun i : Fin 3 => patchString S y (fun _ => false) i = false))
      rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
      omega
    have hwt : weight (patchString S y (fun _ => false)) ≤ 1 := by
      simpa [weight] using hcomp
    rw [Bool.eq_false_iff, ne_eq, Cslib.strictMajority_eq_true_iff]
    omega
  · have hwt : 2 ≤ weight (patchString S y (fun _ => true)) := by
      simpa [weight] using hcnt
    exact Cslib.strictMajority_eq_true_iff.mpr (by omega)

end Papers.arxiv_2607_04850
