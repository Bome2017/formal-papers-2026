module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "On minimal
   pattern-containing inversion sequences", arXiv:2602.12130, https://arxiv.org/abs/2602.12130.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12130.ColouredTree
public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder

import Mathlib.Data.Finset.Powerset
import TauCeti.Order.Partition.Finpartition
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Enumeration of Cayley Inversion Sequences (`I ∩ P`) and Poly-Bernoulli Numbers of Type C

This module formalizes Section 6 of Benjamin Testart, *On minimal
pattern-containing inversion sequences* (`arXiv:2602.12130`). All declarations use standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IPnk`, `mem_ipnk_iff_val_set`, `isEmpty_ipnk_of_zero`, `isEmpty_ipnk_of_le`: the classes
  $\mathcal{I}\mathcal{P}_{n,k}$ of Cayley inversion sequences of length $n$ and maximum $k$.
- `Tnk`, `ipnkEquivTnk`, `invSeqCayleyEquivSigma`, `card_invSeq_cayley_eq_sum_tnk`: increasing trees
  $\mathcal{T}_{n,k}$ with $n$ internal nodes $[0, n - 1]$ and $k$ leaves $[n, n + k - 1]$, the
  bijection $\mathcal{I}\mathcal{P}_{n,k} \simeq \mathcal{T}_{k+1,n-k}$, and the antidiagonal sum
  formula for $|\mathcal{I}_n \cap \mathcal{P}_n|$.
- `tnkYSeries`, `tnkDoublyEGF`, `TnkDecomp`, `tnkSuccEquivDecomp`, `tnkDoublyEGF_ode`,
  `eq_of_derivative_eq_C_mul_exp_subst_sub_one`, `thm_poly_Bernoulli`: root-deletion
  decomposition, bivariate EGF differential equation, uniqueness, and closed form
  $T(x, y) = -\log(e^x + e^y - e^{x+y})$.
- `card_tnk_eq_negPolyBernoulliC`, `card_tnk_symm`, `table_polyBernoulli`,
  `card_invSeq_cayley_table`: identification with companion poly-Bernoulli numbers of negative
  order (`Bernoulli.negPolyBernoulliC`), symmetry $|\mathcal{T}_{n,k}| = |\mathcal{T}_{k,n}|$,
  Table 3 verification, and `A136127` for $n \in \{1, \dots, 7\}$.

## Source correspondence

- `main.tex` (, lines 761–819):
  - Lines 765–767: `IPnk`, `mem_ipnk_iff_val_set`, `isEmpty_ipnk_of_zero`, `isEmpty_ipnk_of_le`,
    `Tnk`, `ipnkEquivTnk`, `invSeqCayleyEquivSigma`, `card_invSeq_cayley_eq_sum_tnk`.
  - Lines 769–788: `tnkYSeries`, `tnkDoublyEGF`,
    `tnkSuccEquivDecomp`, `tnkDoublyEGF_ode`, `thm_poly_Bernoulli`.
  - Lines 790–819: `card_tnk_eq_negPolyBernoulliC`,
    `card_tnk_symm`, `table_polyBernoulli`, `card_invSeq_cayley_table`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12130

open scoped PowerSeries

/-! ### Combinatorial classes `IP_{n,k}` and `T_{n,k}` and the restricted bijection `φ` -/

/-- The class `IP_{n,k}` of Cayley inversion sequences of length `n ≥ 1` with maximum `k`. -/
abbrev IPnk (n k : ℕ) : Type :=
  {σ : InvSeq n // 0 < n ∧ IsCayleyPerm σ.1 ∧ seqMax σ.1 = k}

private lemma invSeq_getElem_lt {n : ℕ} (σ : InvSeq n) (i : Fin n) :
    σ.1[i.1]'(by rw [σ.2.1]; exact i.2) < n :=
  lt_of_le_of_lt ((isInvSeq_def σ.1).mp σ.2.2 i.1 (by rw [σ.2.1]; exact i.2)) i.2

/-- An inversion sequence `σ` of positive length `n` belongs to `IP_{n,k}` iff its set of values
equals `{0, ..., k}`. -/
theorem ipnk_iff_forall_mem_iff_le {n k : ℕ} (hn : 0 < n) (σ : InvSeq n) :
    (0 < n ∧ IsCayleyPerm σ.1 ∧ seqMax σ.1 = k) ↔ ∀ v : ℕ, v ∈ σ.1 ↔ v ≤ k := by
  have hne : σ.1 ≠ [] := List.ne_nil_of_length_pos (by rw [σ.2.1]; exact hn)
  constructor
  · rintro ⟨_, hcp, rfl⟩ v; exact (isCayleyPerm_iff_mem_iff_le_seqMax hne).mp hcp v
  · intro hmem
    have hmax : seqMax σ.1 = k := le_antisymm
      ((hmem (seqMax σ.1)).mp (seqMax_mem_of_ne_nil hne)) (le_seqMax_of_mem ((hmem k).mpr le_rfl))
    exact ⟨hn, (isCayleyPerm_iff_mem_iff_le_seqMax hne).mpr fun v ↦ by
      rw [hmax]; exact hmem v, hmax⟩

/-- An inversion sequence `σ` of positive length `n` belongs to `IP_{n,k}` iff its value set
`σ.1.toFinset` equals `Finset.Icc 0 k`. -/
theorem mem_ipnk_iff_val_set {n k : ℕ} (hn : 0 < n) (σ : InvSeq n) :
    (0 < n ∧ IsCayleyPerm σ.1 ∧ seqMax σ.1 = k) ↔ σ.1.toFinset = Finset.Icc 0 k := by
  rw [ipnk_iff_forall_mem_iff_le hn σ]; constructor
  · intro h; ext v; simpa only [List.mem_toFinset, Finset.mem_Icc, Nat.zero_le, true_and] using h v
  · intro h v
    simpa only [List.mem_toFinset, Finset.mem_Icc, Nat.zero_le, true_and] using
      Finset.ext_iff.mp h v

/-- `IP_{0,k}` is empty for every `k`. -/
theorem isEmpty_ipnk_of_zero (k : ℕ) : IsEmpty (IPnk 0 k) := ⟨fun σ ↦ Nat.lt_irrefl 0 σ.2.1⟩

/-- `IP_{n,k}` is empty whenever `n ≤ k`. -/
theorem isEmpty_ipnk_of_le {n k : ℕ} (h : n ≤ k) : IsEmpty (IPnk n k) := by
  refine ⟨fun σ ↦ ?_⟩
  have hne : σ.1.1 ≠ [] := List.ne_nil_of_length_pos (by rw [σ.1.2.1]; exact σ.2.1)
  obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp (σ.2.2.2 ▸ seqMax_mem_of_ne_nil hne)
  have hlt := invSeq_getElem_lt σ.1 ⟨i, by rw [← σ.1.2.1]; exact hi⟩
  dsimp only at hlt; rw [hik] at hlt; omega

/-- The class `T_{n,k}` of increasing trees on `Fin (n + k)` (`n, k ≥ 1`) whose internal nodes
are `[0, n - 1]` and whose leaves are `[n, n + k - 1]`. -/
abbrev Tnk (n k : ℕ) : Type :=
  {T : IncreasingTree (n + k) //
    0 < n ∧ 0 < k ∧ ∀ v : Fin (n + k), (childrenFinset T.1 v).Nonempty ↔ v.1 < n}

/-- Finite type instance on `Tnk n k`. -/
noncomputable instance instFintypeTnk (n k : ℕ) : Fintype (Tnk n k) :=
  Fintype.ofInjective Subtype.val Subtype.coe_injective

/-- `T_{0,k}` is empty for every `k`. -/
theorem isEmpty_tnk_of_zero_left (k : ℕ) : IsEmpty (Tnk 0 k) := ⟨fun T ↦ Nat.lt_irrefl 0 T.2.1⟩

/-- `T_{n,0}` is empty for every `n`. -/
theorem isEmpty_tnk_of_zero_right (n : ℕ) : IsEmpty (Tnk n 0) := ⟨fun T ↦ Nat.lt_irrefl 0 T.2.2.1⟩

private def castIncreasingTree {N M : ℕ} (h : N = M) : IncreasingTree N ≃ IncreasingTree M :=
  Equiv.cast (congrArg IncreasingTree h)
private lemma castIncreasingTree_symm_cancel {N M : ℕ} (h : N = M) (T : IncreasingTree M) :
    castIncreasingTree h (castIncreasingTree h.symm T) = T := by subst h; rfl
private lemma castIncreasingTree_cancel {N M : ℕ} (h : N = M) (T : IncreasingTree N) :
    castIncreasingTree h.symm (castIncreasingTree h T) = T := by subst h; rfl
private lemma childrenFinset_castIncreasingTree_nonempty {N M : ℕ} (h : N = M)
    (T : IncreasingTree N) (v : Fin M) :
    (childrenFinset (castIncreasingTree h T).1 v).Nonempty ↔
      (childrenFinset T.1 (v.cast h.symm)).Nonempty := by subst h; rfl

private lemma invSeqEquivIncreasingTree_nonempty_children_iff {n : ℕ} (σ : InvSeq n)
    (v : Fin (n + 1)) :
    (childrenFinset (invSeqEquivIncreasingTree n σ).1 v).Nonempty ↔ v.1 ∈ σ.1 := by
  by_cases hlast : v = Fin.last n
  · subst hlast; rw [childrenFinset_last_eq_empty]
    simp only [Finset.not_nonempty_empty, Fin.val_last, false_iff]
    intro hmem; obtain ⟨i, hi, hin⟩ := List.mem_iff_getElem.mp hmem
    have hlt := invSeq_getElem_lt σ ⟨i, by rw [← σ.2.1]; exact hi⟩; dsimp only at hlt; omega
  · have hv_lt : v.1 < n := by
      have hle := Nat.le_of_lt_succ v.2; have hne : v.1 ≠ n := fun h ↦ hlast (Fin.ext h); omega
    let u : Fin n := ⟨v.1, hv_lt⟩
    rw [show v = u.castSucc from Fin.ext rfl, invSeqEquivIncreasingTree_apply_children_castSucc,
      Finset.image_nonempty]
    constructor
    · rintro ⟨i, hi⟩; change u.1 ∈ σ.1; rw [← (Finset.mem_filter.mp hi).2]; exact List.getElem_mem _
    · intro hmem; obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨i, by rw [← σ.2.1]; exact hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget⟩⟩

private lemma invSeqEquivIncreasingTree_symm_mem_iff {n : ℕ} (T : IncreasingTree (n + 1))
    (x : ℕ) :
    x ∈ ((invSeqEquivIncreasingTree n).symm T).1 ↔
      ∃ hx : x < n, (childrenFinset T.1 (⟨x, hx⟩ : Fin n).castSucc).Nonempty := by
  let σ := (invSeqEquivIncreasingTree n).symm T
  have hT : invSeqEquivIncreasingTree n σ = T := (invSeqEquivIncreasingTree n).apply_symm_apply T
  constructor
  · intro hx; obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
    have hlt : x < n := by rw [← hget]; exact invSeq_getElem_lt σ ⟨i, by rw [← σ.2.1]; exact hi⟩
    exact ⟨hlt, by rw [← hT, invSeqEquivIncreasingTree_nonempty_children_iff]; exact hx⟩
  · rintro ⟨hx, hne⟩; rwa [← hT, invSeqEquivIncreasingTree_nonempty_children_iff] at hne

/-- Restricting `invSeqEquivIncreasingTree` yields a bijection `IP_{n,k} ≃ T_{k+1, n-k}`. -/
noncomputable def ipnkEquivTnk (n k : ℕ) : IPnk n k ≃ Tnk (k + 1) (n - k) :=
  if hkn : k < n then
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
    have hnk : (k + 1) + (n - k) = n + 1 := by omega
    { toFun := fun σ ↦
        ⟨castIncreasingTree hnk.symm (invSeqEquivIncreasingTree n σ.1),
          Nat.succ_pos k, Nat.sub_pos_of_lt hkn, fun v ↦ by
            rw [childrenFinset_castIncreasingTree_nonempty,
              invSeqEquivIncreasingTree_nonempty_children_iff]
            simpa only [Fin.val_cast, Nat.lt_succ_iff] using
              (ipnk_iff_forall_mem_iff_le hn σ.1).mp σ.2 v.1⟩
      invFun := fun T ↦
        ⟨(invSeqEquivIncreasingTree n).symm (castIncreasingTree hnk T.1),
          (ipnk_iff_forall_mem_iff_le hn _).mpr fun v ↦ by
            rw [invSeqEquivIncreasingTree_symm_mem_iff]; constructor
            · rintro ⟨hv, hne⟩; rw [childrenFinset_castIncreasingTree_nonempty] at hne
              have hlt := (T.2.2.2 _).mp hne
              simp only [Fin.val_cast, Fin.val_castSucc] at hlt; omega
            · intro hvk; refine ⟨lt_of_le_of_lt hvk hkn, ?_⟩
              rw [childrenFinset_castIncreasingTree_nonempty]
              exact (T.2.2.2 _).mpr (by simp only [Fin.val_cast, Fin.val_castSucc]; omega)⟩
      left_inv := fun σ ↦ by
        ext1; change (invSeqEquivIncreasingTree n).symm (castIncreasingTree hnk
          (castIncreasingTree hnk.symm (invSeqEquivIncreasingTree n σ.1))) = σ.1
        rw [castIncreasingTree_symm_cancel, Equiv.symm_apply_apply]
      right_inv := fun T ↦ by
        ext1; change castIncreasingTree hnk.symm (invSeqEquivIncreasingTree n
          ((invSeqEquivIncreasingTree n).symm (castIncreasingTree hnk T.1))) = T.1
        rw [Equiv.apply_symm_apply, castIncreasingTree_cancel] }
  else
    let _ : IsEmpty (IPnk n k) := isEmpty_ipnk_of_le (Nat.not_lt.mp hkn)
    let _ : IsEmpty (Tnk (k + 1) (n - k)) := by
      rw [Nat.sub_eq_zero_of_le (Nat.not_lt.mp hkn)]; exact isEmpty_tnk_of_zero_right (k + 1)
    Equiv.equivOfIsEmpty (IPnk n k) (Tnk (k + 1) (n - k))

/-- For `0 < n`, Cayley inversion sequences of length `n` decompose by their maximum `k < n`
into `(k : Fin n) × IP_{n, k}`. -/
def invSeqCayleyEquivSigma (n : ℕ) (hn : 0 < n) :
    {σ : InvSeq n // IsCayleyPerm σ.1} ≃ (k : Fin n) × IPnk n k.1 where
  toFun σ :=
    have hne : σ.1.1 ≠ [] := List.ne_nil_of_length_pos (by rw [σ.1.2.1]; exact hn)
    have hk_lt : seqMax σ.1.1 < n := by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (seqMax_mem_of_ne_nil hne)
      rw [← hget]; exact invSeq_getElem_lt σ.1 ⟨i, by rw [← σ.1.2.1]; exact hi⟩
    ⟨⟨seqMax σ.1.1, hk_lt⟩, ⟨σ.1, hn, σ.2, rfl⟩⟩
  invFun p := ⟨p.2.1, p.2.2.2.1⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨k, hk⟩, ⟨σ, hn', hcp, hmax⟩⟩ ↦
    Sigma.ext (Fin.ext hmax) ((Subtype.heq_iff_coe_eq fun _ ↦ by simp [hmax]).mpr rfl)

/-- Antidiagonal sum formula for Cayley inversion sequences (`n ≥ 1`):
`|\mathcal{I}_n ∩ \mathcal{P}_n| = ∑_{k=0}^{n-1} |\mathcal{T}_{k+1, n-k}|`. -/
theorem card_invSeq_cayley_eq_sum_tnk {n : ℕ} (hn : 0 < n) :
    Fintype.card {σ : InvSeq n // IsCayleyPerm σ.1} =
      ∑ k ∈ Finset.range n, Fintype.card (Tnk (k + 1) (n - k)) := by
  rw [Fintype.card_congr (invSeqCayleyEquivSigma n hn), Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (Tnk (k + 1) (n - k))) n]
  exact Finset.sum_congr rfl fun k _ ↦ Fintype.card_congr (ipnkEquivTnk n k.1)

/-! ### Parent-map representation and root-deletion decomposition of `T_{n+1, k}` -/

@[ext] private structure ValidParentMap (a b : ℕ) : Type where
  pos_a : 0 < a
  pos_b : 0 < b
  parent : Fin (a + b) → Fin (a + b)
  parent_zero : parent ⟨0, Nat.add_pos_left pos_a b⟩ = ⟨0, Nat.add_pos_left pos_a b⟩
  parent_lt : ∀ v : Fin (a + b), v ≠ ⟨0, Nat.add_pos_left pos_a b⟩ → parent v < v
  parent_internal : ∀ v : Fin (a + b), v ≠ ⟨0, Nat.add_pos_left pos_a b⟩ → (parent v).1 < a
  internal_has_child : ∀ v : Fin (a + b), v.1 < a →
    ∃ w : Fin (a + b), w ≠ ⟨0, Nat.add_pos_left pos_a b⟩ ∧ parent w = v

private noncomputable instance instFintypeValidParentMap (a b : ℕ) :
    Fintype (ValidParentMap a b) :=
  Fintype.ofInjective (fun p ↦ p.parent) fun _ _ h ↦ ValidParentMap.ext h

private noncomputable def tnkEquivValidParentMap (a b : ℕ) : Tnk a b ≃ ValidParentMap a b where
  toFun T :=
    have hT := T.1.2.choose_spec.isTree
    { pos_a := T.2.1, pos_b := T.2.2.1, parent := hT.rootParent ⟨0, T.1.2.choose⟩
      parent_zero := hT.rootParent_self ⟨0, T.1.2.choose⟩
      parent_lt := fun _ hv ↦ T.1.2.choose_spec.rootParent_lt hv
      parent_internal := fun v hv ↦ (T.2.2.2 _).mp ⟨v,
        (mem_childrenFinset_iff_rootParent T.1.2.choose_spec hT _ v).mpr ⟨hv, rfl⟩⟩
      internal_has_child := fun v hv ↦
        let ⟨w, hw⟩ := (T.2.2.2 v).mpr hv
        ⟨w, (mem_childrenFinset_iff_rootParent T.1.2.choose_spec hT v w).mp hw⟩ }
  invFun p :=
    have hpos : 0 < a + b := Nat.add_pos_left p.pos_a b
    have hinc := isIncreasingTree_graphOfParentMap hpos p.parent p.parent_zero p.parent_lt
    have hroot :=
      rootParent_graphOfParentMap_of_lt hpos p.parent p.parent_zero p.parent_lt hinc.isTree
    ⟨⟨SimpleGraph.graphOfParentMap p.parent, hpos, hinc⟩, p.pos_a, p.pos_b, fun v ↦
      ⟨fun ⟨w, hw⟩ ↦ by
        have hw' := (mem_childrenFinset_iff_rootParent hinc hinc.isTree v w).mp hw
        rw [hroot] at hw'; rw [← hw'.2]; exact p.parent_internal w hw'.1,
      fun hv ↦ let ⟨w, hw0, hpw⟩ := p.internal_has_child v hv
        ⟨w, (mem_childrenFinset_iff_rootParent hinc hinc.isTree v w).mpr
          (by rw [hroot]; exact ⟨hw0, hpw⟩)⟩⟩⟩
  left_inv T := by
    have hT := T.1.2.choose_spec.isTree; apply Subtype.ext; apply Subtype.ext; ext u v
    rw [SimpleGraph.graphOfParentMap_adj, ← hT.adj_iff_rootParent ⟨0, T.1.2.choose⟩]
  right_inv p := by
    apply ValidParentMap.ext
    have hpos : 0 < a + b := Nat.add_pos_left p.pos_a b
    have hinc := isIncreasingTree_graphOfParentMap hpos p.parent p.parent_zero p.parent_lt
    exact rootParent_graphOfParentMap_of_lt hpos p.parent p.parent_zero p.parent_lt hinc.isTree

private theorem card_tnk_one_left {k : ℕ} (hk : 0 < k) : Fintype.card (Tnk 1 k) = 1 := by
  rw [Fintype.card_congr (tnkEquivValidParentMap 1 k), Fintype.card_eq_one_iff]
  refine ⟨⟨Nat.zero_lt_one, hk, fun _ ↦ ⟨0, Nat.add_pos_left Nat.zero_lt_one k⟩, rfl,
    fun v hv ↦ Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hv (Fin.ext h0)),
    fun _ _ ↦ Nat.zero_lt_one,
    fun _ hv ↦ ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this,
      Fin.ext (by dsimp; omega)⟩⟩, fun p ↦ ValidParentMap.ext (funext fun v ↦ ?_)⟩
  by_cases hv : v = ⟨0, Nat.add_pos_left Nat.zero_lt_one k⟩
  · subst hv; exact p.parent_zero
  · exact Fin.ext (by have := p.parent_internal v hv; dsimp; omega)

private def rootBranch {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N)
    (hp_lt : ∀ v : Fin N, v ≠ ⟨0, hN⟩ → p v < v) (v : Fin N) : Fin N :=
  if hv : v = ⟨0, hN⟩ then ⟨0, hN⟩ else if p v = ⟨0, hN⟩ then v
  else have : (p v).1 < v.1 := hp_lt v hv; rootBranch hN p hp_lt (p v)
termination_by v.1
private lemma rootBranch_zero {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N)
    (hp_lt : ∀ v : Fin N, v ≠ ⟨0, hN⟩ → p v < v) :
    rootBranch hN p hp_lt ⟨0, hN⟩ = ⟨0, hN⟩ := by rw [rootBranch, dite_eq_left rfl]
private lemma rootBranch_of_parent_zero {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N)
    (hp_lt : ∀ v : Fin N, v ≠ ⟨0, hN⟩ → p v < v) {v : Fin N} (hv : v ≠ ⟨0, hN⟩)
    (hpv : p v = ⟨0, hN⟩) : rootBranch hN p hp_lt v = v := by
  rw [rootBranch, dite_eq_right hv, ite_eq_left hpv]
private lemma rootBranch_of_parent_ne {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N)
    (hp_lt : ∀ v : Fin N, v ≠ ⟨0, hN⟩ → p v < v) {v : Fin N} (hv : v ≠ ⟨0, hN⟩)
    (hpv : p v ≠ ⟨0, hN⟩) : rootBranch hN p hp_lt v = rootBranch hN p hp_lt (p v) := by
  rw [rootBranch, dite_eq_right hv, ite_eq_right hpv]
private lemma rootBranch_ne_zero {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N)
    (hp_lt : ∀ v : Fin N, v ≠ ⟨0, hN⟩ → p v < v) (v : Fin N) (hv : v ≠ ⟨0, hN⟩) :
    rootBranch hN p hp_lt v ≠ ⟨0, hN⟩ := by
  by_cases hpv : p v = ⟨0, hN⟩
  · rwa [rootBranch_of_parent_zero hN p hp_lt hv hpv]
  · rw [rootBranch_of_parent_ne hN p hp_lt hv hpv]
    have : (p v).1 < v.1 := hp_lt v hv; exact rootBranch_ne_zero hN p hp_lt (p v) hpv
termination_by v.1
private lemma parent_rootBranch {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N)
    (hp_lt : ∀ v : Fin N, v ≠ ⟨0, hN⟩ → p v < v) (v : Fin N) (hv : v ≠ ⟨0, hN⟩) :
    p (rootBranch hN p hp_lt v) = ⟨0, hN⟩ := by
  by_cases hpv : p v = ⟨0, hN⟩
  · rwa [rootBranch_of_parent_zero hN p hp_lt hv hpv]
  · rw [rootBranch_of_parent_ne hN p hp_lt hv hpv]
    have : (p v).1 < v.1 := hp_lt v hv; exact parent_rootBranch hN p hp_lt (p v) hpv
termination_by v.1
private lemma rootBranch_le {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N)
    (hp_lt : ∀ v : Fin N, v ≠ ⟨0, hN⟩ → p v < v) (v : Fin N) :
    rootBranch hN p hp_lt v ≤ v := by
  by_cases hv : v = ⟨0, hN⟩
  · subst hv; rw [rootBranch_zero]
  · by_cases hpv : p v = ⟨0, hN⟩
    · rw [rootBranch_of_parent_zero hN p hp_lt hv hpv]
    · rw [rootBranch_of_parent_ne hN p hp_lt hv hpv]
      have : (p v).1 < v.1 := hp_lt v hv
      exact le_trans (rootBranch_le hN p hp_lt (p v)) (le_of_lt (hp_lt v hv))
termination_by v.1

private def intV (n k : ℕ) (i : Fin n) : Fin (n + 1 + k) := ⟨i.1 + 1, by omega⟩
private def leafV (n k : ℕ) (j : Fin k) : Fin (n + 1 + k) := ⟨n + 1 + j.1, by omega⟩
private lemma intV_inj {n k : ℕ} : Function.Injective (intV n k) := fun _ _ h ↦
  Fin.ext (Nat.succ.inj (Fin.mk.inj h))
private lemma intV_ne_zero {n k : ℕ} (i : Fin n) : intV n k i ≠ ⟨0, by omega⟩ :=
  fun h ↦ by have := congrArg Fin.val h; simp [intV] at this
private lemma leafV_ne_zero {n k : ℕ} (j : Fin k) : leafV n k j ≠ ⟨0, by omega⟩ :=
  fun h ↦ by have := congrArg Fin.val h; simp [leafV] at this
private lemma intV_lt_leafV {n k : ℕ} (i : Fin n) (j : Fin k) : intV n k i < leafV n k j :=
  Fin.mk_lt_mk.mpr (by omega)
private lemma eq_intV_of_lt_succ {n k : ℕ} {v : Fin (n + 1 + k)}
    (hv0 : v ≠ ⟨0, by omega⟩) (hvn : v.1 < n + 1) : ∃ i : Fin n, intV n k i = v :=
  have : 0 < v.1 := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
  ⟨⟨v.1 - 1, by omega⟩, Fin.ext (by simp [intV]; omega)⟩
private lemma eq_leafV_of_succ_le {n k : ℕ} {v : Fin (n + 1 + k)} (hvn : n + 1 ≤ v.1) :
    ∃ j : Fin k, leafV n k j = v := ⟨⟨v.1 - (n + 1), by omega⟩, Fin.ext (by simp [leafV]; omega)⟩

private lemma rootBranch_intV_eq_intV {n k : ℕ} (p : ValidParentMap (n + 1) k) (i : Fin n) :
    ∃ r : Fin n, rootBranch (by omega) p.parent p.parent_lt (intV n k i) = intV n k r :=
  let ⟨r, hr⟩ := eq_intV_of_lt_succ
    (rootBranch_ne_zero (by omega) p.parent p.parent_lt (intV n k i) (intV_ne_zero i))
    (lt_of_le_of_lt (rootBranch_le (by omega) p.parent p.parent_lt (intV n k i)) (by simp [intV]))
  ⟨r, hr.symm⟩

private noncomputable def decompPartition {n k : ℕ} (p : ValidParentMap (n + 1) k) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid
    (Setoid.ker fun i ↦ rootBranch (by omega) p.parent p.parent_lt (intV n k i))

private lemma mem_decompPartition_part_iff {n k : ℕ} (p : ValidParentMap (n + 1) k)
    (i₁ i₂ : Fin n) :
    i₂ ∈ (decompPartition p).part i₁ ↔
      rootBranch (by omega) p.parent p.parent_lt (intV n k i₂) =
        rootBranch (by omega) p.parent p.parent_lt (intV n k i₁) := by
  classical
  simpa [decompPartition, Setoid.ker, eq_comm] using Finpartition.mem_part_ofSetoid_iff_rel
    (s := Setoid.ker fun i ↦ rootBranch (by omega) p.parent p.parent_lt (intV n k i))
    (a := i₁) (b := i₂)

private lemma rootBranch_eq_intV_min' {n k : ℕ} (p : ValidParentMap (n + 1) k)
    {B : Finset (Fin n)} (hB : B ∈ (decompPartition p).parts) {i : Fin n} (hi : i ∈ B) :
    rootBranch (by omega) p.parent p.parent_lt (intV n k i) =
      intV n k (B.min' ((decompPartition p).nonempty_of_mem_parts hB)) := by
  obtain ⟨r, hr⟩ := rootBranch_intV_eq_intV p i
  have hpr : p.parent (intV n k r) = ⟨0, by omega⟩ := by
    rw [← hr]; exact parent_rootBranch (by omega) p.parent p.parent_lt _ (intV_ne_zero i)
  have hrr := rootBranch_of_parent_zero (by omega) p.parent p.parent_lt (intV_ne_zero r) hpr
  have hpart := (decompPartition p).part_eq_of_mem hB hi
  have hr_mem : r ∈ B := by rw [← hpart, mem_decompPartition_part_iff]; exact hrr.trans hr.symm
  have hr_le : ∀ x ∈ B, r ≤ x := fun x hx ↦ by
    rw [← hpart, mem_decompPartition_part_iff] at hx
    have hle := rootBranch_le (by omega) p.parent p.parent_lt (intV n k x)
    rw [hx, hr] at hle; exact Fin.mk_le_mk.mp (by simpa [intV] using hle)
  rw [(Finset.min'_eq_iff B ((decompPartition p).nonempty_of_mem_parts hB) r).mpr
    ⟨hr_mem, hr_le⟩, hr]

private lemma parent_intV_min'_eq_zero {n k : ℕ} (p : ValidParentMap (n + 1) k)
    {B : Finset (Fin n)} (hB : B ∈ (decompPartition p).parts) :
    p.parent (intV n k (B.min' ((decompPartition p).nonempty_of_mem_parts hB))) =
      ⟨0, by omega⟩ := by
  have hne := (decompPartition p).nonempty_of_mem_parts hB
  rw [← rootBranch_eq_intV_min' p hB (Finset.min'_mem B hne)]
  exact parent_rootBranch (by omega) p.parent p.parent_lt _ (intV_ne_zero _)

private noncomputable def decompLeafMap {n k : ℕ} (p : ValidParentMap (n + 1) k) :
    Fin k → Option (decompPartition p).parts := by
  classical
  exact fun j ↦
    if h : p.parent (leafV n k j) = ⟨0, by omega⟩ then none
    else
      let i : Fin n := ⟨(p.parent (leafV n k j)).1 - 1, by
        have hlt := p.parent_internal (leafV n k j) (leafV_ne_zero j)
        have hpos := Nat.pos_of_ne_zero fun h0 ↦ h (Fin.ext h0); omega⟩
      some ⟨(decompPartition p).part i, (decompPartition p).part_mem.mpr (Finset.mem_univ i)⟩

private lemma decompLeafMap_eq_none_iff {n k : ℕ} (p : ValidParentMap (n + 1) k) (j : Fin k) :
    decompLeafMap p j = none ↔ p.parent (leafV n k j) = ⟨0, by omega⟩ := by
  classical
  simp only [decompLeafMap]; split_ifs with h
  exacts [iff_of_true rfl h, iff_of_false (by simp) h]

private lemma decompLeafMap_eq_some_iff {n k : ℕ} (p : ValidParentMap (n + 1) k) (j : Fin k)
    (B : (decompPartition p).parts) :
    decompLeafMap p j = some B ↔ ∃ i ∈ B.1, p.parent (leafV n k j) = intV n k i := by
  classical
  simp only [decompLeafMap]; split_ifs with h
  · exact iff_of_false (by simp) fun ⟨i, _, hpar⟩ ↦ intV_ne_zero i (hpar.symm.trans h)
  · have hlt := p.parent_internal (leafV n k j) (leafV_ne_zero j)
    have hpos := Nat.pos_of_ne_zero fun h0 ↦ h (Fin.ext h0)
    let i₀ : Fin n := ⟨(p.parent (leafV n k j)).1 - 1, by omega⟩
    have hi₀ : p.parent (leafV n k j) = intV n k i₀ := Fin.ext (by simp [intV, i₀]; omega)
    simp only [Option.some.injEq, Subtype.ext_iff]; constructor
    · intro hp; exact ⟨i₀, hp ▸ (decompPartition p).mem_part (Finset.mem_univ i₀), hi₀⟩
    · rintro ⟨i, hiB, hpar⟩; have hi_eq : i₀ = i := intV_inj (hi₀.symm.trans hpar)
      change (decompPartition p).part i₀ = B.1
      rw [hi_eq]; exact (decompPartition p).part_eq_of_mem B.2 hiB

private lemma orderIsoOfFin_zero_eq_min' {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty) :
    (B.orderIsoOfFin rfl ⟨0, hB.card_pos⟩).1 = B.min' hB := by
  symm; refine (Finset.min'_eq_iff B hB _).mpr ⟨(B.orderIsoOfFin rfl ⟨0, hB.card_pos⟩).2, ?_⟩
  intro x hx
  have hle : B.orderIsoOfFin rfl ⟨0, hB.card_pos⟩ ≤
      B.orderIsoOfFin rfl ((B.orderIsoOfFin rfl).symm ⟨x, hx⟩) :=
    (B.orderIsoOfFin rfl).map_rel_iff.mpr
      (Fin.mk_le_mk.mpr (Nat.zero_le ((B.orderIsoOfFin rfl).symm ⟨x, hx⟩).1))
  rwa [OrderIso.apply_symm_apply] at hle
private lemma orderIsoOfFin_symm_min'_eq_zero {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty) :
    (B.orderIsoOfFin rfl).symm ⟨B.min' hB, Finset.min'_mem B hB⟩ = ⟨0, hB.card_pos⟩ := by
  apply (B.orderIsoOfFin rfl).injective; ext
  rw [OrderIso.apply_symm_apply, orderIsoOfFin_zero_eq_min' B hB]

private def embedPart {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k))
    (u : Fin (B.card + L.card)) : Fin (n + 1 + k) :=
  if hu : u.1 < B.card then intV n k (B.orderIsoOfFin rfl ⟨u.1, hu⟩).1
  else leafV n k (L.orderIsoOfFin rfl ⟨u.1 - B.card, by omega⟩).1
private lemma embedPart_strictMono {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k)) :
    StrictMono (embedPart B L) := by
  intro u₁ u₂ hu; dsimp only [embedPart]; split_ifs with h1 h2 h2
  · simp only [intV, Fin.lt_def, Nat.add_lt_add_iff_right]
    exact (B.orderIsoOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hu)
  · exact intV_lt_leafV _ _
  · exfalso; have : u₁.1 < u₂.1 := hu; omega
  · simp only [leafV, Fin.lt_def, Nat.add_lt_add_iff_left]
    exact (L.orderIsoOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by have : u₁.1 < u₂.1 := hu; omega))
private lemma embedPart_ne_zero {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k))
    (u : Fin (B.card + L.card)) : embedPart B L u ≠ ⟨0, by omega⟩ := by
  dsimp only [embedPart]; split_ifs; exacts [intV_ne_zero _, leafV_ne_zero _]
private lemma embedPart_eq_congr_val {n k : ℕ} {B : Finset (Fin n)} {L₁ L₂ : Finset (Fin k)}
    (hL : L₁ = L₂) {u₁ : Fin (B.card + L₁.card)} {u₂ : Fin (B.card + L₂.card)}
    (h : embedPart B L₁ u₁ = embedPart B L₂ u₂) : u₁.1 = u₂.1 := by
  subst hL; exact congrArg Fin.val ((embedPart_strictMono B L₁).injective h)

private def projInt {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k)) (i : Fin n) (hi : i ∈ B) :
    Fin (B.card + L.card) :=
  ⟨((B.orderIsoOfFin rfl).symm ⟨i, hi⟩).1,
    Nat.lt_add_right L.card ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩).2⟩
private lemma projInt_lt_card {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k))
    (i : Fin n) (hi : i ∈ B) : (projInt B L i hi).1 < B.card :=
  ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩).2
private lemma embedPart_projInt {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k))
    (i : Fin n) (hi : i ∈ B) : embedPart B L (projInt B L i hi) = intV n k i := by
  simp only [embedPart, projInt, ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩).2, ↓reduceDIte,
    Fin.eta, OrderIso.apply_symm_apply]
private lemma projInt_orderIso {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k))
    (x : Fin B.card) : projInt B L (B.orderIsoOfFin rfl x).1 (B.orderIsoOfFin rfl x).2 =
      ⟨x.1, Nat.lt_add_right L.card x.2⟩ := by
  apply Fin.ext; dsimp only [projInt]
  exact congrArg Fin.val ((B.orderIsoOfFin rfl).symm_apply_apply x)

private def projLeaf {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k)) (j : Fin k) (hj : j ∈ L) :
    Fin (B.card + L.card) :=
  ⟨B.card + ((L.orderIsoOfFin rfl).symm ⟨j, hj⟩).1,
    Nat.add_lt_add_left ((L.orderIsoOfFin rfl).symm ⟨j, hj⟩).2 B.card⟩
private lemma embedPart_projLeaf {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k))
    (j : Fin k) (hj : j ∈ L) : embedPart B L (projLeaf B L j hj) = leafV n k j := by
  simp only [embedPart, projLeaf,
    show ¬B.card + ((L.orderIsoOfFin rfl).symm ⟨j, hj⟩).1 < B.card by omega,
    ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, OrderIso.apply_symm_apply]
private lemma projLeaf_ne_zero {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k))
    (hB : B.Nonempty) (j : Fin k) (hj : j ∈ L) :
    projLeaf B L j hj ≠ ⟨0, Nat.add_pos_left hB.card_pos L.card⟩ := fun h ↦ by
  have := congrArg Fin.val h; simp only [projLeaf] at this; have := hB.card_pos; omega
private lemma projInt_eq_zero_iff {n k : ℕ} (B : Finset (Fin n)) (L : Finset (Fin k))
    (hB : B.Nonempty) {i : Fin n} (hi : i ∈ B) :
    projInt B L i hi = ⟨0, Nat.add_pos_left hB.card_pos L.card⟩ ↔ i = B.min' hB := by
  constructor
  · intro h
    have h1 : (B.orderIsoOfFin rfl).symm ⟨i, hi⟩ = ⟨0, hB.card_pos⟩ :=
      Fin.ext (by simpa [projInt] using congrArg Fin.val h)
    simpa only [OrderIso.apply_symm_apply, orderIsoOfFin_zero_eq_min' B hB] using
      congrArg (fun x ↦ (B.orderIsoOfFin rfl x).1) h1
  · rintro rfl; apply Fin.ext
    simpa [projInt] using congrArg Fin.val (orderIsoOfFin_symm_min'_eq_zero B hB)
private lemma embedPart_leafV_congr {n k : ℕ} (B : Finset (Fin n)) {L₁ L₂ : Finset (Fin k)}
    (hL : L₁ = L₂) (u : Fin (B.card + L₁.card)) (hu : ¬u.1 < B.card) :
    let j := (L₁.orderIsoOfFin rfl ⟨u.1 - B.card, by omega⟩).1
    ∃ hj₂ : j ∈ L₂, embedPart B L₁ u = leafV n k j ∧ projLeaf B L₂ j hj₂ = ⟨u.1, hL ▸ u.2⟩ := by
  subst hL; refine ⟨(L₁.orderIsoOfFin rfl _).2, by simp [embedPart, hu], Fin.ext ?_⟩
  dsimp only [projLeaf]
  rw [congrArg Fin.val ((L₁.orderIsoOfFin rfl).symm_apply_apply ⟨u.1 - B.card, by omega⟩)]
  dsimp only; omega

private lemma decomp_child_in_B {n k : ℕ} (p : ValidParentMap (n + 1) k)
    (B : (decompPartition p).parts) {i : Fin n} (hi : i ∈ B.1)
    {w : Fin (n + 1 + k)} (hw0 : w ≠ ⟨0, by omega⟩) (hpw : p.parent w = intV n k i) :
    (∃ i' ∈ B.1, i' ≠ B.1.min' ((decompPartition p).nonempty_of_mem_parts B.2) ∧
        w = intV n k i') ∨
      (∃ j : Fin k, decompLeafMap p j = some B ∧ w = leafV n k j) := by
  have hB := (decompPartition p).nonempty_of_mem_parts B.2; by_cases hwn : w.1 < n + 1
  · obtain ⟨i', rfl⟩ := eq_intV_of_lt_succ hw0 hwn
    have hrb : rootBranch (by omega) p.parent p.parent_lt (intV n k i') =
        intV n k (B.1.min' hB) := by
      rw [rootBranch_of_parent_ne (by omega) p.parent p.parent_lt hw0 (hpw ▸ intV_ne_zero i), hpw]
      exact rootBranch_eq_intV_min' p B.2 hi
    have hi'_mem : i' ∈ B.1 := by
      rw [← (decompPartition p).part_eq_of_mem B.2 hi, mem_decompPartition_part_iff, hrb,
        rootBranch_eq_intV_min' p B.2 hi]
    have hi'_ne : i' ≠ B.1.min' hB := fun heq ↦ by
      have h0 := parent_intV_min'_eq_zero p B.2; rw [← heq, hpw] at h0; exact intV_ne_zero i h0
    exact Or.inl ⟨i', hi'_mem, hi'_ne, rfl⟩
  · obtain ⟨j, rfl⟩ := eq_leafV_of_succ_le (Nat.not_lt.mp hwn)
    exact Or.inr ⟨j, (decompLeafMap_eq_some_iff p j B).mpr ⟨i, hi, hpw⟩, rfl⟩

private abbrev leafSet {n k : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    (g : Fin k → Option P.parts) (B : P.parts) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k ↦ g j = some B

private lemma decompSub_pos_b {n k : ℕ} (p : ValidParentMap (n + 1) k)
    (B : (decompPartition p).parts) : 0 < (leafSet (decompLeafMap p) B).card := by
  have hB := (decompPartition p).nonempty_of_mem_parts B.2; let imax := B.1.max' hB
  obtain ⟨w, hw0, hpw⟩ := p.internal_has_child (intV n k imax) (by simp [intV])
  rcases decomp_child_in_B p B (Finset.max'_mem B.1 hB) hw0 hpw with
    ⟨i', hi', _, rfl⟩ | ⟨j, hj, _⟩
  · have hlt : (intV n k imax).1 < (intV n k i').1 := by rw [← hpw]; exact p.parent_lt _ hw0
    simp only [intV] at hlt
    exact absurd (Finset.le_max' B.1 i' hi') (not_le_of_gt (Fin.lt_def.mpr (by omega)))
  · exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

private lemma decompSub_parent_in_B {n k : ℕ} (p : ValidParentMap (n + 1) k)
    (B : (decompPartition p).parts)
    (u : Fin (B.1.card + (leafSet (decompLeafMap p) B).card))
    (hu : u ≠ ⟨0, Nat.add_pos_left ((decompPartition p).nonempty_of_mem_parts B.2).card_pos _⟩) :
    ∃ i' : Fin n, i' ∈ B.1 ∧
      p.parent (embedPart B.1 (leafSet (decompLeafMap p) B) u) = intV n k i' := by
  have hB := (decompPartition p).nonempty_of_mem_parts B.2
  dsimp only [embedPart]; split_ifs with huc
  · let i := (B.1.orderIsoOfFin rfl ⟨u.1, huc⟩).1
    have hi := (B.1.orderIsoOfFin rfl ⟨u.1, huc⟩).2
    have hne_min : i ≠ B.1.min' hB := fun heq ↦ hu <| Fin.ext <| by
      have h1 : u.1 = ((B.1.orderIsoOfFin rfl).symm ⟨i, hi⟩).1 :=
        (congrArg Fin.val ((B.1.orderIsoOfFin rfl).symm_apply_apply ⟨u.1, huc⟩)).symm
      rw [h1]; simp [heq, orderIsoOfFin_symm_min'_eq_zero B.1 hB]
    have hpar0 : p.parent (intV n k i) ≠ ⟨0, by omega⟩ := fun h0 ↦ hne_min <| by
      have hrb := rootBranch_eq_intV_min' p B.2 hi
      rw [rootBranch_of_parent_zero (by omega) p.parent p.parent_lt (intV_ne_zero i) h0] at hrb
      exact intV_inj hrb
    obtain ⟨i', hi'⟩ := eq_intV_of_lt_succ hpar0 (p.parent_internal _ (intV_ne_zero i))
    have hrb' : rootBranch (by omega) p.parent p.parent_lt (intV n k i') =
        intV n k (B.1.min' hB) := by
      rw [hi', ← rootBranch_of_parent_ne (by omega) p.parent p.parent_lt (intV_ne_zero i) hpar0]
      exact rootBranch_eq_intV_min' p B.2 hi
    exact ⟨i', by rw [← (decompPartition p).part_eq_of_mem B.2 hi, mem_decompPartition_part_iff,
      hrb', rootBranch_eq_intV_min' p B.2 hi], hi'.symm⟩
  · have hu_lt : u.1 < B.1.card + (leafSet (decompLeafMap p) B).card := u.2
    have hj := ((leafSet (decompLeafMap p) B).orderIsoOfFin rfl ⟨u.1 - B.1.card, by omega⟩).2
    rw [Finset.mem_filter, decompLeafMap_eq_some_iff] at hj; exact hj.2

private noncomputable def decompSubParentMap {n k : ℕ} (p : ValidParentMap (n + 1) k)
    (B : (decompPartition p).parts) :
    ValidParentMap B.1.card (leafSet (decompLeafMap p) B).card :=
  let L := leafSet (decompLeafMap p) B
  have hB := (decompPartition p).nonempty_of_mem_parts B.2
  { pos_a := hB.card_pos, pos_b := decompSub_pos_b p B
    parent := fun u ↦
      if hu : u = ⟨0, Nat.add_pos_left hB.card_pos L.card⟩ then
        ⟨0, Nat.add_pos_left hB.card_pos L.card⟩
      else projInt B.1 L (decompSub_parent_in_B p B u hu).choose
        (decompSub_parent_in_B p B u hu).choose_spec.1
    parent_zero := dite_eq_left rfl
    parent_lt := fun u hu ↦ by
      rw [dite_eq_right hu, ← (embedPart_strictMono B.1 L).lt_iff_lt, embedPart_projInt,
        ← (decompSub_parent_in_B p B u hu).choose_spec.2]
      exact p.parent_lt _ (embedPart_ne_zero B.1 L u)
    parent_internal := fun u hu ↦ by rw [dite_eq_right hu]; exact projInt_lt_card B.1 L _ _
    internal_has_child := fun u hu ↦ by
      let i := (B.1.orderIsoOfFin rfl ⟨u.1, hu⟩).1
      have hi := (B.1.orderIsoOfFin rfl ⟨u.1, hu⟩).2
      have h_emb : embedPart B.1 L u = intV n k i := by simp [embedPart, hu, i]
      obtain ⟨w, hw0, hpw⟩ := p.internal_has_child (intV n k i) (by simp [intV])
      rcases decomp_child_in_B p B hi hw0 hpw with ⟨i', hi', hi'_ne, rfl⟩ | ⟨j, hj, rfl⟩
      · let w' := projInt B.1 L i' hi'
        have hw'0 := mt (projInt_eq_zero_iff B.1 L hB hi').mp hi'_ne; refine ⟨w', hw'0, ?_⟩
        rw [dite_eq_right hw'0]; apply (embedPart_strictMono B.1 L).injective
        rw [embedPart_projInt, h_emb, ← (decompSub_parent_in_B p B w' hw'0).choose_spec.2,
          embedPart_projInt, hpw]
      · have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        let w' := projLeaf B.1 L j hjL; have hw'0 := projLeaf_ne_zero B.1 L hB j hjL
        refine ⟨w', hw'0, ?_⟩
        rw [dite_eq_right hw'0]; apply (embedPart_strictMono B.1 L).injective
        rw [embedPart_projInt, h_emb, ← (decompSub_parent_in_B p B w' hw'0).choose_spec.2,
          embedPart_projLeaf, hpw] }

private lemma decompSubParentMap_embed {n k : ℕ} (p : ValidParentMap (n + 1) k)
    (B : (decompPartition p).parts)
    {u : Fin (B.1.card + (leafSet (decompLeafMap p) B).card)}
    (hu : u ≠ ⟨0, Nat.add_pos_left ((decompPartition p).nonempty_of_mem_parts B.2).card_pos _⟩) :
    embedPart B.1 (leafSet (decompLeafMap p) B) ((decompSubParentMap p B).parent u) =
      p.parent (embedPart B.1 (leafSet (decompLeafMap p) B) u) := by
  dsimp only [decompSubParentMap]; rw [dite_eq_right hu, embedPart_projInt]
  exact (decompSub_parent_in_B p B u hu).choose_spec.2.symm

/-- Root-deletion decomposition type for `T_{n+1, k}`: a partition `P` of the `n` non-root
internal nodes, a map `g : Fin k → Option P.parts` routing leaves to `0` (`none`) or to a
subtree (`some B`), and a tree `T_B ∈ T_{|B|, |g⁻¹(B)|}` for each block `B ∈ P`. -/
abbrev TnkDecomp (n k : ℕ) : Type :=
  (P : Finpartition (Finset.univ : Finset (Fin n))) ×
    (g : Fin k → Option P.parts) ×
      (∀ B : P.parts, Tnk B.1.card (Finset.univ.filter fun j : Fin k ↦ g j = some B).card)

private abbrev ParentDecomp (n k : ℕ) : Type :=
  (P : Finpartition (Finset.univ : Finset (Fin n))) ×
    (g : Fin k → Option P.parts) × (∀ B : P.parts, ValidParentMap B.1.card (leafSet g B).card)

private lemma parentDecomp_ext {n k : ℕ}
    {P₁ P₂ : Finpartition (Finset.univ : Finset (Fin n))} (hP : P₁ = P₂)
    {g₁ : Fin k → Option P₁.parts} {g₂ : Fin k → Option P₂.parts}
    (hg : ∀ j : Fin k, (g₁ j).map Subtype.val = (g₂ j).map Subtype.val)
    {T₁ : ∀ B : P₁.parts, ValidParentMap B.1.card (leafSet g₁ B).card}
    {T₂ : ∀ B : P₂.parts, ValidParentMap B.1.card (leafSet g₂ B).card}
    (hT : ∀ (B : Finset (Fin n)) (h1 : B ∈ P₁.parts) (h2 : B ∈ P₂.parts)
      (hL : (leafSet g₁ ⟨B, h1⟩).card = (leafSet g₂ ⟨B, h2⟩).card)
      (u : Fin (B.card + (leafSet g₁ ⟨B, h1⟩).card)),
      ((T₁ ⟨B, h1⟩).parent u).1 = ((T₂ ⟨B, h2⟩).parent ⟨u.1, by rw [← hL]; exact u.2⟩).1) :
    (⟨P₁, g₁, T₁⟩ : ParentDecomp n k) = ⟨P₂, g₂, T₂⟩ := by
  subst hP; have hg_eq : g₁ = g₂ := funext fun j ↦ Option.map_injective Subtype.coe_injective (hg j)
  subst hg_eq
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (funext fun ⟨B, hB⟩ ↦ ?_))))
  apply ValidParentMap.ext; ext u; exact hT B hB hB rfl u

private noncomputable def decompParIntAux {n k : ℕ} (d : ParentDecomp n k)
    (B : d.1.parts) (i : Fin n) (hi : i ∈ B.1) : Fin (n + 1 + k) :=
  if i = B.1.min' (d.1.nonempty_of_mem_parts B.2) then ⟨0, by omega⟩
  else embedPart B.1 (leafSet d.2.1 B) ((d.2.2 B).parent (projInt B.1 _ i hi))

private noncomputable def decompParLeaf {n k : ℕ} (d : ParentDecomp n k) (j : Fin k) :
    Fin (n + 1 + k) := match hj : d.2.1 j with
  | none => ⟨0, by omega⟩
  | some B => embedPart B.1 (leafSet d.2.1 B)
      ((d.2.2 B).parent (projLeaf B.1 _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))

private noncomputable def decompPar {n k : ℕ} (d : ParentDecomp n k) (v : Fin (n + 1 + k)) :
    Fin (n + 1 + k) :=
  if hv : v = ⟨0, by omega⟩ then ⟨0, by omega⟩
  else if hvn : v.1 < n + 1 then
    have hv0 : 0 < v.1 := Nat.pos_of_ne_zero fun h ↦ hv (Fin.ext h)
    let i : Fin n := ⟨v.1 - 1, by omega⟩
    decompParIntAux d ⟨d.1.part i, d.1.part_mem.mpr (Finset.mem_univ i)⟩ i
      (d.1.mem_part (Finset.mem_univ i))
  else decompParLeaf d ⟨v.1 - (n + 1), by omega⟩

private lemma decompPar_intV {n k : ℕ} (d : ParentDecomp n k) (B : d.1.parts)
    {i : Fin n} (hi : i ∈ B.1) :
    decompPar d (intV n k i) =
      if i = B.1.min' (d.1.nonempty_of_mem_parts B.2) then ⟨0, by omega⟩
      else embedPart B.1 (leafSet d.2.1 B) ((d.2.2 B).parent (projInt B.1 _ i hi)) := by
  dsimp only [decompPar]; rw [dite_eq_right (intV_ne_zero i), dite_eq_left (by simp [intV])]
  have hi_eq : (⟨(intV n k i).1 - 1, by simp [intV]⟩ : Fin n) = i := Fin.ext (by simp [intV])
  have hcongr : ∀ {i₁ : Fin n} (B₁ : d.1.parts) (hi₁ : i₁ ∈ B₁.1), i₁ = i → B₁ = B →
      decompParIntAux d B₁ i₁ hi₁ = decompParIntAux d B i hi := by rintro _ _ _ rfl rfl; rfl
  exact hcongr _ _ hi_eq (Subtype.ext (d.1.part_eq_of_mem B.2 hi))
private lemma decompPar_leafV {n k : ℕ} (d : ParentDecomp n k) (j : Fin k) :
    decompPar d (leafV n k j) = decompParLeaf d j := by
  dsimp only [decompPar]
  rw [dite_eq_right (leafV_ne_zero j), dite_eq_right (by simp [leafV]; omega)]
  exact congrArg _ (Fin.ext (by simp [leafV]))
private lemma decompPar_leafV_none {n k : ℕ} (d : ParentDecomp n k) {j : Fin k}
    (hj : d.2.1 j = none) : decompPar d (leafV n k j) = ⟨0, by omega⟩ := by
  rw [decompPar_leafV]; dsimp only [decompParLeaf]; split <;> simp_all
private lemma decompPar_leafV_some {n k : ℕ} (d : ParentDecomp n k) {j : Fin k}
    (B : d.1.parts) (hj : d.2.1 j = some B) :
    decompPar d (leafV n k j) =
      embedPart B.1 (leafSet d.2.1 B)
        ((d.2.2 B).parent (projLeaf B.1 _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))) := by
  rw [decompPar_leafV]; dsimp only [decompParLeaf]; split
  · rename_i hnone; simp [hj] at hnone
  · rename_i B' hsome; obtain rfl : B' = B := Option.some.inj (hsome.symm.trans hj); rfl

private lemma decompPar_lt_and_internal {n k : ℕ} (d : ParentDecomp n k)
    (v : Fin (n + 1 + k)) (hv : v ≠ ⟨0, by omega⟩) :
    decompPar d v < v ∧ (decompPar d v).1 < n + 1 := by
  by_cases hvn : v.1 < n + 1
  · obtain ⟨i, rfl⟩ := eq_intV_of_lt_succ hv hvn
    let B : d.1.parts := ⟨d.1.part i, d.1.part_mem.mpr (Finset.mem_univ i)⟩
    have hiB := d.1.mem_part (Finset.mem_univ i)
    rw [decompPar_intV d B hiB]; split_ifs with hmin
    · exact ⟨Fin.mk_lt_mk.mpr (by simp), by simp⟩
    · have hu0 := mt (projInt_eq_zero_iff B.1 (leafSet d.2.1 B)
        (d.1.nonempty_of_mem_parts B.2) hiB).mp hmin
      have hint := (d.2.2 B).parent_internal _ hu0; refine ⟨?_, ?_⟩
      · conv_rhs => rw [← embedPart_projInt B.1 (leafSet d.2.1 B) i hiB]
        exact embedPart_strictMono B.1 _ ((d.2.2 B).parent_lt _ hu0)
      · dsimp only [leafSet] at hint; simp only [embedPart, hint, ↓reduceDIte, intV]; omega
  · obtain ⟨j, rfl⟩ := eq_leafV_of_succ_le (Nat.not_lt.mp hvn)
    cases hj : d.2.1 j with
    | none => rw [decompPar_leafV_none d hj]; exact ⟨Fin.mk_lt_mk.mpr (by simp), by simp⟩
    | some B =>
      rw [decompPar_leafV_some d B hj]
      have hjL : j ∈ leafSet d.2.1 B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hu0 := projLeaf_ne_zero B.1 (leafSet d.2.1 B) (d.1.nonempty_of_mem_parts B.2) j hjL
      have hint := (d.2.2 B).parent_internal _ hu0; refine ⟨?_, ?_⟩
      · conv_rhs => rw [← embedPart_projLeaf B.1 (leafSet d.2.1 B) j hjL]
        exact embedPart_strictMono B.1 _ ((d.2.2 B).parent_lt _ hu0)
      · dsimp only [leafSet] at hint; simp only [embedPart, hint, ↓reduceDIte, intV]; omega

private noncomputable def decompToValidParentMap {n k : ℕ} (hk : 0 < k) (d : ParentDecomp n k) :
    ValidParentMap (n + 1) k where
  pos_a := Nat.succ_pos n
  pos_b := hk
  parent := decompPar d
  parent_zero := by simp [decompPar]
  parent_lt := fun v hv ↦ (decompPar_lt_and_internal d v hv).1
  parent_internal := fun v hv ↦ (decompPar_lt_and_internal d v hv).2
  internal_has_child := fun v hv ↦ by
    by_cases hv0 : v = ⟨0, by omega⟩
    · rw [hv0]; by_cases hn : n = 0
      · subst hn; let j0 : Fin k := ⟨0, hk⟩
        have hj_none : d.2.1 j0 = none := by
          cases hg0 : d.2.1 j0 with
          | none => rfl
          | some B => obtain ⟨x, _⟩ := d.1.nonempty_of_mem_parts B.2; exact Fin.elim0 x
        exact ⟨leafV 0 k j0, leafV_ne_zero j0, decompPar_leafV_none d hj_none⟩
      · have hn_pos := Nat.pos_of_ne_zero hn
        let B0 : d.1.parts := ⟨d.1.part ⟨0, hn_pos⟩, d.1.part_mem.mpr (Finset.mem_univ _)⟩
        let r0 := B0.1.min' (d.1.nonempty_of_mem_parts B0.2)
        exact ⟨intV n k r0, intV_ne_zero r0, by
          rw [decompPar_intV d B0 (Finset.min'_mem B0.1 (d.1.nonempty_of_mem_parts B0.2)),
            ite_eq_left rfl]⟩
    · obtain ⟨i, rfl⟩ := eq_intV_of_lt_succ hv0 hv
      let B : d.1.parts := ⟨d.1.part i, d.1.part_mem.mpr (Finset.mem_univ i)⟩
      obtain ⟨w, hw0, hpw⟩ := (d.2.2 B).internal_has_child
        (projInt B.1 (leafSet d.2.1 B) i (d.1.mem_part (Finset.mem_univ i)))
        (projInt_lt_card B.1 _ i _)
      refine ⟨embedPart B.1 (leafSet d.2.1 B) w, embedPart_ne_zero B.1 _ w, ?_⟩
      by_cases hw_int : w.1 < B.1.card
      · let i' := (B.1.orderIsoOfFin rfl ⟨w.1, hw_int⟩).1
        have hi' := (B.1.orderIsoOfFin rfl ⟨w.1, hw_int⟩).2
        have hw_proj : projInt B.1 (leafSet d.2.1 B) i' hi' = w :=
          (projInt_orderIso B.1 (leafSet d.2.1 B) ⟨w.1, hw_int⟩).trans (Fin.ext rfl)
        have hi'_ne := mt (projInt_eq_zero_iff B.1 _ (d.1.nonempty_of_mem_parts B.2) hi').mpr
          (hw_proj.symm ▸ hw0)
        rw [show embedPart B.1 _ w = intV n k i' by simp [embedPart, hw_int, i'],
          decompPar_intV d B hi', ite_eq_right hi'_ne, hw_proj, hpw, embedPart_projInt]
      · have hw_lt : w.1 < B.1.card + (leafSet d.2.1 B).card := w.2
        let j := ((leafSet d.2.1 B).orderIsoOfFin rfl ⟨w.1 - B.1.card, by omega⟩).1
        have hjL :=
          ((leafSet d.2.1 B).orderIsoOfFin rfl ⟨w.1 - B.1.card, by omega⟩).2
        have hw_proj : projLeaf B.1 (leafSet d.2.1 B) j hjL = w := Fin.ext (by
          dsimp only [projLeaf]
          rw [congrArg Fin.val (((leafSet d.2.1 B).orderIsoOfFin rfl).symm_apply_apply _)]
          dsimp only; omega)
        rw [show embedPart B.1 _ w = leafV n k j by simp [embedPart, hw_int, j],
          decompPar_leafV_some d B (Finset.mem_filter.mp hjL).2, hw_proj, hpw, embedPart_projInt]

private lemma rootBranch_decompToValidParentMap {n k : ℕ} (hk : 0 < k) (d : ParentDecomp n k)
    (B : d.1.parts) {i : Fin n} (hi : i ∈ B.1) :
    rootBranch (by omega) (decompToValidParentMap hk d).parent
        (decompToValidParentMap hk d).parent_lt (intV n k i) =
      intV n k (B.1.min' (d.1.nonempty_of_mem_parts B.2)) := by
  let p := decompToValidParentMap hk d
  have hInd : ∀ m : ℕ, ∀ i ∈ B.1, i.1 = m →
      rootBranch (by omega) p.parent p.parent_lt (intV n k i) =
        intV n k (B.1.min' (d.1.nonempty_of_mem_parts B.2)) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      rintro i hi rfl
      by_cases hmin : i = B.1.min' (d.1.nonempty_of_mem_parts B.2)
      · have hp0 : p.parent (intV n k i) = ⟨0, by omega⟩ := by
          change decompPar d (intV n k i) = _; rw [decompPar_intV d B hi, ite_eq_left hmin]
        rw [rootBranch_of_parent_zero (by omega) p.parent p.parent_lt (intV_ne_zero i) hp0, hmin]
      · have hpar_eq : p.parent (intV n k i) =
            embedPart B.1 (leafSet d.2.1 B) ((d.2.2 B).parent (projInt B.1 _ i hi)) := by
          change decompPar d (intV n k i) = _; rw [decompPar_intV d B hi, ite_eq_right hmin]
        have hu0 := mt (projInt_eq_zero_iff B.1 (leafSet d.2.1 B)
          (d.1.nonempty_of_mem_parts B.2) hi).mp hmin
        have hint := (d.2.2 B).parent_internal _ hu0
        let i' := (B.1.orderIsoOfFin rfl ⟨((d.2.2 B).parent (projInt B.1 _ i hi)).1, hint⟩).1
        have hpar_intV : p.parent (intV n k i) = intV n k i' := by
          rw [hpar_eq]; simp [embedPart, hint, i']
        have hlt_v := p.parent_lt (intV n k i) (intV_ne_zero i)
        rw [hpar_intV, intV, intV, Fin.lt_def] at hlt_v
        rw [rootBranch_of_parent_ne (by omega) p.parent p.parent_lt (intV_ne_zero i)
          (hpar_intV ▸ intV_ne_zero i'), hpar_intV]
        exact ih i'.1 (by dsimp at hlt_v; omega) i' (B.1.orderIsoOfFin rfl _).2 rfl
  exact hInd i.1 i hi rfl

private lemma decompPartition_decompToValidParentMap {n k : ℕ} (hk : 0 < k)
    (d : ParentDecomp n k) : decompPartition (decompToValidParentMap hk d) = d.1 := by
  refine Finpartition.ext_of_part fun i _ ↦ ?_; ext i'; rw [mem_decompPartition_part_iff]
  let B : d.1.parts := ⟨d.1.part i, d.1.part_mem.mpr (Finset.mem_univ i)⟩
  let B' : d.1.parts := ⟨d.1.part i', d.1.part_mem.mpr (Finset.mem_univ i')⟩
  rw [rootBranch_decompToValidParentMap hk d B' (d.1.mem_part (Finset.mem_univ i')),
    rootBranch_decompToValidParentMap hk d B (d.1.mem_part (Finset.mem_univ i))]
  constructor
  · intro heq
    have hmem : B.1.min' (d.1.nonempty_of_mem_parts B.2) ∈ B'.1 := by
      rw [← intV_inj heq]; exact Finset.min'_mem B'.1 (d.1.nonempty_of_mem_parts B'.2)
    have hBeq := d.1.eq_of_mem_parts B'.2 B.2 hmem
      (Finset.min'_mem B.1 (d.1.nonempty_of_mem_parts B.2))
    change i' ∈ B.1; rw [← hBeq]; exact d.1.mem_part (Finset.mem_univ i')
  · intro hi'B; have hBeq : B'.1 = B.1 := d.1.part_eq_of_mem B.2 hi'B
    congr 1
    refine (Finset.min'_eq_iff B'.1 (d.1.nonempty_of_mem_parts B'.2)
      (B.1.min' (d.1.nonempty_of_mem_parts B.2))).mpr ⟨?_, fun x hx ↦ ?_⟩
    · rw [hBeq]; exact Finset.min'_mem B.1 (d.1.nonempty_of_mem_parts B.2)
    · rw [hBeq] at hx; exact Finset.min'_le B.1 x hx

private lemma decompLeafMap_decompToValidParentMap {n k : ℕ} (hk : 0 < k)
    (d : ParentDecomp n k) (j : Fin k) :
    (decompLeafMap (decompToValidParentMap hk d) j).map Subtype.val =
      (d.2.1 j).map Subtype.val := by
  let p := decompToValidParentMap hk d
  cases hj : d.2.1 j with
  | none => rw [(decompLeafMap_eq_none_iff p j).mpr (decompPar_leafV_none d hj)]; rfl
  | some B =>
    have hj_mem : j ∈ leafSet d.2.1 B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hpar := decompPar_leafV_some d B hj
    have hint := (d.2.2 B).parent_internal _
      (projLeaf_ne_zero B.1 _ (d.1.nonempty_of_mem_parts B.2) j hj_mem)
    let i' := (B.1.orderIsoOfFin rfl ⟨((d.2.2 B).parent _).1, hint⟩).1
    have hB1 : B.1 ∈ (decompPartition p).parts := by
      rw [decompPartition_decompToValidParentMap hk d]; exact B.2
    rw [(decompLeafMap_eq_some_iff p j ⟨B.1, hB1⟩).mpr
      ⟨i', (B.1.orderIsoOfFin rfl ⟨((d.2.2 B).parent _).1, hint⟩).2, by
        change decompPar d (leafV n k j) = _; rw [hpar]; simp [embedPart, hint, i']⟩]; rfl

private lemma option_subtype_eq_some_iff {α : Type*} {p₁ p₂ : α → Prop}
    {o₁ : Option {x // p₁ x}} {o₂ : Option {x // p₂ x}}
    (h : o₁.map Subtype.val = o₂.map Subtype.val) {x : α} (h1 : p₁ x) (h2 : p₂ x) :
    o₁ = some ⟨x, h1⟩ ↔ o₂ = some ⟨x, h2⟩ := by
  rcases o₁ with _ | a <;> rcases o₂ with _ | b <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at h ⊢
  constructor <;> intro ha <;> exact Subtype.ext (by
    first | exact h.symm.trans (congrArg Subtype.val ha)
          | exact h.trans (congrArg Subtype.val ha))

private lemma decompSub_right_inv_aux {n k : ℕ} (hk : 0 < k) (d : ParentDecomp n k)
    (B : Finset (Fin n)) (h1 : B ∈ (decompPartition (decompToValidParentMap hk d)).parts)
    (h2 : B ∈ d.1.parts)
    (hL : (leafSet (decompLeafMap (decompToValidParentMap hk d)) ⟨B, h1⟩).card =
      (leafSet d.2.1 ⟨B, h2⟩).card)
    (u : Fin (B.card + (leafSet (decompLeafMap (decompToValidParentMap hk d)) ⟨B, h1⟩).card)) :
    ((decompSubParentMap (decompToValidParentMap hk d) ⟨B, h1⟩).parent u).1 =
      ((d.2.2 ⟨B, h2⟩).parent ⟨u.1, by rw [← hL]; exact u.2⟩).1 := by
  let p := decompToValidParentMap hk d
  let L₁ := leafSet (decompLeafMap p) ⟨B, h1⟩; let L₂ := leafSet d.2.1 ⟨B, h2⟩
  by_cases hu0 : u.1 = 0
  · have h1z : ((decompSubParentMap p ⟨B, h1⟩).parent u).1 = 0 := by
      rw [show u = ⟨0, Nat.add_pos_left ((decompPartition p).nonempty_of_mem_parts h1).card_pos _⟩
        from Fin.ext hu0, ValidParentMap.parent_zero]
    have h2z : ((d.2.2 ⟨B, h2⟩).parent ⟨u.1, by rw [← hL]; exact u.2⟩).1 = 0 := by
      change ((d.2.2 ⟨B, h2⟩).parent ⟨u.1, hL ▸ u.2⟩).1 = 0
      rw [show (⟨u.1, hL ▸ u.2⟩ : Fin (B.card + L₂.card)) =
        ⟨0, Nat.add_pos_left (d.1.nonempty_of_mem_parts h2).card_pos _⟩ from Fin.ext hu0,
        ValidParentMap.parent_zero]
    exact h1z.trans h2z.symm
  · have hu_ne : u ≠ ⟨0, Nat.add_pos_left ((decompPartition p).nonempty_of_mem_parts h1).card_pos
        _⟩ := fun h ↦ hu0 (congrArg Fin.val h)
    have hu'_ne : (⟨u.1, hL ▸ u.2⟩ : Fin (B.card + L₂.card)) ≠
        ⟨0, Nat.add_pos_left (d.1.nonempty_of_mem_parts h2).card_pos _⟩ :=
      fun h ↦ hu0 (congrArg Fin.val h)
    have hL_eq : L₁ = L₂ := by
      ext j; simp only [L₁, L₂, leafSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact option_subtype_eq_some_iff (decompLeafMap_decompToValidParentMap hk d j) h1 h2
    refine embedPart_eq_congr_val hL_eq ?_
    rw [decompSubParentMap_embed p ⟨B, h1⟩ hu_ne]
    by_cases huc : u.1 < B.card
    · let i := (B.orderIsoOfFin rfl ⟨u.1, huc⟩).1; have hi := (B.orderIsoOfFin rfl ⟨u.1, huc⟩).2
      have hi_ne : i ≠ B.min' (d.1.nonempty_of_mem_parts h2) := fun hmin ↦ hu'_ne <| Fin.ext <| by
        have hs : u.1 = ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩).1 :=
          (congrArg Fin.val ((B.orderIsoOfFin rfl).symm_apply_apply ⟨u.1, huc⟩)).symm
        have hmin' : (⟨i, hi⟩ : B) =
            ⟨B.min' (d.1.nonempty_of_mem_parts h2), Finset.min'_mem B _⟩ := Subtype.ext hmin
        rw [hs, hmin', orderIsoOfFin_symm_min'_eq_zero B (d.1.nonempty_of_mem_parts h2)]
      have hu_proj := (projInt_orderIso B L₂ ⟨u.1, huc⟩).trans (Fin.ext rfl)
      change decompPar d (embedPart B L₁ u) = _
      rw [show embedPart B L₁ u = intV n k i by simp [embedPart, huc, i],
        decompPar_intV d ⟨B, h2⟩ hi, ite_eq_right hi_ne, hu_proj]
    · obtain ⟨hj₂, h_emb, hu_proj⟩ := embedPart_leafV_congr B hL_eq u huc
      change decompPar d (embedPart B L₁ u) = _
      rw [h_emb, decompPar_leafV_some d ⟨B, h2⟩ (Finset.mem_filter.mp hj₂).2, hu_proj]

private noncomputable def validParentMapSuccEquivDecomp (n k : ℕ) (hk : 0 < k) :
    ValidParentMap (n + 1) k ≃ ParentDecomp n k where
  toFun p := ⟨decompPartition p, decompLeafMap p, decompSubParentMap p⟩
  invFun d := decompToValidParentMap hk d
  left_inv p := by
    apply ValidParentMap.ext; funext v; change decompPar _ v = p.parent v
    by_cases hv0 : v = ⟨0, by omega⟩
    · subst hv0; exact p.parent_zero.symm
    · by_cases hvn : v.1 < n + 1
      · obtain ⟨i, rfl⟩ := eq_intV_of_lt_succ hv0 hvn
        let B : (decompPartition p).parts :=
          ⟨(decompPartition p).part i, (decompPartition p).part_mem.mpr (Finset.mem_univ i)⟩
        have hiB := (decompPartition p).mem_part (Finset.mem_univ i)
        rw [decompPar_intV _ B hiB]; split_ifs with hmin
        · have h0 := parent_intV_min'_eq_zero p B.2; rw [← hmin] at h0; exact h0.symm
        · have hu0 := mt (projInt_eq_zero_iff B.1 (leafSet (decompLeafMap p) B)
            ((decompPartition p).nonempty_of_mem_parts B.2) hiB).mp hmin
          rw [decompSubParentMap_embed p B hu0, embedPart_projInt]
      · obtain ⟨j, rfl⟩ := eq_leafV_of_succ_le (Nat.not_lt.mp hvn)
        cases hj : decompLeafMap p j with
        | none => rw [decompPar_leafV_none _ hj]; exact ((decompLeafMap_eq_none_iff p j).mp hj).symm
        | some B =>
          rw [decompPar_leafV_some _ B hj]
          have hjL : j ∈ leafSet (decompLeafMap p) B :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hu0 := projLeaf_ne_zero B.1 _ ((decompPartition p).nonempty_of_mem_parts B.2) j hjL
          rw [decompSubParentMap_embed p B hu0, embedPart_projLeaf]
  right_inv d :=
    parentDecomp_ext (decompPartition_decompToValidParentMap hk d)
      (decompLeafMap_decompToValidParentMap hk d) (decompSub_right_inv_aux hk d)

/-- Root-deletion equivalence for `T_{n+1, k}` (`k ≥ 1`). -/
noncomputable def tnkSuccEquivDecomp (n k : ℕ) (hk : 0 < k) : Tnk (n + 1) k ≃ TnkDecomp n k :=
  (tnkEquivValidParentMap (n + 1) k).trans
    ((validParentMapSuccEquivDecomp n k hk).trans
      (Equiv.sigmaCongrRight fun _ ↦ Equiv.sigmaCongrRight fun _ ↦
        Equiv.piCongrRight fun B ↦ (tnkEquivValidParentMap B.1.card _).symm))

private lemma card_tnkSucc_eq_sum_finpartition (n k : ℕ) (hk : 0 < k) :
    (Fintype.card (Tnk (n + 1) k) : ℚ) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)), ∑ g : Fin k → Option P.parts,
        ∏ B : P.parts, (Fintype.card (Tnk B.1.card (leafSet g B).card) : ℚ) := by
  have hcard : Fintype.card (Tnk (n + 1) k) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)), ∑ g : Fin k → Option P.parts,
        ∏ B : P.parts, Fintype.card (Tnk B.1.card (leafSet g B).card) := by
    rw [Fintype.card_congr (tnkSuccEquivDecomp n k hk), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Fintype.card_sigma]; exact Finset.sum_congr rfl fun g _ ↦ Fintype.card_pi
  exact_mod_cast hcard

/-! ### Doubly exponential generating function `T(x, y)` and Theorem 12 -/

/-- Univariate exponential generating series `T_n(y) = ∑_{k ≥ 1} |T_{n,k}| y^k / k!`. -/
noncomputable def tnkYSeries (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.egf fun k ↦ (Fintype.card (Tnk n k) : ℚ)

/-- Definitional unfolding of `tnkYSeries`. -/
theorem tnkYSeries_def (n : ℕ) :
    tnkYSeries n = PowerSeries.egf fun k ↦ (Fintype.card (Tnk n k) : ℚ) := by rfl

/-- Coefficient `[y^k] T_n(y) = |T_{n,k}| / k!`. -/
@[simp] theorem coeff_tnkYSeries (n k : ℕ) :
    PowerSeries.coeff k (tnkYSeries n) = (1 / (k.factorial : ℚ)) * (Fintype.card (Tnk n k) : ℚ) :=
  PowerSeries.coeff_egf k _

@[simp] theorem tnkYSeries_zero : tnkYSeries 0 = 0 := by
  have h0 : (fun k ↦ (Fintype.card (Tnk 0 k) : ℚ)) = 0 :=
    funext fun k ↦ by have : IsEmpty (Tnk 0 k) := isEmpty_tnk_of_zero_left k; simp
  rw [tnkYSeries_def, h0, PowerSeries.egf_zero]

@[simp] theorem constantCoeff_tnkYSeries (n : ℕ) :
    PowerSeries.constantCoeff (tnkYSeries n) = 0 := by
  have : IsEmpty (Tnk n 0) := isEmpty_tnk_of_zero_right n
  rw [tnkYSeries_def, PowerSeries.constantCoeff_egf]; simp

private lemma tnkYSeries_one : tnkYSeries 1 = PowerSeries.exp ℚ - 1 := by
  ext k; cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tnkYSeries, map_sub,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
      PowerSeries.constantCoeff_one, sub_self]
  | succ k =>
    rw [coeff_tnkYSeries, card_tnk_one_left (Nat.succ_pos k), Nat.cast_one, mul_one, map_sub,
      PowerSeries.coeff_exp, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), sub_zero]
    simp

/-- Doubly exponential generating function
`T(x, y) = ∑_{n, k ≥ 1} |T_{n,k}| x^n y^k / (n! k!)` in `(ℚ⟦X⟧)⟦X⟧`. -/
noncomputable def tnkDoublyEGF : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.egf tnkYSeries

/-- Definitional unfolding of `tnkDoublyEGF`. -/
theorem tnkDoublyEGF_def : tnkDoublyEGF = PowerSeries.egf tnkYSeries := by rfl

/-- Coefficient `[x^n] T(x, y) = (1 / n!) • T_n(y)`. -/
@[simp] theorem coeff_tnkDoublyEGF (n : ℕ) :
    PowerSeries.coeff n tnkDoublyEGF =
      algebraMap ℚ (ℚ⟦X⟧) (1 / (n.factorial : ℚ)) * tnkYSeries n :=
  PowerSeries.coeff_egf n tnkYSeries

/-- Initial value `T(0, y) = 0`. -/
@[simp] theorem constantCoeff_tnkDoublyEGF : PowerSeries.constantCoeff tnkDoublyEGF = 0 := by
  rw [tnkDoublyEGF_def, PowerSeries.constantCoeff_egf, tnkYSeries_zero]

private lemma sum_antidiagonal_choose_eq_sum_powerset {α : Type*} [DecidableEq α]
    (A : Finset α) (f g : ℕ → ℚ) :
    ∑ ij ∈ Finset.antidiagonal A.card, (A.card.choose ij.1 : ℚ) * f ij.1 * g ij.2 =
      ∑ S ∈ A.powerset, f (A \ S).card * g S.card := by
  have hfib : ∑ S ∈ A.powerset, f (A \ S).card * g S.card =
      ∑ m ∈ Finset.range (A.card + 1),
        ∑ S ∈ A.powerset.filter (fun S ↦ S.card = m), f (A \ S).card * g S.card := by
    symm; exact Finset.sum_fiberwise_of_maps_to (fun S hS ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS)))) _
  rw [hfib, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ (A.card.choose x : ℚ) * f x * g y) A.card, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hcongr : ∑ S ∈ A.powerset.filter (fun S ↦ S.card = m), f (A \ S).card * g S.card =
      ∑ _S ∈ A.powersetCard m, f (A.card - m) * g m := by
    rw [Finset.powersetCard_eq_filter]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_filter] at hS
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS.1), hS.2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    show A.card.succ - 1 - m = A.card - m by omega,
    show A.card - (A.card - m) = m by omega, Nat.choose_symm hm_le]; ring

private def insertOptionEquiv {ι : Type*} [DecidableEq ι] {b : ι} {s : Finset ι}
    (hb : b ∉ s) (k : ℕ) :
    ((g : Fin k → Option ↥s) × ↥((Finset.univ.filter fun j ↦ g j = none).powerset)) ≃
      (Fin k → Option ↥(insert b s)) where
  toFun p j := if j ∈ p.2.1 then some ⟨b, Finset.mem_insert_self b s⟩
    else (p.1 j).map fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  invFun G :=
    Sigma.mk (fun j ↦ match G j with
      | none => none
      | some x => if hx : x.1 = b then none
        else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)
      ⟨Finset.univ.filter fun j ↦ G j = some ⟨b, Finset.mem_insert_self b s⟩,
        Finset.mem_powerset.mpr fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [hj]; dsimp only; exact dite_eq_left rfl⟩
  left_inv p := by
    rcases p with ⟨g, S, hS⟩
    have hS' : ∀ j ∈ S, g j = none := fun j hj ↦
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp hS) hj)).2
    have hg_eq : (fun j ↦
        match (if j ∈ S then some ⟨b, Finset.mem_insert_self b s⟩
          else (g j).map fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩ :
            Option ↥(insert b s)) with
        | none => none
        | some x => if hx : x.1 = b then none
          else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩) = g := by
      funext j; by_cases hj : j ∈ S
      · rw [ite_eq_left hj]; dsimp only; exact (dite_eq_left rfl).trans (hS' j hj).symm
      · rw [ite_eq_right hj]; cases hgj : g j with
        | none => rfl
        | some x =>
          simp only [Option.map_some]; split_ifs with hx
          · exact absurd (hx ▸ x.2) hb
          · rfl
    refine Sigma.ext hg_eq
      ((Subtype.heq_iff_coe_eq fun T ↦ by dsimp only; simp_rw [congrFun hg_eq]).mpr ?_)
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_cases hj : j ∈ S
    · rw [ite_eq_left hj]; exact iff_of_true rfl hj
    · rw [ite_eq_right hj]; cases g j with
      | none => exact iff_of_false (by simp) hj
      | some x => exact iff_of_false (fun h ↦ by
          simp only [Option.map_some, Option.some.injEq, Subtype.ext_iff] at h
          exact hb (h ▸ x.2)) hj
  right_inv G := funext fun j ↦ by
    dsimp only; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases hGj : G j with
    | none => simp
    | some x =>
      by_cases hx : x.1 = b
      · simp [show x = ⟨b, Finset.mem_insert_self b s⟩ from Subtype.ext hx]
      · have hxb : x ≠ ⟨b, Finset.mem_insert_self b s⟩ := fun h ↦ hx (congrArg Subtype.val h)
        rw [ite_eq_right (by simp [hxb])]; dsimp only; rw [dite_eq_right hx]; rfl

private lemma factorial_mul_coeff_egf_mul_prod_egf {ι : Type*} [DecidableEq ι]
    (s : Finset ι) : ∀ (a₀ : ℕ → ℚ) (a : ι → ℕ → ℚ) (k : ℕ),
    (k.factorial : ℚ) * PowerSeries.coeff k
        (PowerSeries.egf a₀ * ∏ b ∈ s, PowerSeries.egf (a b)) =
      ∑ g : Fin k → Option s, a₀ (Finset.univ.filter fun j ↦ g j = none).card *
        ∏ b : s, a b.1 (Finset.univ.filter fun j ↦ g j = some b).card := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro a₀ a k
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Finset.prod_empty, mul_one, PowerSeries.coeff_egf, Algebra.algebraMap_self,
      RingHom.id_apply, ← mul_assoc, mul_one_div_cancel hkf, one_mul]
    let : Unique (Fin k → Option (∅ : Finset ι)) :=
      ⟨⟨fun _ ↦ none⟩, fun g ↦ funext fun j ↦ match h : g j with
        | none => rfl | some x => absurd x.2 (Finset.notMem_empty _)⟩
    rw [Fintype.sum_unique]
    change a₀ k = a₀ (Finset.univ.filter fun j ↦
      (fun _ : Fin k ↦ (none : Option ↥(∅ : Finset ι))) j = none).card * ∏ b : ↥(∅ : Finset ι), _
    simp
  | @insert b s hb ih =>
    intro a₀ a k
    let a₀' : ℕ → ℚ := fun m ↦
      ∑ ij ∈ Finset.antidiagonal m, (m.choose ij.1 : ℚ) * a₀ ij.1 * a b ij.2
    rw [Finset.prod_insert hb, ← mul_assoc, PowerSeries.egf_mul, ih a₀' a k]
    have hexpand : ∀ g : Fin k → Option s,
        a₀' (Finset.univ.filter fun j ↦ g j = none).card *
            ∏ x : s, a x.1 (Finset.univ.filter fun j ↦ g j = some x).card =
          ∑ S ∈ (Finset.univ.filter fun j ↦ g j = none).powerset,
            a₀ ((Finset.univ.filter fun j ↦ g j = none) \ S).card * a b S.card *
              ∏ x : s, a x.1 (Finset.univ.filter fun j ↦ g j = some x).card := fun g ↦ by
      dsimp only [a₀']; rw [sum_antidiagonal_choose_eq_sum_powerset, Finset.sum_mul]
    simp_rw [hexpand, ← Finset.sum_coe_sort (Finset.univ.filter fun j ↦ _ = none).powerset]
    let F : (g : Fin k → Option s) × ↥((Finset.univ.filter fun j ↦ g j = none).powerset) → ℚ :=
      fun p ↦ a₀ ((Finset.univ.filter fun j ↦ p.1 j = none) \ p.2.1).card * a b p.2.1.card *
        ∏ x : s, a x.1 (Finset.univ.filter fun j ↦ p.1 j = some x).card
    change (∑ g, ∑ S, F ⟨g, S⟩) = _; rw [← Fintype.sum_sigma F]
    refine Fintype.sum_equiv (insertOptionEquiv hb k) _ _ fun ⟨g, S, hS⟩ ↦ ?_
    have hS' : ∀ j ∈ S, g j = none := fun j hj ↦
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp hS) hj)).2
    let G := insertOptionEquiv hb k ⟨g, S, hS⟩
    have hnone : (Finset.univ.filter fun j ↦ G j = none) =
        (Finset.univ.filter fun j ↦ g j = none) \ S := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      by_cases hj : j ∈ S
      · rw [show G j = some ⟨b, Finset.mem_insert_self b s⟩ from by
          dsimp only [G, insertOptionEquiv]; exact ite_eq_left hj]
        exact iff_of_false (by simp) fun h ↦ h.2 hj
      · rw [show G j = (g j).map _ from by dsimp only [G, insertOptionEquiv]; exact ite_eq_right hj]
        cases hgj : g j with
        | none => exact iff_of_true rfl ⟨rfl, hj⟩
        | some _ => exact iff_of_false (by simp) fun h ↦ by simp at h
    let ψ : ι → ℚ := fun x ↦ if hx : x ∈ insert b s then
      a x (Finset.univ.filter fun j ↦ G j = some ⟨x, hx⟩).card else 1
    have hprod_ins : (∏ x : ↥(insert b s), a x.1 (Finset.univ.filter fun j ↦ G j = some x).card) =
        ψ b * ∏ x ∈ s, ψ x := by
      rw [← Finset.prod_insert hb, ← Finset.prod_coe_sort (insert b s)]
      refine Finset.prod_congr rfl fun x _ ↦ ?_; dsimp only [ψ]; rw [dite_eq_left x.2]
    have hψb : ψ b = a b S.card := by
      dsimp only [ψ]; rw [dite_eq_left (Finset.mem_insert_self b s)]; congr 2; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_cases hj : j ∈ S
      · rw [show G j = some ⟨b, Finset.mem_insert_self b s⟩ from by
          dsimp only [G, insertOptionEquiv]; exact ite_eq_left hj]
        exact iff_of_true rfl hj
      · rw [show G j = (g j).map _ from by dsimp only [G, insertOptionEquiv]; exact ite_eq_right hj]
        cases g j with
        | none => exact iff_of_false (by simp) hj
        | some y => exact iff_of_false (fun h ↦ by
            simp only [Option.map_some, Option.some.injEq, Subtype.ext_iff] at h
            exact hb (h ▸ y.2)) hj
    have hψs : (∏ x ∈ s, ψ x) = ∏ x : s, a x.1 (Finset.univ.filter fun j ↦ g j = some x).card := by
      rw [← Finset.prod_coe_sort s]; refine Finset.prod_congr rfl fun x _ ↦ ?_
      dsimp only [ψ]; rw [dite_eq_left (Finset.mem_insert_of_mem x.2)]; congr 2; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_cases hj : j ∈ S
      · rw [show G j = some ⟨b, Finset.mem_insert_self b s⟩ from by
          dsimp only [G, insertOptionEquiv]; exact ite_eq_left hj, hS' j hj]
        exact iff_of_false (fun h ↦ by
          simp only [Option.some.injEq, Subtype.ext_iff] at h
          exact hb (h.symm ▸ x.2)) (by simp)
      · rw [show G j = (g j).map _ from by dsimp only [G, insertOptionEquiv]; exact ite_eq_right hj]
        cases g j with
        | none => exact iff_of_false (by simp) (by simp)
        | some y => simp only [Option.map_some, Option.some.injEq, Subtype.ext_iff]
    dsimp only [F]; rw [hnone, hprod_ins, hψb, hψs, mul_assoc]

/-- The doubly exponential generating function `T(x, y)` satisfies the differential equation
`∂_x T(x, y) = e^y · exp(T(x, y)) - 1` in `(ℚ⟦X⟧)⟦X⟧`. -/
theorem tnkDoublyEGF_ode :
    d⁄dX tnkDoublyEGF =
      PowerSeries.C (PowerSeries.exp ℚ) * (PowerSeries.exp (ℚ⟦X⟧)).subst tnkDoublyEGF - 1 := by
  refine PowerSeries.ext fun n ↦ ?_; cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [map_sub, map_mul, PowerSeries.constantCoeff_subst_exp constantCoeff_tnkDoublyEGF,
      tnkDoublyEGF_def, PowerSeries.derivative_egf, PowerSeries.constantCoeff_egf,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_one, mul_one, tnkYSeries_one]
  | succ m =>
    rw [tnkDoublyEGF_def, PowerSeries.derivative_egf, PowerSeries.coeff_egf, map_sub,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_zero, PowerSeries.coeff_C_mul]
    have hinj : IsUnit (((m + 1).factorial : ℚ⟦X⟧)) := by
      rw [← map_natCast (algebraMap ℚ (ℚ⟦X⟧))]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).map _
    rw [← hinj.mul_right_inj, show ((m + 1).factorial : ℚ⟦X⟧) *
        (algebraMap ℚ (ℚ⟦X⟧) (1 / ((m + 1).factorial : ℚ)) * tnkYSeries (m + 2)) =
        tnkYSeries (m + 2) by
      rw [← mul_assoc, ← map_natCast (algebraMap ℚ (ℚ⟦X⟧)), ← map_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one, one_mul],
      mul_left_comm, ← nsmul_eq_mul,
      PowerSeries.factorial_smul_coeff_exp_subst_egf tnkYSeries_zero (m + 1), Finset.mul_sum]
    ext k; rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tnkYSeries, map_sum]
      symm; refine Finset.sum_eq_zero fun P _ ↦ ?_
      obtain ⟨B, hB⟩ := P.parts_nonempty (by simp [Finset.eq_empty_iff_forall_notMem])
      rw [← Finset.mul_prod_erase P.parts _ hB, ← mul_assoc, mul_comm (PowerSeries.exp ℚ),
        mul_assoc, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_tnkYSeries,
        zero_mul]
    · have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ hkf
      rw [coeff_tnkYSeries, ← mul_assoc, mul_one_div_cancel hkf, one_mul, map_sum, Finset.mul_sum,
        card_tnkSucc_eq_sum_finpartition (m + 1) k hk]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [PowerSeries.egf_const_one.symm,
        show (∏ B ∈ P.parts, tnkYSeries B.card) =
          ∏ B ∈ P.parts, PowerSeries.egf (fun r ↦ (Fintype.card (Tnk B.card r) : ℚ)) from rfl,
        factorial_mul_coeff_egf_mul_prod_egf]
      exact Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm

/-- Uniqueness for the formal ODE `d⁄dX F = C c * exp(F) - 1`, `F(0) = 0` over any commutative
`ℚ`-algebra `A`. -/
theorem eq_of_derivative_eq_C_mul_exp_subst_sub_one {A : Type*} [CommRing A] [Algebra ℚ A]
    {c : A} {F₁ F₂ : A⟦X⟧} (h0₁ : PowerSeries.constantCoeff F₁ = 0)
    (h0₂ : PowerSeries.constantCoeff F₂ = 0)
    (h₁ : d⁄dX F₁ = PowerSeries.C c * (PowerSeries.exp A).subst F₁ - 1)
    (h₂ : d⁄dX F₂ = PowerSeries.C c * (PowerSeries.exp A).subst F₂ - 1) : F₁ = F₂ := by
  ext n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0₁.trans h0₂.symm
    | succ k =>
      have hdvd : PowerSeries.X ^ (k + 1) ∣ F₁ - F₂ := by
        rw [PowerSeries.X_pow_dvd_iff]; intro j hj; rw [map_sub, ih j hj, sub_self]
      have h0 := (PowerSeries.X_pow_dvd_iff.mp
        (PowerSeries.X_pow_dvd_subst_sub_subst h0₁ hdvd (PowerSeries.exp A))) k (Nat.lt_succ_self k)
      rw [map_sub, sub_eq_zero] at h0
      have hderiv_eq : PowerSeries.coeff k (d⁄dX F₁) = PowerSeries.coeff k (d⁄dX F₂) := by
        rw [h₁, h₂, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, h0]
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hderiv_eq
      have hunit : IsUnit ((k : A) + 1) := .of_mul_eq_one (algebraMap ℚ A (1 / ((k : ℚ) + 1))) (by
        have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
        rw [show (k : A) + 1 = algebraMap ℚ A ((k : ℚ) + 1) by simp, ← map_mul,
          mul_one_div_cancel hne, map_one])
      exact hunit.mul_right_cancel hderiv_eq

private lemma subst_exp_neg_mul_subst_exp {A : Type*} [CommRing A] [Algebra ℚ A]
    {g : A⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp A).subst (-g) * (PowerSeries.exp A).subst g = 1 := by
  have hgs : PowerSeries.HasSubst g := .of_constantCoeff_zero' hg
  have heval : (PowerSeries.evalNegHom (PowerSeries.exp A)).subst g =
      (PowerSeries.exp A).subst (-g) := by
    rw [PowerSeries.evalNegHom, PowerSeries.rescale_eq_subst, neg_one_smul,
      PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' (by simp)) hgs,
      ← PowerSeries.coe_substAlgHom hgs, map_neg, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hgs]
  have h1 := congrArg (PowerSeries.subst g) (PowerSeries.exp_mul_exp_neg_eq_one (A := A))
  rwa [PowerSeries.subst_mul hgs, PowerSeries.subst_one, heval, mul_comm] at h1

private lemma neg_logOf_ode_of_deriv {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : A⟦X⟧) (c : A) (hD1 : PowerSeries.constantCoeff D = 1)
    (hD_eq : D = PowerSeries.exp A + PowerSeries.C c - PowerSeries.C c * PowerSeries.exp A) :
    PowerSeries.constantCoeff (-PowerSeries.logOf D) = 0 ∧
      d⁄dX (-PowerSeries.logOf D) =
        PowerSeries.C c * (PowerSeries.exp A).subst (-PowerSeries.logOf D) - 1 := by
  refine ⟨by rw [map_neg, PowerSeries.constantCoeff_logOf hD1, neg_zero], ?_⟩
  have hD_unit : IsUnit D :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hD1]; exact isUnit_one)
  have hexp_inv : D * (PowerSeries.exp A).subst (-PowerSeries.logOf D) = 1 := by
    calc D * (PowerSeries.exp A).subst (-PowerSeries.logOf D)
      _ = (PowerSeries.exp A).subst (PowerSeries.logOf D) *
            (PowerSeries.exp A).subst (-PowerSeries.logOf D) := by
          rw [PowerSeries.subst_exp_logOf hD1]
      _ = 1 := by
          rw [mul_comm]; exact subst_exp_neg_mul_subst_exp (PowerSeries.constantCoeff_logOf hD1)
  have hdD : d⁄dX D = (1 - PowerSeries.C c) * PowerSeries.exp A := by
    rw [hD_eq, map_sub, map_add, PowerSeries.derivative_exp, PowerSeries.derivative_C,
      Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_exp,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; ring
  apply hD_unit.mul_left_cancel
  have hLHS : D * d⁄dX (-PowerSeries.logOf D) = -d⁄dX D := by
    rw [map_neg, mul_neg, mul_comm, ← PowerSeries.logDeriv_def, PowerSeries.logDeriv_mul D hD1]
  have hRHS : D * (PowerSeries.C c * (PowerSeries.exp A).subst (-PowerSeries.logOf D) - 1) =
      PowerSeries.C c - D := by
    rw [mul_sub, mul_one, mul_left_comm, hexp_inv, mul_one]
  rw [hLHS, hRHS, hdD, hD_eq]; ring

/-- The doubly exponential generating function `T(x, y)` equals `-\log(e^x + e^y - e^{x+y})` in
`(ℚ⟦X⟧)⟦X⟧`. -/
theorem thm_poly_Bernoulli :
    tnkDoublyEGF =
      -PowerSeries.logOf (PowerSeries.exp (ℚ⟦X⟧) + PowerSeries.C (PowerSeries.exp ℚ) -
        PowerSeries.C (PowerSeries.exp ℚ) * PowerSeries.exp (ℚ⟦X⟧)) := by
  let D : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.exp (ℚ⟦X⟧) + PowerSeries.C (PowerSeries.exp ℚ) -
    PowerSeries.C (PowerSeries.exp ℚ) * PowerSeries.exp (ℚ⟦X⟧)
  have hode := neg_logOf_ode_of_deriv D (PowerSeries.exp ℚ) (by simp [D]) rfl
  exact eq_of_derivative_eq_C_mul_exp_subst_sub_one constantCoeff_tnkDoublyEGF hode.1
    tnkDoublyEGF_ode hode.2

/-- Unit-inverse form of the doubly exponential generating function identity:
`T(x, y) = \log((e^x + e^y - e^{x+y})^{-1})`. -/
theorem tnkDoublyEGF_eq_logOf_inv :
    let D : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.exp (ℚ⟦X⟧) + PowerSeries.C (PowerSeries.exp ℚ) -
      PowerSeries.C (PowerSeries.exp ℚ) * PowerSeries.exp (ℚ⟦X⟧)
    IsUnit D ∧ ∀ u : ((ℚ⟦X⟧)⟦X⟧)ˣ, (u : (ℚ⟦X⟧)⟦X⟧) = D →
      tnkDoublyEGF = PowerSeries.logOf (↑u⁻¹ : (ℚ⟦X⟧)⟦X⟧) := by
  intro D; have hD1 : PowerSeries.constantCoeff D = 1 := by simp [D]
  refine ⟨PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hD1]; exact isUnit_one), fun u hu ↦ ?_⟩
  have hu1 : PowerSeries.constantCoeff (u : (ℚ⟦X⟧)⟦X⟧) = 1 := hu ▸ hD1
  have hinv1 : PowerSeries.constantCoeff (↑u⁻¹ : (ℚ⟦X⟧)⟦X⟧) = 1 := by
    have hmul := congrArg PowerSeries.constantCoeff u.mul_inv
    rwa [map_mul, map_one, hu1, one_mul] at hmul
  have hlog : PowerSeries.logOf (u : (ℚ⟦X⟧)⟦X⟧) + PowerSeries.logOf (↑u⁻¹ : (ℚ⟦X⟧)⟦X⟧) = 0 := by
    rw [← PowerSeries.logOf_mul hu1 hinv1, u.mul_inv, PowerSeries.logOf_one]
  rw [thm_poly_Bernoulli]; change -PowerSeries.logOf D = PowerSeries.logOf (↑u⁻¹ : (ℚ⟦X⟧)⟦X⟧)
  rw [← hu]; exact add_eq_zero_iff_neg_eq.mp hlog

/-! ### Identification with poly-Bernoulli numbers of type C, symmetry, Table 3 & A136127 -/

private lemma coeff_exp_sub_one_pow {R : Type*} [CommRing R] [Algebra ℚ R] (m n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp R - 1) ^ m) =
      algebraMap ℚ R ((m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) / (n.factorial : ℚ)) := by
  induction n generalizing m with
  | zero => cases m with
    | zero => simp
    | succ m =>
      have hc0 : PowerSeries.constantCoeff (PowerSeries.exp R - 1) = 0 := by simp
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hc0, zero_pow (Nat.succ_ne_zero m),
        Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, zero_div, map_zero]
  | succ n ih => cases m with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
        Nat.factorial_zero, Nat.cast_one, Nat.stirlingSecond_succ_zero, Nat.cast_zero,
        mul_zero, zero_div, map_zero]
    | succ m =>
      have hd : d⁄dX ((PowerSeries.exp R - 1) ^ (m + 1)) =
          PowerSeries.C ((m + 1 : ℕ) : R) *
            ((PowerSeries.exp R - 1) ^ (m + 1) + (PowerSeries.exp R - 1) ^ m) := by
        rw [PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_exp,
          PowerSeries.derivative_one, sub_zero, Nat.add_sub_cancel,
          show ((m + 1 : ℕ) : R⟦X⟧) * (PowerSeries.exp R - 1) ^ m * PowerSeries.exp R =
            PowerSeries.C ((m + 1 : ℕ) : R) *
              ((PowerSeries.exp R - 1) ^ m * ((PowerSeries.exp R - 1) + 1)) by
            rw [map_natCast]; ring, mul_add, mul_one, _root_.pow_succ]
      have hc := congrArg (PowerSeries.coeff n) hd
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, map_add, ih (m + 1), ih m] at hc
      have hunit : IsUnit ((n : R) + 1) := .of_mul_eq_one (algebraMap ℚ R (1 / ((n : ℚ) + 1))) (by
        have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
        rw [show (n : R) + 1 = algebraMap ℚ R ((n : ℚ) + 1) by simp, ← map_mul,
          mul_one_div_cancel hne, map_one])
      apply hunit.mul_right_cancel
      rw [show ((n : ℕ) : R) + 1 = algebraMap ℚ R ((n : ℚ) + 1) by simp] at hc ⊢
      rw [hc, show ((m + 1 : ℕ) : R) = algebraMap ℚ R ((m : ℚ) + 1) by simp, ← map_add,
        ← map_mul, ← map_mul]
      congr 1; rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ n, Nat.factorial_succ m]
      push_cast; have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp

/-- Exact identification with negative-order companion poly-Bernoulli numbers (type C):
`|T_{n+1, k+1}| = C_n^{[-(k+1)]}` for all `n, k ∈ ℕ`. -/
theorem card_tnk_eq_negPolyBernoulliC (n k : ℕ) :
    (Fintype.card (Tnk (n + 1) (k + 1)) : ℤ) = Bernoulli.negPolyBernoulliC (k + 1) n := by
  rw [← Int.cast_inj (α := ℚ), Int.cast_natCast, Bernoulli.cast_negPolyBernoulliC,
    show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring,
    Bernoulli.intPolyBernoulliC_neg_succ_natCast]
  let Ux : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.exp (ℚ⟦X⟧) - 1
  let Uy : ℚ⟦X⟧ := PowerSeries.exp ℚ - 1
  let U : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.C Uy * Ux
  have hD : PowerSeries.exp (ℚ⟦X⟧) + PowerSeries.C (PowerSeries.exp ℚ) -
      PowerSeries.C (PowerSeries.exp ℚ) * PowerSeries.exp (ℚ⟦X⟧) = 1 - U := by
    dsimp only [U, Ux, Uy]; rw [map_sub, map_one]; ring
  have hU0 : PowerSeries.constantCoeff U = 0 := by dsimp only [U, Ux]; simp
  have hlog := congrArg
    (fun S : (ℚ⟦X⟧)⟦X⟧ ↦ PowerSeries.coeff (k + 1) (PowerSeries.coeff (n + 1) S))
    thm_poly_Bernoulli
  rw [hD, PowerSeries.logOf_eq, sub_sub_cancel_left] at hlog
  have hLHS : PowerSeries.coeff (k + 1) (PowerSeries.coeff (n + 1) tnkDoublyEGF) =
      (1 / ((n + 1).factorial : ℚ)) * (1 / ((k + 1).factorial : ℚ)) *
        (Fintype.card (Tnk (n + 1) (k + 1)) : ℚ) := by
    rw [coeff_tnkDoublyEGF, ← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C_mul,
      coeff_tnkYSeries]; ring
  have hRHS_n : PowerSeries.coeff (n + 1) (-(PowerSeries.log (ℚ⟦X⟧)).subst (-U)) =
      ∑ m ∈ Finset.range (n + 1), algebraMap ℚ (ℚ⟦X⟧) (1 / ((m : ℚ) + 1)) * Uy ^ (m + 1) *
        PowerSeries.coeff (n + 1) (Ux ^ (m + 1)) := by
    rw [map_neg, PowerSeries.coeff_subst_eq_sum_range _ (by simp [hU0]) (n + 1),
      Finset.sum_range_succ']
    simp only [PowerSeries.coeff_log, ↓reduceIte, pow_zero, zero_smul, add_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hUneg : -U = PowerSeries.C (-Uy) * Ux := by dsimp only [U]; rw [map_neg, neg_mul]
    have hsign : (-1 : ℚ) ^ (m + 1 + 1) * (-1 : ℚ) ^ (m + 1) = -1 := by
      rw [← pow_add, show m + 1 + 1 + (m + 1) = 2 * (m + 1) + 1 by omega, pow_succ,
        pow_mul, neg_one_sq, one_pow, one_mul]
    have hc : -(algebraMap ℚ (ℚ⟦X⟧) ((-1 : ℚ) ^ (m + 1 + 1) / ((m + 1 : ℕ) : ℚ)) *
        (-1 : ℚ⟦X⟧) ^ (m + 1)) = algebraMap ℚ (ℚ⟦X⟧) (1 / ((m : ℚ) + 1)) := by
      rw [show (-1 : ℚ⟦X⟧) ^ (m + 1) = algebraMap ℚ (ℚ⟦X⟧) ((-1 : ℚ) ^ (m + 1)) by simp,
        ← map_mul, ← map_neg]; congr 1; rw [div_mul_eq_mul_div, hsign]; push_cast; ring
    rw [smul_eq_mul, hUneg, mul_pow, ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul, neg_pow Uy]
    calc -(algebraMap ℚ (ℚ⟦X⟧) ((-1 : ℚ) ^ (m + 1 + 1) / ((m + 1 : ℕ) : ℚ)) *
          ((-1 : ℚ⟦X⟧) ^ (m + 1) * Uy ^ (m + 1) * PowerSeries.coeff (n + 1) (Ux ^ (m + 1))))
      _ = -(algebraMap ℚ (ℚ⟦X⟧) ((-1 : ℚ) ^ (m + 1 + 1) / ((m + 1 : ℕ) : ℚ)) *
            (-1 : ℚ⟦X⟧) ^ (m + 1)) * Uy ^ (m + 1) * PowerSeries.coeff (n + 1) (Ux ^ (m + 1)) := by
          ring
      _ = algebraMap ℚ (ℚ⟦X⟧) (1 / ((m : ℚ) + 1)) * Uy ^ (m + 1) *
            PowerSeries.coeff (n + 1) (Ux ^ (m + 1)) := by rw [hc]
  rw [hLHS, hRHS_n, map_sum] at hlog
  have hterm : ∀ m ∈ Finset.range (n + 1),
      PowerSeries.coeff (k + 1) (algebraMap ℚ (ℚ⟦X⟧) (1 / ((m : ℚ) + 1)) * Uy ^ (m + 1) *
        PowerSeries.coeff (n + 1) (Ux ^ (m + 1))) =
      (1 / ((n + 1).factorial : ℚ)) * (1 / ((k + 1).factorial : ℚ)) *
        ((m.factorial : ℚ) * ((m + 1).factorial : ℚ) *
          (Nat.stirlingSecond (n + 1) (m + 1) : ℚ) *
          (Nat.stirlingSecond (k + 1) (m + 1) : ℚ)) := fun m _ ↦ by
    rw [coeff_exp_sub_one_pow (R := ℚ⟦X⟧) (m + 1) (n + 1), ← PowerSeries.C_eq_algebraMap,
      ← PowerSeries.C_eq_algebraMap, mul_right_comm, ← map_mul PowerSeries.C,
      PowerSeries.coeff_C_mul, coeff_exp_sub_one_pow (R := ℚ) (m + 1) (k + 1),
      Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ m]
    push_cast; have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hnf : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkf : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hlog
  have hfac_ne : (1 / ((n + 1).factorial : ℚ)) * (1 / ((k + 1).factorial : ℚ)) ≠ 0 := by
    have := Nat.factorial_ne_zero (n + 1); have := Nat.factorial_ne_zero (k + 1); positivity
  rw [mul_left_cancel₀ hfac_ne hlog]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left n k))) ?_).symm
  intro j hj hj_min; rw [Finset.mem_range] at hj hj_min
  rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : k + 1 < j + 1)]; simp

/-- Symmetry `|T_{n,k}| = |T_{k,n}|` deduced from the doubly exponential generating function and
poly-Bernoulli duality. -/
theorem card_tnk_symm (n k : ℕ) : Fintype.card (Tnk n k) = Fintype.card (Tnk k n) := by
  rcases n with _ | n
  · exact (Fintype.card_eq_zero_iff.mpr (isEmpty_tnk_of_zero_left k)).trans
      (Fintype.card_eq_zero_iff.mpr (isEmpty_tnk_of_zero_right k)).symm
  · rcases k with _ | k
    · exact (Fintype.card_eq_zero_iff.mpr (isEmpty_tnk_of_zero_right (n + 1))).trans
        (Fintype.card_eq_zero_iff.mpr (isEmpty_tnk_of_zero_left (n + 1))).symm
    · exact_mod_cast (card_tnk_eq_negPolyBernoulliC n k).trans
        ((Bernoulli.negPolyBernoulliC_succ_symm k n).trans
          (card_tnk_eq_negPolyBernoulliC k n).symm)

private def table3Data : List (List ℕ) :=
  [ [1, 1, 1, 1, 1, 1, 1], [1, 3, 7, 15, 31, 63, 127], [1, 7, 31, 115, 391, 1267, 3991],
    [1, 15, 115, 675, 3451, 16275, 72955], [1, 31, 391, 3451, 25231, 164731, 999391],
    [1, 63, 1267, 16275, 164731, 1441923, 11467387],
    [1, 127, 3991, 72955, 999391, 11467387, 116914351] ]

private def table3Entry (i j : ℕ) : ℕ := (table3Data.getD i []).getD j 0

private lemma negPolyBernoulliC_table3 :
    ∀ i j : Fin 7, Bernoulli.negPolyBernoulliC (j.1 + 1) i.1 = (table3Entry i.1 j.1 : ℤ) := by
  decide

private lemma table3Data_len :
    ∀ i : Fin table3Data.length, table3Data[i.1].length = 7 := by decide

private lemma table3Data_get : ∀ i : Fin table3Data.length, ∀ j : Fin 7,
    table3Data[i.1][j.1]'(by rw [table3Data_len i]; exact j.2) = table3Entry i.1 j.1 := by
  decide

/-- Exact values of `|T_{n,k}|` for all `1 ≤ n, k ≤ 7`. -/
theorem table_polyBernoulli :
    List.ofFn (fun i : Fin 7 ↦
        List.ofFn (fun j : Fin 7 ↦ Fintype.card (Tnk (i.1 + 1) (j.1 + 1)))) =
      [ [1, 1, 1, 1, 1, 1, 1], [1, 3, 7, 15, 31, 63, 127], [1, 7, 31, 115, 391, 1267, 3991],
        [1, 15, 115, 675, 3451, 16275, 72955], [1, 31, 391, 3451, 25231, 164731, 999391],
        [1, 63, 1267, 16275, 164731, 1441923, 11467387],
        [1, 127, 3991, 72955, 999391, 11467387, 116914351] ] := by
  have h_entry : ∀ i j : Fin 7, Fintype.card (Tnk (i.1 + 1) (j.1 + 1)) = table3Entry i.1 j.1 := by
    intro i j
    exact_mod_cast (card_tnk_eq_negPolyBernoulliC i.1 j.1).trans (negPolyBernoulliC_table3 i j)
  change _ = table3Data
  apply List.ext_getElem (by rfl) fun i hi hlen ↦ ?_
  simp only [List.length_ofFn] at hi; rw [List.getElem_ofFn]
  apply List.ext_getElem (by rw [List.length_ofFn, table3Data_len ⟨i, hlen⟩]) fun j hj _ ↦ ?_
  simp only [List.length_ofFn] at hj
  rw [List.getElem_ofFn, h_entry ⟨i, hi⟩ ⟨j, hj⟩, ← table3Data_get ⟨i, hlen⟩ ⟨j, hj⟩]

/-- Antidiagonal sums `|I_n ∩ P_n|` for `n ∈ {1, ..., 7}` (`A136127`:
`1, 2, 5, 16, 63, 294, 1585`). -/
theorem card_invSeq_cayley_table :
    [1, 2, 3, 4, 5, 6, 7].map (fun n ↦ Fintype.card {σ : InvSeq n // IsCayleyPerm σ.1}) =
      [1, 2, 5, 16, 63, 294, 1585] := by
  have hvals : ∀ i : Fin 7,
      ∑ k ∈ Finset.range (i.1 + 1), table3Entry k (i.1 - k) =
        ([1, 2, 5, 16, 63, 294, 1585][i.1]'i.2) := by decide
  have hidx : ∀ j : Fin 7, ([1, 2, 3, 4, 5, 6, 7][j.1]'j.2) = j.1 + 1 := by decide
  apply List.ext_getElem (by rfl) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_cons, List.length_nil] at hi
  rw [List.getElem_map, hidx ⟨i, hi⟩, card_invSeq_cayley_eq_sum_tnk (Nat.succ_pos i),
    ← hvals ⟨i, hi⟩]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < i + 1 := Finset.mem_range.mp hk
  rw [show i + 1 - k = (i - k) + 1 by omega]
  exact_mod_cast (card_tnk_eq_negPolyBernoulliC k (i - k)).trans
    (negPolyBernoulliC_table3 ⟨k, by omega⟩ ⟨i - k, by omega⟩)

end Papers.arxiv_2602_12130
