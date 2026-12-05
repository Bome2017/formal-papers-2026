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

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Papers.arxiv_2608_16516.VilenkinGroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Topological Isomorphism from Zero-Dimensional LCA Groups with a Basic Chain

This module proves that any zero-dimensional locally compact Hausdorff abelian group $G$ equipped
with a basic chain $(G_n)_{n \in \mathbb{Z}}$ of open subgroups of prime index $p$ and a basic
system $(g_n)_{n \in \mathbb{Z}}$ ($g_n \in G_n \setminus G_{n+1}$, $p g_n = 0$) is
topologically isomorphic to `VilenkinGroup p`.

## Main declarations

- `Papers.arxiv_2608_16516.vilenkinGroupEquivOfBasicChain`: topological additive group
  isomorphism `VilenkinGroup p ≃ₜ+ G` mapping `basicElem p n` to `g n` and
  `filtrationSubgroup p n` onto `G_n n`.

## Source correspondence

Corresponds to `VilenkStepRefFunc.tex` (Section 2, lines 75--138).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators RestrictedProduct

namespace Papers.arxiv_2608_16516

private lemma chain_antitone {G : Type*} [AddCommGroup G]
    (G_n : ℤ → AddSubgroup G) (hG_anti : ∀ n : ℤ, G_n (n + 1) ≤ G_n n) {m n : ℤ}
    (hmn : m ≤ n) :
    G_n n ≤ G_n m := by
  obtain ⟨d, rfl⟩ := Int.exists_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : m + ((d + 1 : ℕ) : ℤ) = (m + (d : ℤ)) + 1 := by
      push_cast
      ring
    rw [hstep]
    exact (hG_anti (m + (d : ℤ))).trans (ih (Int.le.intro d rfl))

private lemma exists_zmod_smul_sub_mem {G : Type*} [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] (G_n : ℤ → AddSubgroup G)
    (hG_card : ∀ n : ℤ, Nat.card (G_n n ⧸ (G_n (n + 1)).comap (G_n n).subtype) = p)
    (g : ℤ → G) (hg : ∀ n : ℤ, g n ∈ G_n n ∧ g n ∉ G_n (n + 1) ∧ p • g n = 0)
    (n : ℤ) {z : G} (hz : z ∈ G_n n) :
    ∃ a : ZMod p, z - a.val • g n ∈ G_n (n + 1) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let H : AddSubgroup (G_n n) := (G_n (n + 1)).comap (G_n n).subtype
  let q : G_n n ⧸ H := QuotientAddGroup.mk ⟨g n, (hg n).1⟩
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    exact (hg n).2.1 h0
  have hpq : p • q = 0 := by
    change QuotientAddGroup.mk (p • (⟨g n, (hg n).1⟩ : G_n n)) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    change p • g n ∈ G_n (n + 1)
    rw [(hg n).2.2]
    exact zero_mem _
  have hord : addOrderOf q = p := by
    rcases hp_prime.eq_one_or_self_of_dvd (addOrderOf q)
      (addOrderOf_dvd_of_nsmul_eq_zero hpq) with h1 | hp_eq
    · have h1q : (1 : ℕ) • q = 0 := by
        rw [← h1]
        exact addOrderOf_nsmul_eq_zero q
      exact absurd (by simpa using h1q) hq_ne
    · exact hp_eq
  have : Finite (G_n n ⧸ H) :=
    Nat.finite_of_card_ne_zero (by rw [hG_card n]; exact hp_prime.ne_zero)
  let f : ZMod p → G_n n ⧸ H := fun k ↦ k.val • q
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hsub : ((a.val : ℤ) - (b.val : ℤ)) • q = 0 := by
      rw [sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg]
      exact sub_eq_zero.mpr hab
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hord, ← ZMod.intCast_eq_intCast_iff_dvd_sub,
      Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hsub
    exact hsub.symm
  have hf_bij : Function.Bijective f := by
    have : Fintype (G_n n ⧸ H) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hG_card n]
  obtain ⟨a, ha⟩ := hf_bij.2 (QuotientAddGroup.mk ⟨z, hz⟩)
  refine ⟨a, ?_⟩
  have hquot : (a.val • q : G_n n ⧸ H) = QuotientAddGroup.mk ⟨z, hz⟩ := ha
  have hsub := QuotientAddGroup.eq.mp hquot.symm
  have hmem : a.val • g n - z ∈ G_n (n + 1) := by
    simpa [neg_add_eq_sub] using (show -z + a.val • g n ∈ G_n (n + 1) from hsub)
  simpa [neg_sub] using neg_mem hmem

private noncomputable def chainStep {G : Type*} [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] (G_n : ℤ → AddSubgroup G)
    (hG_card : ∀ n : ℤ, Nat.card (G_n n ⧸ (G_n (n + 1)).comap (G_n n).subtype) = p)
    (g : ℤ → G) (hg : ∀ n : ℤ, g n ∈ G_n n ∧ g n ∉ G_n (n + 1) ∧ p • g n = 0)
    (n : ℤ) (z : G_n n) : ZMod p × G_n (n + 1) :=
  let h := exists_zmod_smul_sub_mem p G_n hG_card g hg n z.2
  (Classical.choose h, ⟨z.1 - (Classical.choose h).val • g n, Classical.choose_spec h⟩)

private noncomputable def chainRem {G : Type*} [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] (G_n : ℤ → AddSubgroup G)
    (hG_card : ∀ n : ℤ, Nat.card (G_n n ⧸ (G_n (n + 1)).comap (G_n n).subtype) = p)
    (g : ℤ → G) (hg : ∀ n : ℤ, g n ∈ G_n n ∧ g n ∉ G_n (n + 1) ∧ p • g n = 0)
    (n : ℤ) (y : G_n n) : (j : ℕ) → G_n (n + j)
  | 0 => ⟨y.1, by simp⟩
  | j + 1 =>
    ⟨(chainStep p G_n hG_card g hg (n + j) (chainRem p G_n hG_card g hg n y j)).2.1, by
      have h := (chainStep p G_n hG_card g hg (n + j) (chainRem p G_n hG_card g hg n y j)).2.2
      have hidx : n + (j : ℤ) + 1 = n + ((j + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rwa [← hidx]⟩

private noncomputable def chainDigit {G : Type*} [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] (G_n : ℤ → AddSubgroup G)
    (hG_card : ∀ n : ℤ, Nat.card (G_n n ⧸ (G_n (n + 1)).comap (G_n n).subtype) = p)
    (g : ℤ → G) (hg : ∀ n : ℤ, g n ∈ G_n n ∧ g n ∉ G_n (n + 1) ∧ p • g n = 0)
    (n : ℤ) (y : G_n n) (j : ℕ) : ZMod p :=
  (chainStep p G_n hG_card g hg (n + j) (chainRem p G_n hG_card g hg n y j)).1

private lemma chainRem_telescope {G : Type*} [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] (G_n : ℤ → AddSubgroup G)
    (hG_card : ∀ n : ℤ, Nat.card (G_n n ⧸ (G_n (n + 1)).comap (G_n n).subtype) = p)
    (g : ℤ → G) (hg : ∀ n : ℤ, g n ∈ G_n n ∧ g n ∉ G_n (n + 1) ∧ p • g n = 0)
    (n : ℤ) (y : G_n n) (N : ℕ) :
    y.1 - (chainRem p G_n hG_card g hg n y N).1 =
      ∑ j ∈ Finset.range N, (chainDigit p G_n hG_card g hg n y j).val • g (n + j) := by
  induction N with
  | zero => simp [chainRem]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hstep :
        (chainRem p G_n hG_card g hg n y (N + 1)).1 =
          (chainRem p G_n hG_card g hg n y N).1 -
            (chainDigit p G_n hG_card g hg n y N).val • g (n + N) := rfl
    rw [hstep]
    abel

/-- Any zero-dimensional locally compact Hausdorff abelian group equipped with a basic chain
`(G_n)_{n ∈ ℤ}` of open subgroups of prime index `p` and elements `g_n ∈ G_n \ G_{n+1}` with
`p • g_n = 0` is topologically isomorphic to `VilenkinGroup p`. -/
theorem vilenkinGroupEquivOfBasicChain
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G]
    (p : ℕ) [Fact p.Prime]
    (G_n : ℤ → AddSubgroup G)
    (hG_open : ∀ n : ℤ, IsOpen (G_n n : Set G))
    (hG_basis : (𝓝 (0 : G)).HasBasis (fun _ : ℤ ↦ True) (fun n ↦ (G_n n : Set G)))
    (hG_anti : ∀ n : ℤ, G_n (n + 1) ≤ G_n n)
    (hG_iUnion : ⋃ n : ℤ, (G_n n : Set G) = Set.univ)
    (hG_iInter : ⋂ n : ℤ, (G_n n : Set G) = {0})
    (hG_card : ∀ n : ℤ, Nat.card (G_n n ⧸ (G_n (n + 1)).comap (G_n n).subtype) = p)
    (g : ℤ → G)
    (hg : ∀ n : ℤ, g n ∈ G_n n ∧ g n ∉ G_n (n + 1) ∧ p • g n = 0) :
    ∃ e : VilenkinGroup p ≃ₜ+ G,
      (∀ n : ℤ, e (basicElem p n) = g n) ∧
      (∀ n : ℤ, e '' (filtrationSubgroup p n : Set (VilenkinGroup p)) = (G_n n : Set G)) := by
  classical
  let : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace G := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace G
  have hG_le : ∀ {m n : ℤ}, m ≤ n → G_n n ≤ G_n m := fun hmn ↦ chain_antitone G_n hG_anti hmn
  have hG_closed : ∀ n : ℤ, IsClosed (G_n n : Set G) := fun n ↦
    (G_n n).isClosed_of_isOpen (hG_open n)
  have hsumm : ∀ x : VilenkinGroup p, Summable (fun n : ℤ ↦ (x n).val • g n) := by
    intro x
    rw [summable_iff_vanishing]
    intro U hU
    obtain ⟨N, -, hNU⟩ := hG_basis.mem_iff.mp hU
    obtain ⟨m, hm⟩ := exists_lower_bound x
    refine ⟨Finset.Ico m (max m N), fun t ht ↦ hNU ?_⟩
    refine sum_mem fun k hk ↦ ?_
    by_cases hkm : k < m
    · simp [hm k hkm]
    · have hk_not : k ∉ Finset.Ico m (max m N) := Finset.disjoint_left.mp ht hk
      have hNk : N ≤ k := by
        simp only [Finset.mem_Ico, not_and_or, not_lt] at hk_not
        rcases hk_not with hlt | hge
        · exact absurd (not_lt.mp hkm) hlt
        · exact le_trans (le_max_right m N) hge
      exact hG_le hNk (nsmul_mem (hg k).1 _)
  let toFun : VilenkinGroup p → G := fun x ↦ ∑' n : ℤ, (x n).val • g n
  have hmap_add : ∀ x y : VilenkinGroup p, toFun (x + y) = toFun x + toFun y := by
    intro x y
    dsimp only [toFun]
    rw [← (hsumm x).tsum_add (hsumm y)]
    refine tsum_congr fun n ↦ ?_
    have hmod := Nat.mod_add_div ((x n).val + (y n).val) p
    have hval : ((x + y) n).val = ((x n).val + (y n).val) % p := ZMod.val_add (x n) (y n)
    rw [hval]
    calc
      (((x n).val + (y n).val) % p) • g n
        = (((x n).val + (y n).val) % p) • g n +
            (((x n).val + (y n).val) / p) • (p • g n) := by rw [(hg n).2.2, smul_zero, add_zero]
      _ = (((x n).val + (y n).val) % p + p * (((x n).val + (y n).val) / p)) • g n := by
          rw [add_nsmul, mul_nsmul]
      _ = ((x n).val + (y n).val) • g n := by rw [hmod]
      _ = (x n).val • g n + (y n).val • g n := add_nsmul _ _ _
  have hmap_basic : ∀ n : ℤ, toFun (basicElem p n) = g n := fun n ↦ by
    dsimp only [toFun]
    rw [tsum_eq_single n]
    · simp [ZMod.val_one]
    · intro k hkn
      simp [hkn]
  have hmap_mem : ∀ {N : ℤ} {x : VilenkinGroup p},
      x ∈ filtrationSubgroup p N → toFun x ∈ G_n N := by
    intro N x hx
    refine (hG_closed N).mem_of_tendsto (hsumm x).hasSum (Eventually.of_forall fun s ↦ ?_)
    refine sum_mem fun k _ ↦ ?_
    by_cases hkN : k < N
    · simp [hx k hkN]
    · exact hG_le (not_lt.mp hkN) (nsmul_mem (hg k).1 _)
  have htail_sub : ∀ {m N : ℤ} {x : VilenkinGroup p}, m ≤ N → (∀ k < m, x k = 0) →
      toFun x - ∑ k ∈ Finset.Ico m N, (x k).val • g k ∈ G_n N := by
    intro m N x hmN hm
    let x_tail : VilenkinGroup p :=
      ⟨fun k ↦ if k < N then 0 else x k, by
        filter_upwards [x.2] with k hk
        by_cases hkN : k < N
        · simp [hkN]
        · simp only [hkN, ↓reduceIte]
          exact hk⟩
    have hx_tail_mem : x_tail ∈ filtrationSubgroup p N := fun k hk ↦ ite_eq_left hk
    let ev (k : ℤ) : VilenkinGroup p →+ ZMod p :=
      RestrictedProduct.evalAddMonoidHom (fun _ : ℤ ↦ ZMod p) k
    have hx_decomp : x = (∑ k ∈ Finset.Ico m N, (x k).val • basicElem p k) + x_tail := by
      ext k
      change x k = ev k (∑ k ∈ Finset.Ico m N, (x k).val • basicElem p k) + x_tail k
      rw [map_sum (ev k)]
      by_cases hkN : k < N
      · have hx_tail_k : x_tail k = 0 := ite_eq_left hkN
        rw [hx_tail_k, add_zero]
        by_cases hkm : k < m
        · rw [hm k hkm]
          refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
          rcases eq_or_ne k j with rfl | hkj
          · simp [ev, hm k hkm]
          · change (x j).val • basicElem p j k = 0
            exact nsmul_basicElem_apply_of_ne p _ hkj
        · have hk_ico : k ∈ Finset.Ico m N := Finset.mem_Ico.mpr ⟨not_lt.mp hkm, hkN⟩
          rw [Finset.sum_eq_single k]
          · change x k = (x k).val • basicElem p k k
            simp
          · intro j _ hjk
            exact nsmul_basicElem_apply_of_ne p (x j).val hjk.symm
          · intro hk_not
            exact absurd hk_ico hk_not
      · have hx_tail_k : x_tail k = x k := ite_eq_right hkN
        rw [hx_tail_k]
        have hsum0 : ∑ j ∈ Finset.Ico m N, ev k ((x j).val • basicElem p j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦
            nsmul_basicElem_apply_of_ne p (x j).val (by have := (Finset.mem_Ico.mp hj).2; omega)
        rw [hsum0, zero_add]
    have hmap_fin :
        toFun (∑ k ∈ Finset.Ico m N, (x k).val • basicElem p k) =
          ∑ k ∈ Finset.Ico m N, (x k).val • g k := by
      have hlin : ∀ s : Finset ℤ,
          toFun (∑ k ∈ s, (x k).val • basicElem p k) = ∑ k ∈ s, (x k).val • g k := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          dsimp only [toFun]
          simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hmap_add, ih]
          congr 1
          have hnsmul : ∀ c : ℕ, toFun (c • basicElem p a) = c • g a := fun c ↦ by
            induction c with
            | zero =>
              simp only [zero_smul]
              dsimp only [toFun]
              simp
            | succ c ihc =>
              rw [succ_nsmul, succ_nsmul, hmap_add, ihc, hmap_basic]
          exact hnsmul (x a).val
      exact hlin (Finset.Ico m N)
    have hdiff : toFun x - ∑ k ∈ Finset.Ico m N, (x k).val • g k = toFun x_tail := by
      calc
        toFun x - ∑ k ∈ Finset.Ico m N, (x k).val • g k
          = (toFun (∑ k ∈ Finset.Ico m N, (x k).val • basicElem p k) + toFun x_tail) -
              ∑ k ∈ Finset.Ico m N, (x k).val • g k := by
              conv_lhs =>
                arg 1
                rw [hx_decomp, hmap_add]
        _ = toFun x_tail := by rw [hmap_fin, add_sub_cancel_left]
    rw [hdiff]
    exact hmap_mem hx_tail_mem
  let toHom : VilenkinGroup p →+ G :=
    { toFun := toFun, map_zero' := by simp [toFun], map_add' := hmap_add }
  have hinj : Function.Injective toFun := by
    change Function.Injective toHom
    rw [← AddMonoidHom.ker_eq_bot_iff toHom, eq_bot_iff]
    intro x hx0
    rw [AddMonoidHom.mem_ker] at hx0
    change toFun x = 0 at hx0
    obtain ⟨m, hm⟩ := exists_lower_bound x
    have hzero : ∀ d : ℕ, ∀ k < m + (d : ℤ), x k = 0 := by
      intro d
      induction d with
      | zero => simpa using hm
      | succ d ih =>
        intro k hk
        rcases lt_or_eq_of_le (by push_cast at hk; omega : k ≤ m + (d : ℤ)) with hlt | rfl
        · exact ih k hlt
        · have hsub := htail_sub (le_add_of_nonneg_right zero_le_one) ih
          have hico : Finset.Ico (m + (d : ℤ)) (m + (d : ℤ) + 1) = {m + (d : ℤ)} := by
            ext z
            simp only [Finset.mem_Ico, Finset.mem_singleton]
            omega
          rw [hx0, zero_sub, hico, Finset.sum_singleton] at hsub
          have hmem : (x (m + (d : ℤ))).val • g (m + (d : ℤ)) ∈ G_n (m + (d : ℤ) + 1) :=
            neg_mem_iff.mp hsub
          by_contra hne
          let u : ZMod p := (x (m + (d : ℤ)))⁻¹
          have hu_mul : u * x (m + (d : ℤ)) = 1 := inv_mul_cancel₀ hne
          have hval_mod : (u.val * (x (m + (d : ℤ))).val) % p = 1 := by
            rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
              hu_mul, ZMod.val_one]
          have hdiv := Nat.mod_add_div (u.val * (x (m + (d : ℤ))).val) p
          rw [hval_mod] at hdiv
          have hmem_u : (u.val * (x (m + (d : ℤ))).val) • g (m + (d : ℤ)) ∈
              G_n (m + (d : ℤ) + 1) := by
            rw [mul_comm, mul_nsmul]
            exact nsmul_mem hmem u.val
          have hg_eq : (u.val * (x (m + (d : ℤ))).val) • g (m + (d : ℤ)) = g (m + (d : ℤ)) := by
            rw [← hdiv, add_nsmul, one_nsmul, mul_nsmul, (hg (m + (d : ℤ))).2.2, smul_zero,
              add_zero]
          rw [hg_eq] at hmem_u
          exact (hg (m + (d : ℤ))).2.1 hmem_u
    rw [AddSubgroup.mem_bot]
    ext k
    exact hzero (k - m + 1).toNat k (by omega)
  have himg : ∀ n : ℤ, toFun '' (filtrationSubgroup p n : Set (VilenkinGroup p)) =
      (G_n n : Set G) := by
    intro n
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hx ↦ hmap_mem hx) fun y hy ↦ ?_
    let x : VilenkinGroup p :=
      ⟨fun k ↦ if hnk : n ≤ k then chainDigit p G_n hG_card g hg n ⟨y, hy⟩ (k - n).toNat else 0, by
        rw [Filter.eventually_cofinite]
        refine (Set.finite_Icc (min n 0) (max n 0)).subset fun k hk ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hk ⊢
        have hnk : n ≤ k := by
          by_contra hlt
          push Not at hlt
          simp [hlt] at hk
        have hk0 : k < 0 := by
          by_contra hge
          push Not at hge
          simp [hge] at hk
        exact ⟨le_trans (min_le_left _ _) hnk, le_trans hk0.le (le_max_right _ _)⟩⟩
    have hx_mem : x ∈ filtrationSubgroup p n := fun k hk ↦ dite_eq_right (not_le.mpr hk)
    refine ⟨x, hx_mem, ?_⟩
    have hdiff_mem : y - toFun x ∈ ⋂ M : ℤ, (G_n M : Set G) := by
      rw [Set.mem_iInter]
      intro M
      let N : ℕ := (max M n - n).toNat
      have hMN : M ≤ n + (N : ℤ) := by
        dsimp only [N]
        omega
      have h1 : y - ∑ j ∈ Finset.range N,
          (chainDigit p G_n hG_card g hg n ⟨y, hy⟩ j).val • g (n + j) ∈ G_n (n + N) := by
        rw [← chainRem_telescope p G_n hG_card g hg n ⟨y, hy⟩ N, sub_sub_cancel]
        exact (chainRem p G_n hG_card g hg n ⟨y, hy⟩ N).2
      have hsum_eq : ∑ j ∈ Finset.range N,
          (chainDigit p G_n hG_card g hg n ⟨y, hy⟩ j).val • g (n + j) =
          ∑ k ∈ Finset.Ico n (n + N), (x k).val • g k := by
        let emb : ℕ ↪ ℤ :=
          ⟨fun j : ℕ ↦ n + (j : ℤ), fun (a b : ℕ) h ↦ Int.ofNat.inj (add_left_cancel h)⟩
        have hIco : Finset.Ico n (n + (N : ℤ)) = (Finset.range N).map emb := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(k - n).toNat, by omega, ?_⟩, ?_⟩
          · change n + ((k - n).toNat : ℤ) = k
            omega
          · rintro ⟨j, hj, rfl⟩
            change n ≤ n + (j : ℤ) ∧ n + (j : ℤ) < n + (N : ℤ)
            omega
        rw [hIco, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (chainDigit p G_n hG_card g hg n ⟨y, hy⟩ j).val • g (n + (j : ℤ)) =
          (x (n + (j : ℤ))).val • g (n + (j : ℤ))
        have hnj : n ≤ n + (j : ℤ) := le_add_of_nonneg_right (Nat.cast_nonneg j)
        simp [x, hnj]
      have h2 : toFun x - ∑ k ∈ Finset.Ico n (n + N), (x k).val • g k ∈ G_n (n + N) :=
        htail_sub (le_add_of_nonneg_right (Nat.cast_nonneg N)) hx_mem
      rw [hsum_eq] at h1
      have hsub := sub_mem h1 h2
      have hident :
          (y - ∑ k ∈ Finset.Ico n (n + N), (x k).val • g k) -
            (toFun x - ∑ k ∈ Finset.Ico n (n + N), (x k).val • g k) = y - toFun x := by
        abel
      rw [hident] at hsub
      exact hG_le hMN hsub
    rw [hG_iInter, Set.mem_singleton_iff, sub_eq_zero] at hdiff_mem
    exact hdiff_mem.symm
  have hsurj : Function.Surjective toFun := fun y ↦ by
    have hy : y ∈ ⋃ n : ℤ, (G_n n : Set G) := by
      rw [hG_iUnion]
      trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x, -, hx⟩ := (himg n).symm.subset hn
    exact ⟨x, hx⟩
  let e_alg : VilenkinGroup p ≃+ G := AddEquiv.ofBijective toHom ⟨hinj, hsurj⟩
  have hcont_to : Continuous e_alg := by
    refine continuous_of_continuousAt_zero e_alg ?_
    rw [ContinuousAt, map_zero, hG_basis.tendsto_right_iff]
    rintro n -
    refine Filter.mem_of_superset ((isOpen_filtrationSubgroup p n).mem_nhds (zero_mem _)) ?_
    intro x hx
    exact (himg n).subset (Set.mem_image_of_mem _ hx)
  have hcont_symm : Continuous e_alg.symm := by
    refine continuous_of_continuousAt_zero e_alg.symm ?_
    rw [ContinuousAt, map_zero, (nhds_zero_hasBasis_filtrationSubgroup p).tendsto_right_iff]
    rintro n -
    refine Filter.mem_of_superset ((hG_open n).mem_nhds (zero_mem _)) ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (himg n).symm.subset hy
    change e_alg.symm (e_alg x) ∈ filtrationSubgroup p n
    rw [e_alg.symm_apply_apply]
    exact hx
  exact ⟨⟨e_alg, hcont_to, hcont_symm⟩, hmap_basic, himg⟩

end Papers.arxiv_2608_16516
