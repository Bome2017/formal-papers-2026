module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Fernandes, Claudio Qureshi, Lucas
   Reis, Sávio Ribas, "On a class of combinatorial group invariants", arXiv:2609.20516,
   https://arxiv.org/abs/2609.20516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2609_20516.CompatibleGenerators
public import Papers.arxiv_2609_20516.Defs
public import Papers.arxiv_2609_20516.PrimeComponents
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Subtree-Flip Lemma and Nilpotent Reduction of $P_5 \le P_3$

Formalization of the subtree-flip and energy-minimization argument for $p$-power-map digraphs
and the resulting reduction $P_5 \le P_3$ on finite nilpotent groups:

* `pSubtree` and `ApproxRel`: rooted subtrees $T_g$ in $\Gamma_p(\mathcal{C}_G^{(p)})$ and the
  equivalence relation $g_1 \approx g_2$.
* `approx_of_zpowers_eq_and_pow_eq` and `card_zpowers_eq_and_approx`: counting elements with
  $\langle g' \rangle = \langle g \rangle$ and $g \approx g'$.
* `IsBadPair` and `badPairEnergy`: bad pairs and the energy functional $\mathcal{E}(f)$.
* `exists_pPowerMapDigraph_iso_no_bad_pairs`: existence of an isomorphism
  $\Gamma_p(\mathcal{C}_G^{(p)}) \cong \Gamma_p(\mathcal{C}_H^{(p)})$ without bad pairs.
* `pPowerMapDigraph_iso_imp_pCyclicDigraph_iso`: $\Gamma_p(\mathcal{C}_G^{(p)}) \cong
  \Gamma_p(\mathcal{C}_H^{(p)}) \implies \Lambda(\mathcal{C}_G^{(p)}) \cong
  \Lambda(\mathcal{C}_H^{(p)})$.
* `rel₅_imp_rel₃_of_isNilpotent`: $G \sim_5 H \implies G \sim_3 H$ for finite nilpotent groups.
-/

public section

namespace Papers.arxiv_2609_20516

open Subgroup

private abbrev pUnion (G : Type*) [Group G] (p : ℕ) := sUnionSubgroups (pCyclicSubgroups G p)

private abbrev pDigraph (G : Type*) [Group G] (p : ℕ) :=
  inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)

/-! ### 1. Basic Properties of $\cup \mathcal{C}_G^{(p)}$ and Its Power-Map Digraph -/

private lemma one_mem_pUnion (G : Type*) [Group G] (p : ℕ) : (1 : G) ∈ pUnion G p :=
  mem_sUnionSubgroups_iff.mpr ⟨⊥, bot_mem_pCyclicSubgroups G p, Subgroup.one_mem ⊥⟩

private lemma exists_orderOf_eq_prime_pow {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {g : G} (hg : g ∈ pUnion G p) : ∃ d : ℕ, orderOf g = p ^ d := by
  obtain ⟨k, hk⟩ := (mem_sUnion_pCyclicSubgroups_iff hp).mp hg
  obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hk)
  exact ⟨d, hd⟩

private lemma orderOf_eq_prime_pow_fac {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {g : G} (hg : g ∈ pUnion G p) : orderOf g = p ^ ((orderOf g).factorization p) := by
  obtain ⟨d, hd⟩ := exists_orderOf_eq_prime_pow hp hg
  rw [hd, hp.factorization_pow, Finsupp.single_eq_same]

private lemma orderOf_pow_prime_of_prime_pow {G : Type*} [Group G] {p d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) {g : G} (hord : orderOf g = p ^ d) : orderOf (g ^ p) = p ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [orderOf_pow' g hp.ne_zero, hord, Nat.gcd_eq_right (dvd_pow_self p (Nat.succ_ne_zero m)),
    pow_succ, Nat.mul_div_cancel _ hp.pos, Nat.succ_sub_one]

private lemma eq_one_of_pow_prime_eq_self {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {g : G} (hg : g ∈ pUnion G p) (hgp : g ^ p = g) : g = 1 := by
  obtain ⟨k, hk⟩ := (mem_sUnion_pCyclicSubgroups_iff hp).mp hg
  have hpow : ∀ n : ℕ, g ^ (p ^ n) = g := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, hgp]
  exact (hpow k).symm.trans hk

private lemma pPowerMap_map_pow_iff {G H : Type*} [Group G] [Group H] {p : ℕ}
    (f : (pDigraph G p).Iso (pDigraph H p)) (x y : pUnion G p) :
    (f y).1 = (f x).1 ^ p ↔ y.1 = x.1 ^ p := by
  simpa [inducedPowerMapDigraph_adj, zpow_natCast] using f.map_rel_iff (a := x) (b := y)

private lemma pPowerMap_map_pow_prime_pow_of_eq {G H : Type*} [Group G] [Group H] {p : ℕ}
    (f : (pDigraph G p).Iso (pDigraph H p)) :
    ∀ (k : ℕ) (x y : pUnion G p), y.1 = x.1 ^ (p ^ k) → (f y).1 = (f x).1 ^ (p ^ k) := by
  intro k; induction k with
  | zero =>
    intro x y hxy; simp only [pow_zero, pow_one] at hxy ⊢
    exact congrArg Subtype.val (congrArg f (Subtype.ext hxy))
  | succ k ih =>
    intro x y hxy
    let xp : pUnion G p := ⟨x.1 ^ p, pow_mem_sUnionSubgroups x.2 p⟩
    have hfxp : (f xp).1 = (f x).1 ^ p := (pPowerMap_map_pow_iff f x xp).mpr rfl
    rw [ih xp y (by rw [hxy, pow_succ', pow_mul]), hfxp, ← pow_mul, ← pow_succ']

private lemma pPowerMap_map_pow_prime_pow_iff {G H : Type*} [Group G] [Group H] {p : ℕ}
    (f : (pDigraph G p).Iso (pDigraph H p)) (k : ℕ) (x y : pUnion G p) :
    (f y).1 = (f x).1 ^ (p ^ k) ↔ y.1 = x.1 ^ (p ^ k) :=
  ⟨fun h ↦ by simpa using pPowerMap_map_pow_prime_pow_of_eq f.symm k (f x) (f y) h,
   pPowerMap_map_pow_prime_pow_of_eq f k x y⟩

private lemma pPowerMap_map_one {G H : Type*} [Group G] [Group H] {p : ℕ} (hp : p.Prime)
    (f : (pDigraph G p).Iso (pDigraph H p)) :
    (f ⟨1, one_mem_pUnion G p⟩).1 = 1 := by
  let u : pUnion G p := ⟨1, one_mem_pUnion G p⟩
  exact eq_one_of_pow_prime_eq_self hp (f u).2
    ((pPowerMap_map_pow_iff f u u).mpr (by simp [u])).symm

private lemma pPowerMap_map_orderOf {G H : Type*} [Group G] [Group H]
    {p : ℕ} (hp : p.Prime) (f : (pDigraph G p).Iso (pDigraph H p)) (x : pUnion G p) :
    orderOf (f x).1 = orderOf x.1 := by
  let u : pUnion G p := ⟨1, one_mem_pUnion G p⟩
  have hpow_iff : ∀ k : ℕ, (f x).1 ^ (p ^ k) = 1 ↔ x.1 ^ (p ^ k) = 1 := fun k ↦ by
    have h := pPowerMap_map_pow_prime_pow_iff f k x u
    rw [pPowerMap_map_one hp f] at h
    simpa [u, eq_comm] using h
  obtain ⟨d, hd⟩ := exists_orderOf_eq_prime_pow hp x.2
  obtain ⟨e, he⟩ := exists_orderOf_eq_prime_pow hp (f x).2
  have hed : e ≤ d := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (he ▸ orderOf_dvd_iff_pow_eq_one.mpr ((hpow_iff d).mpr (hd ▸ pow_orderOf_eq_one x.1)))
  have hde : d ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (hd ▸ orderOf_dvd_iff_pow_eq_one.mpr ((hpow_iff e).mp (he ▸ pow_orderOf_eq_one (f x).1)))
  rw [he, hd, le_antisymm hed hde]

/-! ### 2. Subtrees $T_g$ and the Equivalence Relation $\approx$ -/

/-- The rooted subtree $T_g$ of $\Gamma_p(\mathcal{C}_G^{(p)})$ induced by the elements reaching
`g` under iterated $p$-th powers. -/
def pSubtree (G : Type*) [Group G] (p : ℕ)
    (g : sUnionSubgroups (pCyclicSubgroups G p)) :
    Digraph {x : sUnionSubgroups (pCyclicSubgroups G p) | ∃ k : ℕ, x.1 ^ (p ^ k) = g.1} :=
  (inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).induce
    {x : sUnionSubgroups (pCyclicSubgroups G p) | ∃ k : ℕ, x.1 ^ (p ^ k) = g.1}

lemma pSubtree_def (G : Type*) [Group G] (p : ℕ)
    (g : sUnionSubgroups (pCyclicSubgroups G p)) :
    pSubtree G p g =
      (inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).induce
        {x : sUnionSubgroups (pCyclicSubgroups G p) | ∃ k : ℕ, x.1 ^ (p ^ k) = g.1} := by rfl

@[simp]
theorem pSubtree_adj {G : Type*} [Group G] {p : ℕ}
    {g : sUnionSubgroups (pCyclicSubgroups G p)}
    (x y : {x : sUnionSubgroups (pCyclicSubgroups G p) | ∃ k : ℕ, x.1 ^ (p ^ k) = g.1}) :
    (pSubtree G p g).Adj x y ↔ y.1.1 = x.1.1 ^ p := by
  simp [pSubtree_def, Digraph.induce_adj, zpow_natCast]

/-- The equivalence relation $g_1 \approx g_2$ on $\cup \mathcal{C}_G^{(p)}$: the rooted
subtrees $T_{g_1}$ and $T_{g_2}$ are isomorphic and $g_1^p = g_2^p$. -/
def ApproxRel (G : Type*) [Group G] (p : ℕ)
    (g₁ g₂ : sUnionSubgroups (pCyclicSubgroups G p)) : Prop :=
  Nonempty ((pSubtree G p g₁).Iso (pSubtree G p g₂)) ∧ g₁.1 ^ p = g₂.1 ^ p

theorem approxRel_iff {G : Type*} [Group G] {p : ℕ}
    {g₁ g₂ : sUnionSubgroups (pCyclicSubgroups G p)} :
    ApproxRel G p g₁ g₂ ↔
      Nonempty ((pSubtree G p g₁).Iso (pSubtree G p g₂)) ∧ g₁.1 ^ p = g₂.1 ^ p := by rfl

theorem ApproxRel.refl {G : Type*} [Group G] {p : ℕ}
    (g : sUnionSubgroups (pCyclicSubgroups G p)) : ApproxRel G p g g :=
  ⟨⟨RelIso.refl _⟩, rfl⟩

theorem ApproxRel.symm {G : Type*} [Group G] {p : ℕ}
    {g₁ g₂ : sUnionSubgroups (pCyclicSubgroups G p)} (h : ApproxRel G p g₁ g₂) :
    ApproxRel G p g₂ g₁ :=
  ⟨let ⟨e⟩ := h.1; ⟨e.symm⟩, h.2.symm⟩

theorem ApproxRel.trans {G : Type*} [Group G] {p : ℕ}
    {g₁ g₂ g₃ : sUnionSubgroups (pCyclicSubgroups G p)}
    (h₁ : ApproxRel G p g₁ g₂) (h₂ : ApproxRel G p g₂ g₃) :
    ApproxRel G p g₁ g₃ :=
  ⟨let ⟨e₁⟩ := h₁.1; let ⟨e₂⟩ := h₂.1; ⟨e₁.trans e₂⟩, h₁.2.trans h₂.2⟩

private def pPowerMap_map_pSubtree_iso {G H : Type*} [Group G] [Group H] {p : ℕ}
    (f : (pDigraph G p).Iso (pDigraph H p)) (g : pUnion G p) :
    (pSubtree G p g).Iso (pSubtree H p (f g)) where
  toFun x := ⟨f x.1, let ⟨k, hk⟩ := x.2;
    ⟨k, ((pPowerMap_map_pow_prime_pow_iff f k x.1 g).mpr hk.symm).symm⟩⟩
  invFun y := ⟨f.symm y.1, let ⟨k, hk⟩ := y.2;
    ⟨k, by simpa using ((pPowerMap_map_pow_prime_pow_iff f.symm k y.1 (f g)).mpr hk.symm).symm⟩⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y; simp only [pSubtree_adj, Equiv.coe_fn_mk]
    exact pPowerMap_map_pow_iff f x.1 y.1

private lemma pPowerMap_approxRel_iff {G H : Type*} [Group G] [Group H] {p : ℕ}
    (f : (pDigraph G p).Iso (pDigraph H p)) (g₁ g₂ : pUnion G p) :
    ApproxRel H p (f g₁) (f g₂) ↔ ApproxRel G p g₁ g₂ := by
  let g₁p : pUnion G p := ⟨g₁.1 ^ p, pow_mem_sUnionSubgroups g₁.2 p⟩
  let g₂p : pUnion G p := ⟨g₂.1 ^ p, pow_mem_sUnionSubgroups g₂.2 p⟩
  have h1 : (f g₁p).1 = (f g₁).1 ^ p := (pPowerMap_map_pow_iff f g₁ g₁p).mpr rfl
  have h2 : (f g₂p).1 = (f g₂).1 ^ p := (pPowerMap_map_pow_iff f g₂ g₂p).mpr rfl
  constructor
  · rintro ⟨⟨e⟩, hpow⟩
    refine ⟨⟨(pPowerMap_map_pSubtree_iso f g₁).trans
      (e.trans (pPowerMap_map_pSubtree_iso f g₂).symm)⟩, ?_⟩
    exact congrArg Subtype.val (f.injective (Subtype.ext (h1.trans (hpow.trans h2.symm))))
  · rintro ⟨⟨e⟩, hpow⟩
    refine ⟨⟨(pPowerMap_map_pSubtree_iso f g₁).symm.trans
      (e.trans (pPowerMap_map_pSubtree_iso f g₂))⟩, ?_⟩
    rw [← h1, ← h2, show g₁p = g₂p from Subtype.ext hpow]

private lemma ApproxRel.orderOf_eq {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {g₁ g₂ : pUnion G p} (h : ApproxRel G p g₁ g₂) : orderOf g₁.1 = orderOf g₂.1 := by
  have hloop_iff : ∀ g : pUnion G p, g.1 = 1 ↔ ∃ v, (pSubtree G p g).Adj v v := fun g ↦
    ⟨fun hg1 ↦ ⟨⟨g, 0, by simp⟩, by simp [hg1]⟩, fun ⟨v, hv⟩ ↦ by
      rw [pSubtree_adj] at hv
      have hv1 := eq_one_of_pow_prime_eq_self hp v.1.2 hv.symm
      obtain ⟨k, hk⟩ := v.2; rw [hv1, one_pow] at hk; exact hk.symm⟩
  have h1_iff : g₁.1 = 1 ↔ g₂.1 = 1 := by
    rw [hloop_iff g₁, hloop_iff g₂]
    obtain ⟨e⟩ := h.1
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨e v, e.map_rel_iff.mpr hv⟩,
      fun ⟨w, hw⟩ ↦ ⟨e.symm w, e.symm.map_rel_iff.mpr hw⟩⟩
  by_cases hg₁ : g₁.1 = 1
  · rw [hg₁, h1_iff.mp hg₁]
  · have hg₂ : g₂.1 ≠ 1 := mt h1_iff.mpr hg₁
    obtain ⟨d₁, hd₁⟩ := exists_orderOf_eq_prime_pow hp g₁.2
    obtain ⟨d₂, hd₂⟩ := exists_orderOf_eq_prime_pow hp g₂.2
    have hge₁ : 1 ≤ d₁ := by
      by_contra hlt; have h0 : d₁ = 0 := by omega
      rw [h0, pow_zero, orderOf_eq_one_iff] at hd₁; exact hg₁ hd₁
    have hge₂ : 1 ≤ d₂ := by
      by_contra hlt; have h0 : d₂ = 0 := by omega
      rw [h0, pow_zero, orderOf_eq_one_iff] at hd₂; exact hg₂ hd₂
    have hk_eq : p ^ (d₁ - 1) = p ^ (d₂ - 1) := by
      rw [← orderOf_pow_prime_of_prime_pow hp hge₁ hd₁, h.2,
        orderOf_pow_prime_of_prime_pow hp hge₂ hd₂]
    have hd_eq : d₁ = d₂ := by
      have := Nat.pow_right_injective hp.two_le hk_eq; omega
    rw [hd₁, hd₂, hd_eq]

/-! ### 3. Automorphisms $z \mapsto z^k$ and Remark `rem:approx` -/

private lemma exists_mul_modEq_one {k m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime k m) :
    ∃ l : ℕ, k * l ≡ 1 [MOD m] := by
  let a : ℤ := Nat.gcdA k m
  let b : ℤ := Nat.gcdB k m
  have hbez : (k : ℤ) * a + (m : ℤ) * b = 1 := by
    have h := Nat.gcd_eq_gcd_ab k m; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  have hnn : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a (by positivity)
  refine ⟨(a % (m : ℤ)).toNat, ?_⟩
  rw [← Int.natCast_modEq_iff]
  change ((k : ℤ) * ((a % (m : ℤ)).toNat : ℤ)) ≡ (1 : ℤ) [ZMOD (m : ℤ)]
  rw [Int.toNat_of_nonneg hnn]
  exact (Int.ModEq.mul_left (k : ℤ) (Int.mod_modEq a (m : ℤ))).trans
    (Int.modEq_iff_dvd.mpr ⟨b, by linarith⟩)

private noncomputable def pPowerMap_coprime_pow_iso {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {k : ℕ} (hk : Nat.Coprime k p) : (pDigraph G p).Iso (pDigraph G p) := by
  let e : ℕ := (Nat.card G).factorization p
  have hpow_pe : ∀ x : pUnion G p, x.1 ^ (p ^ e) = 1 := fun x ↦ by
    obtain ⟨d, hd⟩ := exists_orderOf_eq_prime_pow hp x.2
    have hle : d ≤ e := (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp
      (hd ▸ orderOf_dvd_natCard x.1)
    exact orderOf_dvd_iff_pow_eq_one.mp (hd ▸ Nat.pow_dvd_pow p hle)
  have hl_ex := exists_mul_modEq_one (pow_pos hp.pos e) (hk.pow_right e)
  let l : ℕ := hl_ex.choose
  have hinv : ∀ x : pUnion G p, x.1 ^ (k * l) = x.1 := fun x ↦ by
    have hmod := hl_ex.choose_spec.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr (hpow_pe x))
    simpa [pow_one] using pow_eq_pow_iff_modEq.mpr hmod
  exact
    { toFun := fun x ↦ ⟨x.1 ^ k, pow_mem_sUnionSubgroups x.2 k⟩
      invFun := fun x ↦ ⟨x.1 ^ l, pow_mem_sUnionSubgroups x.2 l⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp only; rw [← pow_mul, hinv x])
      right_inv := fun x ↦ Subtype.ext (by dsimp only; rw [← pow_mul, mul_comm, hinv x])
      map_rel_iff' := by
        intro x y
        simp only [inducedPowerMapDigraph_adj, Equiv.coe_fn_mk, zpow_natCast]
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ← pow_mul, mul_comm p k, pow_mul]⟩
        have h1 := congrArg (fun z : G ↦ z ^ l) h
        rw [← pow_mul, hinv y, ← pow_mul, ← pow_mul, mul_comm p l, ← mul_assoc,
          pow_mul, hinv x] at h1
        exact h1 }

private lemma exists_nat_pow_and_coprime_of_zpowers_eq {G : Type*} [Group G] [Finite G]
    {x y : G} (hgen : Subgroup.zpowers y = Subgroup.zpowers x) :
    ∃ k : ℕ, x ^ k = y ∧ Nat.Coprime k (orderOf x) := by
  by_cases hx1 : orderOf x = 1
  · have hx : x = 1 := orderOf_eq_one_iff.mp hx1
    have hy : y = 1 := by simpa using (hx ▸ hgen ▸ Subgroup.mem_zpowers y : y ∈ zpowers (1 : G))
    exact ⟨1, by simp [hx, hy], by simp [hx1]⟩
  · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_zpowers y)
    have hpos : 0 < orderOf x := orderOf_pos x
    have hnn : 0 ≤ m % (orderOf x : ℤ) := Int.emod_nonneg m (by positivity)
    set k : ℕ := (m % (orderOf x : ℤ)).toNat
    have hpow : x ^ k = y := by
      rw [← hm, ← zpow_mod_orderOf x m, ← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hord_eq : orderOf y = orderOf x := by rw [← Nat.card_zpowers, ← Nat.card_zpowers, hgen]
    have hk_ne : k ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hpow; rw [← hpow, orderOf_one] at hord_eq; exact hx1 hord_eq.symm
    have h1 := orderOf_pow' x hk_ne; rw [hpow, hord_eq] at h1
    have hmul : Nat.gcd (orderOf x) k * orderOf x = 1 * orderOf x := calc
      Nat.gcd (orderOf x) k * orderOf x
          = Nat.gcd (orderOf x) k * (orderOf x / Nat.gcd (orderOf x) k) := congrArg _ h1
      _ = orderOf x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      _ = 1 * orderOf x := (one_mul _).symm
    exact ⟨k, hpow, Nat.coprime_comm.mp (Nat.eq_of_mul_eq_mul_right hpos hmul)⟩

/-- If two elements of $\cup \mathcal{C}_G^{(p)}$ generate the same cyclic subgroup and have the
same $p$-th power, then they are $\approx$-equivalent. -/
theorem approx_of_zpowers_eq_and_pow_eq {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {g₁ g₂ : sUnionSubgroups (pCyclicSubgroups G p)}
    (hgen : Subgroup.zpowers g₁.1 = Subgroup.zpowers g₂.1) (hpow : g₁.1 ^ p = g₂.1 ^ p) :
    ApproxRel G p g₁ g₂ := by
  by_cases hg₁ : g₁.1 = 1
  · have hg₂ : g₂.1 = 1 := by
      simpa using (hg₁ ▸ hgen ▸ Subgroup.mem_zpowers g₂.1 : g₂.1 ∈ Subgroup.zpowers (1 : G))
    rw [show g₁ = g₂ from Subtype.ext (hg₁.trans hg₂.symm)]
    exact ApproxRel.refl g₂
  · obtain ⟨d, hd⟩ := exists_orderOf_eq_prime_pow hp g₁.2
    have hd_ne : d ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero, orderOf_eq_one_iff] at hd; exact hg₁ hd
    obtain ⟨k, hgk, hk_cop⟩ := exists_nat_pow_and_coprime_of_zpowers_eq hgen.symm
    have hkp : Nat.Coprime k p := hk_cop.coprime_dvd_right (hd ▸ dvd_pow_self p hd_ne)
    let φ := pPowerMap_coprime_pow_iso (G := G) hp hkp
    have hφg : φ g₁ = g₂ := Subtype.ext hgk
    exact ⟨⟨hφg ▸ pPowerMap_map_pSubtree_iso φ g₁⟩, hpow⟩

/-- For an element $g \in \cup \mathcal{C}_G^{(p)}$ of order $p^d$ ($d \ge 1$), the number of
elements $g' \in \cup \mathcal{C}_G^{(p)}$ with $\langle g' \rangle = \langle g \rangle$ and
$g \approx g'$ is $p - 1$ if $d = 1$ and $p$ if $d > 1$. -/
theorem card_zpowers_eq_and_approx {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {g : sUnionSubgroups (pCyclicSubgroups G p)} {d : ℕ} (hd : 1 ≤ d)
    (hord : orderOf g.1 = p ^ d) :
    Nat.card {g' : sUnionSubgroups (pCyclicSubgroups G p) //
      Subgroup.zpowers g'.1 = Subgroup.zpowers g.1 ∧ ApproxRel G p g g'} =
      if d = 1 then p - 1 else p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hpow_pos : 0 < p ^ (m + 1) := pow_pos hp.pos (m + 1)
  have hpow_posZ : (0 : ℤ) < (p ^ (m + 1) : ℕ) := Nat.cast_pos.mpr hpow_pos
  have hmem_iff : ∀ k : ℕ,
      (Subgroup.zpowers (g.1 ^ k) = Subgroup.zpowers g.1 ∧
        ApproxRel G p g ⟨g.1 ^ k, pow_mem_sUnionSubgroups g.2 k⟩) ↔
      (¬ p ∣ k ∧ k ≡ 1 [MOD p ^ m]) := by
    intro k; constructor
    · rintro ⟨hgen, happ⟩
      have hord_k : orderOf (g.1 ^ k) = p ^ (m + 1) := by
        rw [← Nat.card_zpowers, hgen, Nat.card_zpowers, hord]
      have hk_ne : k ≠ 0 := fun h0 ↦ by
        rw [h0, pow_zero, orderOf_one] at hord_k
        exact (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)).ne hord_k
      have h1 := orderOf_pow' g.1 hk_ne; rw [hord_k, hord] at h1
      have hcop : Nat.Coprime k (p ^ (m + 1)) := by
        have hmul : Nat.gcd (p ^ (m + 1)) k * p ^ (m + 1) = 1 * p ^ (m + 1) := calc
          Nat.gcd (p ^ (m + 1)) k * p ^ (m + 1)
              = Nat.gcd (p ^ (m + 1)) k * (p ^ (m + 1) / Nat.gcd (p ^ (m + 1)) k) :=
                  congrArg _ h1
          _ = p ^ (m + 1) := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
          _ = 1 * p ^ (m + 1) := (one_mul _).symm
        exact Nat.coprime_comm.mp (Nat.eq_of_mul_eq_mul_right hpow_pos hmul)
      have hndvd : ¬ p ∣ k := fun hpk ↦ hp.not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpk (dvd_pow_self p (Nat.succ_ne_zero m)))
      have hmod1 : k * p ≡ 1 * p [MOD p ^ (m + 1)] := by
        rw [← hord]; exact pow_eq_pow_iff_modEq.mp (by rw [pow_mul, one_mul]; exact happ.2.symm)
      exact ⟨hndvd, Nat.ModEq.mul_right_cancel' hp.ne_zero (pow_succ p m ▸ hmod1)⟩
    · rintro ⟨hndvd, hmod⟩
      have hcop : Nat.Coprime k (p ^ (m + 1)) :=
        (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (m + 1)
      have hk_ne : k ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
      have hgen : Subgroup.zpowers (g.1 ^ k) = Subgroup.zpowers g.1 := by
        refine Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g.1) k)) ?_
        rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow' g.1 hk_ne, hord,
          Nat.coprime_comm.mp hcop, Nat.div_one]
      have hpow : g.1 ^ p = (g.1 ^ k) ^ p := by
        rw [← pow_mul]
        have hmodp : 1 * p ≡ k * p [MOD orderOf g.1] := by
          rw [hord, pow_succ]; exact hmod.symm.mul_right' p
        simpa [one_mul] using pow_eq_pow_iff_modEq.mpr hmodp
      exact ⟨hgen, approx_of_zpowers_eq_and_pow_eq hp hgen.symm hpow⟩
  let e₁ : {k : ℕ // k < p ^ (m + 1) ∧ ¬ p ∣ k ∧ k ≡ 1 [MOD p ^ m]} ≃
      {g' : pUnion G p // Subgroup.zpowers g'.1 = Subgroup.zpowers g.1 ∧ ApproxRel G p g g'} :=
    { toFun := fun k ↦ ⟨⟨g.1 ^ k.1, pow_mem_sUnionSubgroups g.2 k.1⟩, (hmem_iff k.1).mpr k.2.2⟩
      invFun := fun g' ↦ by
        have hmem : g'.1.1 ∈ Subgroup.zpowers g.1 :=
          (SetLike.ext_iff.mp g'.2.1 g'.1.1).mp (Subgroup.mem_zpowers g'.1.1)
        let a : ℤ := (Subgroup.mem_zpowers_iff.mp hmem).choose
        have ha : g.1 ^ a = g'.1.1 := (Subgroup.mem_zpowers_iff.mp hmem).choose_spec
        have hnn : 0 ≤ a % ((p ^ (m + 1) : ℕ) : ℤ) := Int.emod_nonneg a hpow_posZ.ne'
        have hltZ : a % ((p ^ (m + 1) : ℕ) : ℤ) < ((p ^ (m + 1) : ℕ) : ℤ) :=
          Int.emod_lt_of_pos a hpow_posZ
        let k : ℕ := (a % ((p ^ (m + 1) : ℕ) : ℤ)).toNat
        have hgk : g.1 ^ k = g'.1.1 := by
          rw [← ha, ← zpow_mod_orderOf g.1 a, hord, ← zpow_natCast, Int.toNat_of_nonneg hnn]
        have hg'_eq : (⟨g.1 ^ k, pow_mem_sUnionSubgroups g.2 k⟩ : pUnion G p) = g'.1 :=
          Subtype.ext hgk
        exact ⟨k, by omega, (hmem_iff k).mp ⟨by rw [hgk]; exact g'.2.1,
          by rw [hg'_eq]; exact g'.2.2⟩⟩
      left_inv := fun k ↦ by
        apply Subtype.ext
        have hmem : g.1 ^ k.1 ∈ Subgroup.zpowers g.1 :=
          Subgroup.pow_mem _ (Subgroup.mem_zpowers g.1) k.1
        let a : ℤ := (Subgroup.mem_zpowers_iff.mp hmem).choose
        have ha : g.1 ^ a = g.1 ^ k.1 := (Subgroup.mem_zpowers_iff.mp hmem).choose_spec
        have hnn : 0 ≤ a % ((p ^ (m + 1) : ℕ) : ℤ) := Int.emod_nonneg a hpow_posZ.ne'
        have hltZ : a % ((p ^ (m + 1) : ℕ) : ℤ) < ((p ^ (m + 1) : ℕ) : ℤ) :=
          Int.emod_lt_of_pos a hpow_posZ
        have hlt : (a % ((p ^ (m + 1) : ℕ) : ℤ)).toNat < p ^ (m + 1) := by omega
        have hgk : g.1 ^ (a % ((p ^ (m + 1) : ℕ) : ℤ)).toNat = g.1 ^ k.1 := by
          rw [← ha, ← zpow_mod_orderOf g.1 a, hord, ← zpow_natCast, Int.toNat_of_nonneg hnn]
        have hmod : (a % ((p ^ (m + 1) : ℕ) : ℤ)).toNat ≡ k.1 [MOD orderOf g.1] :=
          pow_eq_pow_iff_modEq.mp hgk
        rw [hord] at hmod
        change (a % ((p ^ (m + 1) : ℕ) : ℤ)).toNat = k.1
        rw [← Nat.mod_eq_of_lt hlt, ← Nat.mod_eq_of_lt k.2.1]; exact hmod
      right_inv := fun g' ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hmem : g'.1.1 ∈ Subgroup.zpowers g.1 :=
          (SetLike.ext_iff.mp g'.2.1 g'.1.1).mp (Subgroup.mem_zpowers g'.1.1)
        let a : ℤ := (Subgroup.mem_zpowers_iff.mp hmem).choose
        have ha : g.1 ^ a = g'.1.1 := (Subgroup.mem_zpowers_iff.mp hmem).choose_spec
        have hnn : 0 ≤ a % ((p ^ (m + 1) : ℕ) : ℤ) := Int.emod_nonneg a hpow_posZ.ne'
        change g.1 ^ (a % ((p ^ (m + 1) : ℕ) : ℤ)).toNat = g'.1.1
        rw [← ha, ← zpow_mod_orderOf g.1 a, hord, ← zpow_natCast, Int.toNat_of_nonneg hnn] }
  rw [← Nat.card_congr e₁]
  cases m with
  | zero =>
    simp only [Nat.reduceAdd, ↓reduceIte, pow_one, pow_zero, Nat.modEq_one, and_true]
    let e₂ : Fin (p - 1) ≃ {k : ℕ // k < p ∧ ¬ p ∣ k} :=
      { toFun := fun j ↦ ⟨j.1 + 1, by omega, fun hdvd ↦ by
          have := Nat.le_of_dvd (by omega) hdvd; omega⟩
        invFun := fun k ↦ ⟨k.1 - 1, by
          have hk0 : k.1 ≠ 0 := fun h0 ↦ k.2.2 (h0 ▸ dvd_zero p); omega⟩
        left_inv := fun j ↦ Fin.ext (by simp)
        right_inv := fun k ↦ Subtype.ext (by
          dsimp only; have hk0 : k.1 ≠ 0 := fun h0 ↦ k.2.2 (h0 ▸ dvd_zero p); omega) }
    rw [← Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_fin]
  | succ m' =>
    have hne : m' + 1 + 1 ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    have hpm_gt : 1 < p ^ (m' + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m')
    let e₂ : Fin p ≃ {k : ℕ // k < p ^ (m' + 1 + 1) ∧ ¬ p ∣ k ∧ k ≡ 1 [MOD p ^ (m' + 1)]} :=
      { toFun := fun j ↦
          ⟨1 + j.1 * p ^ (m' + 1), by
            calc 1 + j.1 * p ^ (m' + 1) < (j.1 + 1) * p ^ (m' + 1) := by nlinarith
              _ ≤ p * p ^ (m' + 1) := Nat.mul_le_mul_right _ j.2
              _ = p ^ (m' + 1 + 1) := (pow_succ' p (m' + 1)).symm,
            fun hpk ↦ hp.not_dvd_one ((Nat.dvd_add_left
              (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero m')) j.1)).mp hpk),
            by change (1 + j.1 * p ^ (m' + 1)) % p ^ (m' + 1) = 1 % p ^ (m' + 1)
               rw [Nat.add_mul_mod_self_right]⟩
        invFun := fun k ↦ ⟨k.1 / p ^ (m' + 1), by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          exact (pow_succ' p (m' + 1) ▸ k.2.1 : k.1 < p * p ^ (m' + 1))⟩
        left_inv := fun j ↦ Fin.ext (by
          change (1 + j.1 * p ^ (m' + 1)) / p ^ (m' + 1) = j.1
          rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hpm_gt, zero_add])
        right_inv := fun k ↦ Subtype.ext (by
          change 1 + (k.1 / p ^ (m' + 1)) * p ^ (m' + 1) = k.1
          have hmod : k.1 % p ^ (m' + 1) = 1 := by
            have := k.2.2.2; change k.1 % p ^ (m' + 1) = 1 % p ^ (m' + 1) at this
            rwa [Nat.mod_eq_of_lt hpm_gt] at this
          have := Nat.div_add_mod k.1 (p ^ (m' + 1)); rw [hmod] at this; linarith) }
    rw [← Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### 4. Bad Pairs, Energy Functional, and the Subtree-Flip Lemma -/

/-- A pair `(g₁, g₂)` of elements of $\cup \mathcal{C}_G^{(p)}$ is a bad pair for an isomorphism
`f : Γ_p(C_G^(p)) ≅ Γ_p(C_H^(p))` if `g₁ ≠ g₂` and `f g₁`, `f g₂` generate the same cyclic
subgroup of `H`. -/
def IsBadPair {G H : Type*} [Group G] [Group H] {p : ℕ}
    (f : (inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).Iso
      (inducedPowerMapDigraph (pCyclicSubgroups H p) (p : ℤ)))
    (g₁ g₂ : sUnionSubgroups (pCyclicSubgroups G p)) : Prop :=
  g₁ ≠ g₂ ∧ Subgroup.zpowers (f g₁).1 = Subgroup.zpowers (f g₂).1

theorem isBadPair_iff {G H : Type*} [Group G] [Group H] {p : ℕ}
    (f : (inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).Iso
      (inducedPowerMapDigraph (pCyclicSubgroups H p) (p : ℤ)))
    {g₁ g₂ : sUnionSubgroups (pCyclicSubgroups G p)} :
    IsBadPair f g₁ g₂ ↔ g₁ ≠ g₂ ∧ Subgroup.zpowers (f g₁).1 = Subgroup.zpowers (f g₂).1 := by rfl

private lemma IsBadPair.symm {G H : Type*} [Group G] [Group H] {p : ℕ}
    {f : (pDigraph G p).Iso (pDigraph H p)} {g₁ g₂ : pUnion G p} (h : IsBadPair f g₁ g₂) :
    IsBadPair f g₂ g₁ := ⟨h.1.symm, h.2.symm⟩

private lemma IsBadPair.orderOf_eq {G H : Type*} [Group G] [Group H]
    {p : ℕ} (hp : p.Prime) {f : (pDigraph G p).Iso (pDigraph H p)} {g₁ g₂ : pUnion G p}
    (h : IsBadPair f g₁ g₂) : orderOf g₁.1 = orderOf g₂.1 := by
  rw [← pPowerMap_map_orderOf hp f g₁, ← pPowerMap_map_orderOf hp f g₂,
    ← Nat.card_zpowers, ← Nat.card_zpowers, h.2]

private lemma IsBadPair.factorization_pos {G H : Type*} [Group G] [Group H]
    {p : ℕ} (hp : p.Prime) {f : (pDigraph G p).Iso (pDigraph H p)} {g₁ g₂ : pUnion G p}
    (h : IsBadPair f g₁ g₂) : 1 ≤ (orderOf g₁.1).factorization p := by
  by_contra hlt
  have h0 : (orderOf g₁.1).factorization p = 0 := by omega
  have ho₁ : orderOf g₁.1 = 1 := by rw [orderOf_eq_prime_pow_fac hp g₁.2, h0, pow_zero]
  exact h.1 (Subtype.ext ((orderOf_eq_one_iff.mp ho₁).trans
    (orderOf_eq_one_iff.mp (h.orderOf_eq hp ▸ ho₁)).symm))

/-- The energy functional $\mathcal{E}(f) = \sum_{1 \le i < j \le s} d_f(g_i, g_j)$ associated to
an isomorphism `f : Γ_p(C_G^(p)) ≅ Γ_p(C_H^(p))` relative to a generator set `S`, expressed as
half the sum over ordered bad pairs in `S`. -/
noncomputable def badPairEnergy {G H : Type*} [Group G] [Fintype G] [Group H]
    {p : ℕ} (S : Set G)
    (f : (inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).Iso
      (inducedPowerMapDigraph (pCyclicSubgroups H p) (p : ℤ))) : ℚ := by
  classical
  exact (2 : ℚ)⁻¹ * ∑ x : pUnion G p × pUnion G p,
    if x.1.1 ∈ S ∧ x.2.1 ∈ S ∧ IsBadPair f x.1 x.2 then
      ((Fintype.card G : ℚ) ^ (2 * (orderOf x.1.1).factorization p))⁻¹
    else 0

theorem badPairEnergy_nonneg {G H : Type*} [Group G] [Fintype G] [Group H]
    {p : ℕ} (S : Set G)
    (f : (inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).Iso
      (inducedPowerMapDigraph (pCyclicSubgroups H p) (p : ℤ))) :
    0 ≤ badPairEnergy S f := by
  classical
  unfold badPairEnergy
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

theorem badPairEnergy_eq_zero_iff {G H : Type*} [Group G] [Fintype G] [Group H]
    {p : ℕ} (S : Set G)
    (f : (inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).Iso
      (inducedPowerMapDigraph (pCyclicSubgroups H p) (p : ℤ))) :
    badPairEnergy S f = 0 ↔
      ∀ g₁ g₂ : sUnionSubgroups (pCyclicSubgroups G p),
        g₁.1 ∈ S → g₂.1 ∈ S → ¬ IsBadPair f g₁ g₂ := by
  classical
  unfold badPairEnergy
  rw [mul_eq_zero, or_iff_right (by norm_num : (2 : ℚ)⁻¹ ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity)]
  constructor
  · intro h g₁ g₂ hg₁ hg₂ hbad
    have hterm := h (g₁, g₂) (Finset.mem_univ _)
    simp only [hg₁, hg₂, hbad, and_self, ↓reduceIte] at hterm
    have hG : (0 : ℚ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    exact (by positivity : (0 : ℚ) <
      ((Fintype.card G : ℚ) ^ (2 * (orderOf g₁.1).factorization p))⁻¹).ne' hterm
  · intro h x _
    by_cases hx : x.1.1 ∈ S ∧ x.2.1 ∈ S ∧ IsBadPair f x.1 x.2
    · exact (h x.1 x.2 hx.1 hx.2.1 hx.2.2).elim
    · simp [hx]

/-! #### Subtree-Flip Automorphism Construction -/

private lemma pSubtree_disjoint {H : Type*} [Group H] {p : ℕ} (hp : p.Prime)
    {h₁ h₂ : pUnion H p} {d : ℕ} (hd : 1 ≤ d) (hne : h₁ ≠ h₂)
    (ho₁ : orderOf h₁.1 = p ^ d) (ho₂ : orderOf h₂.1 = p ^ d) (x : pUnion H p) :
    ¬ ((∃ k₁ : ℕ, x.1 ^ (p ^ k₁) = h₁.1) ∧ (∃ k₂ : ℕ, x.1 ^ (p ^ k₂) = h₂.1)) := by
  rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have hlt_contra : ∀ (a b : pUnion H p) (i j : ℕ), orderOf a.1 = p ^ d → orderOf b.1 = p ^ d →
      x.1 ^ (p ^ i) = a.1 → x.1 ^ (p ^ j) = b.1 → i < j → False := by
    intro a b i j hoa hob hi hj hij
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hij
    have hb : b.1 = a.1 ^ (p ^ (r + 1)) := by
      rw [← hj, hr, show i + r + 1 = i + (r + 1) by omega, pow_add, pow_mul, hi]
    have hb_pow : b.1 ^ (p ^ (d - 1)) = 1 := by
      rw [hb, ← pow_mul, ← pow_add]
      exact orderOf_dvd_iff_pow_eq_one.mp (hoa ▸ Nat.pow_dvd_pow p (by omega))
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (hob ▸ orderOf_dvd_iff_pow_eq_one.mpr hb_pow)
    omega
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hlt_contra h₁ h₂ k₁ k₂ ho₁ ho₂ hk₁ hk₂ hlt
  · exact hne (Subtype.ext (hk₁.symm.trans hk₂))
  · exact hlt_contra h₂ h₁ k₂ k₁ ho₂ ho₁ hk₂ hk₁ hgt

private lemma pSubtree_root_no_out_edge {H : Type*} [Group H] {p : ℕ} (hp : p.Prime)
    {h : pUnion H p} {d : ℕ} (hd : 1 ≤ d) (ho : orderOf h.1 = p ^ d) :
    ¬ (∃ k : ℕ, (h.1 ^ p) ^ (p ^ k) = h.1) := by
  rintro ⟨k, hk⟩
  have hpow : h.1 ^ (p ^ (d - 1)) = 1 := by
    rw [← hk, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']
    exact orderOf_dvd_iff_pow_eq_one.mp (ho ▸ Nat.pow_dvd_pow p (by omega))
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (ho ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow)
  omega

private lemma pSubtree_iso_map_root {H : Type*} [Group H] {p : ℕ} (hp : p.Prime)
    {h₁ h₂ : pUnion H p} {d : ℕ} (hd : 1 ≤ d) (ho₁ : orderOf h₁.1 = p ^ d)
    (τ : (pSubtree H p h₁).Iso (pSubtree H p h₂)) :
    (τ ⟨h₁, 0, by simp⟩).1 = h₂ := by
  set y := τ ⟨h₁, 0, by simp⟩
  by_contra hne
  obtain ⟨k, hk⟩ := y.2
  cases k with
  | zero => simp only [pow_zero, pow_one] at hk; exact hne (Subtype.ext hk)
  | succ k' =>
    let yp : {x : pUnion H p | ∃ k : ℕ, x.1 ^ (p ^ k) = h₂.1} :=
      ⟨⟨y.1.1 ^ p, pow_mem_sUnionSubgroups y.1.2 p⟩, k', by
        change (y.1.1 ^ p) ^ (p ^ k') = h₂.1; rw [← pow_mul, ← pow_succ', hk]⟩
    have hadj' : (pSubtree H p h₁).Adj ⟨h₁, 0, by simp⟩ (τ.symm yp) := by
      simpa [y] using τ.symm.map_rel_iff.mpr (show (pSubtree H p h₂).Adj y yp by simp [yp])
    rw [pSubtree_adj] at hadj'
    obtain ⟨m, hm⟩ := (τ.symm yp).2
    exact pSubtree_root_no_out_edge hp hd ho₁ ⟨m, hadj' ▸ hm⟩

private lemma pSubtree_eq_root_of_orderOf_le {H : Type*} [Group H] {p : ℕ}
    (hp : p.Prime) {h x : pUnion H p} {d : ℕ} (hd : 1 ≤ d) (ho : orderOf h.1 = p ^ d)
    (hx : ∃ k : ℕ, x.1 ^ (p ^ k) = h.1) (hle : orderOf x.1 ≤ p ^ d) : x = h := by
  obtain ⟨k, hk⟩ := hx
  cases k with
  | zero => simp only [pow_zero, pow_one] at hk; exact Subtype.ext hk
  | succ k' =>
    obtain ⟨e, he⟩ := exists_orderOf_eq_prime_pow hp x.2
    have hed : e ≤ d := (Nat.pow_le_pow_iff_right hp.one_lt).mp (he ▸ hle)
    have hh_pow : h.1 ^ (p ^ (d - 1)) = 1 := by
      rw [← hk, ← pow_mul, ← pow_add]
      exact orderOf_dvd_iff_pow_eq_one.mp (he ▸ Nat.pow_dvd_pow p (by omega))
    have hdle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (ho ▸ orderOf_dvd_iff_pow_eq_one.mpr hh_pow)
    omega

private noncomputable def pSubtree_flip_iso {H : Type*} [Group H] {p : ℕ}
    (hp : p.Prime) {h₁ h₂ : pUnion H p} {d : ℕ} (hd : 1 ≤ d) (hne : h₁ ≠ h₂)
    (ho₁ : orderOf h₁.1 = p ^ d) (ho₂ : orderOf h₂.1 = p ^ d) (hpow : h₁.1 ^ p = h₂.1 ^ p)
    (τ : (pSubtree H p h₁).Iso (pSubtree H p h₂)) : (pDigraph H p).Iso (pDigraph H p) := by
  classical
  have hdisj := pSubtree_disjoint hp hd hne ho₁ ho₂
  have hτ_root := pSubtree_iso_map_root hp hd ho₁ τ
  have hτs_root := pSubtree_iso_map_root hp hd ho₂ τ.symm
  let flip : pUnion H p → pUnion H p := fun x ↦
    if hx₁ : ∃ k : ℕ, x.1 ^ (p ^ k) = h₁.1 then (τ ⟨x, hx₁⟩).1
    else if hx₂ : ∃ k : ℕ, x.1 ^ (p ^ k) = h₂.1 then (τ.symm ⟨x, hx₂⟩).1
    else x
  have hflip_T1 : ∀ (x : pUnion H p) (hx : ∃ k, x.1 ^ (p ^ k) = h₁.1),
      flip x = (τ ⟨x, hx⟩).1 := fun x hx ↦ by simp only [flip, hx, ↓reduceDIte]
  have hflip_T2 : ∀ (x : pUnion H p) (hx : ∃ k, x.1 ^ (p ^ k) = h₂.1),
      flip x = (τ.symm ⟨x, hx⟩).1 := fun x hx ↦ by
    have hnot₁ : ¬ ∃ k, x.1 ^ (p ^ k) = h₁.1 := fun h ↦ hdisj x ⟨h, hx⟩
    simp only [flip, hnot₁, hx, ↓reduceDIte]
  have hflip_out : ∀ (x : pUnion H p), (¬ ∃ k, x.1 ^ (p ^ k) = h₁.1) →
      (¬ ∃ k, x.1 ^ (p ^ k) = h₂.1) → flip x = x := fun x h1 h2 ↦ by
    simp only [flip, h1, h2, ↓reduceDIte]
  have hflip_invol : Function.Involutive flip := by
    intro x
    by_cases hx₁ : ∃ k, x.1 ^ (p ^ k) = h₁.1
    · have hfx := hflip_T1 x hx₁
      have hfx₂ : ∃ k, (flip x).1 ^ (p ^ k) = h₂.1 := hfx ▸ (τ ⟨x, hx₁⟩).2
      rw [hflip_T2 (flip x) hfx₂]
      have heq : (⟨flip x, hfx₂⟩ : {y | ∃ k, y.1 ^ (p ^ k) = h₂.1}) = τ ⟨x, hx₁⟩ := Subtype.ext hfx
      rw [heq, τ.symm_apply_apply]
    · by_cases hx₂ : ∃ k, x.1 ^ (p ^ k) = h₂.1
      · have hfx := hflip_T2 x hx₂
        have hfx₁ : ∃ k, (flip x).1 ^ (p ^ k) = h₁.1 := hfx ▸ (τ.symm ⟨x, hx₂⟩).2
        rw [hflip_T1 (flip x) hfx₁]
        have heq : (⟨flip x, hfx₁⟩ : {y | ∃ k, y.1 ^ (p ^ k) = h₁.1}) = τ.symm ⟨x, hx₂⟩ :=
          Subtype.ext hfx
        rw [heq, τ.apply_symm_apply]
      · rw [hflip_out x hx₁ hx₂, hflip_out x hx₁ hx₂]
  have hpow_branch : ∀ {a b : pUnion H p} (σ : (pSubtree H p a).Iso (pSubtree H p b)),
      orderOf a.1 = p ^ d → orderOf b.1 = p ^ d → a.1 ^ p = b.1 ^ p →
      (σ ⟨a, 0, by simp⟩).1 = b →
      (∀ y (hy : ∃ k, y.1 ^ (p ^ k) = a.1), flip y = (σ ⟨y, hy⟩).1) →
      (∀ y, (¬ ∃ k, y.1 ^ (p ^ k) = a.1) → (¬ ∃ k, y.1 ^ (p ^ k) = b.1) → flip y = y) →
      ∀ (x : pUnion H p), (∃ k, x.1 ^ (p ^ k) = a.1) →
        (flip ⟨x.1 ^ p, pow_mem_sUnionSubgroups x.2 p⟩).1 = (flip x).1 ^ p := by
    intro a b σ hoa hob hab hσ_root hfa hfout x hx
    let xp : pUnion H p := ⟨x.1 ^ p, pow_mem_sUnionSubgroups x.2 p⟩
    by_cases hxa : x = a
    · subst hxa
      have hna : ¬ ∃ k, xp.1 ^ (p ^ k) = x.1 := pSubtree_root_no_out_edge hp hd hoa
      have hnb : ¬ ∃ k, xp.1 ^ (p ^ k) = b.1 := by
        change ¬ ∃ k, (x.1 ^ p) ^ (p ^ k) = b.1
        rw [hab]; exact pSubtree_root_no_out_edge hp hd hob
      rw [hfout xp hna hnb, hfa x hx, hσ_root]
      exact hab
    · obtain ⟨k, hk⟩ := hx
      have hk_ne : k ≠ 0 := fun h0 ↦ by
        rw [h0, pow_zero, pow_one] at hk; exact hxa (Subtype.ext hk)
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      have hxp : ∃ m, xp.1 ^ (p ^ m) = a.1 :=
        ⟨k', by change (x.1 ^ p) ^ (p ^ k') = a.1; rw [← pow_mul, ← pow_succ', hk]⟩
      rw [hfa xp hxp, hfa x ⟨k' + 1, hk⟩]
      have hadj := σ.map_rel_iff.mpr (show (pSubtree H p a).Adj ⟨x, ⟨k' + 1, hk⟩⟩ ⟨xp, hxp⟩ by
        simp [xp])
      rw [pSubtree_adj] at hadj; exact hadj
  have hflip_pow : ∀ x : pUnion H p,
      (flip ⟨x.1 ^ p, pow_mem_sUnionSubgroups x.2 p⟩).1 = (flip x).1 ^ p := by
    intro x
    by_cases hx₁ : ∃ k, x.1 ^ (p ^ k) = h₁.1
    · exact hpow_branch τ ho₁ ho₂ hpow hτ_root hflip_T1 hflip_out x hx₁
    · by_cases hx₂ : ∃ k, x.1 ^ (p ^ k) = h₂.1
      · exact hpow_branch τ.symm ho₂ ho₁ hpow.symm hτs_root hflip_T2
          (fun y h2 h1 ↦ hflip_out y h1 h2) x hx₂
      · let xp : pUnion H p := ⟨x.1 ^ p, pow_mem_sUnionSubgroups x.2 p⟩
        have hxp₁ : ¬ ∃ m, xp.1 ^ (p ^ m) = h₁.1 := fun ⟨m, hm⟩ ↦
          hx₁ ⟨m + 1, by rw [pow_succ', pow_mul]; exact hm⟩
        have hxp₂ : ¬ ∃ m, xp.1 ^ (p ^ m) = h₂.1 := fun ⟨m, hm⟩ ↦
          hx₂ ⟨m + 1, by rw [pow_succ', pow_mul]; exact hm⟩
        rw [hflip_out xp hxp₁ hxp₂, hflip_out x hx₁ hx₂]
  let e := hflip_invol.toPerm flip
  exact
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        simp only [inducedPowerMapDigraph_adj, zpow_natCast]
        change (flip y).1 = (flip x).1 ^ p ↔ y.1 = x.1 ^ p
        let xp : pUnion H p := ⟨x.1 ^ p, pow_mem_sUnionSubgroups x.2 p⟩
        exact ⟨fun h ↦ congrArg Subtype.val (hflip_invol.injective
            (Subtype.ext (h.trans (hflip_pow x).symm))),
          fun h ↦ by rw [show y = xp from Subtype.ext h, hflip_pow x]⟩ }

private lemma pSubtree_flip_iso_apply_root {H : Type*} [Group H] {p : ℕ}
    (hp : p.Prime) {h₁ h₂ : pUnion H p} {d : ℕ} (hd : 1 ≤ d) (hne : h₁ ≠ h₂)
    (ho₁ : orderOf h₁.1 = p ^ d) (ho₂ : orderOf h₂.1 = p ^ d) (hpow : h₁.1 ^ p = h₂.1 ^ p)
    (τ : (pSubtree H p h₁).Iso (pSubtree H p h₂)) :
    pSubtree_flip_iso hp hd hne ho₁ ho₂ hpow τ h₁ = h₂ := by
  classical
  have h1 : ∃ k : ℕ, h₁.1 ^ (p ^ k) = h₁.1 := ⟨0, by simp⟩
  change (if hx₁ : ∃ k : ℕ, h₁.1 ^ (p ^ k) = h₁.1 then (τ ⟨h₁, hx₁⟩).1 else _) = h₂
  simp only [h1, ↓reduceDIte]
  exact pSubtree_iso_map_root hp hd ho₁ τ

private lemma pSubtree_flip_iso_apply_of_orderOf_le {H : Type*} [Group H] {p : ℕ}
    (hp : p.Prime) {h₁ h₂ : pUnion H p} {d : ℕ} (hd : 1 ≤ d) (hne : h₁ ≠ h₂)
    (ho₁ : orderOf h₁.1 = p ^ d) (ho₂ : orderOf h₂.1 = p ^ d) (hpow : h₁.1 ^ p = h₂.1 ^ p)
    (τ : (pSubtree H p h₁).Iso (pSubtree H p h₂)) {x : pUnion H p}
    (hle : orderOf x.1 ≤ p ^ d) (hx₁ : x ≠ h₁) (hx₂ : x ≠ h₂) :
    pSubtree_flip_iso hp hd hne ho₁ ho₂ hpow τ x = x := by
  classical
  have hnot₁ : ¬ ∃ k, x.1 ^ (p ^ k) = h₁.1 := fun h ↦
    hx₁ (pSubtree_eq_root_of_orderOf_le hp hd ho₁ h hle)
  have hnot₂ : ¬ ∃ k, x.1 ^ (p ^ k) = h₂.1 := fun h ↦
    hx₂ (pSubtree_eq_root_of_orderOf_le hp hd ho₂ h hle)
  change (if hx₁' : ∃ k, x.1 ^ (p ^ k) = h₁.1 then (τ ⟨x, hx₁'⟩).1
    else if hx₂' : ∃ k, x.1 ^ (p ^ k) = h₂.1 then (τ.symm ⟨x, hx₂'⟩).1
    else x) = x
  simp [hnot₁, hnot₂]

private lemma zpowers_pow_eq_of_zpowers_eq {G : Type*} [Group G] {x y : G}
    (h : Subgroup.zpowers x = Subgroup.zpowers y) (n : ℕ) :
    Subgroup.zpowers (x ^ n) = Subgroup.zpowers (y ^ n) := by
  have hle : ∀ {a b : G}, Subgroup.zpowers a = Subgroup.zpowers b →
      Subgroup.zpowers (a ^ n) ≤ Subgroup.zpowers (b ^ n) := fun hab ↦ by
    rw [Subgroup.zpowers_le]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hab ▸ Subgroup.mem_zpowers _)
    exact Subgroup.mem_zpowers_iff.mpr
      ⟨k, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk]⟩
  exact le_antisymm (hle h) (hle h.symm)

private lemma finite_pPowerMap_iso {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (p : ℕ) : Finite ((pDigraph G p).Iso (pDigraph H p)) :=
  Finite.of_injective (fun f ↦ (f : pUnion G p → pUnion H p)) (fun _ _ h ↦ DFunLike.coe_injective h)

/-- Existence of an isomorphism $\Gamma_p(\mathcal{C}_G^{(p)}) \cong \Gamma_p(\mathcal{C}_H^{(p)})$
without bad pairs relative to a compatible system of generators `S` for $\mathcal{C}_G^{(p)}$.
The result holds for every prime `p` (vacuously when `p` does not divide `|G|`). -/
theorem exists_pPowerMapDigraph_iso_no_bad_pairs {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] {p : ℕ} (hp : p.Prime) {S : Set G}
    (hS : IsCompatibleSystem (pCyclicSubgroups G p) S)
    (hiso : Nonempty ((inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).Iso
      (inducedPowerMapDigraph (pCyclicSubgroups H p) (p : ℤ)))) :
    ∃ f : (inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).Iso
        (inducedPowerMapDigraph (pCyclicSubgroups H p) (p : ℤ)),
      ∀ g₁ g₂ : sUnionSubgroups (pCyclicSubgroups G p),
        g₁.1 ∈ S → g₂.1 ∈ S → g₁ ≠ g₂ →
          Subgroup.zpowers (f g₁).1 ≠ Subgroup.zpowers (f g₂).1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  have : Finite ((pDigraph G p).Iso (pDigraph H p)) := finite_pPowerMap_iso p
  let _ : Fintype ((pDigraph G p).Iso (pDigraph H p)) := Fintype.ofFinite _
  obtain ⟨F₀⟩ := hiso
  obtain ⟨F, _, hF_min⟩ := Finset.exists_min_image Finset.univ (badPairEnergy S)
    ⟨F₀, Finset.mem_univ F₀⟩
  suffices hno : ∀ g₁ g₂ : pUnion G p, g₁.1 ∈ S → g₂.1 ∈ S → ¬ IsBadPair F g₁ g₂ by
    exact ⟨F, fun g₁ g₂ hg₁ hg₂ hne hgen ↦ hno g₁ g₂ hg₁ hg₂ ⟨hne, hgen⟩⟩
  by_contra hex
  push Not at hex
  let badPairs : Finset (pUnion G p × pUnion G p) :=
    Finset.univ.filter fun x ↦ x.1.1 ∈ S ∧ x.2.1 ∈ S ∧ IsBadPair F x.1 x.2
  have hbad_ne : badPairs.Nonempty :=
    let ⟨g₁, g₂, hg₁, hg₂, hbad⟩ := hex
    ⟨(g₁, g₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁, hg₂, hbad⟩⟩
  obtain ⟨⟨g₁, g₂⟩, hpair_mem, hpair_min⟩ := Finset.exists_min_image badPairs
    (fun x ↦ (orderOf x.1.1).factorization p) hbad_ne
  simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpair_mem
  rcases hpair_mem with ⟨hg₁S, hg₂S, hbad₁₂⟩
  set d : ℕ := (orderOf g₁.1).factorization p
  have hd : 1 ≤ d := hbad₁₂.factorization_pos hp
  have hord_g₁ : orderOf g₁.1 = p ^ d := orderOf_eq_prime_pow_fac hp g₁.2
  have hord_g₂ : orderOf g₂.1 = p ^ d := (hbad₁₂.orderOf_eq hp).symm.trans hord_g₁
  have hne1_of_ord : ∀ {x : G}, orderOf x = p ^ d → x ≠ 1 := fun hx h1 ↦ by
    rw [h1, orderOf_one] at hx; have := one_lt_pow₀ hp.one_lt (by omega : d ≠ 0); omega
  -- Step 1: g₁^p = g₂^p, so h₁^p = h₂^p, h₁ ≈ h₂, and g₁ ≈ g₂.
  let g₁p : pUnion G p := ⟨g₁.1 ^ p, pow_mem_sUnionSubgroups g₁.2 p⟩
  let g₂p : pUnion G p := ⟨g₂.1 ^ p, pow_mem_sUnionSubgroups g₂.2 p⟩
  have hg₁pS : g₁p.1 ∈ S := hS.pow_prime_mem hp hg₁S (hne1_of_ord hord_g₁)
  have hg₂pS : g₂p.1 ∈ S := hS.pow_prime_mem hp hg₂S (hne1_of_ord hord_g₂)
  have hfac_g₁p : (orderOf g₁p.1).factorization p = d - 1 := by
    rw [orderOf_pow_prime_of_prime_pow hp hd hord_g₁, hp.factorization_pow, Finsupp.single_eq_same]
  have hFg₁p : (F g₁p).1 = (F g₁).1 ^ p := (pPowerMap_map_pow_iff F g₁ g₁p).mpr rfl
  have hFg₂p : (F g₂p).1 = (F g₂).1 ^ p := (pPowerMap_map_pow_iff F g₂ g₂p).mpr rfl
  have hzp_p : Subgroup.zpowers (F g₁p).1 = Subgroup.zpowers (F g₂p).1 := by
    rw [hFg₁p, hFg₂p]; exact zpowers_pow_eq_of_zpowers_eq hbad₁₂.2 p
  have hgp_eq : g₁p = g₂p := by
    by_contra hne
    have hle := hpair_min (g₁p, g₂p)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁pS, hg₂pS, hne, hzp_p⟩)
    dsimp only at hle; rw [hfac_g₁p] at hle; omega
  set h₁ : pUnion H p := F g₁
  set h₂ : pUnion H p := F g₂
  have hh₁₂_approx : ApproxRel H p h₁ h₂ :=
    approx_of_zpowers_eq_and_pow_eq hp hbad₁₂.2 (by rw [← hFg₁p, ← hFg₂p, hgp_eq])
  have hg₁₂_approx : ApproxRel G p g₁ g₂ := (pPowerMap_approxRel_iff F g₁ g₂).mp hh₁₂_approx
  -- Step 2: Counting argument to produce h' ≈ h₁ outside ∪_{g ∈ A} ⟨F g⟩.
  let A : Finset (pUnion G p) := Finset.univ.filter fun g ↦ g.1 ∈ S ∧ ApproxRel G p g g₁
  have hg₁A : g₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁S, ApproxRel.refl g₁⟩
  have hg₂A : g₂ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₂S, hg₁₂_approx.symm⟩
  have hS_inj : ∀ a b : pUnion G p, a.1 ∈ S → b.1 ∈ S →
      Subgroup.zpowers a.1 = Subgroup.zpowers b.1 → a = b := fun a b haS hbS hzp ↦ by
    have hS' := isCompatibleSystem_iff.mp hS
    obtain ⟨g₀, _, huniq⟩ := hS'.2.2.1 (Subgroup.zpowers a.1) (hS'.2.1 a.1 haS)
    exact Subtype.ext ((huniq a.1 ⟨haS, rfl⟩).trans (huniq b.1 ⟨hbS, hzp.symm⟩).symm)
  set N : ℕ := if d = 1 then p - 1 else p
  have hN_pos : 0 < N := by
    dsimp only [N]; split_ifs
    · have := hp.two_le; omega
    · exact hp.pos
  let X_G : Finset (pUnion G p) := Finset.univ.filter fun x ↦ ApproxRel G p x g₁
  let X_H : Finset (pUnion H p) := Finset.univ.filter fun y ↦ ApproxRel H p y h₁
  have hX_card : X_G.card = X_H.card := Finset.card_bij (fun x _ ↦ F x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (pPowerMap_approxRel_iff F x g₁).mpr (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ F.injective h)
    (fun y hy ↦ ⟨F.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (pPowerMap_approxRel_iff F (F.symm y) g₁).mp (by
        simpa [h₁] using (Finset.mem_filter.mp hy).2)⟩, F.apply_symm_apply y⟩)
  let B_G : pUnion G p → Finset (pUnion G p) := fun g ↦
    Finset.univ.filter fun x ↦ Subgroup.zpowers x.1 = Subgroup.zpowers g.1 ∧ ApproxRel G p g x
  let B_H : pUnion G p → Finset (pUnion H p) := fun g ↦
    Finset.univ.filter fun y ↦
      Subgroup.zpowers y.1 = Subgroup.zpowers (F g).1 ∧ ApproxRel H p (F g) y
  have hBG_card : ∀ g ∈ A, (B_G g).card = N := fun g hg ↦ by
    have hord_g := ((Finset.mem_filter.mp hg).2.2.orderOf_eq hp).trans hord_g₁
    have hc := card_zpowers_eq_and_approx hp hd hord_g
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc; exact hc
  have hBH_card : ∀ g ∈ A, (B_H g).card = N := fun g hg ↦ by
    have hord_Fg := (pPowerMap_map_orderOf hp F g).trans
      (((Finset.mem_filter.mp hg).2.2.orderOf_eq hp).trans hord_g₁)
    have hc := card_zpowers_eq_and_approx hp hd hord_Fg
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc; exact hc
  have hlower : A.card * N ≤ X_H.card := by
    rw [← hX_card]
    have hsub : A.biUnion B_G ⊆ X_G := fun x hx ↦ by
      obtain ⟨g, hgA, hgx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hgx).2.2.symm.trans (Finset.mem_filter.mp hgA).2.2⟩
    have hdisj_BG : Set.PairwiseDisjoint (A : Set (pUnion G p)) B_G := fun a ha b hb hab ↦ by
      change Disjoint (B_G a) (B_G b)
      rw [Finset.disjoint_left]
      intro x hxa hxb
      exact hab (hS_inj a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
        ((Finset.mem_filter.mp hxa).2.1.symm.trans (Finset.mem_filter.mp hxb).2.1))
    calc A.card * N = ∑ g ∈ A, (B_G g).card := by
          rw [Finset.sum_congr rfl hBG_card, Finset.sum_const, smul_eq_mul]
      _ = (A.biUnion B_G).card := (Finset.card_biUnion hdisj_BG).symm
      _ ≤ X_G.card := Finset.card_le_card hsub
  have hBH_eq : B_H g₁ = B_H g₂ := by
    ext y; simp only [B_H, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (by rw [hbad₁₂.2])
      ⟨fun h ↦ hh₁₂_approx.symm.trans h, fun h ↦ hh₁₂_approx.trans h⟩
  have hupper : (A.biUnion B_H).card < X_H.card := by
    have hsub_u : A.biUnion B_H ⊆ (A.erase g₂).biUnion B_H := fun y hy ↦ by
      obtain ⟨g, hgA, hgy⟩ := Finset.mem_biUnion.mp hy
      by_cases hg₂ : g = g₂
      · subst hg₂
        exact Finset.mem_biUnion.mpr ⟨g₁, Finset.mem_erase.mpr ⟨hbad₁₂.1, hg₁A⟩, hBH_eq ▸ hgy⟩
      · exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hg₂, hgA⟩, hgy⟩
    have hcard_le : (A.biUnion B_H).card ≤ (A.card - 1) * N := calc
      (A.biUnion B_H).card ≤ ((A.erase g₂).biUnion B_H).card := Finset.card_le_card hsub_u
      _ ≤ ∑ g ∈ A.erase g₂, (B_H g).card := Finset.card_biUnion_le
      _ = (A.card - 1) * N := by
        rw [Finset.sum_congr rfl (fun g hg ↦ hBH_card g (Finset.mem_of_mem_erase hg)),
          Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hg₂A]
    have hA_pos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨g₁, hg₁A⟩
    have hlt : (A.card - 1) * N < A.card * N := by
      rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left N hA_pos; omega
    exact lt_of_le_of_lt hcard_le (lt_of_lt_of_le hlt hlower)
  have hex_h' : (X_H \ A.biUnion B_H).Nonempty := by
    rw [← Finset.card_pos]; have := Finset.le_card_sdiff (A.biUnion B_H) X_H; omega
  obtain ⟨h', hh'_mem⟩ := hex_h'
  have hh'_X : ApproxRel H p h' h₁ :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hh'_mem).1).2
  have hh'_not_zp : ∀ g ∈ A, Subgroup.zpowers h'.1 ≠ Subgroup.zpowers (F g).1 := fun g hgA hzp ↦
    (Finset.mem_sdiff.mp hh'_mem).2 (Finset.mem_biUnion.mpr ⟨g, hgA, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hzp,
        ((pPowerMap_approxRel_iff F g g₁).mpr (Finset.mem_filter.mp hgA).2.2).trans hh'_X.symm⟩⟩)
  have hh₁_ne_h' : h₁ ≠ h' := fun heq ↦ hh'_not_zp g₁ hg₁A (by rw [show F g₁ = h₁ from rfl, heq])
  set g' : pUnion G p := F.symm h'
  have hg'_notS : g'.1 ∉ S := fun hg'S ↦ hh'_not_zp g' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hg'S, (pPowerMap_approxRel_iff F g' g₁).mp (by simpa [g', h₁] using hh'_X)⟩) (by simp [g'])
  -- Step 3: Build the subtree-flip automorphism Θ and composed isomorphism Ψ = Θ ∘ F.
  have hord_h₁ : orderOf h₁.1 = p ^ d := (pPowerMap_map_orderOf hp F g₁).trans hord_g₁
  have hord_h' : orderOf h'.1 = p ^ d := (hh'_X.orderOf_eq hp).trans hord_h₁
  obtain ⟨τ⟩ := hh'_X.symm.1
  let Θ := pSubtree_flip_iso hp hd hh₁_ne_h' hord_h₁ hord_h' hh'_X.symm.2 τ
  let Ψ := F.trans Θ
  have hΨ_g₁ : Ψ g₁ = h' :=
    pSubtree_flip_iso_apply_root hp hd hh₁_ne_h' hord_h₁ hord_h' hh'_X.symm.2 τ
  have hΨ_eq_F : ∀ g : pUnion G p, g.1 ∈ S → (orderOf g.1).factorization p ≤ d → g ≠ g₁ →
      Ψ g = F g := fun g hgS hfac hne₁ ↦ by
    have hle : orderOf (F g).1 ≤ p ^ d := by
      rw [pPowerMap_map_orderOf hp F g, orderOf_eq_prime_pow_fac hp g.2]
      exact Nat.pow_le_pow_right hp.pos hfac
    exact pSubtree_flip_iso_apply_of_orderOf_le hp hd hh₁_ne_h' hord_h₁ hord_h'
      hh'_X.symm.2 τ hle (fun h ↦ hne₁ (F.injective h))
      (fun h ↦ hg'_notS ((show g = g' from
        F.injective (h.trans (F.apply_symm_apply h').symm)) ▸ hgS))
  -- Step 4: Analyze bad pairs of Ψ of order ≤ p^d.
  have hΨ_no_g₁ : ∀ b : pUnion G p, b.1 ∈ S → ¬ IsBadPair Ψ g₁ b := by
    intro b hbS hbad
    have hord_b : orderOf b.1 = p ^ d := (hbad.orderOf_eq hp).symm.trans hord_g₁
    have hfac_b : (orderOf b.1).factorization p = d := by
      rw [hord_b, hp.factorization_pow, Finsupp.single_eq_same]
    have hΨb : Ψ b = F b := hΨ_eq_F b hbS (le_of_eq hfac_b) hbad.1.symm
    let bp : pUnion G p := ⟨b.1 ^ p, pow_mem_sUnionSubgroups b.2 p⟩
    have hbpS : bp.1 ∈ S := hS.pow_prime_mem hp hbS (hne1_of_ord hord_b)
    have hfac_bp : (orderOf bp.1).factorization p = d - 1 := by
      rw [orderOf_pow_prime_of_prime_pow hp hd hord_b, hp.factorization_pow, Finsupp.single_eq_same]
    have hg₁p_ne : g₁p ≠ g₁ := fun h ↦ by
      have := congrArg (fun z : pUnion G p ↦ (orderOf z.1).factorization p) h
      rw [hfac_g₁p] at this; change d - 1 = d at this; omega
    have hbp_ne : bp ≠ g₁ := fun h ↦ by
      have := congrArg (fun z : pUnion G p ↦ (orderOf z.1).factorization p) h
      rw [hfac_bp] at this; change d - 1 = d at this; omega
    have hΨg₁p : Ψ g₁p = F g₁p := hΨ_eq_F g₁p hg₁pS (by omega) hg₁p_ne
    have hΨbp : Ψ bp = F bp := hΨ_eq_F bp hbpS (by omega) hbp_ne
    have hzp_bp : Subgroup.zpowers (F g₁p).1 = Subgroup.zpowers (F bp).1 := by
      rw [← hΨg₁p, ← hΨbp, (pPowerMap_map_pow_iff Ψ g₁ g₁p).mpr rfl,
        (pPowerMap_map_pow_iff Ψ b bp).mpr rfl]
      exact zpowers_pow_eq_of_zpowers_eq hbad.2 p
    have hg₁p_eq_bp : g₁p = bp := by
      by_contra hne
      have hle := hpair_min (g₁p, bp)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁pS, hbpS, hne, hzp_bp⟩)
      dsimp only at hle; rw [hfac_g₁p] at hle; omega
    have hpow_h'b : h'.1 ^ p = (F b).1 ^ p := by
      rw [← hΨ_g₁, ← hΨb, ← (pPowerMap_map_pow_iff Ψ g₁ g₁p).mpr rfl,
        ← (pPowerMap_map_pow_iff Ψ b bp).mpr rfl, hg₁p_eq_bp]
    have hzp_h'b : Subgroup.zpowers h'.1 = Subgroup.zpowers (F b).1 := by
      rw [← hΨ_g₁, ← hΨb]; exact hbad.2
    have happ_b : ApproxRel G p b g₁ := (pPowerMap_approxRel_iff F b g₁).mp
      ((approx_of_zpowers_eq_and_pow_eq hp hzp_h'b hpow_h'b).symm.trans hh'_X)
    exact hh'_not_zp b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS, happ_b⟩) hzp_h'b
  have hΨ_le_imp_F : ∀ a b : pUnion G p, a.1 ∈ S → b.1 ∈ S →
      (orderOf a.1).factorization p ≤ d → IsBadPair Ψ a b → IsBadPair F a b := by
    intro a b haS hbS hfac hbad
    have hfac_b : (orderOf b.1).factorization p ≤ d := by rw [← hbad.orderOf_eq hp]; exact hfac
    have hΨa := hΨ_eq_F a haS hfac (fun h ↦ hΨ_no_g₁ b hbS (h ▸ hbad))
    have hΨb := hΨ_eq_F b hbS hfac_b (fun h ↦ hΨ_no_g₁ a haS (h ▸ hbad.symm))
    exact ⟨hbad.1, by rw [← hΨa, ← hΨb]; exact hbad.2⟩
  -- Step 5: Energy comparison showing badPairEnergy S Ψ < badPairEnergy S F.
  let term : (pDigraph G p).Iso (pDigraph H p) → pUnion G p × pUnion G p → ℚ := fun f x ↦
    if x.1.1 ∈ S ∧ x.2.1 ∈ S ∧ IsBadPair f x.1 x.2 then
      ((Fintype.card G : ℚ) ^ (2 * (orderOf x.1.1).factorization p))⁻¹
    else 0
  have hE_eq : ∀ f, badPairEnergy S f = (2 : ℚ)⁻¹ * ∑ x, term f x := fun _ ↦ rfl
  let P_le := Finset.univ.filter fun x : pUnion G p × pUnion G p ↦
    (orderOf x.1.1).factorization p ≤ d
  let P_gt := Finset.univ.filter fun x : pUnion G p × pUnion G p ↦
    ¬ (orderOf x.1.1).factorization p ≤ d
  have hsplit : ∀ f, ∑ x, term f x = (∑ x ∈ P_le, term f x) + ∑ x ∈ P_gt, term f x := fun f ↦
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : pUnion G p × pUnion G p ↦ (orderOf x.1.1).factorization p ≤ d) (term f)).symm
  set X : ℚ := ((Fintype.card G : ℚ) ^ (2 * d))⁻¹
  have hG_pos : (0 : ℚ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hG_ge1 : (1 : ℚ) ≤ Fintype.card G := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hX_pos : 0 < X := by positivity
  have hsum_le : (∑ x ∈ P_le, term Ψ x) + 2 * X ≤ ∑ x ∈ P_le, term F x := by
    let pairSet : Finset (pUnion G p × pUnion G p) := {(g₁, g₂), (g₂, g₁)}
    have hp_ne : (g₁, g₂) ≠ (g₂, g₁) := fun h ↦ hbad₁₂.1 (congrArg Prod.fst h)
    have hfac₂ : (orderOf g₂.1).factorization p = d := by
      rw [hord_g₂, hp.factorization_pow, Finsupp.single_eq_same]
    have hp_sub : pairSet ⊆ P_le := fun x hx ↦ by
      simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hfac₂⟩
    have hdiff_le : ∑ x ∈ P_le \ pairSet, term Ψ x ≤ ∑ x ∈ P_le \ pairSet, term F x := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hfac := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      dsimp only [term]; split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 ⟨h1.1, h1.2.1, hΨ_le_imp_F x.1 x.2 h1.1 h1.2.1 hfac h1.2.2⟩).elim
      · positivity
      · exact le_rfl
    have hpair_Ψ : ∑ x ∈ pairSet, term Ψ x = 0 := by
      rw [Finset.sum_pair hp_ne]
      have h1 : term Ψ (g₁, g₂) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hΨ_no_g₁ g₂ hg₂S h.2.2).elim
      have h2 : term Ψ (g₂, g₁) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hΨ_no_g₁ g₂ hg₂S h.2.2.symm).elim
      rw [h1, h2, add_zero]
    have hpair_F : ∑ x ∈ pairSet, term F x = 2 * X := by
      rw [Finset.sum_pair hp_ne]
      have h1 : term F (g₁, g₂) = X := by
        simp only [term, hg₁S, hg₂S, hbad₁₂, and_self, ↓reduceIte, X, d]
      have h2 : term F (g₂, g₁) = X := by
        simp only [term, hg₁S, hg₂S, hbad₁₂.symm, and_self, ↓reduceIte, hfac₂, X]
      rw [h1, h2]; ring
    rw [← Finset.sum_sdiff hp_sub, ← Finset.sum_sdiff hp_sub, hpair_Ψ, hpair_F, add_zero]
    linarith
  have hsum_gt_F : 0 ≤ ∑ x ∈ P_gt, term F x :=
    Finset.sum_nonneg fun _ _ ↦ by dsimp only [term]; split_ifs <;> positivity
  have hsum_gt_Ψ : ∑ x ∈ P_gt, term Ψ x ≤ X := by
    have hterm_le : ∀ x ∈ P_gt, term Ψ x ≤ ((Fintype.card G : ℚ) ^ (2 * (d + 1)))⁻¹ := fun x hx ↦ by
      have hgt : d + 1 ≤ (orderOf x.1.1).factorization p := by
        have := (Finset.mem_filter.mp hx).2; omega
      dsimp only [term]; split_ifs
      · rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact pow_le_pow_right₀ hG_ge1 (by omega)
      · positivity
    have hcard_Pgt : (P_gt.card : ℚ) ≤ (Fintype.card G : ℚ) ^ 2 := by
      have h1 : P_gt.card ≤ Fintype.card (pUnion G p × pUnion G p) := Finset.card_le_univ P_gt
      have h2 : Fintype.card (pUnion G p) ≤ Fintype.card G := Fintype.card_subtype_le _
      rw [Fintype.card_prod] at h1
      have h3 : P_gt.card ≤ Fintype.card G ^ 2 :=
        h1.trans ((Nat.mul_le_mul h2 h2).trans (le_of_eq (sq _).symm))
      exact_mod_cast h3
    calc ∑ x ∈ P_gt, term Ψ x
        ≤ (P_gt.card : ℚ) * ((Fintype.card G : ℚ) ^ (2 * (d + 1)))⁻¹ := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm_le
      _ ≤ (Fintype.card G : ℚ) ^ 2 * ((Fintype.card G : ℚ) ^ (2 * (d + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_Pgt (by positivity)
      _ = X := by
          dsimp only [X]; rw [show 2 * (d + 1) = 2 + 2 * d by omega, pow_add, mul_inv]
          field_simp [hG_pos.ne']
  have hlt_energy : badPairEnergy S Ψ < badPairEnergy S F := by
    rw [hE_eq Ψ, hE_eq F, hsplit Ψ, hsplit F]; linarith
  exact hlt_energy.not_ge (hF_min Ψ (Finset.mem_univ Ψ))

/-! ### 5. Corollary: $\Gamma_p(\mathcal{C}_G^{(p)}) \cong \Gamma_p(\mathcal{C}_H^{(p)})
\implies \Lambda(\mathcal{C}_G^{(p)}) \cong \Lambda(\mathcal{C}_H^{(p)})$ -/

private lemma pCyclicDigraph_emb_of_pPowerMapDigraph_iso {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] {p : ℕ} (hp : p.Prime)
    (hiso : Nonempty ((pDigraph G p).Iso (pDigraph H p))) :
    ∃ φ : pCyclicSubgroups G p → pCyclicSubgroups H p,
      Function.Injective φ ∧
      (∀ C, Nat.card (φ C).1 = Nat.card C.1) ∧
      (∀ C₁ C₂, C₂.1 < C₁.1 → (φ C₂).1 < (φ C₁).1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨S, hS⟩ := exists_compatibleSystem ⟨⊥, bot_mem_pCyclicSubgroups G p⟩
    (pCyclicSubgroups_subset_cyclicSubgroups G p)
  obtain ⟨F, hF_nobad⟩ := exists_pPowerMapDigraph_iso_no_bad_pairs hp hS hiso
  have hS' := isCompatibleSystem_iff.mp hS
  have hex_g : ∀ C : pCyclicSubgroups G p,
      ∃ g : pUnion G p, g.1 ∈ S ∧ Subgroup.zpowers g.1 = C.1 := fun C ↦ by
    obtain ⟨g, ⟨hgS, hgeq⟩, _⟩ := hS'.2.2.1 C.1 C.2
    exact ⟨⟨g, mem_sUnionSubgroups_iff.mpr ⟨C.1, C.2, hgeq ▸ Subgroup.mem_zpowers g⟩⟩, hgS, hgeq⟩
  let g_of : pCyclicSubgroups G p → pUnion G p := fun C ↦ (hex_g C).choose
  have hg_memS : ∀ C, (g_of C).1 ∈ S := fun C ↦ (hex_g C).choose_spec.1
  have hg_gen : ∀ C, Subgroup.zpowers (g_of C).1 = C.1 := fun C ↦ (hex_g C).choose_spec.2
  have hφ_mem : ∀ C : pCyclicSubgroups G p,
      Subgroup.zpowers (F (g_of C)).1 ∈ pCyclicSubgroups H p := fun C ↦ by
    obtain ⟨d, hd⟩ := exists_orderOf_eq_prime_pow hp (F (g_of C)).2
    exact mem_pCyclicSubgroups_iff.mpr ⟨inferInstance, d, by rw [Nat.card_zpowers, hd]⟩
  let φ : pCyclicSubgroups G p → pCyclicSubgroups H p :=
    fun C ↦ ⟨Subgroup.zpowers (F (g_of C)).1, hφ_mem C⟩
  have hφ_wt : ∀ C, Nat.card (φ C).1 = Nat.card C.1 := fun C ↦ by
    change Nat.card (Subgroup.zpowers (F (g_of C)).1) = Nat.card C.1
    rw [Nat.card_zpowers, pPowerMap_map_orderOf hp F (g_of C), ← Nat.card_zpowers, hg_gen C]
  have hφ_inj : Function.Injective φ := fun C₁ C₂ hEq ↦ by
    have hg_eq : g_of C₁ = g_of C₂ := by
      by_contra hne
      exact hF_nobad (g_of C₁) (g_of C₂) (hg_memS C₁) (hg_memS C₂) hne (congrArg Subtype.val hEq)
    exact Subtype.ext ((hg_gen C₁).symm.trans (by rw [hg_eq, hg_gen C₂]))
  have hφ_adj : ∀ C₁ C₂ : pCyclicSubgroups G p, C₂.1 < C₁.1 → (φ C₂).1 < (φ C₁).1 := by
    intro C₁ C₂ hlt
    have hpow := hS.pow_index_eq (hg_memS C₁) (hg_memS C₂)
      (by rw [hg_gen C₁, hg_gen C₂]; exact hlt.le)
    obtain ⟨a, ha⟩ := (mem_pCyclicSubgroups_iff.mp C₁.2).2
    obtain ⟨b, hb⟩ := (mem_pCyclicSubgroups_iff.mp C₂.2).2
    have hcard_lt : Nat.card C₂.1 < Nat.card C₁.1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_injective_not_surjective
        (fun x : C₂.1 ↦ (⟨x.1, hlt.le x.2⟩ : C₁.1))
        (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C₁.1 → G) h)) fun hsurj ↦ hlt.ne ?_
      refine le_antisymm hlt.le fun x hx ↦ ?_
      obtain ⟨⟨y, hy⟩, hyx⟩ := hsurj ⟨x, hx⟩
      have : y = x := congrArg (Subtype.val : C₁.1 → G) hyx
      exact this ▸ hy
    have hba : b < a := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hb ▸ ha ▸ hcard_lt)
    have hidx : Nat.card (Subgroup.zpowers (g_of C₁).1) /
        Nat.card (Subgroup.zpowers (g_of C₂).1) = p ^ (a - b) := by
      rw [hg_gen C₁, hg_gen C₂, ha, hb, ← Nat.pow_div hba.le hp.pos]
    rw [hidx] at hpow
    have hFpow := (pPowerMap_map_pow_prime_pow_iff F (a - b) (g_of C₁) (g_of C₂)).mpr hpow.symm
    have hle_φ : (φ C₂).1 ≤ (φ C₁).1 := by
      change Subgroup.zpowers (F (g_of C₂)).1 ≤ Subgroup.zpowers (F (g_of C₁)).1
      rw [Subgroup.zpowers_le, hFpow]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) (p ^ (a - b))
    exact lt_of_le_of_ne hle_φ fun heq ↦ hcard_lt.ne (by rw [← hφ_wt C₂, ← hφ_wt C₁, heq])
  exact ⟨φ, hφ_inj, hφ_wt, hφ_adj⟩

/-- If $\Gamma_p(\mathcal{C}_G^{(p)}) \cong \Gamma_p(\mathcal{C}_H^{(p)})$ for finite groups
`G, H` and a prime `p`, then $\Lambda(\mathcal{C}_G^{(p)}) \cong \Lambda(\mathcal{C}_H^{(p)})$
as vertex-weighted digraphs. -/
theorem pPowerMapDigraph_iso_imp_pCyclicDigraph_iso {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] {p : ℕ} (hp : p.Prime)
    (hiso : Nonempty ((inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).Iso
      (inducedPowerMapDigraph (pCyclicSubgroups H p) (p : ℤ)))) :
    Nonempty ((inducedCyclicDigraph (pCyclicSubgroups G p)).Iso
      (inducedCyclicDigraph (pCyclicSubgroups H p))) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  have : Finite (Subgroup G) := Finite.of_injective (fun C : Subgroup G ↦ (C : Set G))
    (fun _ _ h ↦ SetLike.ext' h)
  have : Finite (Subgroup H) := Finite.of_injective (fun C : Subgroup H ↦ (C : Set H))
    (fun _ _ h ↦ SetLike.ext' h)
  let _ : Fintype (pCyclicSubgroups G p) := Fintype.ofFinite _
  let _ : Fintype (pCyclicSubgroups H p) := Fintype.ofFinite _
  obtain ⟨φ, hφ_inj, hφ_wt, hφ_adj⟩ := pCyclicDigraph_emb_of_pPowerMapDigraph_iso hp hiso
  obtain ⟨ψ, hψ_inj, _, hψ_adj⟩ :=
    pCyclicDigraph_emb_of_pPowerMapDigraph_iso hp (let ⟨e⟩ := hiso; ⟨e.symm⟩)
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, le_antisymm (Fintype.card_le_of_injective φ hφ_inj)
      (Fintype.card_le_of_injective ψ hψ_inj)⟩
  let edgesG : Finset (pCyclicSubgroups G p × pCyclicSubgroups G p) :=
    Finset.univ.filter fun x ↦ x.2.1 < x.1.1
  let edgesH : Finset (pCyclicSubgroups H p × pCyclicSubgroups H p) :=
    Finset.univ.filter fun y ↦ y.2.1 < y.1.1
  have hle_GH : edgesG.card ≤ edgesH.card := Finset.card_le_card_of_injOn (fun x ↦ (φ x.1, φ x.2))
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hφ_adj x.1 x.2 (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (hφ_inj (congrArg Prod.fst h)) (hφ_inj (congrArg Prod.snd h)))
  have hle_HG : edgesH.card ≤ edgesG.card := Finset.card_le_card_of_injOn (fun y ↦ (ψ y.1, ψ y.2))
    (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hψ_adj y.1 y.2 (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (hψ_inj (congrArg Prod.fst h)) (hψ_inj (congrArg Prod.snd h)))
  have himg_eq : edgesG.image (fun x ↦ (φ x.1, φ x.2)) = edgesH :=
    Finset.eq_of_subset_of_card_le
      (fun y hy ↦ let ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
        hxy ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_adj x.1 x.2 (Finset.mem_filter.mp hx).2⟩)
      (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦
            Prod.ext (hφ_inj (congrArg Prod.fst h)) (hφ_inj (congrArg Prod.snd h))),
          le_antisymm hle_GH hle_HG])
  refine ⟨⟨⟨Equiv.ofBijective φ hbij, fun {C₁ C₂} ↦ ?_⟩,
    fun C ↦ by simpa [inducedCyclicDigraph_weight] using hφ_wt C⟩⟩
  simp only [inducedCyclicDigraph_adj, Equiv.ofBijective_apply]
  refine ⟨fun hlt ↦ ?_, hφ_adj C₁ C₂⟩
  have hmem : (φ C₁, φ C₂) ∈ edgesG.image (fun x ↦ (φ x.1, φ x.2)) :=
    himg_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  obtain ⟨⟨C₁', C₂'⟩, hmem', heq⟩ := Finset.mem_image.mp hmem
  rw [← hφ_inj (congrArg Prod.fst heq), ← hφ_inj (congrArg Prod.snd heq)]
  exact (Finset.mem_filter.mp hmem').2

/-! ### 6. Main Reduction on Finite Nilpotent Groups: $P_5 \le P_3$ -/

/-- For finite nilpotent groups `G` and `H`, $G \sim_5 H$ implies $G \sim_3 H$, i.e., $P_5 \le P_3$
on the class of finite nilpotent groups. -/
theorem rel₅_imp_rel₃_of_isNilpotent {G H : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    [Group H] [Finite H] [Group.IsNilpotent H] (h : Rel₅ G H) : Rel₃ G H := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  have hcard : Fintype.card G = Fintype.card H := by
    rw [← card_orderMultiset G, ← card_orderMultiset H, rel₆_iff.mp (rel₅_imp_rel₆ h)]
  refine rel₃_of_nilpotent_pCyclicSubgroups_iso (congrArg Nat.primeFactors hcard) ?_
  intro p hp _
  exact pPowerMapDigraph_iso_imp_pCyclicDigraph_iso hp (rel₅_imp_pPowerMapDigraph_iso h hp)

end Papers.arxiv_2609_20516
