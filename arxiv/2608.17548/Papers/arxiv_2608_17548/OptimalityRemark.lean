module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Sengoku, Haruki Watanabe, "Absence
   of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains",
   arXiv:2608.17548 (v1), https://arxiv.org/abs/2608.17548v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17548.OneLocal

import Mathlib.Tactic

/-!
# Optimality of the $N / 2$ Locality Bound via Powers of Trivial Conserved Quantities

This module formalizes the optimality Remark of Section II (`lines 266-275`) of Shunsuke
Sengoku and Haruki Watanabe, *Absence of nontrivial local conserved quantities in a class of
$U(1)$-symmetric spin-1 chains* (`arXiv:2608.17548v1`) under standard Lean axioms.

## Main declarations

- `totalSz_pow_commutator_u1Hamiltonian`, `totalSz_pow_commutator_frustrationFreeHamiltonian`,
  `u1Hamiltonian_pow_commutator`, `frustrationFreeHamiltonian_pow_commutator`: conservation of
  powers $(S^z)^n$ and $H^n$.
- `spin1Len_totalSz_sq_eq`, `repr_totalSz_sq_antipodal`:
  $\mathrm{len}((S^z)^2) = \lfloor N/2 \rfloor + 1$ for $N \ge 2$, with coefficient $2$ on the
  antipodal strings $E_{0, i} E_{0, i + \lfloor N/2 \rfloor}$.
- `spin1Len_totalSz_pow_eq`: $\mathrm{len}((S^z)^n) = N - \lceil N/n \rceil + 1$ for
  $2 \le n \le N$.
- `spin1Len_u1Hamiltonian_pow_eq`, `spin1Len_frustrationFreeHamiltonian_pow_eq`:
  $\mathrm{len}(H^n) = N - \lceil N/n \rceil + 2$ for $2 \le n$ and $2n \le N$.

## Source correspondence

- `ffspin_abs_v4.tex` (`arXiv:2608.17548v1`):
  - Section II Remark (`lines 266-275`): all declarations above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section ConservedPowers

private lemma site_ne_succ_opt {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := fun h ↦ by
  have h0 := periodicArc_injOn hN i (r₁ := 0) (r₂ := 1) (by omega) (by omega) (by simpa using h)
  omega

private lemma commutator_pow_right_eq_zero {A : Type*} [Ring A] {x y : A} (h : ⁅x, y⁆ = 0)
    (n : ℕ) : ⁅x ^ n, y⁆ = 0 := by
  have hxy : Commute x y := by rw [Commute, SemiconjBy]; simpa [Ring.lie_def, sub_eq_zero] using h
  rw [Ring.lie_def, (hxy.pow_left n).eq, sub_self]

/-- Every power $(S^z)^n$ commutes with `u1Hamiltonian N J`. -/
theorem totalSz_pow_commutator_u1Hamiltonian (N n : ℕ) [NeZero N] (J : U1Couplings) :
    ⁅totalSz N ^ n, u1Hamiltonian N J⁆ = 0 :=
  commutator_pow_right_eq_zero (commutator_totalSz_u1Hamiltonian N J) n

/-- Every power $(S^z)^n$ commutes with `frustrationFreeHamiltonian N Δ` (`Δ ≠ 0`). -/
theorem totalSz_pow_commutator_frustrationFreeHamiltonian (N n : ℕ) [NeZero N] {Δ : ℝ}
    (hΔ : Δ ≠ 0) : ⁅totalSz N ^ n, frustrationFreeHamiltonian N Δ⁆ = 0 := by
  rw [frustrationFreeHamiltonian_eq_u1Hamiltonian N hΔ]
  have h0 : ⁅totalSz N, u1Hamiltonian N (frustrationFreeCouplings Δ) +
      ((N : ℂ) * (1 + 2 * (Δ : ℂ)) ^ 2 / (9 * (Δ : ℂ))) • 1⁆ = 0 := by
    rw [lie_add, commutator_totalSz_u1Hamiltonian, zero_add, Ring.lie_def, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul, sub_self]
  exact commutator_pow_right_eq_zero h0 n

/-- Every power $H^n$ commutes with `H = u1Hamiltonian N J`. -/
theorem u1Hamiltonian_pow_commutator (N n : ℕ) [NeZero N] (J : U1Couplings) :
    ⁅u1Hamiltonian N J ^ n, u1Hamiltonian N J⁆ = 0 :=
  commutator_pow_right_eq_zero (lie_self _) n

/-- Every power $H^n$ commutes with `H = frustrationFreeHamiltonian N Δ`. -/
theorem frustrationFreeHamiltonian_pow_commutator (N n : ℕ) [NeZero N] (Δ : ℝ) :
    ⁅frustrationFreeHamiltonian N Δ ^ n, frustrationFreeHamiltonian N Δ⁆ = 0 :=
  commutator_pow_right_eq_zero (lie_self _) n

end ConservedPowers

section EqualSpacingAndBounds

private lemma basis_repr_sum_apply_opt {ι R M β : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] (b : Module.Basis ι R M) (s : Finset β) (f : β → M) (x : ι) :
    b.repr (∑ i ∈ s, f i) x = ∑ i ∈ s, b.repr (f i) x := by
  change (Finsupp.lapply x (R := R)) (b.repr (∑ i ∈ s, f i)) = _
  rw [map_sum, map_sum]; rfl

private lemma sum_pow_eq_sum_fin_listProd {α M : Type*} [Fintype α] [Semiring M]
    (A : α → M) : ∀ n : ℕ, (∑ j : α, A j) ^ n =
      ∑ f : Fin n → α, ((List.finRange n).map fun r ↦ A (f r)).prod
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', sum_pow_eq_sum_fin_listProd A n, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun ⟨a, g⟩ ↦ Prod.ext rfl (by ext i; rfl)
        right_inv := fun f ↦ by ext i; cases i using Fin.cases <;> rfl }
    rw [← Fintype.sum_prod_type (f := fun p : α × (Fin n → α) ↦
      A p.1 * ((List.finRange n).map fun r ↦ A (p.2 r)).prod)]
    refine Fintype.sum_equiv e _ _ fun ⟨a, g⟩ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    congr 1

private lemma list_perm_prod_eq_of_commute {M : Type*} [Monoid M]
    {l₁ l₂ : List M} (hp : l₁.Perm l₂) (hc : ∀ x ∈ l₁, ∀ y ∈ l₁, Commute x y) :
    l₁.prod = l₂.prod := by
  induction hp with
  | nil => rfl
  | @cons x l₁' l₂' _ ih =>
    simp only [List.prod_cons]
    rw [ih fun a ha b hb ↦ hc a (by simp [ha]) b (by simp [hb])]
  | @swap x y l =>
    simp only [List.prod_cons, ← mul_assoc]
    rw [(hc y (by simp) x (by simp)).eq]
  | trans h1 _ ih1 ih2 =>
    exact (ih1 hc).trans (ih2 fun a ha b hb ↦ hc a (h1.mem_iff.mpr ha) b (h1.mem_iff.mpr hb))

private lemma list_prod_mem_supportSubmodule {N : ℕ} [NeZero N]
    {A : ZMod N → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    {s : ZMod N → Finset (ZMod N)}
    (hsupp : ∀ j, A j ∈ supportSubmodule spin1Basis (s j))
    {ι : Type*} (l : List ι) (f : ι → ZMod N) {S : Finset (ZMod N)}
    (hS : ∀ r ∈ l, f r ∈ S) :
    (l.map fun r ↦ A (f r)).prod ∈ supportSubmodule spin1Basis (S.biUnion s) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact (mem_supportSubmodule_iff spin1Basis _ 1).mpr fun β hβ ↦ by
      have h1 : (1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) =
          piKroneckerBasis spin1Basis (fun _ ↦ none) := by simp [spin1Basis_none]
      rw [h1, Module.Basis.repr_self, Finsupp.single_apply] at hβ
      split_ifs at hβ with h
      · subst h; exact fun z hz ↦ False.elim ((mem_stringSupport_iff _ z).mp hz rfl)
      · contradiction
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hr_mem : A (f r) ∈ supportSubmodule spin1Basis (S.biUnion s) :=
      supportSubmodule_mono spin1Basis (Finset.subset_biUnion_of_mem s (hS r (by simp)))
        (hsupp (f r))
    simpa [Finset.union_self] using mul_mem_supportSubmodule_union spin1Basis spin1Basis_none
      hr_mem (ih fun x hx ↦ hS x (by simp [hx]))

private lemma ceilDiv_bounds {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    1 ≤ (N + n - 1) / n ∧ (N + n - 1) / n ≤ N ∧
      ((N + n - 1) / n - 1) * n < N ∧ N ≤ ((N + n - 1) / n) * n := by
  set q := (N + n - 1) / n
  have h1 : 1 ≤ q := Nat.div_pos (by omega) hn
  have hle_mul : q * n ≤ N + n - 1 := Nat.div_mul_le_self (N + n - 1) n
  have hlt_mul : N + n - 1 < (q + 1) * n := by
    simpa [Nat.succ_mul] using Nat.lt_div_mul_add hn (a := N + n - 1)
  have hqN : q ≤ N := by
    by_contra hgt
    have hge : N + 1 ≤ q := by omega
    have hmul : (N + 1) * n ≤ N + n - 1 := (Nat.mul_le_mul_right n hge).trans hle_mul
    rw [add_mul, one_mul] at hmul
    have hNn : N ≤ N * n := Nat.le_mul_of_pos_right N hn
    omega
  have hsub : (q - 1) * n < N := by rw [Nat.sub_mul, one_mul]; omega
  have hsup : N ≤ q * n := by rw [add_mul, one_mul] at hlt_mul; omega
  exact ⟨h1, hqN, hsub, hsup⟩

private lemma exists_periodicArc_of_card_le {N n : ℕ} [NeZero N] (hn : 1 ≤ n)
    (S : Finset (ZMod N)) (hS : S.card ≤ n) :
    ∃ i : ZMod N, S ⊆ periodicArc N i (N - (N + n - 1) / n + 1) := by
  have hN1 : 1 ≤ N := NeZero.pos N
  obtain ⟨hq1, hqN, hsub, _⟩ := ceilDiv_bounds (N := N) hN1 hn
  set q := (N + n - 1) / n
  set g := q - 1
  have hNg : N - g = N - q + 1 := by omega
  have hcard : ((S ×ˢ Finset.range g).image fun p : ZMod N × ℕ ↦ p.1 - (p.2 : ZMod N)).card <
      (Finset.univ : Finset (ZMod N)).card := by
    calc ((S ×ˢ Finset.range g).image fun p : ZMod N × ℕ ↦ p.1 - (p.2 : ZMod N)).card
        ≤ (S ×ˢ Finset.range g).card := Finset.card_image_le
      _ = S.card * g := by simp
      _ ≤ n * g := Nat.mul_le_mul_right g hS
      _ < N := by rw [mul_comm]; exact hsub
      _ = (Finset.univ : Finset (ZMod N)).card := by simp [ZMod.card]
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨b + (g : ZMod N), fun s hs ↦ ?_⟩
  rw [mem_periodicArc_iff, ← hNg]
  have hd_ge : g ≤ (s - b).val := by
    by_contra hd_lt
    apply hb
    refine Finset.mem_image.mpr ⟨(s, (s - b).val),
      Finset.mem_product.mpr ⟨hs, Finset.mem_range.mpr (by omega)⟩, ?_⟩
    rw [ZMod.natCast_zmod_val]; ring
  have hd_lt : (s - b).val < N := ZMod.val_lt (s - b)
  refine ⟨(s - b).val - g, by omega, ?_⟩
  rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hd_ge, ZMod.natCast_zmod_val, add_sub_cancel]

private lemma opLen_pow_support_bound {N n m l : ℕ} [NeZero N] (hmn : m ≤ n)
    {A : ZMod N → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    {s : ZMod N → Finset (ZMod N)}
    (hsupp : ∀ j, A j ∈ supportSubmodule spin1Basis (s j))
    (hs_bound : ∀ S : Finset (ZMod N), S.card ≤ n →
      ∃ i : ZMod N, (S.biUnion s) ⊆ periodicArc N i l) :
    opLen spin1Basis ((∑ j : ZMod N, A j) ^ m) ≤ l := by
  rw [sum_pow_eq_sum_fin_listProd A m, opLen_le_iff]
  intro α hnz
  rw [basis_repr_sum_apply_opt] at hnz
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hmem := list_prod_mem_supportSubmodule hsupp (List.finRange m) f
    fun r _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ r)
  obtain ⟨i, hi⟩ := hs_bound (Finset.univ.image f)
    ((Finset.card_image_le).trans (by simpa using hmn))
  exact (opLen_le_iff spin1Basis _ l).mp
    (opLen_le_of_mem_supportSubmodule_periodicArc spin1Basis
      (supportSubmodule_mono spin1Basis hi hmem)) α hf

private def eqGap (N n j : ℕ) : ℕ :=
  let q := (N + n - 1) / n
  let k := N - n * (q - 1)
  if j < k then q else q - 1

private def eqPos (N n m : ℕ) : ℕ := ∑ j ∈ Finset.range m, eqGap N n j

private lemma eqGap_sum {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) : eqPos N n n = N := by
  obtain ⟨hq1, _, hsub, hsup⟩ := ceilDiv_bounds (N := N) hN hn
  set q := (N + n - 1) / n
  set k := N - n * (q - 1)
  have hsub' : n * (q - 1) < N := by rw [mul_comm]; exact hsub
  have hsup' : N ≤ n * (q - 1) + n := by
    calc N ≤ q * n := hsup
      _ = (q - 1 + 1) * n := by rw [Nat.sub_add_cancel hq1]
      _ = n * (q - 1) + n := by ring
  have hk_le : k ≤ n := by omega
  rw [eqPos]
  have hsplit : Finset.range n = Finset.range k ∪ (Finset.range n \ Finset.range k) :=
    (Finset.union_sdiff_of_subset (Finset.range_mono hk_le)).symm
  rw [hsplit, Finset.sum_union disjoint_sdiff_self_right]
  have hs1 : ∑ j ∈ Finset.range k, eqGap N n j = k * q := by
    have : ∀ j ∈ Finset.range k, eqGap N n j = q := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      dsimp only [eqGap]; change (if j < k then q else q - 1) = q; simp only [hj, ↓reduceIte]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hs2 : ∑ j ∈ Finset.range n \ Finset.range k, eqGap N n j = (n - k) * (q - 1) := by
    have : ∀ j ∈ Finset.range n \ Finset.range k, eqGap N n j = q - 1 := fun j hj ↦ by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
      dsimp only [eqGap]; change (if j < k then q else q - 1) = q - 1; simp only [hj.2, ↓reduceIte]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_sdiff_of_subset
      (Finset.range_mono hk_le), Finset.card_range, Finset.card_range, smul_eq_mul]
  rw [hs1, hs2]
  have hmul : k * q + (n - k) * (q - 1) = n * (q - 1) + k := by zify [hq1, hk_le]; ring
  rw [hmul]; omega

private lemma eqGap_le {N n j : ℕ} : eqGap N n j ≤ (N + n - 1) / n := by
  dsimp [eqGap]; split_ifs
  · exact le_rfl
  · exact Nat.sub_le _ 1

private lemma eqGap_ge_one {N n j : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hj : j < n) :
    1 ≤ eqGap N n j := by
  obtain ⟨hq1, _, hsub, _⟩ := ceilDiv_bounds (N := N) (by omega) hn
  set q := (N + n - 1) / n
  have hsub' : n * (q - 1) < N := by rw [mul_comm]; exact hsub
  dsimp [eqGap]; split_ifs with hjk
  · exact hq1
  · by_cases hq : q = 1
    · change ¬ j < N - n * (q - 1) at hjk
      rw [hq] at hjk; simp at hjk; omega
    · omega

private lemma eqGap_ge_two {N n j : ℕ} (hn : 1 ≤ n) (hnN : 2 * n ≤ N) (hj : j < n) :
    2 ≤ eqGap N n j := by
  obtain ⟨_, _, hsub, _⟩ := ceilDiv_bounds (N := N) (by omega) hn
  set q := (N + n - 1) / n
  have hsub' : n * (q - 1) < N := by rw [mul_comm]; exact hsub
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  dsimp [eqGap]; split_ifs with hjk
  · exact hq2
  · by_cases hq : q = 2
    · change ¬ j < N - n * (q - 1) at hjk
      rw [hq] at hjk; omega
    · omega

private lemma eqPos_succ (N n m : ℕ) : eqPos N n (m + 1) = eqPos N n m + eqGap N n m := by
  simp [eqPos, Finset.sum_range_succ]

private lemma eqPos_strictMono {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    ∀ {a b : ℕ}, a < b → b ≤ n → eqPos N n a < eqPos N n b := by
  intro a b hab hbn
  induction b with
  | zero => omega
  | succ b ih =>
    rw [eqPos_succ]
    have hg := eqGap_ge_one hn hnN (j := b) (by omega)
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | ha
    · omega
    · exact lt_of_lt_of_le (ih ha (by omega)) (by omega)

private lemma eqPos_gap_ge_two {N n : ℕ} (hn : 1 ≤ n) (hnN : 2 * n ≤ N) :
    ∀ {a b : ℕ}, a < b → b ≤ n → eqPos N n a + 2 ≤ eqPos N n b := by
  intro a b hab hbn
  induction b with
  | zero => omega
  | succ b ih =>
    rw [eqPos_succ]
    have hg := eqGap_ge_two hn hnN (j := b) (by omega)
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | ha
    · omega
    · exact (ih ha (by omega)).trans (by omega)

private lemma eqPos_lt_N {N n m : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hm : m < n) :
    eqPos N n m < N := by
  calc eqPos N n m < eqPos N n n := eqPos_strictMono hn hnN hm le_rfl
    _ = N := eqGap_sum (by omega) hn

private def eqSite (N n : ℕ) (r : Fin n) : ZMod N := ((eqPos N n r.1 : ℕ) : ZMod N)

private lemma eqSite_inj {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    Function.Injective (eqSite N n) := by
  intro a b hab
  have ha := congrArg ZMod.val hab
  simp only [eqSite, ZMod.val_natCast_of_lt (eqPos_lt_N hn hnN a.isLt),
    ZMod.val_natCast_of_lt (eqPos_lt_N hn hnN b.isLt)] at ha
  ext
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact absurd ha (ne_of_lt (eqPos_strictMono hn hnN hlt (Nat.le_of_lt b.isLt)))
  · exact heq
  · exact absurd ha.symm (ne_of_lt (eqPos_strictMono hn hnN hgt (Nat.le_of_lt a.isLt)))

private lemma eqSite_disjoint_bonds {N n : ℕ} (hn : 1 ≤ n) (hnN : 2 * n ≤ N) :
    Pairwise fun r₁ r₂ : Fin n ↦ Disjoint ({eqSite N n r₁, eqSite N n r₁ + 1} : Finset (ZMod N))
      {eqSite N n r₂, eqSite N n r₂ + 1} := by
  have h1N : n ≤ N := by omega
  have hstep : ∀ {a b : Fin n}, a.1 < b.1 →
      Disjoint ({eqSite N n a, eqSite N n a + 1} : Finset (ZMod N))
        {eqSite N n b, eqSite N n b + 1} := fun {a b} hab ↦ by
    rw [Finset.disjoint_left]; intro x hx hy
    have hpab : eqPos N n a.1 + 2 ≤ eqPos N n b.1 := eqPos_gap_ge_two hn hnN hab (by omega)
    have hpbN : eqPos N n b.1 + 2 ≤ N := by
      calc eqPos N n b.1 + 2 ≤ eqPos N n b.1 + eqGap N n b.1 :=
            Nat.add_le_add_left (eqGap_ge_two hn hnN b.isLt) _
        _ = eqPos N n (b.1 + 1) := (eqPos_succ N n b.1).symm
        _ ≤ eqPos N n n := by
            rcases eq_or_lt_of_le (show b.1 + 1 ≤ n by omega) with hb | hb
            · rw [hb]
            · exact le_of_lt (eqPos_strictMono hn h1N hb le_rfl)
        _ = N := eqGap_sum (by omega) hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with hy | hy
    · have := congrArg ZMod.val hy
      simp only [eqSite, ZMod.val_natCast_of_lt (by omega : eqPos N n a.1 < N),
        ZMod.val_natCast_of_lt (by omega : eqPos N n b.1 < N)] at this; omega
    · have := congrArg ZMod.val hy
      simp only [eqSite, ← Nat.cast_add_one,
        ZMod.val_natCast_of_lt (by omega : eqPos N n a.1 < N),
        ZMod.val_natCast_of_lt (by omega : eqPos N n b.1 + 1 < N)] at this; omega
    · have := congrArg ZMod.val hy
      simp only [eqSite, ← Nat.cast_add_one,
        ZMod.val_natCast_of_lt (by omega : eqPos N n a.1 + 1 < N),
        ZMod.val_natCast_of_lt (by omega : eqPos N n b.1 < N)] at this; omega
    · have := congrArg ZMod.val hy
      simp only [eqSite, ← Nat.cast_add_one,
        ZMod.val_natCast_of_lt (by omega : eqPos N n a.1 + 1 < N),
        ZMod.val_natCast_of_lt (by omega : eqPos N n b.1 + 1 < N)] at this; omega
  intro r₁ r₂ hne
  rcases lt_trichotomy r₁.1 r₂.1 with h | h | h
  · exact hstep h
  · exact absurd (Fin.ext h) hne
  · exact (hstep h).symm

private lemma eqPos_mod_zero {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    ((eqPos N n n : ℕ) : ZMod N) = eqSite N n ⟨0, hn⟩ := by
  rw [eqGap_sum hN hn, ZMod.natCast_self]; simp [eqSite, eqPos]

private lemma eqPos_min_interval {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (x : ZMod N) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ m₀ ≤ n ∧ x.val < eqPos N n m₀ ∧ eqPos N n (m₀ - 1) ≤ x.val := by
  have : NeZero N := ⟨by omega⟩
  have hne_univ : (Finset.Icc 1 n).filter (fun m ↦ x.val < eqPos N n m) |>.Nonempty :=
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩,
      by rw [eqGap_sum (hn.trans hnN) hn]; exact ZMod.val_lt x⟩⟩
  set S := (Finset.Icc 1 n).filter (fun m ↦ x.val < eqPos N n m)
  refine ⟨S.min' hne_univ, ?_⟩
  have hmem := Finset.min'_mem S hne_univ
  rw [Finset.mem_filter, Finset.mem_Icc] at hmem
  refine ⟨hmem.1.1, hmem.1.2, hmem.2, ?_⟩
  by_cases h1 : S.min' hne_univ = 1
  · rw [h1]; simp [eqPos]
  · by_contra hlt'
    have hle := Finset.min'_le S (S.min' hne_univ - 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    omega

private lemma periodicArc_add_notMem {N a d : ℕ} (hN : a + d < N) (i : ZMod N) :
    i + ((a + d : ℕ) : ZMod N) ∉ periodicArc N i a := fun hmem ↦ by
  obtain ⟨r, hr, hreq⟩ := mem_periodicArc_iff.mp hmem
  have h0 : ((a + d - r : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]; rw [Nat.cast_add] at hreq
    linear_combination -hreq
  have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ N).mp h0)
  omega

private lemma eqPos_gap_step {N n m : ℕ} (hm : 1 ≤ m) :
    eqPos N n m - eqPos N n (m - 1) ≤ (N + n - 1) / n := by
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel hm, eqPos_succ]
  rw [add_tsub_cancel_left]; exact eqGap_le

private lemma eqSite_stringLen_ge {N n : ℕ} [NeZero N] (hn : 2 ≤ n) (hnN : n ≤ N)
    {α : ZMod N → Option Spin1Tag}
    (hsub : Finset.univ.image (eqSite N n) ⊆ stringSupport α) :
    N - (N + n - 1) / n + 1 ≤ stringLen α := by
  set q := (N + n - 1) / n
  obtain ⟨hq1, hqN, _, _⟩ := ceilDiv_bounds (N := N) (n := n) (by omega) (by omega)
  by_contra hlt
  have hL : stringLen α ≤ N - q := by omega
  obtain ⟨i, hi⟩ := (stringLen_le_iff α (stringLen α)).mp le_rfl
  have hi' : Finset.univ.image (eqSite N n) ⊆ periodicArc N i (N - q) :=
    hsub.trans (hi.trans (periodicArc_mono i hL))
  set x : ZMod N := i + ((N - q : ℕ) : ZMod N)
  obtain ⟨m₀, hm₀_1, hm₀_n, hm₀_lt, hm₀_prev⟩ := eqPos_min_interval (n := n) (by omega) hnN x
  have hm₀_gap : eqPos N n m₀ - eqPos N n (m₀ - 1) ≤ q := eqPos_gap_step hm₀_1
  by_cases hxeq : x.val = eqPos N n (m₀ - 1)
  · apply periodicArc_add_notMem (a := N - q) (d := 0) (by omega) i
    refine hi' (Finset.mem_image.mpr ⟨⟨m₀ - 1, by omega⟩, Finset.mem_univ _, ?_⟩)
    simp only [add_zero, eqSite, ← hxeq, ZMod.natCast_zmod_val, x]
  · set d := eqPos N n m₀ - x.val
    have hd_lt : d < q := by omega
    apply periodicArc_add_notMem (a := N - q) (d := d) (by omega) i
    have heq : i + ((N - q + d : ℕ) : ZMod N) = ((eqPos N n m₀ : ℕ) : ZMod N) := by
      rw [Nat.cast_add, ← add_assoc]
      change x + (d : ZMod N) = _
      have hxz : ((x.val : ℕ) : ZMod N) = x := ZMod.natCast_zmod_val x
      dsimp only [d]; conv_lhs => lhs; rw [← hxz]
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hm₀_lt)]
    rw [heq]
    by_cases hm₀n : m₀ < n
    · exact hi' (Finset.mem_image.mpr ⟨⟨m₀, hm₀n⟩, Finset.mem_univ _, rfl⟩)
    · have heqn : m₀ = n := by omega
      rw [heqn, eqPos_mod_zero (by omega) (by omega)]
      exact hi' (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)

private lemma eqBond_stringLen_ge {N n : ℕ} [NeZero N] (hn : 2 ≤ n) (hnN : 2 * n ≤ N)
    {α : ZMod N → Option Spin1Tag}
    (hsub : (Finset.univ.biUnion fun r : Fin n ↦ {eqSite N n r, eqSite N n r + 1}) ⊆
      stringSupport α) :
    N - (N + n - 1) / n + 2 ≤ stringLen α := by
  set q := (N + n - 1) / n
  obtain ⟨hq1, hqN, _, _⟩ := ceilDiv_bounds (N := N) (n := n) (by omega) (by omega)
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  let U : Finset (ZMod N) :=
    Finset.univ.biUnion fun r : Fin n ↦ {eqSite N n r, eqSite N n r + 1}
  have hU_card : U.card = 2 * n := by
    rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ eqSite_disjoint_bonds (by omega) hnN hne)]
    have hpair : ∀ r : Fin n, ({eqSite N n r, eqSite N n r + 1} : Finset (ZMod N)).card = 2 :=
      fun r ↦ Finset.card_pair (site_ne_succ_opt (by omega) (eqSite N n r))
    simp [hpair, mul_comm]
  by_cases h2nN : 2 * n = N
  · have hqeq : q = 2 := by
      have : (2 * n + n - 1) / n = 2 := by
        have hle : 2 * n ≤ 2 * n + n - 1 := by omega
        exact Nat.le_antisymm
          (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
          ((Nat.le_div_iff_mul_le (by omega)).mpr hle)
      simpa [q, h2nN] using this
    rw [hqeq, show N - 2 + 2 = N by omega]
    obtain ⟨i, hi⟩ := (stringLen_le_iff α (stringLen α)).mp le_rfl
    calc N = 2 * n := h2nN.symm
      _ = U.card := hU_card.symm
      _ ≤ (periodicArc N i (stringLen α)).card := Finset.card_le_card (hsub.trans hi)
      _ ≤ stringLen α := card_periodicArc_le N i (stringLen α)
  · have hq3 : 3 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    by_contra hlt
    have hL : stringLen α ≤ N - q + 1 := by omega
    obtain ⟨i, hi⟩ := (stringLen_le_iff α (stringLen α)).mp le_rfl
    have hi' : U ⊆ periodicArc N i (N - q + 1) := hsub.trans (hi.trans (periodicArc_mono i hL))
    set x : ZMod N := i + ((N - q + 1 : ℕ) : ZMod N)
    obtain ⟨m₀, hm₀_1, hm₀_n, hm₀_lt, hm₀_prev⟩ :=
      eqPos_min_interval (n := n) (by omega) (by omega) x
    have hm₀_gap : eqPos N n m₀ - eqPos N n (m₀ - 1) ≤ q := eqPos_gap_step hm₀_1
    have hx_in_U : ∀ r : Fin n, eqSite N n r ∈ U ∧ eqSite N n r + 1 ∈ U := fun r ↦
      ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, by simp⟩,
       Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩
    by_cases hxeq0 : x.val = eqPos N n (m₀ - 1)
    · apply periodicArc_add_notMem (a := N - q + 1) (d := 0) (by omega) i
      refine hi' ?_; simp only [add_zero]; change x ∈ U
      rw [← ZMod.natCast_zmod_val x, hxeq0]; exact (hx_in_U ⟨m₀ - 1, by omega⟩).1
    · by_cases hxeq1 : x.val = eqPos N n (m₀ - 1) + 1
      · apply periodicArc_add_notMem (a := N - q + 1) (d := 0) (by omega) i
        refine hi' ?_; simp only [add_zero]; change x ∈ U
        rw [← ZMod.natCast_zmod_val x, hxeq1, Nat.cast_add, Nat.cast_one]
        exact (hx_in_U ⟨m₀ - 1, by omega⟩).2
      · set d := eqPos N n m₀ - x.val
        have hd_lt : d < q - 1 := by omega
        apply periodicArc_add_notMem (a := N - q + 1) (d := d) (by omega) i
        have heq : i + ((N - q + 1 + d : ℕ) : ZMod N) = ((eqPos N n m₀ : ℕ) : ZMod N) := by
          rw [Nat.cast_add, ← add_assoc]; change x + (d : ZMod N) = _
          have hxz : ((x.val : ℕ) : ZMod N) = x := ZMod.natCast_zmod_val x
          dsimp only [d]; conv_lhs => lhs; rw [← hxz]
          rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hm₀_lt)]
        rw [heq]; refine hi' ?_
        by_cases hm₀n : m₀ < n
        · exact (hx_in_U ⟨m₀, hm₀n⟩).1
        · have heqn : m₀ = n := by omega
          rw [heqn, eqPos_mod_zero (by omega) (by omega)]; exact (hx_in_U ⟨0, by omega⟩).1

end EqualSpacingAndBounds

section SzPowers

private lemma countP_eq_card_filter_fin {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α)
    (z : α) : (List.finRange n).countP (fun r ↦ decide (f r = z)) =
      (Finset.univ.filter fun r : Fin n ↦ f r = z).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext r; simp

private lemma list_map_subsystemLift_opE0_prod {N n : ℕ} [NeZero N] (L : List (Fin n))
    (f : Fin n → ZMod N) :
    (L.map fun r ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 3) (f r) opE0).prod =
      Matrix.piKronecker (fun z ↦ opE0 ^ (L.countP fun r ↦ decide (f r = z))) := by
  induction L with
  | nil => simp [Matrix.piKronecker_one]
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons, ih, subsystemLift_eq_piKronecker_update,
      Matrix.piKronecker_mul]
    congr 1; funext z
    by_cases hrz : f r = z
    · subst hrz; simp [Function.update_self, pow_succ']
    · simp [Function.update_of_ne (Ne.symm hrz), hrz]

private lemma repr_totalSz_pow_eq_zero_of_not_surj {N n : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ZMod N → Option Spin1Tag}
    (hα : ∀ z ∈ S, α z = some .e0) (f : Fin n → ZMod N)
    (hnot : ∃ s ∈ S, s ∉ Finset.image f Finset.univ) :
    (piKroneckerBasis spin1Basis).repr
      (((List.finRange n).map fun r ↦
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) (f r) opE0).prod) α = 0 := by
  obtain ⟨s, hsS, hsnot⟩ := hnot
  let k (z : ZMod N) : Matrix (Fin 3) (Fin 3) ℂ :=
    opE0 ^ (Finset.univ.filter (fun r : Fin n ↦ f r = z)).card
  have hk_prod : ((List.finRange n).map fun r ↦
      Matrix.subsystemLift (α := fun _ ↦ Fin 3) (f r) opE0).prod = Matrix.piKronecker k := by
    simpa [k, countP_eq_card_filter_fin] using
      list_map_subsystemLift_opE0_prod (List.finRange n) f
  have hcount0 : (Finset.univ.filter (fun r : Fin n ↦ f r = s)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hfr; exact hsnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hfr⟩)
  rw [hk_prod, piKroneckerBasis_repr_piKronecker]
  refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
  dsimp only [k]; rw [hcount0, pow_zero, hα s hsS, ← spin1Basis_none, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp

private lemma repr_totalSz_pow_eq_one_of_bij {N n : ℕ} [NeZero N] (hn : 1 ≤ n) (hnN : n ≤ N)
    {α : ZMod N → Option Spin1Tag}
    (hα : α = fun z ↦ if z ∈ Finset.univ.image (eqSite N n) then some .e0 else none)
    (f : Fin n → ZMod N) (hf : Finset.univ.image f = Finset.univ.image (eqSite N n)) :
    (piKroneckerBasis spin1Basis).repr
      (((List.finRange n).map fun r ↦
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) (f r) opE0).prod) α = 1 := by
  have hScard : (Finset.univ.image (eqSite N n)).card = n := by
    rw [Finset.card_image_of_injective _ (eqSite_inj hn hnN), Finset.card_fin]
  have hf_inj : Function.Injective f := fun a b hab ↦
    Finset.card_image_iff.mp (by rw [hf, hScard, Finset.card_fin])
      (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  have hf_eq : ∀ z : ZMod N,
      (Finset.univ.filter (fun r : Fin n ↦ f r = z)).card =
        if z ∈ Finset.univ.image (eqSite N n) then 1 else 0 := fun z ↦ by
    split_ifs with hz
    · rw [← hf, Finset.mem_image] at hz; obtain ⟨r₀, _, rfl⟩ := hz
      have : Finset.univ.filter (fun r : Fin n ↦ f r = f r₀) = {r₀} := by
        ext r; simp [hf_inj.eq_iff]
      rw [this, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hfr; apply hz; rw [← hf]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hfr⟩
  have hpi : ((List.finRange n).map fun r ↦
      Matrix.subsystemLift (α := fun _ ↦ Fin 3) (f r) opE0).prod =
      piKroneckerBasis spin1Basis α := by
    rw [list_map_subsystemLift_opE0_prod, piKroneckerBasis_apply]; congr 1; funext z
    rw [countP_eq_card_filter_fin, hf_eq z, hα]
    by_cases hz : z ∈ Finset.univ.image (eqSite N n)
    · simp [hz]
    · simp [hz, spin1Basis_none]
  rw [hpi, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- Exact basis-string length of `(S^z)^n` (`lines 269-271`): for `2 ≤ n ≤ N`,
`spin1Len N ((totalSz N) ^ n) = N - (N + n - 1) / n + 1`. -/
theorem spin1Len_totalSz_pow_eq {N n : ℕ} [NeZero N] (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    spin1Len N ((totalSz N) ^ n) = N - (N + n - 1) / n + 1 := by
  rw [spin1Len_def]
  apply le_antisymm
  · rw [totalSz_def]
    refine opLen_pow_support_bound le_rfl (s := fun j ↦ {j})
      (fun j ↦ subsystemLift_mem_supportSubmodule spin1Basis spin1Basis_none j opE0)
      fun S hS ↦ ?_
    have hbi : S.biUnion (fun j : ZMod N ↦ ({j} : Finset (ZMod N))) = S := by ext x; simp
    rw [hbi]
    exact exists_periodicArc_of_card_le (by omega) S hS
  · set S : Finset (ZMod N) := Finset.univ.image (eqSite N n)
    let α₀ : ZMod N → Option Spin1Tag := fun z ↦ if z ∈ S then some .e0 else none
    have hsupp : stringSupport α₀ = S := by
      ext z; rw [mem_stringSupport_iff]; dsimp only [α₀]; split_ifs with hz <;> simp [hz]
    have hge : N - (N + n - 1) / n + 1 ≤ stringLen α₀ :=
      eqSite_stringLen_ge hn2 hnN (by rw [hsupp])
    have hScard : S.card = n := by
      dsimp [S]; rw [Finset.card_image_of_injective _ (eqSite_inj (by omega) hnN), Finset.card_fin]
    have hnz : (piKroneckerBasis spin1Basis).repr ((totalSz N) ^ n) α₀ ≠ 0 := by
      rw [totalSz_def, sum_pow_eq_sum_fin_listProd _ n, basis_repr_sum_apply_opt]
      let T : Finset (Fin n → ZMod N) := Finset.univ.filter fun f ↦ Finset.univ.image f = S
      have hsplit : (∑ f : Fin n → ZMod N,
          (piKroneckerBasis spin1Basis).repr (((List.finRange n).map fun r ↦
            Matrix.subsystemLift (α := fun _ ↦ Fin 3) (f r) opE0).prod) α₀) = ∑ f ∈ T, 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · refine Finset.sum_congr rfl fun f hf ↦ ?_
          exact repr_totalSz_pow_eq_one_of_bij (by omega) hnN rfl f (Finset.mem_filter.mp hf).2
        · intro f _ hfT
          have hne : Finset.univ.image f ≠ S := by simpa [T] using hfT
          have hex : ∃ s ∈ S, s ∉ Finset.univ.image f := by
            by_contra hall; push Not at hall
            have hsub : S ⊆ Finset.univ.image f := fun s hs ↦ hall s hs
            have hcard : (Finset.univ.image f).card ≤ S.card :=
              (Finset.card_image_le).trans (by rw [hScard, Finset.card_fin])
            exact hne (Finset.eq_of_subset_of_card_le hsub hcard).symm
          exact repr_totalSz_pow_eq_zero_of_not_surj (fun z hz ↦ by simp [α₀, hz]) f hex
      have hTne : T.Nonempty := ⟨eqSite N n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_ne_zero]
      exact (Finset.card_pos.mpr hTne).ne'
    have hle := (opLen_le_iff spin1Basis ((totalSz N) ^ n)
      (opLen spin1Basis ((totalSz N) ^ n))).mp le_rfl α₀ hnz
    omega

/-- Specialization to `n = 2` (`line 268`): for `2 ≤ N`,
`spin1Len N ((totalSz N) ^ 2) = N / 2 + 1`. -/
theorem spin1Len_totalSz_sq_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    spin1Len N ((totalSz N) ^ 2) = N / 2 + 1 := by
  rw [spin1Len_totalSz_pow_eq le_rfl hN]
  have hdiv : (N + 2 - 1) / 2 + N / 2 = N := by omega
  omega

/-- Antipodal coefficient witness (`line 268`): for `2 ≤ N`, `(totalSz N) ^ 2` contains the
basis string $E_{0, i} E_{0, i + \lfloor N/2 \rfloor}$ with coefficient `2`. -/
theorem repr_totalSz_sq_antipodal {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N) :
    (piKroneckerBasis spin1Basis).repr ((totalSz N) ^ 2)
      (fun z ↦ if z = i then some .e0 else if z = i + ((N / 2 : ℕ) : ZMod N) then some .e0
        else none) = 2 := by
  let j : ZMod N := i + ((N / 2 : ℕ) : ZMod N)
  have hij : i ≠ j := by
    intro h
    have h0 : ((N / 2 : ℕ) : ZMod N) = 0 := by linear_combination -h
    have hdvd := (ZMod.natCast_eq_zero_iff (N / 2) N).mp h0
    have := Nat.le_of_dvd (Nat.div_pos hN (by decide)) hdvd; omega
  let α : ZMod N → Option Spin1Tag :=
    fun z ↦ if z = i then some .e0 else if z = j then some .e0 else none
  change (piKroneckerBasis spin1Basis).repr ((totalSz N) ^ 2) α = 2
  have h12 : (totalSz N) ^ 2 = ∑ x : ZMod N, ∑ y : ZMod N,
      Matrix.subsystemLift x opE0 * Matrix.subsystemLift y opE0 := by
    rw [sq, totalSz_def, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [h12, basis_repr_sum_apply_opt]; simp_rw [basis_repr_sum_apply_opt]
  have hpair : ∀ x y : ZMod N,
      (piKroneckerBasis spin1Basis).repr
        (Matrix.subsystemLift x opE0 * Matrix.subsystemLift y opE0) α =
        if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then 1 else 0 := fun x y ↦ by
    by_cases hxy : (x = i ∧ y = j) ∨ (x = j ∧ y = i)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h]
      have hpi : Matrix.subsystemLift x opE0 * Matrix.subsystemLift y opE0 =
          piKroneckerBasis spin1Basis α := by
        rw [subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
          Matrix.piKronecker_mul, piKroneckerBasis_apply]
        congr 1; funext z
        rcases hxy with ⟨hxi, hyj⟩ | ⟨hxj, hyi⟩
        · rw [hxi, hyj]
          by_cases hzi : z = i
          · rw [hzi]; simp [α, hij]
          · by_cases hzj : z = j
            · rw [hzj]; simp [α, hij.symm]
            · simp [α, hzi, hzj, spin1Basis_none]
        · rw [hxj, hyi]
          by_cases hzj : z = j
          · rw [hzj]; simp [α, hij.symm]
          · by_cases hzi : z = i
            · rw [hzi]; simp [α, hij]
            · simp [α, hzi, hzj, spin1Basis_none]
      rw [hpi, Module.Basis.repr_self, Finsupp.single_eq_same]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
      have hex : ∃ s ∈ ({i, j} : Finset (ZMod N)), s ≠ x ∧ s ≠ y := by
        by_contra hall; push Not at hall
        have hi' : i = x ∨ i = y := or_iff_not_imp_left.mpr (hall i (Finset.mem_insert_self _ _))
        have hj' : j = x ∨ j = y :=
          or_iff_not_imp_left.mpr (hall j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        rcases hi' with hix | hiy <;> rcases hj' with hjx | hjy
        · exact hij (hix.trans hjx.symm)
        · exact hxy (Or.inl ⟨hix.symm, hjy.symm⟩)
        · exact hxy (Or.inr ⟨hjx.symm, hiy.symm⟩)
        · exact hij (hiy.trans hjy.symm)
      obtain ⟨s, hs, hsx, hsy⟩ := hex
      rw [subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
        Matrix.piKronecker_mul, piKroneckerBasis_repr_piKronecker]
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      rw [Function.update_of_ne hsx, Function.update_of_ne hsy, mul_one]
      have hαs : α s = some .e0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · simp [α]
        · simp [α, hij.symm]
      rw [hαs, ← spin1Basis_none, Module.Basis.repr_self, Finsupp.single_apply]
      simp
  simp_rw [hpair]
  rw [Finset.sum_eq_add i j hij]
  · have h1 : (∑ y : ZMod N, if (i = i ∧ y = j) ∨ (i = j ∧ y = i) then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single j _ (by simp)]
      · simp [hij]
      · intro y _ hyj; simp [hyj, hij]
    have h2 : (∑ y : ZMod N, if (j = i ∧ y = j) ∨ (j = j ∧ y = i) then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single i _ (by simp)]
      · simp [hij.symm]
      · intro y _ hyi; simp [hyi, hij.symm]
    rw [h1, h2]; norm_num
  · intro x _ ⟨hxi, hxj⟩; exact Finset.sum_eq_zero fun y _ ↦ by simp [hxi, hxj]
  · simp
  · simp

end SzPowers

section HamiltonianPowers

private lemma sum_lie_univ_opt {ι A : Type*} [Fintype ι] [Ring A] (f : ι → A) (y : A) :
    ⁅∑ i : ι, f i, y⁆ = ∑ i : ι, ⁅f i, y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_sum_finset_opt {ι A : Type*} (s : Finset ι) [Ring A] (x : A) (f : ι → A) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma u1Local_mem_pair_opt {N : ℕ} [NeZero N] (hN : 2 ≤ N) (J : U1Couplings) (j : ZMod N) :
    u1H2 N J j + u1H1 N J j ∈ supportSubmodule spin1Basis {j, j + 1} := by
  refine Submodule.add_mem _ (supportSubmodule_mono spin1Basis (fun z hz ↦ by
      obtain ⟨r, hr, rfl⟩ := mem_periodicArc_iff.mp hz
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp)
    (strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 2 j
      (u1H2_mem_strictlyLocalAtSubmodule hN J j))) ?_
  exact supportSubmodule_mono spin1Basis (Finset.singleton_subset_iff.mpr (by simp))
    (u1H1_mem_supportSubmodule J j)

private lemma opLen_u1Hamiltonian_pow_le {N n m : ℕ} [NeZero N] (hN : 2 ≤ N) (hn : 1 ≤ n)
    (hmn : m ≤ n) (J : U1Couplings) :
    opLen spin1Basis ((u1Hamiltonian N J) ^ m) ≤ N - (N + n - 1) / n + 2 := by
  rw [u1Hamiltonian_def]
  refine opLen_pow_support_bound hmn (fun j ↦ u1Local_mem_pair_opt hN J j) fun S hS ↦ ?_
  obtain ⟨i, hi⟩ := exists_periodicArc_of_card_le hn S hS
  refine ⟨i, Finset.biUnion_subset.mpr fun j hj ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := mem_periodicArc_iff.mp (hi hj)
  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact mem_periodicArc_iff.mpr ⟨r, by omega, rfl⟩
  · exact mem_periodicArc_iff.mpr ⟨r + 1, by omega, by push_cast; ring⟩

private lemma piKroneckerBasis_repr_mul_disjoint {N : ℕ} [NeZero N]
    {s₁ s₂ : Finset (ZMod N)} (hdisj : Disjoint s₁ s₂)
    {X Y : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ supportSubmodule spin1Basis s₁) (hY : Y ∈ supportSubmodule spin1Basis s₂)
    (α : ZMod N → Option Spin1Tag) (hsupp : stringSupport α ⊆ s₁ ∪ s₂) :
    (piKroneckerBasis spin1Basis).repr (X * Y) α =
      (piKroneckerBasis spin1Basis).repr X (fun z ↦ if z ∈ s₁ then α z else none) *
        (piKroneckerBasis spin1Basis).repr Y (fun z ↦ if z ∈ s₂ then α z else none) := by
  let S₁ : Finset (ZMod N → Option Spin1Tag) :=
    Finset.univ.filter fun β ↦ stringSupport β ⊆ s₁
  let S₂ : Finset (ZMod N → Option Spin1Tag) :=
    Finset.univ.filter fun γ ↦ stringSupport γ ⊆ s₂
  have hXeq : X = ∑ β ∈ S₁, (piKroneckerBasis spin1Basis).repr X β •
      piKroneckerBasis spin1Basis β := by
    conv_lhs => rw [← (piKroneckerBasis spin1Basis).sum_repr X]
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun β : ZMod N → Option Spin1Tag ↦ stringSupport β ⊆ s₁)
        Finset.univ)]
    intro β _ hβ
    have h0 : (piKroneckerBasis spin1Basis).repr X β = 0 := by
      by_contra hnz
      exact hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_supportSubmodule_iff spin1Basis s₁ X).mp hX β hnz⟩)
    rw [h0, zero_smul]
  have hYeq : Y = ∑ γ ∈ S₂, (piKroneckerBasis spin1Basis).repr Y γ •
      piKroneckerBasis spin1Basis γ := by
    conv_lhs => rw [← (piKroneckerBasis spin1Basis).sum_repr Y]
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun γ : ZMod N → Option Spin1Tag ↦ stringSupport γ ⊆ s₂)
        Finset.univ)]
    intro γ _ hγ
    have h0 : (piKroneckerBasis spin1Basis).repr Y γ = 0 := by
      by_contra hnz
      exact hγ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_supportSubmodule_iff spin1Basis s₂ Y).mp hY γ hnz⟩)
    rw [h0, zero_smul]
  let α₁ : ZMod N → Option Spin1Tag := fun z ↦ if z ∈ s₁ then α z else none
  let α₂ : ZMod N → Option Spin1Tag := fun z ↦ if z ∈ s₂ then α z else none
  have hα₁_mem : α₁ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ by
    rw [mem_stringSupport_iff] at hz; dsimp only [α₁] at hz
    split_ifs at hz with h
    · exact h
    · contradiction⟩
  have hα₂_mem : α₂ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ by
    rw [mem_stringSupport_iff] at hz; dsimp only [α₂] at hz
    split_ifs at hz with h
    · exact h
    · contradiction⟩
  have hmul : ∀ β ∈ S₁, ∀ γ ∈ S₂,
      piKroneckerBasis spin1Basis β * piKroneckerBasis spin1Basis γ =
        piKroneckerBasis spin1Basis (fun z ↦ if z ∈ s₁ then β z else γ z) := by
    intro β hβ γ hγ
    have hβs : stringSupport β ⊆ s₁ := (Finset.mem_filter.mp hβ).2
    have hγs : stringSupport γ ⊆ s₂ := (Finset.mem_filter.mp hγ).2
    rw [piKroneckerBasis_apply, piKroneckerBasis_apply, piKroneckerBasis_apply,
      Matrix.piKronecker_mul]
    congr 1; funext z
    by_cases hz1 : z ∈ s₁
    · have hz2 : z ∉ s₂ := Finset.disjoint_left.mp hdisj hz1
      have hγz : γ z = none := by
        by_contra hne; exact hz2 (hγs ((mem_stringSupport_iff γ z).mpr hne))
      simp [hz1, hγz, spin1Basis_none]
    · have hβz : β z = none := by
        by_contra hne; exact hz1 (hβs ((mem_stringSupport_iff β z).mpr hne))
      simp [hz1, hβz, spin1Basis_none]
  have heq_join : ∀ β ∈ S₁, ∀ γ ∈ S₂,
      ((fun z ↦ if z ∈ s₁ then β z else γ z) = α) ↔ (β = α₁ ∧ γ = α₂) := by
    intro β hβ γ hγ
    have hβs : stringSupport β ⊆ s₁ := (Finset.mem_filter.mp hβ).2
    have hγs : stringSupport γ ⊆ s₂ := (Finset.mem_filter.mp hγ).2
    constructor
    · intro heq; constructor <;> funext z
      · dsimp only [α₁]; split_ifs with hz1
        · rw [← heq]; simp [hz1]
        · by_contra hne; exact hz1 (hβs ((mem_stringSupport_iff β z).mpr hne))
      · dsimp only [α₂]; split_ifs with hz2
        · have hz1 : z ∉ s₁ := Finset.disjoint_right.mp hdisj hz2
          rw [← heq]; simp [hz1]
        · by_contra hne; exact hz2 (hγs ((mem_stringSupport_iff γ z).mpr hne))
    · rintro ⟨rfl, rfl⟩; funext z; dsimp only [α₁, α₂]
      by_cases hz1 : z ∈ s₁
      · simp [hz1]
      · by_cases hz2 : z ∈ s₂
        · simp [hz1, hz2]
        · have hnone : α z = none := by
            by_contra hne
            rcases Finset.mem_union.mp (hsupp ((mem_stringSupport_iff α z).mpr hne)) with h | h
            · exact hz1 h
            · exact hz2 h
          simp [hz1, hz2, hnone]
  conv_lhs => rw [hXeq, hYeq, Finset.sum_mul]
  rw [basis_repr_sum_apply_opt]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, basis_repr_sum_apply_opt, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single α₁ _ (fun h ↦ absurd hα₁_mem h)]
  · rw [Finset.sum_eq_single α₂ _ (fun h ↦ absurd hα₂_mem h)]
    · rw [hmul α₁ hα₁_mem α₂ hα₂_mem,
        show (fun z ↦ if z ∈ s₁ then α₁ z else α₂ z) = α from
          (heq_join α₁ hα₁_mem α₂ hα₂_mem).mpr ⟨rfl, rfl⟩,
        Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    · intro γ hγ hne
      rw [hmul α₁ hα₁_mem γ hγ, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne ((heq_join α₁ hα₁_mem γ hγ).mp h).2)),
        mul_zero]
  · intro β hβ hne
    exact Finset.sum_eq_zero fun γ hγ ↦ by
      rw [hmul β hβ γ hγ, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne ((heq_join β hβ γ hγ).mp h).1)),
        mul_zero]

private lemma weight_sum_zero_of_u1Local {N : ℕ} [NeZero N] (hN : 2 ≤ N) (J : U1Couplings)
    (j : ZMod N) (β : ZMod N → Option Spin1Tag)
    (hβ : (piKroneckerBasis spin1Basis).repr (u1H2 N J j + u1H1 N J j) β ≠ 0) :
    optionWeight (β j) + optionWeight (β (j + 1)) = 0 := by
  have hjj1 := site_ne_succ_opt hN j
  have hcomm : ⁅totalSz N, u1H2 N J j + u1H1 N J j⁆ = 0 := by
    rw [Ring.lie_def, mul_add, add_mul, add_sub_add_comm, ← Ring.lie_def, ← Ring.lie_def,
      commutator_totalSz_u1H2, commutator_totalSz_u1H1, add_zero]
  have hsupp : stringSupport β ⊆ {j, j + 1} :=
    (mem_supportSubmodule_iff spin1Basis _ _).mp (u1Local_mem_pair_opt hN J j) β hβ
  have hnone : ∀ z : ZMod N, z ≠ j → z ≠ j + 1 → β z = none := fun z hzj hzj1 ↦ by
    by_contra hne; exact absurd (hsupp ((mem_stringSupport_iff β z).mpr hne)) (by simp [hzj, hzj1])
  have htot : (∑ z : ZMod N, optionWeight (β z)) = 0 := by
    have hpi : ∀ γ : ZMod N → Option Spin1Tag, ⁅totalSz N, piKroneckerBasis spin1Basis γ⁆ =
        ((∑ z : ZMod N, optionWeight (γ z) : ℤ) : ℂ) • piKroneckerBasis spin1Basis γ := fun γ ↦ by
      rw [totalSz_def, sum_lie_univ_opt]
      have hsite : ∀ z : ZMod N,
          ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) z opE0, piKroneckerBasis spin1Basis γ⁆ =
            (optionWeight (γ z) : ℂ) • piKroneckerBasis spin1Basis γ := fun z ↦ by
        rw [piKroneckerBasis_apply, subsystemLift_eq_piKronecker_update, Ring.lie_def,
          Matrix.piKronecker_mul, Matrix.piKronecker_mul]
        have hL : (fun i ↦ Function.update
            (fun _ : ZMod N ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) z opE0 i * spin1Basis (γ i)) =
            Function.update (fun i ↦ spin1Basis (γ i)) z (opE0 * spin1Basis (γ z)) := by
          funext i; by_cases hiz : i = z <;> simp [hiz]
        have hR : (fun i ↦ spin1Basis (γ i) *
            Function.update (fun _ : ZMod N ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) z opE0 i) =
            Function.update (fun i ↦ spin1Basis (γ i)) z (spin1Basis (γ z) * opE0) := by
          funext i; by_cases hiz : i = z <;> simp [hiz]
        have heq : Matrix.piKronecker (Function.update (fun i ↦ spin1Basis (γ i)) z
              (opE0 * spin1Basis (γ z))) -
            Matrix.piKronecker (Function.update (fun i ↦ spin1Basis (γ i)) z
              (spin1Basis (γ z) * opE0)) =
            Matrix.piKronecker (Function.update (fun i ↦ spin1Basis (γ i)) z
              ⁅opE0, spin1Basis (γ z)⁆) := by
          rw [Ring.lie_def, sub_eq_add_neg, sub_eq_add_neg,
            ← neg_one_smul ℂ (spin1Basis (γ z) * opE0), piKronecker_update_add,
            piKronecker_update_smul, neg_one_smul]
        rw [hL, hR, heq, commutator_opE0_spin1Basis, piKronecker_update_smul,
          Function.update_eq_self, ← piKroneckerBasis_apply]
      simp_rw [hsite, ← Finset.sum_smul, ← Int.cast_sum]
    have hrep : u1H2 N J j + u1H1 N J j =
        ∑ γ : ZMod N → Option Spin1Tag,
          (piKroneckerBasis spin1Basis).repr (u1H2 N J j + u1H1 N J j) γ •
            piKroneckerBasis spin1Basis γ := by
      exact ((piKroneckerBasis spin1Basis).sum_repr (u1H2 N J j + u1H1 N J j)).symm
    have hc := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M β) hcomm
    rw [map_zero, Finsupp.zero_apply] at hc
    conv_lhs at hc => rw [hrep, lie_sum_finset_opt]
    simp_rw [lie_smul, hpi, smul_smul, basis_repr_sum_apply_opt, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at hc
    rw [Finset.sum_eq_single β (fun γ _ hγ ↦ by simp [hγ]) (by simp)] at hc
    simp only [↓reduceIte, mul_one] at hc
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hβ)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjj1.symm, Finset.mem_univ (j + 1)⟩),
    Finset.sum_eq_zero fun z hz ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hz; simp [hnone z hz.2.1 hz.1], add_zero] at htot
  exact htot

private lemma repr_subsystemLift_twoSiteStr_opt {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j i : ZMod N)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (a b : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr
      (Matrix.subsystemLift (α := fun _ ↦ Fin 3) j M) (twoSiteStr i a b) = 0 := by
  have h01 := site_ne_succ_opt hN i
  rw [subsystemLift_eq_piKronecker_update, piKroneckerBasis_repr_piKronecker]
  by_cases hji : j = i
  · subst hji; refine Finset.prod_eq_zero (Finset.mem_univ (j + 1)) ?_
    rw [Function.update_of_ne h01.symm, twoSiteStr_right hN, ← spin1Basis_none,
      Module.Basis.repr_self, Finsupp.single_apply]; simp
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Function.update_of_ne (Ne.symm hji), twoSiteStr_left, ← spin1Basis_none,
      Module.Basis.repr_self, Finsupp.single_apply]; simp

private def optWitnessU (N n : ℕ) : Finset (ZMod N) :=
  Finset.univ.biUnion fun r : Fin n ↦ {eqSite N n r, eqSite N n r + 1}

private def optWitnessAlpha (N n : ℕ) (hn : 0 < n) : ZMod N → Option Spin1Tag := fun z ↦
  if z = eqSite N n ⟨0, hn⟩ then some .ep1
  else if z = eqSite N n ⟨0, hn⟩ + 1 then some .em1
  else if z ∈ optWitnessU N n then some .e0
  else none

private lemma u1Hamiltonian_witness_repr {N n : ℕ} [NeZero N] (hn2 : 2 ≤ n) (hnN : 2 * n ≤ N)
    (J : U1Couplings) :
    stringSupport (optWitnessAlpha N n (by omega)) = optWitnessU N n ∧
      (optWitnessU N n).card = 2 * n ∧
      (piKroneckerBasis spin1Basis).repr ((u1Hamiltonian N J) ^ n)
        (optWitnessAlpha N n (by omega)) =
        (n.factorial : ℂ) * J.ep1 * (J.e0 : ℂ) ^ (n - 1) := by
  have hN2 : 2 ≤ N := by omega
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnle : n ≤ N := by omega
  let A (j : ZMod N) : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ := u1H2 N J j + u1H1 N J j
  have hA_supp : ∀ j, A j ∈ supportSubmodule spin1Basis {j, j + 1} := u1Local_mem_pair_opt hN2 J
  let B (r : Fin n) : Finset (ZMod N) := {eqSite N n r, eqSite N n r + 1}
  let U : Finset (ZMod N) := Finset.univ.biUnion B
  let α₀ : ZMod N → Option Spin1Tag := fun z ↦
    if z = eqSite N n ⟨0, by omega⟩ then some .ep1
    else if z = eqSite N n ⟨0, by omega⟩ + 1 then some .em1
    else if z ∈ U then some .e0
    else none
  have hsupp_α₀ : stringSupport α₀ = U := by
    have h0U : eqSite N n ⟨0, hn0⟩ ∈ U :=
      Finset.mem_biUnion.mpr ⟨⟨0, hn0⟩, Finset.mem_univ _, by simp [B]⟩
    have h1U : eqSite N n ⟨0, hn0⟩ + 1 ∈ U :=
      Finset.mem_biUnion.mpr ⟨⟨0, hn0⟩, Finset.mem_univ _, by simp [B]⟩
    ext z; rw [mem_stringSupport_iff]; dsimp only [α₀]
    split_ifs with h0 h1 hu
    · simp [h0, h0U]
    · simp [h1, h1U]
    · simp [hu]
    · simp [hu]
  have hU_card : U.card = 2 * n := by
    rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ eqSite_disjoint_bonds hn1 hnN hne)]
    have hpair : ∀ r : Fin n, (B r).card = 2 := fun r ↦
      Finset.card_pair (site_ne_succ_opt hN2 (eqSite N n r))
    rw [Finset.sum_congr rfl fun r _ ↦ hpair r]; simp [mul_comm]
  let T₀ : Finset (ZMod N) := Finset.univ.image (eqSite N n)
  have hT₀_card : T₀.card = n := by
    dsimp [T₀]; rw [Finset.card_image_of_injective _ (eqSite_inj hn1 hnle), Finset.card_fin]
  have hrepr_prod : ∀ f : Fin n → ZMod N,
      (piKroneckerBasis spin1Basis).repr (((List.finRange n).map fun r ↦ A (f r)).prod) α₀ =
        if Finset.univ.image f = T₀ then J.ep1 * (J.e0 : ℂ) ^ (n - 1) else 0 := fun f ↦ by
    let T : Finset (ZMod N) := Finset.univ.image f
    let V : Finset (ZMod N) := T.biUnion fun j ↦ {j, j + 1}
    by_cases hUV : U ⊆ V
    · have hT_card : T.card = n := by
        have h1 : 2 * n ≤ 2 * T.card := by
          calc 2 * n = U.card := hU_card.symm
            _ ≤ V.card := Finset.card_le_card hUV
            _ ≤ ∑ j ∈ T, ({j, j + 1} : Finset (ZMod N)).card := Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ T, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
            _ = 2 * T.card := by simp [mul_comm]
        have h2 : T.card ≤ n := (Finset.card_image_le).trans (by simp)
        omega
      have hV_eq_U : V = U := by
        have hVle : V.card ≤ 2 * n := by
          calc V.card ≤ ∑ j ∈ T, ({j, j + 1} : Finset (ZMod N)).card := Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ T, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
            _ = 2 * T.card := by simp [mul_comm]
            _ = 2 * n := by rw [hT_card]
        exact (Finset.eq_of_subset_of_card_le hUV (hVle.trans hU_card.ge)).symm
      have hT_disj :
          (T : Set (ZMod N)).PairwiseDisjoint fun j ↦ ({j, j + 1} : Finset (ZMod N)) := by
        by_contra hnot
        have hlt : V.card < ∑ j ∈ T, ({j, j + 1} : Finset (ZMod N)).card := by
          unfold Set.PairwiseDisjoint Set.Pairwise at hnot; push Not at hnot
          obtain ⟨j₁, hj₁, j₂, hj₂, hne, hnd⟩ := hnot
          rw [Finset.not_disjoint_iff] at hnd; obtain ⟨z, hz1, hz2⟩ := hnd
          have hUeq : T.biUnion (fun j ↦ {j, j + 1}) =
              {j₁, j₁ + 1} ∪ (T.erase j₁).biUnion fun j ↦ {j, j + 1} := by
            conv_lhs => rw [← Finset.insert_erase hj₁, Finset.biUnion_insert]
          have hle2 := Finset.card_union_add_card_inter ({j₁, j₁ + 1} : Finset (ZMod N))
            ((T.erase j₁).biUnion fun j ↦ {j, j + 1})
          have hinter_pos : 0 < ({j₁, j₁ + 1} ∩ (T.erase j₁).biUnion fun j ↦ {j, j + 1}).card :=
            Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr
              ⟨hz1, Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_erase.mpr ⟨hne.symm, hj₂⟩, hz2⟩⟩⟩
          calc V.card = ({j₁, j₁ + 1} ∪ (T.erase j₁).biUnion fun j ↦ {j, j + 1}).card := by
                  rw [← hUeq]
            _ < ({j₁, j₁ + 1} : Finset (ZMod N)).card +
                  ((T.erase j₁).biUnion fun j ↦ {j, j + 1}).card := by omega
            _ ≤ ({j₁, j₁ + 1} : Finset (ZMod N)).card +
                  ∑ j ∈ T.erase j₁, ({j, j + 1} : Finset (ZMod N)).card :=
                  Nat.add_le_add_left Finset.card_biUnion_le _
            _ = ∑ j ∈ T, ({j, j + 1} : Finset (ZMod N)).card := by
                  rw [← Finset.add_sum_erase _ _ hj₁]
        have hsum_le : (∑ j ∈ T, ({j, j + 1} : Finset (ZMod N)).card) ≤ 2 * n :=
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two).trans (by simp [hT_card, mul_comm])
        rw [hV_eq_U, hU_card] at hlt; omega
      have hf_inj : Function.Injective f := fun a b hab ↦
        Finset.card_image_iff.mp
          (by change T.card = Finset.univ.card; rw [hT_card, Finset.card_fin])
          (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
      have hcomm_T : ∀ {x y : ZMod N}, x ∈ T → y ∈ T → Commute (A x) (A y) := fun {x y} hx hy ↦ by
        by_cases hxy : x = y
        · subst hxy; exact Commute.refl _
        · exact commute_of_mem_supportSubmodule_disjoint spin1Basis spin1Basis_none
            (hT_disj hx hy hxy) (hA_supp x) (hA_supp y)
      by_cases h0T : eqSite N n ⟨0, hn0⟩ ∈ T
      · have h_all : ∀ (m : ℕ) (hm : m < n), eqSite N n ⟨m, hm⟩ ∈ T := by
          intro m hm
          induction m with
          | zero => exact h0T
          | succ m ih =>
            have hmemU : eqSite N n ⟨m + 1, hm⟩ ∈ V := by
              rw [hV_eq_U]
              exact Finset.mem_biUnion.mpr ⟨⟨m + 1, hm⟩, Finset.mem_univ _, by simp [B]⟩
            obtain ⟨j, hjT, hjmem⟩ := Finset.mem_biUnion.mp hmemU
            simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
            rcases hjmem with rfl | hj1
            · exact hjT
            · have hjeq : j = eqSite N n ⟨m + 1, hm⟩ - 1 := by linear_combination -hj1
              have hjU : j ∈ U := hV_eq_U ▸ Finset.mem_biUnion.mpr ⟨j, hjT, by simp⟩
              have hgap := eqPos_gap_ge_two (N := N) (n := n) hn1 hnN
                (a := m) (b := m + 1) (by omega) hm.le
              have hltN : eqPos N n (m + 1) < N := eqPos_lt_N hn1 hnle hm
              have hm_in : eqSite N n ⟨m, by omega⟩ ∈ T := ih (by omega)
              by_cases hgap2 : eqPos N n (m + 1) = eqPos N n m + 2
              · have hj_s1 : j = eqSite N n ⟨m, by omega⟩ + 1 := by
                  rw [hjeq]; simp [eqSite, hgap2]; ring
                have hne_jm : j ≠ eqSite N n ⟨m, by omega⟩ := by
                  rw [hj_s1]; exact (site_ne_succ_opt hN2 _).symm
                exact False.elim (Finset.disjoint_left.mp (hT_disj hjT hm_in hne_jm)
                  (Finset.mem_insert_self _ _)
                  (by rw [hj_s1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hjU
                have hneq_j : j.val = eqPos N n (m + 1) - 1 := by
                  rw [hjeq, show eqSite N n ⟨m + 1, hm⟩ - 1 =
                      ((eqPos N n (m + 1) - 1 : ℕ) : ZMod N) by
                    rw [eqSite, Nat.cast_sub (by omega), Nat.cast_one],
                    ZMod.val_natCast_of_lt (by omega)]
                simp only [B, Finset.mem_insert, Finset.mem_singleton] at hr
                have hneq_pos : ∀ {x : ℕ}, x = eqPos N n r.1 ∨ x = eqPos N n r.1 + 1 →
                    x ≠ eqPos N n (m + 1) - 1 := fun {x} hx ↦ by
                  rcases lt_trichotomy r.1 (m + 1) with _ | heq_r | hgt_r
                  · have hpos_le : eqPos N n r.1 ≤ eqPos N n m := by
                      rcases eq_or_lt_of_le (show r.1 ≤ m by omega) with h | h
                      · rw [h]
                      · exact le_of_lt (eqPos_strictMono hn1 hnle h (by omega))
                    omega
                  · rw [heq_r] at hx; omega
                  · have := eqPos_gap_ge_two (N := N) (n := n) hn1 hnN hgt_r r.isLt.le; omega
                rcases hr with rfl | rfl
                · rw [eqSite, ZMod.val_natCast_of_lt (eqPos_lt_N hn1 hnle r.isLt)] at hneq_j
                  exact False.elim (hneq_pos (Or.inl hneq_j.symm) rfl)
                · have hrb : eqPos N n r.1 + 1 < N := by
                    have := eqGap_ge_two (N := N) (n := n) hn1 hnN r.isLt
                    have := eqPos_lt_N (N := N) (n := n) hn1 hnle r.isLt
                    calc eqPos N n r.1 + 1 < eqPos N n r.1 + eqGap N n r.1 := by omega
                      _ = eqPos N n (r.1 + 1) := (eqPos_succ N n r.1).symm
                      _ ≤ eqPos N n n := by
                          rcases eq_or_lt_of_le (show r.1 + 1 ≤ n by omega) with hr' | hr'
                          · rw [hr']
                          · exact le_of_lt (eqPos_strictMono hn1 hnle hr' le_rfl)
                      _ = N := eqGap_sum (by omega) hn1
                  rw [eqSite, ← Nat.cast_add_one, ZMod.val_natCast_of_lt hrb] at hneq_j
                  exact False.elim (hneq_pos (Or.inr hneq_j.symm) rfl)
        have him_eq : Finset.univ.image f = T₀ := by
          have hsub : T₀ ⊆ Finset.univ.image f := fun z hz ↦ by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz; exact h_all r.1 r.isLt
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [hT₀_card]; exact (Finset.card_image_le).trans (by simp))).symm
        rw [ite_eq_left_iff.mpr fun h ↦ absurd him_eq h]
        have hperm : ((List.finRange n).map fun r ↦ A (f r)).Perm
            ((List.finRange n).map fun r ↦ A (eqSite N n r)) := by
          have hlist_perm : ((List.finRange n).map f).Perm ((List.finRange n).map (eqSite N n)) :=
            (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map hf_inj)
              ((List.nodup_finRange n).map (eqSite_inj hn1 hnle))).mpr fun z ↦ by
                simp only [List.mem_map, List.mem_finRange, true_and]
                have : z ∈ Finset.univ.image f ↔ z ∈ T₀ := by rw [him_eq]
                simpa [T₀] using this
          simpa [Function.comp_def] using hlist_perm.map A
        have hcomm_list : ∀ x ∈ ((List.finRange n).map fun r ↦ A (f r)),
            ∀ y ∈ ((List.finRange n).map fun r ↦ A (f r)), Commute x y := by
          intro x hx y hy
          rw [List.mem_map] at hx hy; obtain ⟨r₁, _, rfl⟩ := hx; obtain ⟨r₂, _, rfl⟩ := hy
          exact hcomm_T (Finset.mem_image_of_mem f (Finset.mem_univ _))
            (Finset.mem_image_of_mem f (Finset.mem_univ _))
        rw [list_perm_prod_eq_of_commute hperm hcomm_list]
        have hlist_repr : ∀ (l : List (Fin n)), l.Nodup → l ≠ [] →
            (piKroneckerBasis spin1Basis).repr ((l.map fun r ↦ A (eqSite N n r)).prod)
              (fun z ↦ if z ∈ l.toFinset.biUnion B then α₀ z else none) =
              ∏ r ∈ l.toFinset, (piKroneckerBasis spin1Basis).repr (A (eqSite N n r))
                (fun z ↦ if z ∈ B r then α₀ z else none) := fun l hnd hne ↦ by
          induction l with
          | nil => exact absurd rfl hne
          | cons r rs ih =>
            rcases List.nodup_cons.mp hnd with ⟨hr_not, hrs_nd⟩
            by_cases hrs : rs = []
            · subst hrs; simp
            · rw [List.map_cons, List.prod_cons, List.toFinset_cons,
                Finset.prod_insert (by simpa using hr_not)]
              have hdisj_r : Disjoint (B r) (rs.toFinset.biUnion B) := by
                rw [Finset.disjoint_biUnion_right]; intro s hs
                exact eqSite_disjoint_bonds hn1 hnN (fun h ↦ hr_not (h ▸ List.mem_toFinset.mp hs))
              have hrs_mem : (rs.map fun r ↦ A (eqSite N n r)).prod ∈
                  supportSubmodule spin1Basis (rs.toFinset.biUnion B) := by
                have hmem := list_prod_mem_supportSubmodule hA_supp rs (eqSite N n)
                  fun s hs ↦ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hs)
                have hbi : (rs.toFinset.image (eqSite N n)).biUnion (fun j ↦ {j, j + 1}) =
                    rs.toFinset.biUnion B := by ext z; simp [B]
                exact hbi ▸ hmem
              have hbi_eq : (insert r rs.toFinset).biUnion B = B r ∪ rs.toFinset.biUnion B := by
                simp
              have hα_supp : stringSupport (fun z ↦ if z ∈ B r ∪ rs.toFinset.biUnion B then α₀ z
                  else none) ⊆ B r ∪ rs.toFinset.biUnion B := fun z hz ↦ by
                rw [mem_stringSupport_iff] at hz
                split_ifs at hz with h <;> [exact h; contradiction]
              rw [hbi_eq, piKroneckerBasis_repr_mul_disjoint hdisj_r (hA_supp (eqSite N n r))
                hrs_mem _ hα_supp]
              congr 1
              · congr 1; funext z; by_cases hz : z ∈ B r <;> simp [hz]
              · have heq_rs : (fun z ↦ if z ∈ rs.toFinset.biUnion B then
                    (if z ∈ B r ∪ rs.toFinset.biUnion B then α₀ z else none) else none) =
                    fun z ↦ if z ∈ rs.toFinset.biUnion B then α₀ z else none := by
                  funext z; by_cases hz : z ∈ rs.toFinset.biUnion B <;> simp [hz]
                rw [heq_rs]; exact ih hrs_nd hrs
        have hjoin := hlist_repr (List.finRange n) (List.nodup_finRange n)
          (by intro h; have := congrArg List.length h; simp at this; omega)
        have htofin : (List.finRange n).toFinset = Finset.univ := by ext r; simp
        have hα_univ : (fun z ↦ if z ∈ (List.finRange n).toFinset.biUnion B then α₀ z
            else none) = α₀ := by
          rw [htofin]; funext z; change (if z ∈ U then α₀ z else none) = α₀ z
          by_cases hz : z ∈ U
          · simp [hz]
          · dsimp only [α₀]
            by_cases h0 : z = eqSite N n ⟨0, hn0⟩
            · exact absurd (h0 ▸ Finset.mem_biUnion.mpr ⟨⟨0, hn0⟩, Finset.mem_univ _,
                by simp [B]⟩) hz
            · by_cases h1 : z = eqSite N n ⟨0, hn0⟩ + 1
              · exact absurd (h1 ▸ Finset.mem_biUnion.mpr ⟨⟨0, hn0⟩, Finset.mem_univ _,
                  by simp [B]⟩) hz
              · simp only [h0, ↓reduceIte, h1, hz]
        rw [hα_univ, htofin] at hjoin
        rw [hjoin]
        have hB0 : (piKroneckerBasis spin1Basis).repr (A (eqSite N n ⟨0, hn0⟩))
            (fun z ↦ if z ∈ B ⟨0, hn0⟩ then α₀ z else none) = J.ep1 := by
          let s0 := eqSite N n ⟨0, hn0⟩
          have heq_two : (fun z ↦ if z ∈ B ⟨0, hn0⟩ then α₀ z else none) =
              twoSiteStr s0 .ep1 .em1 := by
            funext z; rw [twoSiteStr_apply, show B ⟨0, hn0⟩ = {s0, s0 + 1} from rfl]
            by_cases hz0 : z = s0
            · rw [hz0]; simp [α₀, show s0 = eqSite N n ⟨0, hn0⟩ from rfl]
            · by_cases hz1 : z = s0 + 1
              · rw [hz1]; simp [α₀, show s0 = eqSite N n ⟨0, hn0⟩ from rfl]
              · simp [hz0, hz1]
          rw [heq_two, show A s0 = u1H2 N J s0 + u1H1 N J s0 from rfl, map_add, Finsupp.add_apply,
            u1H1_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
            repr_subsystemLift_twoSiteStr_opt hN2,
            mul_zero, add_zero, u1H2_def, basis_repr_sum_apply_opt]
          simp_rw [← piKroneckerBasis_twoSiteStr hN2 s0, map_smul, Finsupp.smul_apply,
            Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, twoSiteStr_inj hN2 s0]
          rw [Finset.sum_eq_single .ep1 (fun a _ ha ↦ by simp [ha]) (by simp)]
          simp
        have hBr : ∀ r : Fin n, r ≠ ⟨0, hn0⟩ →
            (piKroneckerBasis spin1Basis).repr (A (eqSite N n r))
              (fun z ↦ if z ∈ B r then α₀ z else none) = (J.e0 : ℂ) := fun r hr0 ↦ by
          let sr := eqSite N n r
          have hdisj' := Finset.disjoint_left.mp (eqSite_disjoint_bonds hn1 hnN hr0)
          have heq_two : (fun z ↦ if z ∈ B r then α₀ z else none) = twoSiteStr sr .e0 .e0 := by
            funext z; rw [twoSiteStr_apply, show B r = {sr, sr + 1} from rfl]
            by_cases hz : z ∈ B r
            · have hzin : z ∈ U := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hz⟩
              have hz0 := hdisj' hz
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz0
              have hz_α : α₀ z = some .e0 := by simp [α₀, hz0.1, hz0.2, hzin]
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · simp [sr, hz_α]
              · have hze : z = sr + 1 := Finset.mem_singleton.mp hz'
                subst hze; simp [sr, hz_α]
            · simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              simp [sr, hz.1, hz.2]
          rw [heq_two, show A sr = u1H2 N J sr + u1H1 N J sr from rfl, map_add, Finsupp.add_apply,
            u1H1_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
            repr_subsystemLift_twoSiteStr_opt hN2,
            mul_zero, add_zero, u1H2_def, basis_repr_sum_apply_opt]
          simp_rw [← piKroneckerBasis_twoSiteStr hN2 sr, map_smul, Finsupp.smul_apply,
            Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, twoSiteStr_inj hN2 sr]
          rw [Finset.sum_eq_single .e0 (fun a _ ha ↦ by simp [ha]) (by simp)]
          simp
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn0⟩), hB0]
        have hprod_e0 : (∏ r ∈ Finset.univ.erase ⟨0, hn0⟩,
            (piKroneckerBasis spin1Basis).repr (A (eqSite N n r))
              (fun z ↦ if z ∈ B r then α₀ z else none)) = (J.e0 : ℂ) ^ (n - 1) := by
          rw [Finset.prod_congr rfl fun r hr ↦ hBr r (Finset.mem_erase.mp hr).1,
            Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        rw [hprod_e0]
      · have him_ne : Finset.univ.image f ≠ T₀ := by
          intro h; apply h0T
          change eqSite N n ⟨0, hn0⟩ ∈ Finset.univ.image f
          rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h him_ne]
        have h0U : eqSite N n ⟨0, hn0⟩ ∈ V :=
          hUV (Finset.mem_biUnion.mpr ⟨⟨0, hn0⟩, Finset.mem_univ _, by simp [B]⟩)
        obtain ⟨j₀, hj₀T, hj₀_mem⟩ := Finset.mem_biUnion.mp h0U
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj₀_mem
        have hj₀_eq : j₀ = eqSite N n ⟨0, hn0⟩ - 1 := by
          rcases hj₀_mem with rfl | h
          · exact absurd hj₀T h0T
          · linear_combination -h
        obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hj₀T
        have hpermA : ((List.finRange n).map fun r ↦ A (f r)).Perm
            (A (f r₀) :: ((List.finRange n).erase r₀).map fun r ↦ A (f r)) := by
          simpa using (List.perm_cons_erase (List.mem_finRange r₀)).map (fun r ↦ A (f r))
        have hcomm_list : ∀ x ∈ ((List.finRange n).map fun r ↦ A (f r)),
            ∀ y ∈ ((List.finRange n).map fun r ↦ A (f r)), Commute x y := by
          intro x hx y hy
          rw [List.mem_map] at hx hy; obtain ⟨r₁, _, rfl⟩ := hx; obtain ⟨r₂, _, rfl⟩ := hy
          exact hcomm_T (Finset.mem_image_of_mem f (Finset.mem_univ _))
            (Finset.mem_image_of_mem f (Finset.mem_univ _))
        rw [list_perm_prod_eq_of_commute hpermA hcomm_list, List.prod_cons]
        let s₁ : Finset (ZMod N) := {f r₀, f r₀ + 1}
        let s₂ : Finset (ZMod N) := (Finset.univ.erase r₀).biUnion fun r ↦ {f r, f r + 1}
        have hdisj12 : Disjoint s₁ s₂ := by
          rw [Finset.disjoint_biUnion_right]; intro r hr
          exact hT_disj (Finset.mem_image_of_mem f (Finset.mem_univ r₀))
            (Finset.mem_image_of_mem f (Finset.mem_univ r))
            (fun h ↦ (Finset.mem_erase.mp hr).1 (hf_inj h).symm)
        have hY_mem : (((List.finRange n).erase r₀).map fun r ↦ A (f r)).prod ∈
            supportSubmodule spin1Basis s₂ := by
          have hmem := list_prod_mem_supportSubmodule hA_supp ((List.finRange n).erase r₀) f
            fun r hr ↦ Finset.mem_image_of_mem f (Finset.mem_erase.mpr
              ⟨((List.nodup_finRange n).mem_erase_iff).mp hr |>.1, Finset.mem_univ r⟩)
          have hbi_eq : ((Finset.univ.erase r₀).image f).biUnion (fun j ↦ {j, j + 1}) = s₂ := by
            ext z; simp [s₂]
          exact hbi_eq ▸ hmem
        have hα_supp : stringSupport α₀ ⊆ s₁ ∪ s₂ := by
          rw [hsupp_α₀, ← hV_eq_U]; intro z hz
          obtain ⟨j, hjT, hzj⟩ := Finset.mem_biUnion.mp (hz : z ∈ T.biUnion fun j ↦ {j, j + 1})
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hjT
          by_cases hrr₀ : r = r₀
          · subst hrr₀; exact Finset.mem_union_left _ hzj
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨r, Finset.mem_erase.mpr ⟨hrr₀, Finset.mem_univ _⟩, hzj⟩)
        rw [piKroneckerBasis_repr_mul_disjoint hdisj12 (hA_supp (f r₀)) hY_mem α₀ hα_supp]
        have hzeroX : (piKroneckerBasis spin1Basis).repr (A (f r₀))
            (fun z ↦ if z ∈ s₁ then α₀ z else none) = 0 := by
          by_contra hnz
          have hw := weight_sum_zero_of_u1Local hN2 J (f r₀)
            (fun z ↦ if z ∈ s₁ then α₀ z else none) hnz
          have h4N : 4 ≤ N := by omega
          have hs0_ne : eqSite N n ⟨0, hn0⟩ - 1 ≠ eqSite N n ⟨0, hn0⟩ := fun h ↦ by
            have hdvd := (ZMod.natCast_eq_zero_iff 1 N).mp
              (by simpa using (by linear_combination -h : (1 : ZMod N) = 0))
            have := Nat.le_of_dvd Nat.one_pos hdvd; omega
          have hs0_ne2 : eqSite N n ⟨0, hn0⟩ - 1 ≠ eqSite N n ⟨0, hn0⟩ + 1 := fun h ↦ by
            have hdvd := (ZMod.natCast_eq_zero_iff 2 N).mp
              (by simpa using (by linear_combination -h : (2 : ZMod N) = 0))
            have := Nat.le_of_dvd (by decide) hdvd; omega
          have hfr0_U : f r₀ ∈ U := by
            rw [← hV_eq_U]; exact Finset.mem_biUnion.mpr ⟨f r₀, hj₀T, by simp⟩
          have ha1 : α₀ (eqSite N n ⟨0, hn0⟩ - 1) = some .e0 := by
            dsimp only [α₀]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs0_ne),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hs0_ne2),
              ite_eq_left_iff.mpr fun h ↦ absurd (hj₀_eq ▸ hfr0_U) h]
          have ha2 : α₀ (eqSite N n ⟨0, hn0⟩) = some .ep1 := by dsimp only [α₀]; simp
          have hs1 : (if f r₀ ∈ s₁ then α₀ (f r₀) else none) = some .e0 := by
            simp [s₁, hj₀_eq, ha1]
          have hs2 : (if f r₀ + 1 ∈ s₁ then α₀ (f r₀ + 1) else none) = some .ep1 := by
            simp [s₁, hj₀_eq, ha2]
          rw [hs1, hs2] at hw; simp at hw
        rw [hzeroX, zero_mul]
    · have him_ne : Finset.univ.image f ≠ T₀ := by
        intro h; apply hUV; intro z hz
        obtain ⟨r, _, hzr⟩ := Finset.mem_biUnion.mp hz
        have hmemT : eqSite N n r ∈ T := by
          change eqSite N n r ∈ Finset.univ.image f
          rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.mem_biUnion.mpr ⟨eqSite N n r, hmemT, hzr⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h him_ne]
      have hex : ∃ z ∈ U, z ∉ V := by by_contra hall; push Not at hall; exact hUV hall
      obtain ⟨z, hzU, hzV⟩ := hex
      have hmem := list_prod_mem_supportSubmodule hA_supp (List.finRange n) f
        fun r _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ r)
      have hbi_eq : (Finset.univ.image f).biUnion (fun j ↦ {j, j + 1}) = V := rfl
      rw [hbi_eq] at hmem
      by_contra hnz
      exact hzV ((mem_supportSubmodule_iff spin1Basis V _).mp hmem α₀ hnz (by rwa [hsupp_α₀]))
  refine ⟨hsupp_α₀, hU_card, ?_⟩
  change (piKroneckerBasis spin1Basis).repr ((u1Hamiltonian N J) ^ n) α₀ = _
  rw [u1Hamiltonian_def, sum_pow_eq_sum_fin_listProd _ n, basis_repr_sum_apply_opt]
  let Tset : Finset (Fin n → ZMod N) := Finset.univ.filter fun f ↦ Finset.univ.image f = T₀
  have hsplit : (∑ f : Fin n → ZMod N,
      (piKroneckerBasis spin1Basis).repr (((List.finRange n).map fun r ↦ A (f r)).prod) α₀) =
      ∑ _f ∈ Tset, (J.ep1 * (J.e0 : ℂ) ^ (n - 1)) := by
    rw [← Finset.sum_subset (Finset.subset_univ Tset)]
    · refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [hrepr_prod f, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hf).2 h]
    · intro f _ hfT
      rw [hrepr_prod f, ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa [Tset] using hfT)]
  have hTset_card : Tset.card = n.factorial := by
    let φ : Equiv.Perm (Fin n) → (Fin n → ZMod N) := fun σ r ↦ eqSite N n (σ r)
    have hφ_inj : Function.Injective φ := fun σ₁ σ₂ h ↦
      Equiv.ext fun r ↦ eqSite_inj hn1 hnle (congrFun h r)
    have hTset_eq : Tset = Finset.univ.image φ := by
      ext f
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        have hfc : (Finset.univ.image f).card = Fintype.card (Fin n) := by
          rw [hf, hT₀_card, Fintype.card_fin]
        have hf_inj : Function.Injective f := fun a b hab ↦
          Finset.card_image_iff.mp hfc
            (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
        have hex_bij : ∀ r : Fin n, ∃! s : Fin n, eqSite N n s = f r := fun r ↦ by
          have hmem : f r ∈ T₀ := by rw [← hf]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
          exact ⟨s, hs, fun s' hs' ↦ eqSite_inj hn1 hnle (hs'.trans hs.symm)⟩
        let g : Fin n → Fin n := fun r ↦ (hex_bij r).choose
        have hg_spec : ∀ r, eqSite N n (g r) = f r := fun r ↦ (hex_bij r).choose_spec.1
        have hg_inj : Function.Injective g := fun a b hab ↦
          hf_inj (by rw [← hg_spec a, ← hg_spec b, hab])
        exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩),
          funext hg_spec⟩
      · rintro ⟨σ, rfl⟩
        ext z; simp only [T₀, Finset.mem_image, Finset.mem_univ, true_and, φ]
        exact ⟨fun ⟨r, h⟩ ↦ ⟨σ r, h⟩, fun ⟨r, h⟩ ↦ ⟨σ.symm r, by simpa using h⟩⟩
    rw [hTset_eq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  rw [hsplit, Finset.sum_const, hTset_card, nsmul_eq_mul]; ring

/-- Exact basis-string length of $H^n$ (`lines 269-271`) for `u1Hamiltonian N J`: for `2 ≤ n`
and `2 * n ≤ N`, `spin1Len N ((u1Hamiltonian N J) ^ n) = N - (N + n - 1) / n + 2` whenever
`(J.e0 : ℂ) ≠ 0` and `J.ep1 ≠ 0`. -/
theorem spin1Len_u1Hamiltonian_pow_eq {N n : ℕ} [NeZero N] (hn2 : 2 ≤ n) (hnN : 2 * n ≤ N)
    {J : U1Couplings} (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) :
    spin1Len N ((u1Hamiltonian N J) ^ n) = N - (N + n - 1) / n + 2 := by
  rw [spin1Len_def]
  apply le_antisymm
  · exact opLen_u1Hamiltonian_pow_le (by omega) (by omega) le_rfl J
  · obtain ⟨hsupp, _, hrepr⟩ := u1Hamiltonian_witness_repr hn2 hnN J
    have hge := eqBond_stringLen_ge hn2 hnN hsupp.ge
    have hnz : (piKroneckerBasis spin1Basis).repr ((u1Hamiltonian N J) ^ n)
        (optWitnessAlpha N n (by omega)) ≠ 0 := by
      rw [hrepr]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hep1)
        (pow_ne_zero (n - 1) he0)
    have hle := (opLen_le_iff spin1Basis ((u1Hamiltonian N J) ^ n)
      (opLen spin1Basis ((u1Hamiltonian N J) ^ n))).mp le_rfl
      (optWitnessAlpha N n (by omega)) hnz
    omega

/-- Exact basis-string length of $H^n$ (`lines 269-271`) for `frustrationFreeHamiltonian N Δ`:
for `2 ≤ n`, `2 * n ≤ N`, and `Δ ≠ 0`,
`spin1Len N ((frustrationFreeHamiltonian N Δ) ^ n) = N - (N + n - 1) / n + 2`. -/
theorem spin1Len_frustrationFreeHamiltonian_pow_eq {N n : ℕ} [NeZero N] (hn2 : 2 ≤ n)
    (hnN : 2 * n ≤ N) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    spin1Len N ((frustrationFreeHamiltonian N Δ) ^ n) = N - (N + n - 1) / n + 2 := by
  have hN2 : 2 ≤ N := by omega
  let J := frustrationFreeCouplings Δ
  let H0 := u1Hamiltonian N J
  let c : ℂ := (N : ℂ) * (1 + 2 * (Δ : ℂ)) ^ 2 / (9 * (Δ : ℂ))
  have he0 : (J.e0 : ℂ) ≠ 0 := by simp [J, hΔ]
  have hep1 : J.ep1 ≠ 0 := by simp [J]
  have hcomm : Commute H0 (c • (1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ)) :=
    (Commute.one_right H0).smul_right c
  have hbin : (frustrationFreeHamiltonian N Δ) ^ n =
      ∑ m ∈ Finset.range (n + 1), (c ^ (n - m) * (Nat.choose n m : ℂ)) • H0 ^ m := by
    rw [frustrationFreeHamiltonian_eq_u1Hamiltonian N hΔ]
    change (H0 + c • 1) ^ n = _
    rw [hcomm.add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_pow, one_pow, mul_smul_comm, smul_mul_assoc, mul_one]
    ext x y; simp [Matrix.mul_apply, Matrix.natCast_apply]; ring
  rw [spin1Len_def]
  apply le_antisymm
  · rw [hbin, opLen_le_iff]; intro α hnz
    rw [basis_repr_sum_apply_opt] at hnz
    obtain ⟨m, hm, hαm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hαm
    exact (opLen_le_iff spin1Basis _ _).mp
      (opLen_u1Hamiltonian_pow_le hN2 (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) J)
      α (right_ne_zero_of_mul hαm)
  · obtain ⟨hsupp, hUcard, hrepr⟩ := u1Hamiltonian_witness_repr hn2 hnN J
    set α₀ := optWitnessAlpha N n (by omega)
    have hge := eqBond_stringLen_ge hn2 hnN hsupp.ge
    let A (j : ZMod N) : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ := u1H2 N J j + u1H1 N J j
    have hlt_zero : ∀ m < n, (piKroneckerBasis spin1Basis).repr (H0 ^ m) α₀ = 0 := fun m hm ↦ by
      rw [show H0 = ∑ j : ZMod N, A j from u1Hamiltonian_def N J,
        sum_pow_eq_sum_fin_listProd A m, basis_repr_sum_apply_opt]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      let V := (Finset.univ.image f).biUnion fun j ↦ ({j, j + 1} : Finset (ZMod N))
      have hmem := list_prod_mem_supportSubmodule (u1Local_mem_pair_opt hN2 J) (List.finRange m) f
        fun r _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ r)
      have hbi : (Finset.univ.image f).biUnion (fun j ↦ ({j, j + 1} : Finset (ZMod N))) = V := rfl
      rw [hbi] at hmem
      have hVcard : V.card < (stringSupport α₀).card := by
        calc V.card ≤ ∑ j ∈ Finset.univ.image f, ({j, j + 1} : Finset (ZMod N)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ Finset.univ.image f, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
          _ = 2 * (Finset.univ.image f).card := by simp [mul_comm]
          _ ≤ 2 * m := Nat.mul_le_mul_left 2 ((Finset.card_image_le).trans (by simp))
          _ < 2 * n := by omega
          _ = (stringSupport α₀).card := by rw [hsupp, hUcard]
      by_contra hnz
      exact absurd (Finset.card_le_card
        ((mem_supportSubmodule_iff spin1Basis V _).mp hmem α₀ hnz)) (by omega)
    have hnz :
        (piKroneckerBasis spin1Basis).repr ((frustrationFreeHamiltonian N Δ) ^ n) α₀ ≠ 0 := by
      rw [hbin, basis_repr_sum_apply_opt, Finset.sum_eq_single n]
      · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul]
        dsimp only [H0]; rw [hrepr]
        exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hep1)
          (pow_ne_zero (n - 1) he0)
      · intro m hm hmn
        have hmlt : m < n := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega
        simp [hlt_zero m hmlt]
      · simp
    have hle := (opLen_le_iff spin1Basis ((frustrationFreeHamiltonian N Δ) ^ n)
      (opLen spin1Basis ((frustrationFreeHamiltonian N Δ) ^ n))).mp le_rfl α₀ hnz
    omega

/-- Optimality of the $N / 2$ bound (`line 266`): for all $N \ge 2$, $(S^z)^2$ has support length
$N / 2 + 1 > N / 2$, commutes with `u1Hamiltonian N J`, and (for $\Delta \neq 0$) commutes with
`frustrationFreeHamiltonian N Δ`. -/
theorem exists_conserved_len_gt_half {N : ℕ} [NeZero N] (hN : 2 ≤ N) (J : U1Couplings) :
    ∃ Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ,
      N / 2 < spin1Len N Q ∧ spin1Len N Q = N / 2 + 1 ∧ ⁅Q, u1Hamiltonian N J⁆ = 0 :=
  ⟨totalSz N ^ 2, by rw [spin1Len_totalSz_sq_eq hN]; omega, spin1Len_totalSz_sq_eq hN,
    totalSz_pow_commutator_u1Hamiltonian N 2 J⟩

end HamiltonianPowers

end Papers.arxiv_2608_17548

end
