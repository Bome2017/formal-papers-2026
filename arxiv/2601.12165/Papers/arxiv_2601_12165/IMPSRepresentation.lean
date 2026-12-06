module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.PartitionsRenewal
public import Papers.arxiv_2601_12165.VirtualFockAlgebra
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite Matrix Product Representation of Vandermonde Powers and Power Sums

Formalization of Sections 2.3–2.4 and equation `(203)` from Severin Schraven and Simone Warzel,
*"Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications"*
(`arXiv:2601.12165v3`). Main declarations: `wListProd`, `wProd`, `wProd_perm`, `sign_fin_revPerm`,
`wListProd_shifted_eq_wProd`, `inner_fockVac_wListProd_coreVac`, `wListProd_inner_coreVac_bounds`,
`wListProd_shifted_inner_eq_zero_of_exists_neg`, `prod_lt_sub_eq_alternant`, `vandermonde_eq_mps`,
`prodAnnihil`, `psum_mul_vandermonde_eq_mps`, `wProd_coreVac_mem_momentumSubspace`,
`wProd_coreVac_eq_inner_smul`, `wProd_root_normalization`,
`wProd_inner_coreVac_eq_zero_of_not_dom`, `vandermonde_eq_mps_partitions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12165

open scoped ComplexConjugate InnerProductSpace Papers.arxiv_2601_12165
open MvPolynomial

noncomputable section

section Helpers

private lemma toFock_coreVac : toFock coreVac = fockVac := rfl
private lemma inner_fockVac_coreVac : ⟪fockVac, toFock coreVac⟫_ℂ = 1 := by
  rw [← toFock_coreVac, coreVac_def, inner_coreKet]; simp
private lemma sum_card_fin_Ioi (N : ℕ) :
    ∑ i : Fin N, (Finset.Ioi i).card = N * (N - 1) / 2 := by
  simp_rw [Fin.card_Ioi]
  have h : ∑ i : Fin N, (N - 1 - i.1) = ∑ i : Fin N, (Fin.revPerm i).1 :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [h, Equiv.sum_comp Fin.revPerm (fun i : Fin N ↦ i.1),
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) N, Finset.sum_range_id]
private lemma int_sub_one_eq {N : ℕ} (hN : 1 ≤ N) : ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) := by
  rw [Nat.cast_sub hN]; push_cast; ring
private lemma int_sub_one_sub_eq {N : ℕ} (i : Fin N) :
    ((N : ℤ) - 1 - (i.1 : ℤ)) = (i.rev.1 : ℤ) := by have := i.isLt; rw [Fin.val_rev]; omega
private lemma int_mul_sub_one_div_two (N : ℕ) :
    (N : ℤ) * ((N : ℤ) - 1) / 2 = ((N * (N - 1) / 2 : ℕ) : ℤ) := by
  rcases N with _ | n; · simp
  · rw [int_sub_one_eq (Nat.succ_pos n)]; exact_mod_cast rfl
private lemma sum_mul_val_fin (q N : ℕ) :
    ∑ j : Fin N, (q : ℤ) * j.1 = (q : ℤ) * (N * (N - 1) / 2) := by
  have h : ∑ j : Fin N, (j.1 : ℤ) = ((N * (N - 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) N).trans (Finset.sum_range_id N)
  rw [← Finset.mul_sum, h, ← int_mul_sub_one_div_two N]
private lemma prod_smul_alg {ι A : Type*} [CommSemiring A] [Algebra ℂ A]
    (s : Finset ι) (c : ι → ℂ) (f : ι → A) :
    ∏ i ∈ s, c i • f i = (∏ i ∈ s, c i) • ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
      smul_mul_assoc, mul_smul_comm, smul_smul]

end Helpers

section WOperatorProducts

/-- Ordered product `W_{m_0} ⋯ W_{m_{N-1}}` of vertex operators on `VirtualFockCore`. -/
@[expose] def wListProd (q : ℕ) {N : ℕ} (m : Fin N → ℤ) : Module.End ℂ VirtualFockCore :=
  (List.ofFn fun i : Fin N ↦ WOp q (m i)).prod
/-- Unfolding lemma for `wListProd`. -/
theorem wListProd_def (q : ℕ) {N : ℕ} (m : Fin N → ℤ) :
    wListProd q m = (List.ofFn fun i : Fin N ↦ WOp q (m i)).prod := rfl
/-- Empty product of vertex operators equals the identity operator. -/
@[simp] theorem wListProd_zero (q : ℕ) (m : Fin 0 → ℤ) : wListProd q m = 1 := by simp [wListProd]
/-- Head-tail decomposition of `wListProd` along `Fin.succ`. -/
theorem wListProd_succ (q : ℕ) {N : ℕ} (m : Fin (N + 1) → ℤ) :
    wListProd q m = WOp q (m 0) * wListProd q (fun i ↦ m i.succ) := by
  simp [wListProd, List.ofFn_succ]
/-- Init-last decomposition of `wListProd` along `Fin.castSucc` and `Fin.last`. -/
theorem wListProd_succ' (q : ℕ) {N : ℕ} (m : Fin (N + 1) → ℤ) :
    wListProd q m = wListProd q (fun i : Fin N ↦ m i.castSucc) * WOp q (m (Fin.last N)) := by
  rw [wListProd, wListProd, List.ofFn_succ', List.prod_concat]

/-- Shifted ordered product `W(k) = W_{k_{N-1}-q(N-1)} ⋯ W_{k_1-q} W_{k_0}`. -/
@[expose] def wProd (q : ℕ) {N : ℕ} (k : Fin N → ℤ) : Module.End ℂ VirtualFockCore :=
  wListProd q fun i ↦ k i.rev - (q : ℤ) * i.rev
/-- Unfolding lemma for `wProd`. -/
theorem wProd_def (q : ℕ) {N : ℕ} (k : Fin N → ℤ) :
    wProd q k = wListProd q fun i ↦ k i.rev - (q : ℤ) * i.rev := rfl
/-- Empty shifted vertex-operator product equals the identity operator. -/
@[simp] theorem wProd_zero (q : ℕ) (k : Fin 0 → ℤ) : wProd q k = 1 := by simp [wProd]
/-- Inductive decomposition `W(k₀, …, k_N) = W_{k_N - q N} W(k₀, …, k_{N-1})`. -/
theorem wProd_succ' (q : ℕ) {N : ℕ} (k : Fin (N + 1) → ℤ) :
    wProd q k = WOp q (k (Fin.last N) - (q : ℤ) * N) * wProd q (fun j ↦ k j.castSucc) := by
  rw [wProd_def, wListProd_succ, wProd_def]
  simp_rw [Fin.rev_zero, Fin.val_last, Fin.rev_succ, Fin.val_castSucc]

private lemma wListProd_adjacent_swap (q : ℕ) :
    ∀ {M : ℕ} (p : Fin M) (m₁ m₂ : Fin (M + 1) → ℤ),
      m₂ p.castSucc = m₁ p.succ - q → m₂ p.succ = m₁ p.castSucc + q →
      (∀ r : Fin (M + 1), r ≠ p.castSucc → r ≠ p.succ → m₂ r = m₁ r) →
      wListProd q m₁ = (-1 : ℂ) ^ q • wListProd q m₂
  | 0, p, _, _, _, _, _ => Fin.elim0 p
  | M + 1, p, m₁, m₂, hcs, hsuc, hrest => by
    induction p using Fin.cases with
    | zero =>
      change m₂ 0 = m₁ 1 - q at hcs; change m₂ 1 = m₁ 0 + q at hsuc
      have htail : (fun i : Fin M ↦ m₂ i.succ.succ) = fun i : Fin M ↦ m₁ i.succ.succ :=
        funext fun i ↦ hrest i.succ.succ (Fin.succ_ne_zero _)
          fun h ↦ Fin.succ_ne_zero i (Fin.succ_inj.mp h)
      have h1 : Fin.succ (0 : Fin (M + 1)) = 1 := rfl
      rw [wListProd_succ, wListProd_succ (m := fun i ↦ m₁ i.succ), h1, ← mul_assoc,
        wOp_mul_wOp q (m₁ 0) (m₁ 1), smul_mul_assoc, ← hcs, ← hsuc, mul_assoc, ← htail, ← h1,
        ← wListProd_succ (m := fun i ↦ m₂ i.succ), ← wListProd_succ]
    | succ p' =>
      have hhead : m₂ 0 = m₁ 0 := hrest 0 (Fin.castSucc_succ p' ▸ (Fin.succ_ne_zero _).symm)
        (Fin.succ_ne_zero _).symm
      have hih := wListProd_adjacent_swap q p' (fun i ↦ m₁ i.succ) (fun i ↦ m₂ i.succ)
        (by simpa [Fin.castSucc_succ] using hcs) (by simpa using hsuc)
        (fun r hr1 hr2 ↦ hrest r.succ (by simpa [Fin.castSucc_succ, Fin.succ_inj] using hr1)
          (by simpa [Fin.succ_inj] using hr2))
      rw [wListProd_succ (m := m₁), wListProd_succ (m := m₂), ← hhead, hih, mul_smul_comm]
private lemma wProd_swap_castSucc_succ (q : ℕ) {M : ℕ} (k : Fin (M + 1) → ℤ) (j : Fin M) :
    wProd q k = (-1 : ℂ) ^ q • wProd q (k ∘ Equiv.swap j.castSucc j.succ) := by
  let p := j.rev
  have hpcs : p.castSucc.rev = j.succ := by simp [p, Fin.rev_castSucc]
  have hps : p.succ.rev = j.castSucc := by simp [p, Fin.rev_succ]
  refine wListProd_adjacent_swap q p (fun i ↦ k i.rev - (q : ℤ) * i.rev)
    (fun i ↦ (k ∘ Equiv.swap j.castSucc j.succ) i.rev - (q : ℤ) * i.rev) ?_ ?_ fun r h1 h2 ↦ ?_
  · simp [hpcs, hps, Equiv.swap_apply_right, Fin.val_succ, Fin.val_castSucc]; ring
  · simp [hpcs, hps, Equiv.swap_apply_left, Fin.val_succ, Fin.val_castSucc]; ring
  · exact by simp [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h2 (Fin.rev_inj.mp (h.trans hps.symm)))
      (fun h ↦ h1 (Fin.rev_inj.mp (h.trans hpcs.symm)))]

/-- Permutation symmetry `W(k) = sgn(σ)^q W(k ∘ σ)` of shifted vertex-operator products. -/
theorem wProd_perm (q : ℕ) {N : ℕ} (k : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) :
    wProd q k = (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) • wProd q (k ∘ σ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · rw [Subsingleton.elim σ 1]; simp
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let S : Submonoid (Equiv.Perm (Fin (M + 1))) :=
    { carrier := { τ | ∀ k' : Fin (M + 1) → ℤ,
        wProd q k' = (((Equiv.Perm.sign τ : ℤ) : ℂ) ^ q) • wProd q (k' ∘ τ) }
      one_mem' := fun k' ↦ by simp
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ k' ↦ by
        rw [h₁ k', h₂ (k' ∘ τ₁), smul_smul, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul,
          mul_pow]; rfl }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.mclosure_swap_castSucc_succ M, Submonoid.closure_le]
    rintro _ ⟨j, rfl⟩ k'
    rw [Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := j)).ne, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one]; exact wProd_swap_castSucc_succ q k' j
  exact (eq_top_iff.mp htop (Set.mem_univ σ)) k

/-- Sign of the reversal permutation `Fin.revPerm` on `Fin N` is `(-1)^(N(N-1)/2)`. -/
theorem sign_fin_revPerm (N : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) = (-1) ^ (N * (N - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hterm (i j : Fin N) (hj : j ∈ Finset.Ioi i) :
      (if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) = -1 := by
    simp [Fin.revPerm_apply, Fin.rev_lt_rev, (Finset.mem_Ioi.mp hj).not_gt]
  simp_rw [Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (hterm i)),
    Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_card_fin_Ioi]

/-- Reversed-order identity relating shifted `wListProd` and `wProd`. -/
theorem wListProd_shifted_eq_wProd (q N : ℕ) (k : Fin N → ℤ) :
    wListProd q (fun i ↦ k i - (q : ℤ) * (N - 1 - i.1)) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) • wProd q k := by
  have h1 : (fun i : Fin N ↦ k i - (q : ℤ) * (N - 1 - i.1)) =
      fun i ↦ (k ∘ Fin.revPerm) i.rev - (q : ℤ) * i.rev := by
    funext i; simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev, int_sub_one_sub_eq i]
  have h2 := wProd_perm q k Fin.revPerm
  rw [sign_fin_revPerm, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one, ← pow_mul, mul_comm (N * (N - 1) / 2) q] at h2
  have h3 : (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) * (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [h1, ← wProd_def, h2, smul_smul, h3, one_smul]

end WOperatorProducts

section DCommutationAndBounds

private def dMinusListProd (q : ℕ) {K : ℕ} (b : Fin K → ℤ) : Module.End ℂ VirtualFockCore :=
  (List.ofFn fun i : Fin K ↦ DMinus q (b i)).prod
@[simp] private lemma dMinusListProd_zero (q : ℕ) (b : Fin 0 → ℤ) : dMinusListProd q b = 1 := by
  simp [dMinusListProd]
private lemma dMinusListProd_succ (q : ℕ) {K : ℕ} (b : Fin (K + 1) → ℤ) :
    dMinusListProd q b = DMinus q (b 0) * dMinusListProd q (fun i ↦ b i.succ) := by
  simp [dMinusListProd, List.ofFn_succ]
private lemma inner_fockVac_dMinusListProd_coreVac (q : ℕ) :
    ∀ {K : ℕ} (b : Fin K → ℤ),
      ⟪fockVac, toFock (dMinusListProd q b coreVac)⟫_ℂ = if ∀ i, b i = 0 then 1 else 0
  | 0, _ => by simpa using inner_fockVac_coreVac
  | K + 1, b => by
    rw [dMinusListProd_succ, mul_apply_eq_comp, ← toFock_coreVac, ← inner_dMinusAdj_left,
      dMinusAdj_coreVac]
    by_cases hb0 : b 0 = 0
    · simp only [hb0, ↓reduceIte, toFock_coreVac, inner_fockVac_dMinusListProd_coreVac q,
        Fin.forall_fin_succ, true_and]
    · simp [hb0, Fin.forall_fin_succ]

private abbrev UpperTri (N : ℕ) := { p : Fin N × Fin N // p.1 < p.2 }
@[to_additive]
private lemma prod_upperTri_left {A : Type*} [CommMonoid A] {N : ℕ} (f : Fin N → Fin N → A) :
    (∏ e : UpperTri N, f e.1.1 e.1.2) = ∏ s : Fin N, ∏ u ∈ Finset.Ioi s, f s u := by
  rw [Fintype.prod_equiv (⟨fun p ↦ ⟨p.1.1, ⟨p.1.2, Finset.mem_Ioi.mpr p.2⟩⟩,
    fun p ↦ ⟨(p.1, p.2.1), Finset.mem_Ioi.mp p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      UpperTri N ≃ Σ s : Fin N, Finset.Ioi s) (fun e ↦ f e.1.1 e.1.2)
    (fun p ↦ f p.1 p.2.1) (fun _ ↦ rfl), Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun s _ ↦ Finset.prod_coe_sort (Finset.Ioi s) (fun u ↦ f s u)
@[to_additive]
private lemma prod_upperTri_right {A : Type*} [CommMonoid A] {N : ℕ} (f : Fin N → Fin N → A) :
    (∏ e : UpperTri N, f e.1.1 e.1.2) = ∏ s : Fin N, ∏ t ∈ Finset.Iio s, f t s := by
  rw [Fintype.prod_equiv (⟨fun p ↦ ⟨p.1.2, ⟨p.1.1, Finset.mem_Iio.mpr p.2⟩⟩,
    fun p ↦ ⟨(p.2.1, p.1), Finset.mem_Iio.mp p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      UpperTri N ≃ Σ s : Fin N, Finset.Iio s) (fun e ↦ f e.1.1 e.1.2)
    (fun p ↦ f p.2.1 p.1) (fun _ ↦ rfl), Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun s _ ↦ Finset.prod_coe_sort (Finset.Iio s) (fun t ↦ f t s)
private def upperTriSuccEquiv (N : ℕ) : UpperTri (N + 1) ≃ Fin N ⊕ UpperTri N where
  toFun
    | ⟨(⟨0, _⟩, ⟨j + 1, hj⟩), _⟩ => Sum.inl ⟨j, Nat.succ_lt_succ_iff.mp hj⟩
    | ⟨(⟨i + 1, hi⟩, ⟨j + 1, hj⟩), h⟩ => Sum.inr ⟨(⟨i, Nat.succ_lt_succ_iff.mp hi⟩,
        ⟨j, Nat.succ_lt_succ_iff.mp hj⟩), Nat.succ_lt_succ_iff.mp h⟩
    | ⟨(_, ⟨0, _⟩), h⟩ => absurd h (Fin.not_lt_zero _)
  invFun
    | Sum.inl k => ⟨(0, k.succ), Fin.succ_pos k⟩
    | Sum.inr p => ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.mpr p.2⟩
  left_inv
    | ⟨(⟨0, _⟩, ⟨_ + 1, _⟩), _⟩ | ⟨(⟨_ + 1, _⟩, ⟨_ + 1, _⟩), _⟩ => rfl
    | ⟨(_, ⟨0, _⟩), h⟩ => absurd h (Fin.not_lt_zero _)
  right_inv | Sum.inl _ | Sum.inr ⟨(_, _), _⟩ => rfl
private def valℓ {q N : ℕ} (ℓ : UpperTri N → Fin (q + 1)) (i j : Fin N) : ℕ :=
  if h : i < j then (ℓ ⟨(i, j), h⟩ : ℕ) else 0
private lemma valℓ_le {q N : ℕ} (ℓ : UpperTri N → Fin (q + 1)) (i j : Fin N) : valℓ ℓ i j ≤ q := by
  dsimp only [valℓ]; split_ifs with h
  · exact Nat.lt_succ_iff.mp (ℓ ⟨(i, j), h⟩).isLt
  · exact Nat.zero_le q
private lemma valℓ_cast {q N : ℕ} (ℓ : UpperTri N → Fin (q + 1)) (i j : Fin N) :
    (valℓ ℓ i j : ℤ) = if h : i < j then ((ℓ ⟨(i, j), h⟩ : ℕ) : ℤ) else 0 := by
  dsimp [valℓ]; split_ifs <;> simp
private lemma valℓ_mk {q N : ℕ} (ℓ : UpperTri N → Fin (q + 1)) (e : UpperTri N) :
    valℓ ℓ e.1.1 e.1.2 = ℓ e := dite_eq_left e.2
private def upperDelta {q N : ℕ} (ℓ : UpperTri N → Fin (q + 1)) (s : Fin N) : ℤ :=
  (∑ u : Fin N, (valℓ ℓ s u : ℤ)) - ∑ t : Fin N, (valℓ ℓ t s : ℤ)
private lemma upperDelta_eq_ite {q N : ℕ} (ℓ : UpperTri N → Fin (q + 1)) (s : Fin N) :
    upperDelta ℓ s = (∑ u ∈ Finset.Ioi s, if h : s < u then ((ℓ ⟨(s, u), h⟩ : ℕ) : ℤ) else 0) -
      ∑ t ∈ Finset.Iio s, if h : t < s then ((ℓ ⟨(t, s), h⟩ : ℕ) : ℤ) else 0 := by
  have h1 : ∑ u ∈ Finset.Ioi s, (valℓ ℓ s u : ℤ) = ∑ u : Fin N, (valℓ ℓ s u : ℤ) :=
    Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ by
      simp [valℓ, Finset.mem_Ioi.not.mp hu]
  have h2 : ∑ t ∈ Finset.Iio s, (valℓ ℓ t s : ℤ) = ∑ t : Fin N, (valℓ ℓ t s : ℤ) :=
    Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by
      simp [valℓ, Finset.mem_Iio.not.mp ht]
  rw [upperDelta, ← h1, ← h2]; simp_rw [valℓ_cast]
private def expNat {q N : ℕ} (ℓ : UpperTri N → Fin (q + 1)) (s : Fin N) : ℕ :=
  (∑ u ∈ Finset.Ioi s, (q - valℓ ℓ s u)) + ∑ t ∈ Finset.Iio s, valℓ ℓ t s
private lemma expNat_cast {q N : ℕ} (ℓ : UpperTri N → Fin (q + 1)) (s : Fin N) :
    (expNat ℓ s : ℤ) = (q : ℤ) * (N - 1 - s.1) - upperDelta ℓ s := by
  rw [upperDelta_eq_ite]; simp_rw [← valℓ_cast]; simp only [expNat, Nat.cast_add, Nat.cast_sum]
  have hsub : ∑ u ∈ Finset.Ioi s, ((q - valℓ ℓ s u : ℕ) : ℤ) =
      ∑ u ∈ Finset.Ioi s, ((q : ℤ) - (valℓ ℓ s u : ℤ)) :=
    Finset.sum_congr rfl fun u _ ↦ Nat.cast_sub (valℓ_le ℓ s u)
  have hs := s.isLt
  rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul,
    Nat.cast_sub (by omega : s.1 ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N)]
  push_cast; ring
private lemma expNat_le {q N : ℕ} (ℓ : UpperTri N → Fin (q + 1)) (s : Fin N) :
    expNat ℓ s ≤ q * (N - 1) := by
  have h1 : ∑ u ∈ Finset.Ioi s, (q - valℓ ℓ s u) ≤ (N - 1 - s.1) * q := by
    rw [← Fin.card_Ioi s]; exact (Finset.sum_le_sum fun u _ ↦ Nat.sub_le q _).trans_eq (by simp)
  have h2 : ∑ t ∈ Finset.Iio s, valℓ ℓ t s ≤ s.1 * q := by
    rw [← Fin.card_Iio s]; exact (Finset.sum_le_sum fun t _ ↦ valℓ_le ℓ t s).trans_eq (by simp)
  have hs := s.isLt
  calc expNat ℓ s ≤ (N - 1 - s.1) * q + s.1 * q := Nat.add_le_add h1 h2
    _ = ((N - 1 - s.1) + s.1) * q := (Nat.add_mul _ _ _).symm
    _ = q * (N - 1) := by rw [show N - 1 - s.1 + s.1 = N - 1 by omega, Nat.mul_comm]
private lemma sum_expNat {q N : ℕ} (ℓ : UpperTri N → Fin (q + 1)) :
    ∑ s : Fin N, expNat ℓ s = q * (N * (N - 1) / 2) := by
  have hs1 : ∑ s : Fin N, ∑ u ∈ Finset.Ioi s, (q - valℓ ℓ s u) = ∑ e : UpperTri N, (q - ℓ e) := by
    rw [← sum_upperTri_left (fun s u ↦ q - valℓ ℓ s u)]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [valℓ_mk]
  have hs2 : ∑ s : Fin N, ∑ t ∈ Finset.Iio s, valℓ ℓ t s = ∑ e : UpperTri N, (ℓ e : ℕ) := by
    rw [← sum_upperTri_right (fun t s ↦ valℓ ℓ t s)]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [valℓ_mk]
  have hc : (Finset.univ : Finset (UpperTri N)).card = N * (N - 1) / 2 := by
    have hsum : (∑ _e : UpperTri N, (1 : ℕ)) = N * (N - 1) / 2 := by
      rw [sum_upperTri_left (fun _ _ ↦ (1 : ℕ))]
      simp only [Finset.sum_const, smul_eq_mul, mul_one, sum_card_fin_Ioi]
    simpa using hsum
  simp_rw [expNat, Finset.sum_add_distrib, hs1, hs2, ← Finset.sum_add_distrib]
  have ha : ∑ e : UpperTri N, (q - (ℓ e : ℕ) + (ℓ e : ℕ)) = ∑ _e : UpperTri N, q :=
    Finset.sum_congr rfl fun e _ ↦ Nat.sub_add_cancel (Nat.lt_succ_iff.mp (ℓ e).isLt)
  rw [ha, Finset.sum_const, smul_eq_mul, hc, mul_comm]

private lemma dPlus_dMinusListProd_coreVac (q : ℕ) :
    ∀ {K : ℕ} (r : ℤ) (b : Fin K → ℤ), DPlus q r (dMinusListProd q b coreVac) =
      ∑ ℓ : Fin K → Fin (q + 1), if r = ∑ i : Fin K, ((ℓ i : ℕ) : ℤ) then
        (∏ i : Fin K, (-1 : ℂ) ^ (ℓ i : ℕ) * (q.choose (ℓ i : ℕ) : ℂ)) •
          dMinusListProd q (fun i ↦ b i - ((ℓ i : ℕ) : ℤ)) coreVac else 0
  | 0, r, b => by
    rw [dMinusListProd_zero, one_apply_eq_self, dPlus_coreVac, Fintype.sum_unique]
    simp
  | K + 1, r, b => by
    rw [dMinusListProd_succ, mul_apply_eq_comp, ← mul_apply_eq_comp (DPlus q r),
      dPlus_mul_dMinus, LinearMap.coe_sum, Finset.sum_apply]
    simp_rw [LinearMap.smul_apply, mul_apply_eq_comp,
      dPlus_dMinusListProd_coreVac q _ (fun i ↦ b i.succ), map_sum, apply_ite (DMinus q _),
      map_zero, map_smul, Finset.smul_sum, smul_ite, smul_zero]
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦ ∑ ℓ : Fin K → Fin (q + 1), _)]
    let heq : Fin (q + 1) × (Fin K → Fin (q + 1)) ≃ (Fin (K + 1) → Fin (q + 1)) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun ℓ ↦ (ℓ 0, fun i ↦ ℓ i.succ),
       fun ⟨_, _⟩ ↦ Prod.ext rfl rfl, fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl)⟩
    rw [← Fintype.sum_prod_type']; refine Fintype.sum_equiv heq _ _ fun p ↦ ?_
    dsimp only [heq, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hc : (r - ((p.1 : ℕ) : ℤ) = ∑ i : Fin K, ((p.2 i : ℕ) : ℤ)) ↔
        r = ((p.1 : ℕ) : ℤ) + ∑ i : Fin K, ((p.2 i : ℕ) : ℤ) := sub_eq_iff_eq_add'
    split_ifs with h1 h2 h2
    · rw [smul_smul, mul_assoc]; congr 1
      rw [← mul_apply_eq_comp, dMinusListProd_succ]; simp [Fin.cons_zero, Fin.cons_succ]
    · exact absurd (hc.mp h1) h2
    · exact absurd (hc.mpr h2) h1
    · rfl
private lemma wOp_dMinusListProd_coreVac (q : ℕ) {K : ℕ} (m₀ : ℤ) (b : Fin K → ℤ) :
    WOp q m₀ (dMinusListProd q b coreVac) =
      ∑ ℓ : Fin K → Fin (q + 1),
        (∏ i : Fin K, (-1 : ℂ) ^ (ℓ i : ℕ) * (q.choose (ℓ i : ℕ) : ℂ)) •
          dMinusListProd q (Fin.cons (m₀ + ∑ i : Fin K, ((ℓ i : ℕ) : ℤ))
            (fun i ↦ b i - ((ℓ i : ℕ) : ℤ))) coreVac := by
  rw [wOp_apply_eq_tsum]
  have hbd (ℓ : Fin K → Fin (q + 1)) :
      (∑ i : Fin K, ((ℓ i : ℕ) : ℤ)) ∈ Finset.Icc (0 : ℤ) (q * K : ℤ) :=
    Finset.mem_Icc.mpr ⟨Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _,
      (Finset.sum_le_sum (f := fun i ↦ ((ℓ i : ℕ) : ℤ)) (g := fun _ ↦ (q : ℤ)) fun i _ ↦
        Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (ℓ i).isLt)).trans_eq (by simp [mul_comm])⟩
  rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) (q * K : ℤ)) fun r hr ↦ by
    rw [dPlus_dMinusListProd_coreVac, map_sum, Finset.sum_eq_zero]
    intro ℓ _; simp [show r ≠ ∑ i : Fin K, ((ℓ i : ℕ) : ℤ) from fun h ↦ hr (h ▸ hbd ℓ)]]
  simp_rw [dPlus_dMinusListProd_coreVac, map_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_eq_single (∑ i : Fin K, ((ℓ i : ℕ) : ℤ))
    (fun r _ hr ↦ by simp [hr]) (fun h ↦ absurd (hbd ℓ) h)]
  simp only [↓reduceIte, map_smul]; congr 1; rw [← mul_apply_eq_comp, dMinusListProd_succ]; simp
private def upperTriArrowEquiv (q N : ℕ) :
    (Fin N → Fin (q + 1)) × (UpperTri N → Fin (q + 1)) ≃ (UpperTri (N + 1) → Fin (q + 1)) :=
  (Equiv.sumArrowEquivProdArrow (Fin N) (UpperTri N) (Fin (q + 1))).symm.trans
    (Equiv.arrowCongr (upperTriSuccEquiv N).symm (Equiv.refl _))
private lemma upperDelta_eArrow {q N : ℕ}
    (p : (Fin N → Fin (q + 1)) × (UpperTri N → Fin (q + 1))) (m : Fin (N + 1) → ℤ) :
    Fin.cons (m 0 + ∑ i : Fin N, ((p.1 i : ℕ) : ℤ))
        (fun i : Fin N ↦ m i.succ + upperDelta p.2 i - ((p.1 i : ℕ) : ℤ)) =
      fun s : Fin (N + 1) ↦ m s + upperDelta (upperTriArrowEquiv q N p) s := by
  have hinl (k : Fin N) : upperTriArrowEquiv q N p ⟨(0, k.succ), Fin.succ_pos k⟩ = p.1 k := rfl
  have hinr (e : UpperTri N) :
      upperTriArrowEquiv q N p ⟨(e.1.1.succ, e.1.2.succ), Fin.succ_lt_succ_iff.mpr e.2⟩ =
        p.2 e := rfl
  funext s; induction s using Fin.cases with
  | zero => simp [upperDelta, Fin.sum_univ_succ, valℓ, Fin.succ_pos, hinl]
  | succ k =>
    have h1 (u : Fin N) : (valℓ (upperTriArrowEquiv q N p) k.succ u.succ : ℤ) = valℓ p.2 k u := by
      by_cases h : k < u
      · simp [valℓ, h, Fin.succ_lt_succ_iff.mpr h, hinr ⟨(k, u), h⟩]
      · simp [valℓ, h, Fin.succ_lt_succ_iff]
    have h2 (t : Fin N) : (valℓ (upperTriArrowEquiv q N p) t.succ k.succ : ℤ) = valℓ p.2 t k := by
      by_cases h : t < k
      · simp [valℓ, h, Fin.succ_lt_succ_iff.mpr h, hinr ⟨(t, k), h⟩]
      · simp [valℓ, h, Fin.succ_lt_succ_iff]
    simp only [Fin.cons_succ, upperDelta, Fin.sum_univ_succ, h1, h2,
      show (valℓ (upperTriArrowEquiv q N p) k.succ 0 : ℤ) = 0 by simp [valℓ],
      show (valℓ (upperTriArrowEquiv q N p) 0 k.succ : ℤ) = (p.1 k : ℕ) by
        simp [valℓ, Fin.succ_pos, hinl]]
    ring
private lemma wListProd_coreVac_eq_sum (q : ℕ) :
    ∀ {N : ℕ} (m : Fin N → ℤ), wListProd q m coreVac =
      ∑ ℓ : UpperTri N → Fin (q + 1),
        (∏ e : UpperTri N, (-1 : ℂ) ^ (ℓ e : ℕ) * (q.choose (ℓ e : ℕ) : ℂ)) •
          dMinusListProd q (fun s : Fin N ↦ m s + upperDelta ℓ s) coreVac
  | 0, m => by
    let : IsEmpty (UpperTri 0) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    rw [wListProd_zero, one_apply_eq_self, Fintype.sum_unique]
    simp
  | N + 1, m => by
    rw [wListProd_succ, mul_apply_eq_comp, wListProd_coreVac_eq_sum q (fun i ↦ m i.succ), map_sum]
    simp_rw [map_smul, wOp_dMinusListProd_coreVac, Finset.smul_sum]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (upperTriArrowEquiv q N) _ _ fun p ↦ ?_
    have hp : (∏ i : Fin N, (-1 : ℂ) ^ (p.1 i : ℕ) * (q.choose (p.1 i : ℕ) : ℂ)) *
        (∏ e : UpperTri N, (-1 : ℂ) ^ (p.2 e : ℕ) * (q.choose (p.2 e : ℕ) : ℂ)) =
        ∏ e : UpperTri (N + 1), (-1 : ℂ) ^ (upperTriArrowEquiv q N p e : ℕ) *
          (q.choose (upperTriArrowEquiv q N p e : ℕ) : ℂ) := by
      symm
      rw [Fintype.prod_equiv (upperTriSuccEquiv N)
        (fun e ↦ (-1 : ℂ) ^ (upperTriArrowEquiv q N p e : ℕ) *
          (q.choose (upperTriArrowEquiv q N p e : ℕ) : ℂ))
        (fun | Sum.inl k => (-1 : ℂ) ^ (p.1 k : ℕ) * (q.choose (p.1 k : ℕ) : ℂ)
             | Sum.inr e => (-1 : ℂ) ^ (p.2 e : ℕ) * (q.choose (p.2 e : ℕ) : ℂ))
        (fun | ⟨(⟨0, _⟩, ⟨_ + 1, _⟩), _⟩ | ⟨(⟨_ + 1, _⟩, ⟨_ + 1, _⟩), _⟩ => rfl
             | ⟨(_, ⟨0, _⟩), h⟩ => absurd h (Fin.not_lt_zero _)), Fintype.prod_sum_type]
    rw [smul_smul, mul_comm, hp, upperDelta_eArrow]

/-- Upper-triangular binomial expansion of `⟪fockVac, toFock (wListProd q m coreVac)⟫_ℂ`. -/
theorem inner_fockVac_wListProd_coreVac (q : ℕ) {N : ℕ} (m : Fin N → ℤ) :
    ⟪fockVac, toFock (wListProd q m coreVac)⟫_ℂ =
      ∑ ℓ : { p : Fin N × Fin N // p.1 < p.2 } → Fin (q + 1),
        if ∀ s : Fin N, m s +
            ((∑ u ∈ Finset.Ioi s, if h : s < u then ((ℓ ⟨(s, u), h⟩ : ℕ) : ℤ) else 0) -
              ∑ t ∈ Finset.Iio s, if h : t < s then ((ℓ ⟨(t, s), h⟩ : ℕ) : ℤ) else 0) = 0
        then ∏ e, (-1 : ℂ) ^ (ℓ e : ℕ) * (q.choose (ℓ e : ℕ) : ℂ) else 0 := by
  rw [wListProd_coreVac_eq_sum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [map_smul, inner_smul_right, inner_fockVac_dMinusListProd_coreVac, mul_ite, mul_one, mul_zero]
  simp_rw [upperDelta_eq_ite]

/-- Nonvanishing of `⟪fockVac, toFock (wListProd q m coreVac)⟫_ℂ` forces nonnegativity and
upper bounds on the shifted exponents `m s + q * (N - 1 - s)`. -/
theorem wListProd_inner_coreVac_bounds (q : ℕ) {N : ℕ} (m : Fin N → ℤ)
    (hne : ⟪fockVac, toFock (wListProd q m coreVac)⟫_ℂ ≠ 0) :
    (∀ s : Fin N, 0 ≤ m s + (q : ℤ) * (N - 1 - s.1)) ∧
      (∀ s : Fin N, m s + (q : ℤ) * (N - 1 - s.1) ≤ (q : ℤ) * (N - 1)) ∧
      ∑ s : Fin N, (m s + (q : ℤ) * (N - 1 - s.1)) = (q : ℤ) * (N * (N - 1) / 2) := by
  rw [inner_fockVac_wListProd_coreVac] at hne
  obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hall : ∀ s : Fin N, m s + upperDelta ℓ s = 0 := by
    by_contra hc; simp only [upperDelta_eq_ite] at hc; simp [hc] at hℓ
  have hms (s : Fin N) : m s + (q : ℤ) * (N - 1 - s.1) = (expNat ℓ s : ℤ) := by
    rw [expNat_cast]; linarith [hall s]
  refine ⟨fun s ↦ by rw [hms s]; exact Int.natCast_nonneg _, fun s ↦ ?_, ?_⟩
  · rw [hms s, int_sub_one_eq (Nat.one_le_of_lt s.isLt)]; exact_mod_cast expNat_le ℓ s
  · simp_rw [hms]; rw [int_mul_sub_one_div_two]; exact_mod_cast sum_expNat ℓ

/-- Shifted vacuum inner product vanishes whenever some `k i` is negative. -/
theorem wListProd_shifted_inner_eq_zero_of_exists_neg (q N : ℕ) (k : Fin N → ℤ)
    (hneg : ∃ i : Fin N, k i < 0) :
    ⟪fockVac, toFock (wListProd q (fun i ↦ k i - (q : ℤ) * (N - 1 - i.1)) coreVac)⟫_ℂ = 0 := by
  by_contra hne; obtain ⟨hnn, _, _⟩ := wListProd_inner_coreVac_bounds q _ hne
  obtain ⟨i, hi⟩ := hneg; have h0 := hnn i; omega

end DCommutationAndBounds

section VandermondeAndPowerSum

/-- Relation between `∏_{i < j} (X_i - X_j)^q` and `TauCeti.alternant`. -/
theorem prod_lt_sub_eq_alternant (R : Type*) [CommRing R] (q N : ℕ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) R) - X j) ^ q) =
      ((-1 : R) ^ (q * (N * (N - 1) / 2))) •
        TauCeti.alternant (Fin N) R (fun j ↦ (j : ℕ)) ^ q := by
  have hi (i : Fin N) : ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) R) - X j) =
      (-1 : MvPolynomial (Fin N) R) ^ (Finset.Ioi i).card *
        ∏ j ∈ Finset.Ioi i, ((X j : MvPolynomial (Fin N) R) - X i) := by
    rw [← Finset.prod_neg]; exact Finset.prod_congr rfl fun j _ ↦ by ring
  have h2 : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) R) - X j) =
      (-1 : MvPolynomial (Fin N) R) ^ (N * (N - 1) / 2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X j : MvPolynomial (Fin N) R) - X i) := by
    simp_rw [hi, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_fin_Ioi]
  rw [show (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) R) - X j) ^ q) =
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) R) - X j)) ^ q by
    simp only [Finset.prod_pow]]
  rw [h2, ← TauCeti.alternant_fin_val_eq_vandermonde, mul_pow, ← pow_mul, mul_comm _ q,
    smul_eq_C_mul]; simp

private lemma vandermonde_eq_mps_piAntidiag (q N : ℕ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      ∑ k ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2)),
        ⟪fockVac, toFock (wListProd q (fun i ↦ (k i : ℤ) - (q : ℤ) * (N - 1 - i.1)) coreVac)⟫_ℂ •
          ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
  have hLHS1 : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      ∏ e : UpperTri N, ((X e.1.1 : MvPolynomial (Fin N) ℂ) - X e.1.2) ^ q :=
    (prod_upperTri_left fun i j ↦ ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q).symm
  have hbin (e : UpperTri N) : ((X e.1.1 : MvPolynomial (Fin N) ℂ) - X e.1.2) ^ q =
      ∑ r : Fin (q + 1), ((-1 : ℂ) ^ (r : ℕ) * (q.choose (r : ℕ) : ℂ)) •
        ((X e.1.1 : MvPolynomial (Fin N) ℂ) ^ (q - (r : ℕ)) * X e.1.2 ^ (r : ℕ)) := by
    rw [sub_eq_add_neg, add_comm, add_pow]; symm
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ((-1 : ℂ) ^ r * (q.choose r : ℂ)) •
      ((X e.1.1 : MvPolynomial (Fin N) ℂ) ^ (q - r) * X e.1.2 ^ r)) (q + 1)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow, smul_eq_C_mul]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  have hLHS2 : (∏ e : UpperTri N, ((X e.1.1 : MvPolynomial (Fin N) ℂ) - X e.1.2) ^ q) =
      ∑ ℓ : UpperTri N → Fin (q + 1),
        (∏ e : UpperTri N, (-1 : ℂ) ^ (ℓ e : ℕ) * (q.choose (ℓ e : ℕ) : ℂ)) •
          ∏ s : Fin N, (X s : MvPolynomial (Fin N) ℂ) ^ expNat ℓ s := by
    simp_rw [hbin, Fintype.prod_sum, prod_smul_alg, Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg (_ • ·) ?_
    have hp1 : (∏ e : UpperTri N, (X e.1.1 : MvPolynomial (Fin N) ℂ) ^ (q - (ℓ e : ℕ))) =
        ∏ s : Fin N, (X s : MvPolynomial (Fin N) ℂ) ^ ∑ u ∈ Finset.Ioi s, (q - valℓ ℓ s u) := by
      simp_rw [← valℓ_mk ℓ, prod_upperTri_left fun s u ↦
        (X s : MvPolynomial (Fin N) ℂ) ^ (q - valℓ ℓ s u), Finset.prod_pow_eq_pow_sum]
    have hp2 : (∏ e : UpperTri N, (X e.1.2 : MvPolynomial (Fin N) ℂ) ^ (ℓ e : ℕ)) =
        ∏ s : Fin N, (X s : MvPolynomial (Fin N) ℂ) ^ ∑ t ∈ Finset.Iio s, valℓ ℓ t s := by
      simp_rw [← valℓ_mk ℓ, prod_upperTri_right fun t s ↦
        (X s : MvPolynomial (Fin N) ℂ) ^ valℓ ℓ t s, Finset.prod_pow_eq_pow_sum]
    rw [hp1, hp2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [expNat, pow_add]
  rw [hLHS1, hLHS2]; simp_rw [inner_fockVac_wListProd_coreVac, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hmem : expNat ℓ ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2)) :=
    Finset.mem_piAntidiag.mpr ⟨sum_expNat ℓ, fun _ _ ↦ Finset.mem_univ _⟩
  have hiff (k : Fin N → ℕ) : (∀ s : Fin N, (k s : ℤ) - (q : ℤ) * (N - 1 - s.1) +
      ((∑ u ∈ Finset.Ioi s, if h : s < u then ((ℓ ⟨(s, u), h⟩ : ℕ) : ℤ) else 0) -
        ∑ t ∈ Finset.Iio s, if h : t < s then ((ℓ ⟨(t, s), h⟩ : ℕ) : ℤ) else 0) = 0) ↔
      k = expNat ℓ := by
    simp_rw [← upperDelta_eq_ite]; refine ⟨fun h ↦ funext fun s ↦ ?_, fun h s ↦ ?_⟩
    · have hs := h s; have he := expNat_cast ℓ s; omega
    · subst h; have he := expNat_cast ℓ s; linarith
  rw [Finset.sum_eq_single (expNat ℓ) (fun k _ hk ↦ by simp [(hiff k).not.mpr hk])
    (fun h ↦ absurd hmem h)]
  simp [(hiff (expNat ℓ)).mpr rfl]

/-- iMPS representation of the $q$th power of the Vandermonde determinant. -/
theorem vandermonde_eq_mps (q N : ℕ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      ∑ k ∈ (Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2))).filter
          (fun k ↦ ∀ i, k i ≤ q * (N - 1)),
        ⟪fockVac, toFock (wListProd q (fun i ↦ (k i : ℤ) - (q : ℤ) * (N - 1 - i.1)) coreVac)⟫_ℂ •
          ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
  rw [vandermonde_eq_mps_piAntidiag]; refine (Finset.sum_filter_of_ne fun k _ hk ↦ ?_).symm
  by_contra hgt; apply hk
  have h0 : ⟪fockVac, toFock
      (wListProd q (fun i ↦ (k i : ℤ) - (q : ℤ) * (N - 1 - i.1)) coreVac)⟫_ℂ = 0 := by
    by_contra hne; have hle := (wListProd_inner_coreVac_bounds q _ hne).2.1
    exact hgt fun i ↦ by
      have hi := hle i
      rw [int_sub_one_eq (Nat.one_le_of_lt i.isLt)] at hi
      exact_mod_cast (by linarith : (k i : ℤ) ≤ (q : ℤ) * ((N - 1 : ℕ) : ℤ))
  simp [h0]

/-- Product `∏_{n ∈ J} a_n` of bosonic annihilation operators on `VirtualFockCore`. -/
@[expose] def prodAnnihil (J : List ℕ+) : Module.End ℂ VirtualFockCore :=
  (J.map annihilMode).prod
/-- Unfolding lemma for `prodAnnihil`. -/
theorem prodAnnihil_def (J : List ℕ+) : prodAnnihil J = (J.map annihilMode).prod := rfl
/-- Empty product of annihilation operators equals the identity operator. -/
@[simp] theorem prodAnnihil_nil : prodAnnihil [] = 1 := by simp [prodAnnihil]
/-- Cons decomposition of `prodAnnihil`. -/
theorem prodAnnihil_cons (n : ℕ+) (J : List ℕ+) :
    prodAnnihil (n :: J) = annihilMode n * prodAnnihil J := by simp [prodAnnihil]
private lemma prodAnnihil_cons_comm (n : ℕ+) (J : List ℕ+) :
    prodAnnihil (n :: J) = prodAnnihil J * annihilMode n := by
  induction J with
  | nil => simp [prodAnnihil_cons]
  | cons a J' ih =>
    rw [prodAnnihil_cons, prodAnnihil_cons, ← mul_assoc, annihilMode_comm n a, mul_assoc,
      ← prodAnnihil_cons, ih, ← mul_assoc, ← prodAnnihil_cons]
private lemma annihilMode_wListProd_coreVac (q : ℕ) (n : ℕ+) :
    ∀ {N : ℕ} (m : Fin N → ℤ), annihilMode n (wListProd q m coreVac) =
      ∑ j : Fin N, (Real.sqrt q : ℂ) • wListProd q (Function.update m j (m j - n)) coreVac
  | 0, m => by simp
  | N + 1, m => by
    rw [wListProd_succ, mul_apply_eq_comp, annihilMode_wOp_apply,
      annihilMode_wListProd_coreVac q n (fun i ↦ m i.succ), map_sum]
    simp_rw [map_smul]; rw [Fin.sum_univ_succ, add_comm]; congr 1
    · have hu0 : Function.update m 0 (m 0 - n) = Fin.cons (m 0 - n) (fun i ↦ m i.succ) := by
        funext i; induction i using Fin.cases <;> simp
      rw [hu0, wListProd_succ, mul_apply_eq_comp, Fin.cons_zero]; simp_rw [Fin.cons_succ]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have huj : Function.update m j.succ (m j.succ - n) =
          Fin.cons (m 0) (Function.update (fun i ↦ m i.succ) j (m j.succ - n)) := by
        funext i; induction i using Fin.cases <;>
          simp [Function.update_apply, eq_comm, Fin.succ_ne_zero]
      rw [huj, wListProd_succ, mul_apply_eq_comp, Fin.cons_zero]; simp_rw [Fin.cons_succ]
private lemma update_shift_sub (q N : ℕ) (f : Fin N → ℤ) (j : Fin N) (n : ℕ+) :
    Function.update (fun i : Fin N ↦ f i - (q : ℤ) * (N - 1 - i.1)) j
        (f j - (q : ℤ) * (N - 1 - j.1) - n) =
      fun i : Fin N ↦ Function.update f j (f j - n) i - (q : ℤ) * (N - 1 - i.1) := by
  funext i; by_cases hij : i = j <;> simp [hij]; ring

/-- Shifted vacuum inner product with annihilation modes vanishes when some `k i` is negative. -/
theorem prodAnnihil_wListProd_shifted_inner_eq_zero_of_exists_neg (q N : ℕ) (J : List ℕ+)
    (k : Fin N → ℤ) (hneg : ∃ i : Fin N, k i < 0) :
    ⟪fockVac, toFock (prodAnnihil J
      (wListProd q (fun i ↦ k i - (q : ℤ) * (N - 1 - i.1)) coreVac))⟫_ℂ = 0 := by
  induction J generalizing k with
  | nil => simpa using wListProd_shifted_inner_eq_zero_of_exists_neg q N k hneg
  | cons n J' ih =>
    rw [prodAnnihil_cons_comm, mul_apply_eq_comp, annihilMode_wListProd_coreVac]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [update_shift_sub, ih (Function.update k j (k j - n)) _, mul_zero]
    obtain ⟨i, hi⟩ := hneg; refine ⟨i, ?_⟩
    by_cases hij : i = j
    · subst hij; simp only [Function.update_self]; have := n.pos; omega
    · simpa [Function.update_of_ne hij] using hi
private lemma prodAnnihil_cons_shifted_inner (q N : ℕ) (n : ℕ+) (J : List ℕ+) (k : Fin N → ℕ) :
    ⟪fockVac, toFock (prodAnnihil (n :: J)
      (wListProd q (fun i ↦ (k i : ℤ) - (q : ℤ) * (N - 1 - i.1)) coreVac))⟫_ℂ =
    ∑ j : Fin N, if (n : ℕ) ≤ k j then (Real.sqrt q : ℂ) * ⟪fockVac, toFock (prodAnnihil J
      (wListProd q (fun i ↦ ((Function.update k j (k j - n) i : ℕ) : ℤ) -
        (q : ℤ) * (N - 1 - i.1)) coreVac))⟫_ℂ else 0 := by
  rw [prodAnnihil_cons_comm, mul_apply_eq_comp, annihilMode_wListProd_coreVac]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [update_shift_sub]; split_ifs with hle
  · have hfun : (fun i : Fin N ↦ Function.update (fun r ↦ (k r : ℤ)) j ((k j : ℤ) - n) i -
        (q : ℤ) * (N - 1 - i.1)) = fun i : Fin N ↦ ((Function.update k j (k j - n) i : ℕ) : ℤ) -
        (q : ℤ) * (N - 1 - i.1) := by
      funext i; by_cases hij : i = j
      · subst hij; simp [Nat.cast_sub hle]
      · simp [Function.update_of_ne hij]
    rw [hfun]
  · rw [prodAnnihil_wListProd_shifted_inner_eq_zero_of_exists_neg, mul_zero]
    exact ⟨j, by simp only [Function.update_self]; omega⟩
private lemma sum_update_nat {N : ℕ} (k : Fin N → ℕ) (j : Fin N) (a : ℕ) :
    (∑ i ∈ Finset.univ, Function.update k j a i) + k j = (∑ i ∈ Finset.univ, k i) + a := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update k j a) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)
  have heq : ∑ i ∈ Finset.univ.erase j, Function.update k j a i =
      ∑ i ∈ Finset.univ.erase j, k i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 a k
  rw [Function.update_self, heq] at h1
  linarith
private lemma sum_piAntidiag_update_add (N D n : ℕ) (f : (Fin N → ℕ) → ℂ) (j : Fin N) :
    (X j : MvPolynomial (Fin N) ℂ) ^ n * ∑ k ∈ Finset.piAntidiag Finset.univ D,
        f k • ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i =
    ∑ k' ∈ (Finset.piAntidiag Finset.univ (D + n)).filter (fun k' ↦ n ≤ k' j),
      f (Function.update k' j (k' j - n)) • ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k' i := by
  rw [Finset.mul_sum]; refine Finset.sum_bij' (fun k _ ↦ Function.update k j (k j + n))
    (fun k' _ ↦ Function.update k' j (k' j - n)) (fun k hk ↦ ?_) (fun k' hk' ↦ ?_)
    (fun k _ ↦ by ext i; by_cases hij : i = j <;> simp [hij])
    (fun k' hk' ↦ by have hle := (Finset.mem_filter.mp hk').2
                     ext i; by_cases hij : i = j <;> simp [hij]; omega) (fun k _ ↦ ?_)
  · rw [Finset.mem_piAntidiag] at hk; rw [Finset.mem_filter, Finset.mem_piAntidiag]
    have hs := sum_update_nat k j (k j + n)
    have hsum : ∑ i ∈ Finset.univ, k i = D := hk.1
    refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, by simp⟩
    change ∑ i ∈ Finset.univ, Function.update k j (k j + n) i = D + n
    omega
  · rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk'; rw [Finset.mem_piAntidiag]
    have hs := sum_update_nat k' j (k' j - n)
    have hsum : ∑ i ∈ Finset.univ, k' i = D + n := hk'.1.1
    have hle := hk'.2
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    change ∑ i ∈ Finset.univ, Function.update k' j (k' j - n) i = D
    omega
  · have hupd : Function.update (Function.update k j (k j + n)) j
        (Function.update k j (k j + n) j - n) = k := by
      ext i; by_cases hij : i = j <;> simp [hij]
    have hprod : (∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^
          Function.update k j (k j + n) i) =
        (X j : MvPolynomial (Fin N) ℂ) ^ n * ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1],
        Function.update_self, pow_add]; ring
    rw [hupd, hprod, mul_smul_comm]

/-- iMPS expansion for power-sum symmetric polynomials times the $q$th Vandermonde power. -/
theorem psum_mul_vandermonde_eq_mps (q N : ℕ) (J : List ℕ+) :
    (J.map fun n : ℕ+ ↦ (Real.sqrt q : ℂ) • MvPolynomial.psum (Fin N) ℂ (n : ℕ)).prod *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      ∑ k ∈ Finset.piAntidiag Finset.univ
          (q * (N * (N - 1) / 2) + (J.map fun n : ℕ+ ↦ (n : ℕ)).sum),
        ⟪fockVac, toFock (prodAnnihil J
          (wListProd q (fun i ↦ (k i : ℤ) - (q : ℤ) * (N - 1 - i.1)) coreVac))⟫_ℂ •
          ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
  induction J with
  | nil => simpa using vandermonde_eq_mps_piAntidiag q N
  | cons n J' ih =>
    have hD : q * (N * (N - 1) / 2) + ((n :: J').map fun m : ℕ+ ↦ (m : ℕ)).sum =
        (q * (N * (N - 1) / 2) + (J'.map fun m : ℕ+ ↦ (m : ℕ)).sum) + (n : ℕ) := by
      simp [add_assoc, add_comm (n : ℕ)]
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, hD, MvPolynomial.psum, Finset.smul_sum,
      Finset.sum_mul]
    simp_rw [smul_mul_assoc, sum_piAntidiag_update_add N _ (n : ℕ), Finset.smul_sum, smul_smul,
      Finset.sum_filter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [prodAnnihil_cons_shifted_inner, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

end VandermondeAndPowerSum

section VanishingConditionAndPartitions

private lemma wOp_mem_momentumSubspaceInt (q : ℕ) (m M : ℤ) {x : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspaceInt M) :
    toFock (WOp q m x) ∈ momentumSubspaceInt (M + m) := by
  by_cases hM : 0 ≤ M
  · have hx' : toFock x ∈ momentumSubspace M.toNat := (mem_momentumSubspace_iff M.toNat _).mpr
      fun p hp ↦ by have := (mem_momentumSubspaceInt_iff M x).mp hx p hp; omega
    have hw := wOp_mem_momentumSubspace q m M.toNat hx'; rwa [Int.toNat_of_nonneg hM] at hw
  · rw [momentumSubspaceInt_of_neg (not_le.mp hM), Submodule.mem_bot] at hx
    simp [toFock.injective (hx.trans (map_zero toFock).symm)]
private lemma wListProd_mem_momentumSubspaceInt (q : ℕ) :
    ∀ {N : ℕ} (m : Fin N → ℤ) (M : ℤ) {x : VirtualFockCore}, toFock x ∈ momentumSubspaceInt M →
      toFock (wListProd q m x) ∈ momentumSubspaceInt (M + ∑ i : Fin N, m i)
  | 0, _, _, _, hx => by simpa using hx
  | N + 1, m, M, x, hx => by
    rw [wListProd_succ, mul_apply_eq_comp, Fin.sum_univ_succ, add_comm (m 0), ← add_assoc]
    exact wOp_mem_momentumSubspaceInt q (m 0) _
      (wListProd_mem_momentumSubspaceInt q (fun i ↦ m i.succ) M hx)

/-- Momentum conservation for shifted `W(k) |0⟩`. -/
theorem wProd_coreVac_mem_momentumSubspace (q : ℕ) {N : ℕ} (k : Fin N → ℤ) :
    toFock (wProd q k coreVac) ∈
      momentumSubspaceInt (∑ j : Fin N, (k j - (q : ℤ) * j.1)) := by
  have hvac : toFock coreVac ∈ momentumSubspaceInt 0 :=
    (mem_momentumSubspaceInt_iff 0 coreVac).mpr fun p hp ↦ by
      exact_mod_cast (mem_momentumSubspace_iff 0 coreVac).mp
        (by rw [coreVac_def]; exact coreKet_mem_momentumSubspace 0) p hp
  have hmem := wListProd_mem_momentumSubspaceInt q (fun i : Fin N ↦ k i.rev - (q : ℤ) * i.rev.1)
    0 hvac
  rw [zero_add] at hmem; simp_rw [← Fin.revPerm_apply] at hmem
  rwa [Equiv.sum_comp Fin.revPerm (fun j : Fin N ↦ k j - (q : ℤ) * j.1)] at hmem

private lemma momentumWeight_eq_zero_iff (p : ℕ+ →₀ ℕ) : momentumWeight p = 0 ↔ p = 0 := by
  refine ⟨fun hp ↦ Finsupp.ext fun n ↦ ?_, fun h ↦ by subst h; exact momentumWeight_zero⟩
  have hd := congrArg momentumWeight (Finsupp.single_add_erase n p)
  rw [momentumWeight_add, momentumWeight_single, hp] at hd
  exact (mul_eq_zero.mp (by omega : (n : ℕ) * p n = 0)).elim (fun h ↦ absurd h n.ne_zero) id

/-- Factorization `W(k) |0⟩ = ⟨0 | W(k) | 0⟩ |0⟩` whenever `∑ k_j ≤ q N(N-1)/2`. -/
theorem wProd_coreVac_eq_inner_smul (q : ℕ) {N : ℕ} (k : Fin N → ℤ)
    (hsum : ∑ j : Fin N, k j ≤ (q : ℤ) * (N * (N - 1) / 2)) :
    wProd q k coreVac = ⟪fockVac, toFock (wProd q k coreVac)⟫_ℂ • coreVac := by
  set M : ℤ := ∑ j : Fin N, (k j - (q : ℤ) * j.1)
  have hMle : M ≤ 0 := by simp only [M, Finset.sum_sub_distrib, sum_mul_val_fin]; omega
  have hmem := wProd_coreVac_mem_momentumSubspace q k
  rcases lt_or_eq_of_le hMle with hlt | heq
  · rw [momentumSubspaceInt_of_neg hlt, Submodule.mem_bot] at hmem
    have hx0 : wProd q k coreVac = 0 := toFock.injective (hmem.trans (map_zero toFock).symm)
    rw [hx0, map_zero, inner_zero_right, zero_smul]
  · change toFock (wProd q k coreVac) ∈ momentumSubspaceInt M at hmem
    rw [heq, mem_momentumSubspaceInt_iff] at hmem
    have hrep : ∀ p, coreBasis.repr (wProd q k coreVac) p ≠ 0 → p = 0 := fun p hp ↦
      (momentumWeight_eq_zero_iff p).mp (by exact_mod_cast hmem p hp)
    have hvec : wProd q k coreVac = coreBasis.repr (wProd q k coreVac) 0 • coreVac := by
      conv_lhs => rw [← sum_coreBasis_repr (wProd q k coreVac)]
      by_cases h0 : (0 : ℕ+ →₀ ℕ) ∈ (coreBasis.repr (wProd q k coreVac)).support
      · rw [Finset.sum_eq_single 0 (fun p hp hp0 ↦ absurd (hrep p (Finsupp.mem_support_iff.mp hp))
            hp0) (fun h ↦ absurd h0 h), coreVac_def]
      · rw [Finsupp.notMem_support_iff.mp h0, zero_smul, Finset.sum_eq_zero]
        intro p hp; exact absurd (hrep p (Finsupp.mem_support_iff.mp hp)) (fun hp0 ↦ h0 (hp0 ▸ hp))
    have hc : ⟪fockVac, toFock (wProd q k coreVac)⟫_ℂ = coreBasis.repr (wProd q k coreVac) 0 := by
      conv_lhs => rw [hvec]
      rw [map_smul, inner_smul_right, inner_fockVac_coreVac, mul_one]
    rw [hc]; exact hvec

private lemma wListProd_zero_coreVac (q : ℕ) :
    ∀ M : ℕ, wListProd q (fun _ : Fin M ↦ 0) coreVac = coreVac
  | 0 => by simp
  | M + 1 => by
    rw [wListProd_succ, mul_apply_eq_comp, wListProd_zero_coreVac q M,
      wOp_apply_eq_sum q 0 coreVac (N := 0) (by rw [maxMomentum_coreVac])]; simp

/-- Normalization `⟨0 | W(λ^{(q)}_N) | 0⟩ = 1` on the Laughlin root partition. -/
theorem wProd_root_normalization (q N : ℕ) :
    ⟪fockVac, toFock (wProd q (fun j : Fin N ↦ (rootPart q N 0 j : ℤ)) coreVac)⟫_ℂ = 1 := by
  have h0 : wProd q (fun j : Fin N ↦ (rootPart q N 0 j : ℤ)) =
      wListProd q (fun _ : Fin N ↦ 0) := by
    rw [wProd_def]; congr 1; funext i; simp [rootPart_apply]
  rw [h0, wListProd_zero_coreVac q N, inner_fockVac_coreVac]

private lemma wProd_factor_prefix_add (q : ℕ) : ∀ (d m : ℕ) (k : Fin (m + d) → ℤ),
      ∃ A : Module.End ℂ VirtualFockCore,
        wProd q k = A * wProd q (k ∘ Fin.castLE (Nat.le_add_right m d))
  | 0, _, _ => ⟨1, by simp⟩
  | d + 1, m, k => by
    obtain ⟨A, hA⟩ := wProd_factor_prefix_add q d m (fun j ↦ k j.castSucc)
    refine ⟨WOp q (k (Fin.last (m + d)) - (q : ℤ) * (m + d)) * A, ?_⟩
    rw [wProd_succ']
    change WOp q (k (Fin.last (m + d)) - (q : ℤ) * (m + d)) *
        wProd q (fun j : Fin (m + d) ↦ k j.castSucc) = _
    rw [hA, ← mul_assoc]; rfl
private lemma wProd_factor_prefix (q : ℕ) {N m : ℕ} (hm : m ≤ N) (k : Fin N → ℤ) :
    ∃ A : Module.End ℂ VirtualFockCore, wProd q k = A * wProd q (k ∘ Fin.castLE hm) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; exact wProd_factor_prefix_add q d m k

/-- Vanishing condition (item 4): nonvanishing `⟨0 | W(k) | 0⟩` forces `k ∈ ℕ₀^N`,
prefix/suffix dominance inequalities relative to the root partition, and exact weight equality. -/
theorem wProd_inner_coreVac_eq_zero_of_not_dom (q : ℕ) {N : ℕ} (k : Fin N → ℤ)
    (hne : ⟪fockVac, toFock (wProd q k coreVac)⟫_ℂ ≠ 0) :
    (∀ j : Fin N, 0 ≤ k j) ∧
      (∀ s : Fin N, ∑ j ∈ Finset.Iic s, (q : ℤ) * j.1 ≤ ∑ j ∈ Finset.Iic s, k j) ∧
      (∀ s : Fin N, ∑ j ∈ Finset.Ici s, k j ≤ ∑ j ∈ Finset.Ici s, (q : ℤ) * j.1) ∧
      ∑ j : Fin N, k j = (q : ℤ) * (N * (N - 1) / 2) := by
  have hrev : ⟪fockVac, toFock (wListProd q (fun i ↦ k i - (q : ℤ) * (N - 1 - i.1))
      coreVac)⟫_ℂ ≠ 0 := by
    rw [wListProd_shifted_eq_wProd, LinearMap.smul_apply, map_smul, inner_smul_right]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
  have hnn : ∀ j : Fin N, 0 ≤ k j := fun j ↦ by
    by_contra hj; exact hrev (wListProd_shifted_inner_eq_zero_of_exists_neg q N k ⟨j, not_le.mp hj⟩)
  have htot : ∑ j : Fin N, k j = (q : ℤ) * (N * (N - 1) / 2) := by
    have hmem := wProd_coreVac_mem_momentumSubspace q k
    set M : ℤ := ∑ j : Fin N, (k j - (q : ℤ) * j.1)
    have hM0 : M = 0 := by
      by_contra hne0; rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · rw [momentumSubspaceInt_of_neg hlt, Submodule.mem_bot] at hmem
        exact hne (by rw [hmem, inner_zero_right])
      · have hmem' : toFock (wProd q k coreVac) ∈ momentumSubspace M.toNat :=
          (mem_momentumSubspace_iff M.toNat _).mpr fun p hp ↦ by
            have := (mem_momentumSubspaceInt_iff M _).mp hmem p hp; omega
        have hvac0 : fockVac ∈ momentumSubspace 0 := by
          rw [← toFock_coreVac, coreVac_def]; exact coreKet_mem_momentumSubspace 0
        exact hne (inner_eq_zero_of_mem_momentumSubspace (by omega : 0 ≠ M.toNat) hvac0 hmem')
    simp only [M, Finset.sum_sub_distrib, sum_mul_val_fin] at hM0; linarith
  have hpre : ∀ s : Fin N, ∑ j ∈ Finset.Iic s, (q : ℤ) * j.1 ≤ ∑ j ∈ Finset.Iic s, k j := by
    intro s; obtain ⟨A, hA⟩ := wProd_factor_prefix q (Nat.succ_le_of_lt s.isLt) k
    have hmem_s := wProd_coreVac_mem_momentumSubspace q (k ∘ Fin.castLE (Nat.succ_le_of_lt s.isLt))
    by_contra hlt; push Not at hlt
    have hbi : ∑ j ∈ Finset.Iic s, (k j - (q : ℤ) * j.1) =
        ∑ j : Fin (s.1 + 1), ((k ∘ Fin.castLE (Nat.succ_le_of_lt s.isLt)) j - (q : ℤ) * j.1) :=
      Finset.sum_nbij' (fun j ↦ ⟨min j.1 s.1, Nat.lt_succ_of_le (min_le_right _ _)⟩)
        (fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt s.isLt)⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.isLt)))
        (fun j hj ↦ Fin.ext (by simp [min_eq_left (Fin.le_def.mp (Finset.mem_Iic.mp hj))]))
        (fun j _ ↦ Fin.ext (by simp [min_eq_left (Nat.lt_succ_iff.mp j.isLt)]))
        (fun j hj ↦ by simp [min_eq_left (Fin.le_def.mp (Finset.mem_Iic.mp hj))])
    have hneg : ∑ j : Fin (s.1 + 1),
        ((k ∘ Fin.castLE (Nat.succ_le_of_lt s.isLt)) j - (q : ℤ) * j.1) < 0 := by
      rw [← hbi, Finset.sum_sub_distrib]; omega
    rw [momentumSubspaceInt_of_neg hneg, Submodule.mem_bot] at hmem_s
    have hw0 : wProd q (k ∘ Fin.castLE (Nat.succ_le_of_lt s.isLt)) coreVac = 0 :=
      toFock.injective (hmem_s.trans (map_zero toFock).symm)
    exact hne (by rw [hA, mul_apply_eq_comp, hw0, map_zero, map_zero, inner_zero_right])
  have hsuf : ∀ s : Fin N, ∑ j ∈ Finset.Ici s, k j ≤ ∑ j ∈ Finset.Ici s, (q : ℤ) * j.1 := by
    intro s; rcases Nat.eq_zero_or_pos s.1 with hs0 | hspos
    · have hIci : Finset.Ici s = Finset.univ := by
        ext j; simp only [Finset.mem_Ici, Finset.mem_univ, iff_true, Fin.le_def]; omega
      rw [hIci, htot, sum_mul_val_fin]
    · let s' : Fin N := ⟨s.1 - 1, by omega⟩
      have hsp (f : Fin N → ℤ) :
          ∑ j ∈ Finset.Iic s', f j + ∑ j ∈ Finset.Ici s, f j = ∑ j : Fin N, f j := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          have h1 := Fin.le_def.mp (Finset.mem_Iic.mp hj1)
          have h2 := Fin.le_def.mp (Finset.mem_Ici.mp hj2); dsimp [s'] at h1; omega)]
        refine Finset.sum_congr (Finset.ext fun j ↦ ?_) (fun _ _ ↦ rfl)
        simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ici, Finset.mem_univ,
          iff_true, Fin.le_def, s']; omega
      have hp := hpre s'; have hk := hsp k; have hq := hsp (fun j : Fin N ↦ (q : ℤ) * j.1)
      rw [htot] at hk; rw [sum_mul_val_fin] at hq; linarith
  exact ⟨hnn, hpre, hsuf, htot⟩

private lemma ordPartition_occ_eq {k : ℕ} (lam : OrdPartition k) (j : ℕ) :
    lam.occ j = (Finset.univ.filter fun i : Fin k ↦ lam i = j).card := rfl
private lemma perm_fiber_eq {N M : ℕ} {lam : Fin N → ℕ} (hle : ∀ i, lam i ≤ M)
    (f : ∀ j : Fin (M + 1), { i : Fin N // lam i = j.1 } → { i : Fin N // lam i = j.1 })
    {j : Fin (M + 1)} {i : Fin N} (hi : lam i = j.1) :
    (f ⟨lam i, Nat.lt_succ_of_le (hle i)⟩ ⟨i, rfl⟩).1 = (f j ⟨i, hi⟩).1 := by
  rcases j with ⟨j, hj⟩; dsimp only at hi; subst hi; rfl
private lemma card_perm_stabilizer_eq_occFact {N : ℕ} (lam : OrdPartition N) :
    Fintype.card { π : Equiv.Perm (Fin N) // lam ∘ π = lam } = lam.occFact := by
  let M : ℕ := Finset.univ.sup lam.toFun
  have hle (i : Fin N) : lam i ≤ M := Finset.le_sup (f := lam.toFun) (Finset.mem_univ i)
  let F (j : Fin (M + 1)) := { i : Fin N // lam i = j.1 }
  let eqv : { π : Equiv.Perm (Fin N) // lam ∘ π = lam } ≃ ∀ j : Fin (M + 1), Equiv.Perm (F j) :=
    { toFun := fun ⟨π, hπ⟩ j ↦
        { toFun := fun ⟨i, hi⟩ ↦ ⟨π i, by simpa [← hi] using congrFun hπ i⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨π.symm i, by
            simpa [← hi] using (congrFun hπ (π.symm i)).symm⟩
          left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (π.symm_apply_apply i)
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (π.apply_symm_apply i) }
      invFun := fun g ↦
        ⟨{ toFun := fun i ↦ (g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩ ⟨i, rfl⟩).1
           invFun := fun i ↦ ((g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩).symm ⟨i, rfl⟩).1
           left_inv := fun i ↦ by
             dsimp; rw [perm_fiber_eq hle (fun j ↦ ⇑(g j).symm) (g _ ⟨i, rfl⟩).2]
             exact congrArg Subtype.val ((g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩).left_inv ⟨i, rfl⟩)
           right_inv := fun i ↦ by
             dsimp; rw [perm_fiber_eq hle (fun j ↦ ⇑(g j)) ((g _).symm ⟨i, rfl⟩).2]
             exact congrArg Subtype.val
               ((g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩).right_inv ⟨i, rfl⟩) },
         by funext i; exact (g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩ ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun g ↦ funext fun j ↦ Equiv.ext fun ⟨i, hi⟩ ↦
        Subtype.ext (perm_fiber_eq hle (fun r ↦ ⇑(g r)) hi) }
  rw [Fintype.card_congr eqv, Fintype.card_pi, lam.occFact_eq_prod_of_le hle,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ Nat.factorial (lam.occ j))]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Fintype.card_perm, Fintype.card_subtype, ordPartition_occ_eq]
private def sortPart {N : ℕ} (k : Fin N → ℕ) : OrdPartition N where
  toFun := k ∘ Tuple.sort k; monotone' := Tuple.monotone_sort k
private lemma sortPart_comp_perm {N : ℕ} (lam : OrdPartition N) (σ : Equiv.Perm (Fin N)) :
    sortPart (lam ∘ σ) = lam :=
  OrdPartition.ext ((Tuple.comp_perm_comp_sort_eq_comp_sort).trans
    (by rw [Tuple.sort_eq_refl_iff_monotone.mpr lam.monotone]; rfl))
private lemma sortPart_domLE {q N : ℕ} {k : Fin N → ℕ}
    (hne : ⟪fockVac, toFock (wProd q (fun i ↦ (k i : ℤ)) coreVac)⟫_ℂ ≠ 0) :
    sortPart k ⪯ rootPart q N 0 := by
  let τ := Tuple.sort k
  have hne' : ⟪fockVac, toFock (wProd q (fun i ↦ (sortPart k i : ℤ)) coreVac)⟫_ℂ ≠ 0 := by
    intro h0; apply hne
    rw [wProd_perm q (fun i ↦ (k i : ℤ)) τ, LinearMap.smul_apply, map_smul, inner_smul_right,
      show (fun i ↦ (k i : ℤ)) ∘ τ = fun i ↦ (sortPart k i : ℤ) from rfl, h0, mul_zero]
  obtain ⟨_, _, hsuf, htot⟩ := wProd_inner_coreVac_eq_zero_of_not_dom q _ hne'
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [OrdPartition.weight_def, OrdPartition.weight_def]
    have hsum : (∑ j : Fin N, (rootPart q N 0 j : ℤ)) = (q : ℤ) * (N * (N - 1) / 2) := by
      simpa [rootPart_apply] using sum_mul_val_fin q N
    exact_mod_cast htot.trans hsum.symm
  · have hi : ∑ j ∈ Finset.Ici i, sortPart k j ≤ ∑ j ∈ Finset.Ici i, q * j.1 := by
      exact_mod_cast hsuf i
    simpa [rootPart_apply] using hi
private lemma sum_perm_wProd_eq_filter_sort (q N : ℕ) (lam : OrdPartition N)
    (hwt : lam.weight = q * (N * (N - 1) / 2)) :
    (⟪fockVac, toFock (wProd q (fun j ↦ (lam j : ℤ)) coreVac)⟫_ℂ / (lam.occFact : ℂ)) •
      (∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
        ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam j) =
    ∑ k ∈ (Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2))).filter
        (fun k ↦ sortPart k = lam),
      ⟪fockVac, toFock (wProd q (fun i ↦ (k i : ℤ)) coreVac)⟫_ℂ •
        ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
  let S := Finset.piAntidiag (Finset.univ : Finset (Fin N)) (q * (N * (N - 1) / 2))
  let F : (Fin N → ℕ) → MvPolynomial (Fin N) ℂ := fun k ↦
    ⟪fockVac, toFock (wProd q (fun i ↦ (k i : ℤ)) coreVac)⟫_ℂ •
      ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i
  let g : Equiv.Perm (Fin N) → (Fin N → ℕ) := fun σ j ↦ lam (σ.symm j)
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
      g σ ∈ S.filter (fun k ↦ sortPart k = lam) := fun σ _ ↦ by
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, sortPart_comp_perm lam σ.symm⟩
    rw [Equiv.sum_comp σ.symm lam.toFun]; exact hwt
  have hL : (⟪fockVac, toFock (wProd q (fun j ↦ (lam j : ℤ)) coreVac)⟫_ℂ / (lam.occFact : ℂ)) •
        (∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
          ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam j) =
      ∑ σ : Equiv.Perm (Fin N), (lam.occFact : ℂ)⁻¹ • F (g σ) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod : (∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam j) =
        ∏ j : Fin N, (X j : MvPolynomial (Fin N) ℂ) ^ lam (σ.symm j) := by
      rw [← Equiv.prod_comp σ fun j ↦ (X j : MvPolynomial (Fin N) ℂ) ^ lam (σ.symm j)]; simp
    have hw : ⟪fockVac, toFock (wProd q (fun j ↦ (lam (σ.symm j) : ℤ)) coreVac)⟫_ℂ =
        (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) *
          ⟪fockVac, toFock (wProd q (fun j ↦ (lam j : ℤ)) coreVac)⟫_ℂ := by
      have hp := wProd_perm q (fun j ↦ (lam (σ.symm j) : ℤ)) σ
      rw [show (fun j ↦ (lam (σ.symm j) : ℤ)) ∘ σ = fun j ↦ (lam j : ℤ) from
        funext fun j ↦ by simp] at hp
      rw [hp, LinearMap.smul_apply, map_smul, inner_smul_right]
    simp only [F, g, hprod, smul_smul, hw, div_eq_mul_inv]; congr 1; ring
  rw [hL, ← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsort : sortPart k = lam := (Finset.mem_filter.mp hk).2
  let τ₀ : Equiv.Perm (Fin N) := Tuple.sort k
  have hτ₀ : g τ₀ = k := funext fun j ↦ by
    change lam (τ₀.symm j) = k j; rw [← hsort]; exact congrArg k (τ₀.apply_symm_apply j)
  have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ g σ = k)).card = lam.occFact := by
    rw [← card_perm_stabilizer_eq_occFact lam, Fintype.card_subtype]
    refine Finset.card_bij (fun σ _ ↦ σ.symm * τ₀) (fun σ hσ ↦ ?_)
      (fun σ₁ _ σ₂ _ h ↦ Equiv.symm_bijective.injective (mul_right_cancel h)) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hσ ⊢; refine ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩
      change lam (σ.symm (τ₀ j)) = lam j
      have h1 := congrFun hσ.2 (τ₀ j); dsimp [g] at h1
      rw [h1, ← hτ₀]; exact congrArg lam (τ₀.symm_apply_apply j)
    · refine ⟨τ₀ * π⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩,
        by ext j; simp [← Equiv.Perm.inv_def]⟩
      change lam ((τ₀ * π⁻¹).symm j) = k j
      have h1 : (τ₀ * π⁻¹).symm j = π (τ₀.symm j) := by
        simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
      have h2 := congrFun (Finset.mem_filter.mp hπ).2 (τ₀.symm j); dsimp at h2
      rw [h1, h2, ← hτ₀]
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr lam.occFact_pos.ne'), one_smul]

/-- Partition expansion `(203)` of the $q$th Vandermonde power in terms of iMPS vacuum
expectations on partitions dominated by the root partition `λ^{(q)}_N`. -/
theorem vandermonde_eq_mps_partitions (q N : ℕ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) •
        ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N 0 },
          (⟪fockVac, toFock (wProd q (fun j ↦ (lam.1 j : ℤ)) coreVac)⟫_ℂ /
            (lam.1.occFact : ℂ)) •
          ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
            ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam.1 j := by
  rw [vandermonde_eq_mps_piAntidiag]
  have hshift : (∑ k ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2)),
        ⟪fockVac, toFock (wListProd q (fun i ↦ (k i : ℤ) - (q : ℤ) * (N - 1 - i.1)) coreVac)⟫_ℂ •
          ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) •
        ∑ k ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2)),
          ⟪fockVac, toFock (wProd q (fun i ↦ (k i : ℤ)) coreVac)⟫_ℂ •
            ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wListProd_shifted_eq_wProd, LinearMap.smul_apply, map_smul, inner_smul_right, smul_smul]
  rw [hshift]; refine congrArg ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) • ·) ?_; symm
  have hwt (lam : { lam : OrdPartition N // lam ⪯ rootPart q N 0 }) :
      lam.1.weight = q * (N * (N - 1) / 2) := by
    rw [lam.2.1, OrdPartition.weight_def]
    have h := (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) N).trans (Finset.sum_range_id N)
    simp_rw [rootPart_apply, OrdPartition.zero_apply, add_zero, ← Finset.mul_sum]
    exact congrArg (q * ·) h
  rw [Finset.sum_congr rfl fun lam _ ↦ sum_perm_wProd_eq_filter_sort q N lam.1 (hwt lam),
    ← Finset.sum_biUnion fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      hxy (Subtype.ext ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2))]
  refine Finset.sum_subset (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
    fun k hkS hkU ↦ ?_
  by_cases hne0 : ⟪fockVac, toFock (wProd q (fun i ↦ (k i : ℤ)) coreVac)⟫_ℂ = 0
  · simp [hne0]
  · exfalso; apply hkU; rw [Finset.mem_biUnion]
    exact ⟨⟨sortPart k, sortPart_domLE hne0⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hkS, rfl⟩⟩

end VanishingConditionAndPartitions

end

end Papers.arxiv_2601_12165
