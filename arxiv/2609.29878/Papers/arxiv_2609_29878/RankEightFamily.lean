module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Disproving Conjectures on the Davenport and Narkiewicz Constants",
arXiv:2609.29878v5, https://arxiv.org/abs/2609.29878v5.
Original paper copyright (c) 2026 Guoqing Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_29878.Conjectures
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Rank $\ge 8$ Counterexample Family (`arXiv:2609.29878`, Section 3.1)

Formalizes the binary weight-parity lemma (`\label{lem:binary}`), the explicit family
$G_{m,r} = C_m^{r-5} \oplus C_{2m}^4 \oplus C_{6m}$ (`\label{thm:main}`), and the disproof of the
Gao--Geroldinger upper-bound conjecture (`\label{conj:upper-bound}`) from Section 3.1 of Guoqing
Wang, *Disproving Conjectures on the Davenport and Narkiewicz Constants* (`arXiv:2609.29878`).

## Main declarations

- `Papers.«arxiv-2609.29878».binaryOmega`,
  `Papers.«arxiv-2609.29878».card_eq_four_of_subset_binaryOmega_sum_zero` (`\label{lem:binary}`).
- `Papers.«arxiv-2609.29878».WangGroupG`,
  `Papers.«arxiv-2609.29878».invariantFactors_wangGroupG`,
  `Papers.«arxiv-2609.29878».invariantFactorDavenportBound_wangGroupG`,
  `Papers.«arxiv-2609.29878».rank_wangGroupG`,
  `Papers.«arxiv-2609.29878».davenportExcess_wangGroupG` (`\label{thm:main}`).
- `Papers.«arxiv-2609.29878».not_gaoGeroldingerConjecture` (Section 3.1, `line 575`).

## Source correspondence

`arXiv:2609.29878`
(`Disproving_Conjectures_on_the_Davenport_and_Narkiewicz_Constants-for_Arxiv-11-2.tex`):
- `\label{lem:binary}` (`lines 428–466`): `binaryOmega`,
  `card_eq_four_of_subset_binaryOmega_sum_zero`.
- `\label{thm:main}` (`lines 419–573`): `WangGroupG`, `invariantFactors_wangGroupG`,
  `invariantFactorDavenportBound_wangGroupG`, `rank_wangGroupG`, `davenportExcess_wangGroupG`.
- Disproof of `\label{conj:upper-bound}` (`line 575`): `not_gaoGeroldingerConjecture`.
-/

public section

namespace Papers.arxiv_2609_29878

open AddCommGroup AddCommMonoid

/-! ### 1. Binary weight-parity lemma (`\label{lem:binary}`) -/

/-- The seven odd-weight vectors in a four-dimensional $\mathbb{F}_2$-vector space with basis $v$,
excluding $v_0 + v_1 + v_2$ (`\label{lem:binary}`). -/
noncomputable def binaryOmega {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq V] (v : Module.Basis (Fin 4) (ZMod 2) V) : Finset V :=
  {v 0, v 1, v 2, v 3, v 1 + v 2 + v 3, v 0 + v 2 + v 3, v 0 + v 1 + v 3}

/-- Definitional unfolding of `binaryOmega`. -/
theorem binaryOmega_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
    (v : Module.Basis (Fin 4) (ZMod 2) V) :
    binaryOmega v =
      {v 0, v 1, v 2, v 3, v 1 + v 2 + v 3, v 0 + v 2 + v 3, v 0 + v 1 + v 3} := by rfl

private lemma binaryOmega_linear_weight {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : Module.Basis (Fin 4) (ZMod 2) V) :
    let lam : V →+ ZMod 2 :=
      (v.constr (ZMod 2) (fun _ ↦ (1 : ZMod 2))).toAddMonoidHom
    lam (v 0) = 1 ∧ lam (v 1) = 1 ∧ lam (v 2) = 1 ∧ lam (v 3) = 1 ∧
      lam (v 1 + v 2 + v 3) = 1 ∧ lam (v 0 + v 2 + v 3) = 1 ∧ lam (v 0 + v 1 + v 3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Fin.isValue, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_apply_fintype,
      Module.Basis.equivFun_apply, map_add, Module.Basis.repr_self, Fin.sum_univ_four,
      Finsupp.single_apply, smul_eq_mul, mul_one]; decide)

private lemma binaryOmega_pairwise_ne {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : Module.Basis (Fin 4) (ZMod 2) V) :
    let w : Fin 8 → V :=
      ![v 0, v 1, v 2, v 3, v 1 + v 2 + v 3, v 0 + v 2 + v 3, v 0 + v 1 + v 3, v 0 + v 1 + v 2]
    Function.Injective w := by
  intro w i j hij
  have hrep : ∀ k : Fin 4, (v.repr (w i) k) = (v.repr (w j) k) := fun k ↦ by rw [hij]
  let sig : Fin 8 → Fin 4 → ZMod 2 :=
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
      ![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]
  have hsig : ∀ idx : Fin 8, ∀ k : Fin 4, v.repr (w idx) k = sig idx k := by
    intro idx k
    fin_cases idx <;> fin_cases k <;> simp [w, sig, map_add, Module.Basis.repr_self]
  have hsig_eq : sig i = sig j := funext fun k ↦ (hsig i k).symm.trans ((hrep k).trans (hsig j k))
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hsig_eq (by decide)

/-- Every nonempty zero-sum subset $B \subseteq \Omega$ has cardinality $4$
(`\label{lem:binary}`). -/
theorem card_eq_four_of_subset_binaryOmega_sum_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq V] (v : Module.Basis (Fin 4) (ZMod 2) V) {B : Finset V} (hB : B ⊆ binaryOmega v)
    (hBne : B.Nonempty) (hsum : ∑ x ∈ B, x = 0) : B.card = 4 := by
  let lam : V →+ ZMod 2 := (v.constr (ZMod 2) (fun _ ↦ (1 : ZMod 2))).toAddMonoidHom
  have hw := binaryOmega_linear_weight v
  have hlam : ∀ x ∈ binaryOmega v, lam x = 1 := by
    intro x hx
    rw [binaryOmega_def] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [lam, hw]
  have hcard_mod : (B.card : ZMod 2) = 0 := by
    have h0 : lam (∑ x ∈ B, x) = lam 0 := congrArg lam hsum
    rw [map_zero, map_sum, Finset.sum_congr rfl fun x hx ↦ hlam x (hB hx), Finset.sum_const,
      nsmul_eq_mul, mul_one] at h0
    exact h0
  have hdvd : 2 ∣ B.card := (ZMod.natCast_eq_zero_iff B.card 2).mp hcard_mod
  have hinj := binaryOmega_pairwise_ne v
  let w : Fin 8 → V :=
    ![v 0, v 1, v 2, v 3, v 1 + v 2 + v 3, v 0 + v 2 + v 3, v 0 + v 1 + v 3, v 0 + v 1 + v 2]
  have hdisj : ∀ a b : Fin 8, a ≠ b → w a ≠ w b := fun a b hab h ↦ hab (hinj h)
  have hΩ_eq : binaryOmega v = Finset.image w (Finset.univ.erase 7) := by
    ext x
    rw [binaryOmega_def]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
      · exact ⟨5, by decide, rfl⟩
      · exact ⟨6, by decide, rfl⟩
    · rintro ⟨i, hi7, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact (hi7 rfl).elim
  have hΩ_card : (binaryOmega v).card = 7 := by
    rw [hΩ_eq, Finset.card_image_of_injective _ hinj,
      Finset.card_erase_of_mem (Finset.mem_univ 7), Finset.card_fin]
  have hcard_le : B.card ≤ 7 := (Finset.card_le_card hB).trans_eq hΩ_card
  have hcard_pos : 0 < B.card := Finset.card_pos.mpr hBne
  rcases hdvd with ⟨k, hk⟩
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hz2 : ∀ a : V, a + a = 0 := fun a ↦ by
    have h : ((2 : ℕ) : ZMod 2) • a = 0 := by
      have hz : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [hz, zero_smul]
    rwa [← two_smul (ZMod 2) a]
  rcases hk_cases with rfl | rfl | rfl
  · obtain ⟨x, y, hxy, hBxy⟩ := Finset.card_eq_two.mp hk
    rw [hBxy, Finset.sum_pair hxy] at hsum
    have hx_eq_y : x = y := by
      calc x = x + 0 := (add_zero x).symm
        _ = x + (x + y) := by rw [hsum]
        _ = (x + x) + y := (add_assoc x x y).symm
        _ = y := by rw [hz2 x, zero_add]
    exact (hxy hx_eq_y).elim
  · exact hk
  · exfalso
    have hsdiff : (binaryOmega v \ B).card = 1 := by
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hB
      rw [hΩ_card, hk] at hcard_sdiff
      omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hsdiff
    have hu_mem : u ∈ binaryOmega v := (Finset.sdiff_subset (s := binaryOmega v) (t := B))
      (hu ▸ Finset.mem_singleton_self u)
    have hsum_univ : ∑ x ∈ binaryOmega v, x = v 0 + v 1 + v 2 := by
      rw [hΩ_eq, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      have hsum8 : ∑ i : Fin 8, w i = 0 := by
        rw [Fin.sum_univ_eight]
        dsimp only [w]
        calc v 0 + v 1 + v 2 + v 3 + (v 1 + v 2 + v 3) + (v 0 + v 2 + v 3) +
              (v 0 + v 1 + v 3) + (v 0 + v 1 + v 2)
            = (v 0 + v 0) + (v 0 + v 0) + (v 1 + v 1) + (v 1 + v 1) +
                (v 2 + v 2) + (v 2 + v 2) + (v 3 + v 3) + (v 3 + v 3) := by abel
          _ = 0 := by simp [hz2]
      have h0 := hsum8
      rw [← Finset.add_sum_erase _ w (Finset.mem_univ (7 : Fin 8))] at h0
      have hadd : w 7 + ∑ x ∈ Finset.univ.erase (7 : Fin 8), w x = w 7 + w 7 := by
        rw [h0, hz2]
      exact add_left_cancel hadd
    have hsplit : ∑ x ∈ binaryOmega v, x = u + ∑ x ∈ B, x := by
      rw [← Finset.sum_sdiff hB, hu, Finset.sum_singleton]
    rw [hsum_univ, hsum, add_zero] at hsplit
    have hu_eq : u = w 7 := hsplit.symm
    rw [binaryOmega_def] at hu_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with h | h | h | h | h | h | h
    · exact hdisj 0 7 (by decide) (h.symm.trans hu_eq)
    · exact hdisj 1 7 (by decide) (h.symm.trans hu_eq)
    · exact hdisj 2 7 (by decide) (h.symm.trans hu_eq)
    · exact hdisj 3 7 (by decide) (h.symm.trans hu_eq)
    · exact hdisj 4 7 (by decide) (h.symm.trans hu_eq)
    · exact hdisj 5 7 (by decide) (h.symm.trans hu_eq)
    · exact hdisj 6 7 (by decide) (h.symm.trans hu_eq)

/-! ### 2. Explicit rank $\ge 8$ counterexample family (`\label{thm:main}`) -/

/-- The finite abelian group $G_{m,r} = (\mathbb{Z}/m\mathbb{Z})^{r-5} \times
(\mathbb{Z}/2m\mathbb{Z})^4 \times (\mathbb{Z}/6m\mathbb{Z})$ (`\label{thm:main}`). -/
abbrev WangGroupG (m r : ℕ) : Type :=
  (Fin (r - 5) → ZMod m) × (Fin 4 → ZMod (2 * m)) × ZMod (6 * m)

private abbrev wangGroupBm (m : ℕ) : Type :=
  (Fin 3 → ZMod m) × (Fin 4 → ZMod (2 * m)) × ZMod (6 * m)

private def wangGroupGChainEquiv (m r : ℕ) :
    WangGroupG m r ≃+
      ∀ i : Fin ((if m = 1 then [] else List.replicate (r - 5) m) ++
        (List.replicate 4 (2 * m) ++ [6 * m])).length,
        ZMod ((if m = 1 then [] else List.replicate (r - 5) m) ++
          (List.replicate 4 (2 * m) ++ [6 * m]))[i] := by
  let e1 : ZMod (6 * m) ≃+ (Fin 1 → ZMod (6 * m)) :=
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i], map_add' := fun _ _ ↦ rfl }
  let eTail : (Fin 4 → ZMod (2 * m)) × ZMod (6 * m) ≃+
      ∀ i : Fin (List.replicate 4 (2 * m) ++ [6 * m]).length,
        ZMod (List.replicate 4 (2 * m) ++ [6 * m])[i] :=
    ((piReplicateZModEquiv (k := 4) (m := 2 * m)).prodCongr
      (e1.trans (piReplicateZModEquiv (k := 1) (m := 6 * m)))).trans piAppendAddEquiv
  by_cases hm1 : m = 1
  · subst hm1
    have : Subsingleton (Fin (r - 5) → ZMod 1) := inferInstance
    exact (prodSubsingletonLeftAddEquiv.trans eTail).trans (piCastListEquiv (by simp))
  · exact (((piReplicateZModEquiv (k := r - 5) (m := m)).prodCongr eTail).trans
      piAppendAddEquiv).trans (piCastListEquiv (by simp [hm1]))

private lemma isInvariantFactorChain_wangGroupG {m r : ℕ} (hm : 1 ≤ m) :
    IsInvariantFactorChain ((if m = 1 then [] else List.replicate (r - 5) m) ++
      (List.replicate 4 (2 * m) ++ [6 * m])) := by
  have hm2 : 1 < 2 * m := by omega
  have hm6 : 1 < 6 * m := by omega
  have htail : IsInvariantFactorChain (List.replicate 4 (2 * m) ++ [6 * m]) := by
    apply isInvariantFactorChain_replicate_append hm2
    · exact isInvariantFactorChain_singleton_iff.mpr hm6
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨3, by ring⟩
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte, List.nil_append]
    exact htail
  · simp only [hm1, ↓reduceIte]
    refine isInvariantFactorChain_replicate_append (by omega : 1 < m) htail ?_ (r - 5)
    intro x hx
    rcases List.mem_append.mp hx with hx' | hx'
    · rw [(List.mem_replicate.mp hx').2]; exact ⟨2, by ring⟩
    · simp only [List.mem_singleton] at hx'; subst hx'; exact ⟨6, by ring⟩

/-- Canonical invariant factors of `WangGroupG m r` for $m \ge 1$. -/
theorem invariantFactors_wangGroupG {m r : ℕ} [NeZero m] (hm : 1 ≤ m) :
    invariantFactors (WangGroupG m r) =
      (if m = 1 then [] else List.replicate (r - 5) m) ++
        (List.replicate 4 (2 * m) ++ [6 * m]) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  exact invariantFactors_of_list_equiv (isInvariantFactorChain_wangGroupG hm)
    (wangGroupGChainEquiv m r)

/-- Exact evaluation $D^*(G_{m,r}) = (r + 9)m - r + 1$ for $r \ge 8$ and $m \ge 1$. -/
theorem invariantFactorDavenportBound_wangGroupG {m r : ℕ} [NeZero m] (hr : 8 ≤ r) (hm : 1 ≤ m) :
    invariantFactorDavenportBound (WangGroupG m r) = (r + 9) * m - r + 1 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  rw [invariantFactorDavenportBound_def, invariantFactors_wangGroupG hm]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte, List.nil_append, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.map_singleton, List.sum_singleton]
    omega
  · simp only [hm1, ↓reduceIte, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.map_singleton, List.sum_singleton]
    have h1 : (r - 5) * (m - 1) + 4 * (2 * m - 1) + (6 * m - 1) = (r + 9) * m - r := by
      have h1a : r - 5 ≤ (r - 5) * m := Nat.le_mul_of_pos_right (r - 5) hm
      have h2a : r ≤ (r + 9) * m := by
        have : r ≤ (r + 9) * 1 := by omega
        exact this.trans (Nat.mul_le_mul_left (r + 9) hm)
      have hm2 : 1 ≤ 2 * m := by omega
      have hm6 : 1 ≤ 6 * m := by omega
      zify [show 5 ≤ r by omega, hm, hm2, hm6, h1a, h2a]
      ring
    omega

/-- For $r \ge 8$ and $m \ge 2$, `AddGroup.rank (WangGroupG m r) = r`. -/
theorem rank_wangGroupG {m r : ℕ} [NeZero m] (hr : 8 ≤ r) (hm : 2 ≤ m) :
    AddGroup.rank (WangGroupG m r) = r := by
  have hm1 : 1 ≤ m := by omega
  have hmne : m ≠ 1 := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  rw [rank_eq_length_invariantFactors, invariantFactors_wangGroupG hm1]
  simp [hmne]
  omega

private def wangGroupBmQ (m : ℕ) :
    Fin 7 → wangGroupBm m := fun k ↦
  if hk : k.1 < 4 then (0, Pi.single ⟨k.1, hk⟩ 1, (2 : ZMod (6 * m)))
  else (Pi.single ⟨k.1 - 4, by omega⟩ 1,
    (fun j : Fin 4 ↦ if j.1 = k.1 - 4 then 0 else 1), (2 : ZMod (6 * m)))

private lemma wangGroupBmQ_fst {m : ℕ}
    (k : Fin 7) (i : Fin 3) :
    (wangGroupBmQ m k).1 i = if k.1 = 4 + i.1 then (1 : ZMod m) else 0 := by
  dsimp only [wangGroupBmQ]
  fin_cases k <;> fin_cases i <;> simp

private lemma wangGroupBmQ_snd {m : ℕ}
    (k : Fin 7) (j : Fin 4) :
    (wangGroupBmQ m k).2.1 j =
      if k.1 = j.1 then (1 : ZMod (2 * m))
      else if 4 ≤ k.1 ∧ k.1 - 4 ≠ j.1 then 1 else 0 := by
  dsimp only [wangGroupBmQ]
  fin_cases k <;> fin_cases j <;> simp

private lemma wangGroupBmQ_thd {m : ℕ}
    (k : Fin 7) : (wangGroupBmQ m k).2.2 = (2 : ZMod (6 * m)) := by
  dsimp only [wangGroupBmQ]; split_ifs <;> rfl

private lemma exists_isZeroSumFree_wangGroupBm (m : ℕ) (hm : 1 ≤ m) :
    ∃ s : Fin (18 * m - 8) → wangGroupBm m, IsZeroSumFree s := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  let e : wangGroupBm m := (0, 0, 1)
  let q : Fin 7 → wangGroupBm m := wangGroupBmQ m
  let len : ℕ := 4 * m - 1 + 7 * (2 * m - 1)
  have hlen : len = 18 * m - 8 := by omega
  let idxEquiv : Fin (4 * m - 1) ⊕ (Fin 7 × Fin (2 * m - 1)) ≃ Fin len :=
    (Equiv.sumCongr (.refl _) finProdFinEquiv).trans finSumFinEquiv
  let S₀ : Fin len → wangGroupBm m := fun idx ↦
    match idxEquiv.symm idx with
    | Sum.inl _ => e
    | Sum.inr (j, _) => q j
  have hS₀ : IsZeroSumFree S₀ := by
    rw [isZeroSumFree_iff]
    intro T hTne hTsum
    let T' := T.map idxEquiv.symm.toEmbedding
    let c : ℕ := T'.toLeft.card
    let ab : Fin 7 → ℕ := fun j ↦ (T'.toRight.filter fun p ↦ p.1 = j).card
    have hc_le : c ≤ 4 * m - 1 := by
      calc c ≤ Fintype.card (Fin (4 * m - 1)) := Finset.card_le_univ _
        _ = 4 * m - 1 := Fintype.card_fin _
    have hab_le : ∀ j : Fin 7, ab j ≤ 2 * m - 1 := fun j ↦ by
      have hinj : Set.InjOn Prod.snd
          ((T'.toRight.filter fun p ↦ p.1 = j) : Set (Fin 7 × Fin (2 * m - 1))) := by
        intro p hp q hq hpq
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) hpq
      calc ab j = ((T'.toRight.filter fun p ↦ p.1 = j).image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin (2 * m - 1)) := Finset.card_le_univ _
        _ = 2 * m - 1 := Fintype.card_fin _
    have hsum_eq : c • e + ∑ j : Fin 7, ab j • q j = 0 := by
      have hmap : ∑ x ∈ T, S₀ x =
          ∑ p ∈ T', match p with | Sum.inl _ => e | Sum.inr (j, _) => q j := by
        calc ∑ x ∈ T, S₀ x = ∑ p ∈ T', S₀ (idxEquiv p) := by simp [T', Finset.sum_map]
          _ = ∑ p ∈ T', match p with | Sum.inl _ => e | Sum.inr (j, _) => q j := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [S₀]
      rw [← Finset.toLeft_disjSum_toRight (u := T'), Finset.sum_disjSum] at hmap
      have hL : (∑ _ ∈ T'.toLeft, e) = c • e := by simp [c, Finset.sum_const]
      have hR : (∑ p ∈ T'.toRight, q p.1) = ∑ j : Fin 7, ab j • q j := by
        calc (∑ p ∈ T'.toRight, q p.1)
            = ∑ j : Fin 7, ∑ p ∈ T'.toRight with p.1 = j, q p.1 :=
                (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
          _ = ∑ j : Fin 7, ab j • q j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              calc ∑ p ∈ T'.toRight with p.1 = j, q p.1
                  = ∑ p ∈ T'.toRight with p.1 = j, q j :=
                      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
                _ = ab j • q j := by simp [ab, Finset.sum_const]
      rw [hTsum, hL, hR] at hmap
      exact hmap.symm
    let a : Fin 4 → ℕ := fun j ↦ ab ⟨j.1, by omega⟩
    let b : Fin 3 → ℕ := fun i ↦ ab ⟨4 + i.1, by omega⟩
    have ha_le : ∀ j : Fin 4, a j ≤ 2 * m - 1 := fun j ↦ hab_le _
    have hb_le : ∀ i : Fin 3, b i ≤ 2 * m - 1 := fun i ↦ hab_le _
    have hb_dvd : ∀ i : Fin 3, m ∣ b i := fun i ↦ by
      have hfst := congrFun (congrArg (fun x : wangGroupBm m ↦ x.1) hsum_eq) i
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, e, q, wangGroupBmQ_fst, smul_zero, zero_add] at hfst
      rw [Fin.sum_univ_seven] at hfst
      have hb_eq : (b i : ZMod m) = 0 := by
        fin_cases i <;> simpa [b, nsmul_eq_mul] using hfst
      exact (ZMod.natCast_eq_zero_iff (b i) m).mp hb_eq
    have hy_cong : ∀ j : Fin 4,
        2 * m ∣ a j + ∑ i : Fin 3, if i.1 = j.1 then 0 else b i := fun j ↦ by
      have hsnd := congrFun (congrArg (fun x : wangGroupBm m ↦ x.2.1) hsum_eq) j
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sum,
        Prod.fst_sum, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, e, q,
        wangGroupBmQ_snd, smul_zero, zero_add] at hsnd
      rw [Fin.sum_univ_seven] at hsnd
      have hsnd' : ((a j + ∑ i : Fin 3, if i.1 = j.1 then 0 else b i : ℕ) : ZMod (2 * m)) = 0 := by
        fin_cases j <;>
          simpa [a, b, Fin.sum_univ_three, nsmul_eq_mul, add_assoc] using hsnd
      exact (ZMod.natCast_eq_zero_iff _ (2 * m)).mp hsnd'
    have ha_dvd : ∀ j : Fin 4, m ∣ a j := fun j ↦ by
      have h2m := hy_cong j
      have hm_sum : m ∣ ∑ i : Fin 3, if i.1 = j.1 then 0 else b i :=
        Finset.dvd_sum fun i _ ↦ by
          split_ifs
          · exact dvd_zero m
          · exact hb_dvd i
      have hm_tot : m ∣ a j + ∑ i : Fin 3, if i.1 = j.1 then 0 else b i :=
        dvd_trans ⟨2, by ring⟩ h2m
      exact (Nat.dvd_add_left hm_sum).mp hm_tot
    have he_cong : 6 * m ∣ c + 2 * ∑ j : Fin 4, a j + 2 * ∑ i : Fin 3, b i := by
      have hthd := congrArg (fun x : wangGroupBm m ↦ x.2.2) hsum_eq
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, e, q, wangGroupBmQ_thd,
        Prod.snd_zero] at hthd
      rw [Fin.sum_univ_seven] at hthd
      simp only [nsmul_eq_mul, mul_one] at hthd
      have hthd' : ((c + 2 * ∑ j : Fin 4, a j + 2 * ∑ i : Fin 3, b i : ℕ) : ZMod (6 * m)) = 0 := by
        push_cast
        simp only [a, b, Fin.sum_univ_four, Fin.sum_univ_three]
        calc (c : ZMod (6 * m)) + 2 * (↑(ab 0) + ↑(ab 1) + ↑(ab 2) + ↑(ab 3)) +
              2 * (↑(ab 4) + ↑(ab 5) + ↑(ab 6))
            = ↑c + (↑(ab 0) * 2 + ↑(ab 1) * 2 + ↑(ab 2) * 2 + ↑(ab 3) * 2 +
                ↑(ab 4) * 2 + ↑(ab 5) * 2 + ↑(ab 6) * 2) := by ring
          _ = 0 := hthd
      exact (ZMod.natCast_eq_zero_iff _ (6 * m)).mp hthd'
    have hc_dvd : m ∣ c := by
      have hm_tot : m ∣ c + 2 * ∑ j : Fin 4, a j + 2 * ∑ i : Fin 3, b i :=
        dvd_trans ⟨6, by ring⟩ he_cong
      have hm_a : m ∣ 2 * ∑ j : Fin 4, a j :=
        dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ ↦ ha_dvd j) 2
      have hm_b : m ∣ 2 * ∑ i : Fin 3, b i :=
        dvd_mul_of_dvd_right (Finset.dvd_sum fun i _ ↦ hb_dvd i) 2
      have h1 : m ∣ c + (2 * ∑ j : Fin 4, a j + 2 * ∑ i : Fin 3, b i) := by
        simpa [add_assoc] using hm_tot
      exact (Nat.dvd_add_left (dvd_add hm_a hm_b)).mp h1
    rcases hc_dvd with ⟨c', hc'⟩
    choose a' ha' using ha_dvd
    choose b' hb' using hb_dvd
    have hc'_le : c' ≤ 3 := by
      have hlt : m * c' < m * 4 := by
        rw [← hc']; omega
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have ha'_lt : ∀ j : Fin 4, a' j ≤ 1 := fun j ↦ by
      have hlt : m * a' j < m * 2 := by
        rw [← ha' j]; have := ha_le j; omega
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have hb'_lt : ∀ i : Fin 3, b' i ≤ 1 := fun i ↦ by
      have hlt : m * b' i < m * 2 := by
        rw [← hb' i]; have := hb_le i; omega
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    let v : Module.Basis (Fin 4) (ZMod 2) (Fin 4 →₀ ZMod 2) :=
      Module.Basis.ofRepr (LinearEquiv.refl (ZMod 2) (Fin 4 →₀ ZMod 2))
    let wList : Fin 7 → (Fin 4 →₀ ZMod 2) :=
      ![v 0, v 1, v 2, v 3, v 1 + v 2 + v 3, v 0 + v 2 + v 3, v 0 + v 1 + v 3]
    let coeff : Fin 7 → ℕ :=
      ![a' 0, a' 1, a' 2, a' 3, b' 0, b' 1, b' 2]
    have hcoeff_01 : ∀ k : Fin 7, coeff k = 0 ∨ coeff k = 1 := fun k ↦ by
      fin_cases k
      · change a' 0 = 0 ∨ a' 0 = 1; have := ha'_lt 0; omega
      · change a' 1 = 0 ∨ a' 1 = 1; have := ha'_lt 1; omega
      · change a' 2 = 0 ∨ a' 2 = 1; have := ha'_lt 2; omega
      · change a' 3 = 0 ∨ a' 3 = 1; have := ha'_lt 3; omega
      · change b' 0 = 0 ∨ b' 0 = 1; have := hb'_lt 0; omega
      · change b' 1 = 0 ∨ b' 1 = 1; have := hb'_lt 1; omega
      · change b' 2 = 0 ∨ b' 2 = 1; have := hb'_lt 2; omega
    have hw_inj : Function.Injective wList := by
      intro i j hij
      have h := binaryOmega_pairwise_ne v
      let w8 : Fin 8 → (Fin 4 →₀ ZMod 2) :=
        ![v 0, v 1, v 2, v 3, v 1 + v 2 + v 3, v 0 + v 2 + v 3, v 0 + v 1 + v 3, v 0 + v 1 + v 2]
      have hi : wList i = w8 i.castSucc := by fin_cases i <;> rfl
      have hj : wList j = w8 j.castSucc := by fin_cases j <;> rfl
      exact Fin.castSucc_injective 7 (h (hi.symm.trans (hij.trans hj)))
    let S_idx : Finset (Fin 7) := Finset.univ.filter fun k ↦ coeff k = 1
    let B : Finset (Fin 4 →₀ ZMod 2) := S_idx.image wList
    have hB_sub : B ⊆ binaryOmega v := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨k, _, rfl⟩
      rw [binaryOmega_def]
      fin_cases k <;> simp [wList]
    have hB_sum : ∑ x ∈ B, x = 0 := by
      rw [Finset.sum_image (fun k₁ _ k₂ _ hk ↦ hw_inj hk)]
      ext j
      have hsum_eval : ∀ (T : Finset (Fin 7)),
          (∑ x ∈ T, wList x) j = ∑ x ∈ T, wList x j := fun T ↦ by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
      rw [hsum_eval, Finsupp.coe_zero, Pi.zero_apply]
      have hy_div : 2 ∣ a' j + ∑ i : Fin 3, if i.1 = j.1 then 0 else b' i := by
        obtain ⟨k, hk⟩ := hy_cong j
        have hk' : m * (a' j + ∑ i : Fin 3, if i.1 = j.1 then 0 else b' i) = m * (2 * k) := by
          calc m * (a' j + ∑ i : Fin 3, if i.1 = j.1 then 0 else b' i)
              = m * a' j + ∑ i : Fin 3, m * (if i.1 = j.1 then 0 else b' i) := by
                  rw [mul_add, Finset.mul_sum]
            _ = a j + ∑ i : Fin 3, if i.1 = j.1 then 0 else b i := by
                  rw [ha' j]
                  congr 1
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  split_ifs
                  · simp
                  · rw [hb' i]
            _ = (2 * m) * k := hk
            _ = m * (2 * k) := by ring
        exact ⟨k, Nat.eq_of_mul_eq_mul_left hm hk'⟩
      have hsum_nat :
          (∑ k ∈ S_idx, if k.1 < 4 then (if k.1 = j.1 then 1 else 0)
            else if k.1 - 4 ≠ j.1 then 1 else 0) =
          a' j + ∑ i : Fin 3, if i.1 = j.1 then 0 else b' i := by
        rw [Finset.sum_filter]
        have hstep : ∀ k : Fin 7,
            (if coeff k = 1 then
              (if k.1 < 4 then (if k.1 = j.1 then 1 else 0) else if k.1 - 4 ≠ j.1 then 1 else 0)
            else 0) =
            (if k.1 < 4 then (if k.1 = j.1 then coeff k else 0)
              else if k.1 - 4 ≠ j.1 then coeff k else 0) := fun k ↦ by
          rcases hcoeff_01 k with hk | hk <;> simp [hk]
        rw [Finset.sum_congr rfl fun k _ ↦ hstep k, Fin.sum_univ_seven, Fin.sum_univ_three]
        fin_cases j <;> simp [coeff] <;> omega
      have hv_eval : ∀ (i c : Fin 4), v i c = if i = c then 1 else 0 := fun i c ↦ by
        have hrepr : v.repr (v i) = Finsupp.single i (1 : ZMod 2) := v.repr_self i
        have hv_eq : v i = Finsupp.single i (1 : ZMod 2) := hrepr
        rw [hv_eq, Finsupp.single_apply]
      have hcoord : ∀ k : Fin 7, wList k j =
          ((if k.1 < 4 then (if k.1 = j.1 then 1 else 0)
            else if k.1 - 4 ≠ j.1 then 1 else 0 : ℕ) : ZMod 2) := by
        intro k
        have hw0 : wList 0 = v 0 := rfl
        have hw1 : wList 1 = v 1 := rfl
        have hw2 : wList 2 = v 2 := rfl
        have hw3 : wList 3 = v 3 := rfl
        have hw4 : wList 4 = v 1 + v 2 + v 3 := rfl
        have hw5 : wList 5 = v 0 + v 2 + v 3 := rfl
        have hw6 : wList 6 = v 0 + v 1 + v 3 := rfl
        fin_cases k <;> fin_cases j <;>
          simp [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hv_eval]
      calc (∑ k ∈ S_idx, wList k j)
          = ∑ k ∈ S_idx, ((if k.1 < 4 then (if k.1 = j.1 then 1 else 0)
              else if k.1 - 4 ≠ j.1 then 1 else 0 : ℕ) : ZMod 2) :=
              Finset.sum_congr rfl fun k _ ↦ hcoord k
        _ = ((∑ k ∈ S_idx, if k.1 < 4 then (if k.1 = j.1 then 1 else 0)
              else if k.1 - 4 ≠ j.1 then 1 else 0 : ℕ) : ZMod 2) := (Nat.cast_sum _ _).symm
        _ = ((a' j + ∑ i : Fin 3, if i.1 = j.1 then 0 else b' i : ℕ) : ZMod 2) := by
              rw [hsum_nat]
        _ = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr hy_div
    have h_card : S_idx.card = B.card := (Finset.card_image_of_injective S_idx hw_inj).symm
    let h_sum : ℕ := ∑ j : Fin 4, a' j + ∑ i : Fin 3, b' i
    have h_eq_card : h_sum = B.card := by
      rw [← h_card]
      have hsc : ∑ k : Fin 7, coeff k = S_idx.card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases hcoeff_01 k with hk | hk <;> simp [hk]
      rw [← hsc, Fin.sum_univ_seven]
      dsimp only [h_sum]
      rw [Fin.sum_univ_four, Fin.sum_univ_three]
      simp [coeff]
      omega
    have h_cases : h_sum = 0 ∨ h_sum = 4 := by
      by_cases hSne : S_idx.Nonempty
      · right
        rw [h_eq_card]
        exact card_eq_four_of_subset_binaryOmega_sum_zero v hB_sub
          (Finset.image_nonempty.mpr hSne) hB_sum
      · left
        have hSempty : S_idx = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        rw [h_eq_card, ← h_card, hSempty, Finset.card_empty]
    have h6_div : 6 ∣ c' + 2 * h_sum := by
      obtain ⟨k, hk⟩ := he_cong
      have hk' : m * (c' + 2 * h_sum) = m * (6 * k) := by
        calc m * (c' + 2 * h_sum)
            = m * c' + 2 * (m * ∑ j : Fin 4, a' j + m * ∑ i : Fin 3, b' i) := by
                dsimp only [h_sum]; ring
          _ = m * c' + 2 * (∑ j : Fin 4, m * a' j + ∑ i : Fin 3, m * b' i) := by
                rw [Finset.mul_sum, Finset.mul_sum]
          _ = c + 2 * ∑ j : Fin 4, a j + 2 * ∑ i : Fin 3, b i := by
                rw [hc']; simp only [← ha', ← hb']; ring
          _ = (6 * m) * k := hk
          _ = m * (6 * k) := by ring
      exact ⟨k, Nat.eq_of_mul_eq_mul_left hm hk'⟩
    have hh0 : h_sum = 0 := by
      rcases h_cases with hh | hh
      · exact hh
      · exfalso
        rw [hh] at h6_div
        obtain ⟨k, hk⟩ := h6_div
        omega
    have hc'0 : c' = 0 := by
      rw [hh0, mul_zero, add_zero] at h6_div
      obtain ⟨k, hk⟩ := h6_div
      omega
    have hc0 : c = 0 := by rw [hc', hc'0, mul_zero]
    have ha'0 : ∀ j : Fin 4, a' j = 0 := fun j ↦ by
      have hle : a' j ≤ h_sum :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
          (Nat.le_add_right _ _)
      omega
    have hb'0 : ∀ i : Fin 3, b' i = 0 := fun i ↦ by
      have hle : b' i ≤ h_sum :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (Nat.le_add_left _ _)
      omega
    have ha0 : ∀ j : Fin 4, a j = 0 := fun j ↦ by rw [ha' j, ha'0 j, mul_zero]
    have hb0 : ∀ i : Fin 3, b i = 0 := fun i ↦ by rw [hb' i, hb'0 i, mul_zero]
    have hab0 : ∀ k : Fin 7, ab k = 0 := fun k ↦ by
      fin_cases k
      · exact ha0 0
      · exact ha0 1
      · exact ha0 2
      · exact ha0 3
      · exact hb0 0
      · exact hb0 1
      · exact hb0 2
    have hT'L : T'.toLeft = ∅ := Finset.card_eq_zero.mp hc0
    have hT'R : T'.toRight = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨k, x⟩ hk
      have hpos : 0 < ab k := Finset.card_pos.mpr ⟨(k, x), Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
      have hzk := hab0 k
      omega
    have hT' : T' = ∅ := by rw [← Finset.toLeft_disjSum_toRight (u := T'), hT'L, hT'R]; rfl
    exact (Finset.map_nonempty.mpr hTne).ne_empty hT'
  refine ⟨fun i ↦ S₀ (Fin.cast hlen.symm i), ?_⟩
  rw [isZeroSumFree_iff]
  intro S hSne hsum
  exact isZeroSumFree_iff.mp hS₀
    (S.map ⟨Fin.cast hlen.symm, Fin.cast_injective _⟩)
    (Finset.map_nonempty.mpr hSne) (by simpa [Finset.sum_map] using hsum)

/-- Lower bound $\delta(G_{m,r}) \ge m$ for $r \ge 8$ and $m \ge 1$ (`\label{thm:main}`). -/
theorem davenportExcess_wangGroupG {m r : ℕ} [NeZero m] (hr : 8 ≤ r) (hm : 1 ≤ m) :
    m ≤ davenportConstant (WangGroupG m r) - invariantFactorDavenportBound (WangGroupG m r) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  obtain ⟨s, hs⟩ := exists_isZeroSumFree_wangGroupBm m hm
  obtain ⟨t, ht⟩ := pad_pi_zmod_zero_sum_free (m := m) (r := r - 8) hs
  let e1 : ((Fin 3 → ZMod m) × (Fin (r - 8) → ZMod m)) ≃+ (Fin (r - 5) → ZMod m) :=
    splitSumPiAddEquiv (M := ZMod m) (by omega : 3 + (r - 8) = r - 5)
  let e : wangGroupBm m × (Fin (r - 8) → ZMod m) ≃+ WangGroupG m r :=
    { toFun := fun ⟨⟨z, y, c⟩, f⟩ ↦ (e1 (z, f), y, c)
      invFun := fun ⟨w, y, c⟩ ↦ (((e1.symm w).1, y, c), (e1.symm w).2)
      left_inv := fun ⟨⟨z, y, c⟩, f⟩ ↦ by simp
      right_inv := fun ⟨w, y, c⟩ ↦ by simp
      map_add' := fun ⟨⟨z₁, y₁, c₁⟩, f₁⟩ ⟨⟨z₂, y₂, c₂⟩, f₂⟩ ↦ by
        exact Prod.ext (e1.map_add (z₁, f₁) (z₂, f₂)) rfl }
  have hlt := lt_davenportConstant_iff.mpr ⟨e ∘ t, e.isZeroSumFree_comp_iff.mpr ht⟩
  have hbound := invariantFactorDavenportBound_wangGroupG (m := m) hr hm
  have hlen : 18 * m - 8 + (r - 8) * (m - 1) + 1 = (r + 10) * m - r + 1 := by
    have h1 : 8 ≤ 18 * m := by omega
    have h2 : r ≤ (r + 10) * m := by
      have : r ≤ (r + 10) * 1 := by omega
      exact this.trans (Nat.mul_le_mul_left (r + 10) hm)
    zify [hm, hr, show 5 ≤ r by omega, h1, h2]
    ring
  have hle : (r + 10) * m - r + 1 ≤ davenportConstant (WangGroupG m r) := by omega
  have hadd : (r + 9) * m - r + 1 + m = (r + 10) * m - r + 1 := by
    have h1 : r ≤ (r + 9) * m := by
      have : r ≤ (r + 9) * 1 := by omega
      exact this.trans (Nat.mul_le_mul_left (r + 9) hm)
    have h2 : r ≤ (r + 10) * m := by
      have : r ≤ (r + 10) * 1 := by omega
      exact this.trans (Nat.mul_le_mul_left (r + 10) hm)
    zify [h1, h2]
    ring
  rw [hbound]
  omega

/-- Disproof of the Gao--Geroldinger upper-bound conjecture (`\label{conj:upper-bound}`,
`line 575`). -/
theorem not_gaoGeroldingerConjecture : ¬ GaoGeroldingerConjecture := by
  rw [gaoGeroldingerConjecture_def]
  intro h
  have : Nontrivial (WangGroupG 8 8) := ⟨⟨0, (0, 0, 1), by decide⟩⟩
  have hspec := h (WangGroupG 8 8)
  have hrank : AddGroup.rank (WangGroupG 8 8) = 8 :=
    rank_wangGroupG (r := 8) (m := 8) (by decide) (by decide)
  have hexcess : 8 ≤ davenportConstant (WangGroupG 8 8) -
      invariantFactorDavenportBound (WangGroupG 8 8) :=
    davenportExcess_wangGroupG (r := 8) (m := 8) (by decide) (by decide)
  omega

end Papers.arxiv_2609_29878

end
