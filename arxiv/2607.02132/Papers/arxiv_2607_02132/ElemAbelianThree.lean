module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02132.MinimalSets

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2607_02132.ElemAbelianThreeSubspace
import Papers.arxiv_2607_02132.PositiveGroups
import Papers.arxiv_2607_02132.VAtom

/-!
# Minimality of $\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^r)$ for Ranks $1 \le r \le 4$

Establishes the positive direction ($1 \le r \le 4$) of the elementary abelian $3$-group
classification in Section 3 of Guoqing Wang, *The universal zero-sum invariant and weighted
zero-sum for infinite abelian groups II* (`arXiv:2607.02132v1`): for every $1 \le r \le 4$, the set
$\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^r)$ of minimal zero-sum sequences is a minimal set with
respect to Davenport's constant $\mathrm{D}((\mathbb{Z}/3\mathbb{Z})^r) = 2r + 1$.

The proof proceeds by strong induction on $r$: non-spanning atoms $W$ lie in a proper subspace $S$
of dimension $s < r$ and lift by adjoining two copies of a basis of a complement $C$, whereas
spanning atoms of length $|W| \le 2r$ have support multiplicities in $\{1, 2\}$ and reduce via the
$\mathbb{F}_3$-relation kernel on their multiplicity-$1$ support to isolating $\{0, 1\}$-vectors of
an $\mathbb{F}_3$-subspace $K \le \mathbb{F}_3^m$ on $2k - 1$ coordinates. All declarations live
strictly inside `namespace Papers.arxiv_2607_02132` under standard Lean axioms.

## Main declarations

* `isMinimalDavenportSet_pi_zmod_three_of_le_four`: for every $1 \le r \le 4$,
  $\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^r)$ is a minimal set representing
  $\mathrm{D}((\mathbb{Z}/3\mathbb{Z})^r)$.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`, Section 3):
* First theorem with `\label{theorem in group exp(G)geq 6}` ($1 \le r \le 4$ direction) —
  `isMinimalDavenportSet_pi_zmod_three_of_le_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

section ElemAbelianThree

private lemma eq_of_le_two_of_natCast_zmod_three_eq {m n : ℕ} (hm : m ≤ 2) (hn : n ≤ 2)
    (h : (m : ZMod 3) = (n : ZMod 3)) : m = n := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

private lemma eq_zero_of_le_two_of_natCast_zmod_three_eq_zero {c : ℕ} (hc : c ≤ 2)
    (h0 : (c : ZMod 3) = 0) : c = 0 :=
  eq_of_le_two_of_natCast_zmod_three_eq hc (by omega) h0

private lemma one_ne_zero_zmod_three : (1 : ZMod 3) ≠ 0 := by decide

private lemma two_ne_zero_zmod_three : (2 : ZMod 3) ≠ 0 := by decide

private lemma zmod_three_cases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide

private lemma exists_le_two_natCast_zmod_three_eq (z : ZMod 3) :
    ∃ n : ℕ, n ≤ 2 ∧ (n : ZMod 3) = z ∧ ((z = 0 ∨ z = 1) → n ≤ 1) := by
  rcases zmod_three_cases z with rfl | rfl | rfl
  · exact ⟨0, by omega, by decide, fun _ ↦ by omega⟩
  · exact ⟨1, by omega, by decide, fun _ ↦ by omega⟩
  · exact ⟨2, by omega, by decide, fun h ↦ by rcases h with h | h <;> exact absurd h (by decide)⟩

private lemma three_nsmul_pi_zmod_three {r : ℕ} (x : Fin r → ZMod 3) : 3 • x = 0 := by
  ext i; exact (by decide : ∀ z : ZMod 3, 3 • z = 0) (x i)

private lemma count_finset_sum_replicate {α : Type*} [DecidableEq α]
    (F : Finset α) (c : α → ℕ) (z : α) :
    Multiset.count z (∑ x ∈ F, Multiset.replicate (c x) x) = if z ∈ F then c z else 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate, ih]
    by_cases hza : z = a
    · subst hza; simp [ha]
    · simp [hza, Ne.symm hza]

private lemma multiset_eq_sum_toFinset_replicate {α : Type*} [DecidableEq α] (W : Multiset α) :
    W = ∑ x ∈ W.toFinset, Multiset.replicate (Multiset.count x W) x := by
  ext z
  rw [count_finset_sum_replicate]
  by_cases hz : z ∈ W
  · simp [Multiset.mem_toFinset.mpr hz]
  · simp [mt Multiset.mem_toFinset.mp hz, Multiset.count_eq_zero.mpr hz]

private lemma card_finset_sum_replicate {α β : Type*} (s : Finset α) (b : α → ℕ) (f : α → β) :
    (∑ i ∈ s, Multiset.replicate (b i) (f i)).card = ∑ i ∈ s, b i := by simp

private lemma sum_finset_sum_replicate {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (b : α → ℕ) (f : α → M) :
    (∑ i ∈ s, Multiset.replicate (b i) (f i)).sum = ∑ i ∈ s, b i • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, Multiset.sum_replicate, ih]

private lemma exists_le_of_le_finset_sum_replicate {ι α : Type*}
    (s : Finset ι) (b : ι → ℕ) (a : ι → α) {U : Multiset α}
    (hU : U ≤ ∑ i ∈ s, Multiset.replicate (b i) (a i)) :
    ∃ n : ι → ℕ, (∀ i ∈ s, n i ≤ b i) ∧ U = ∑ i ∈ s, Multiset.replicate (n i) (a i) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.sum_empty, nonpos_iff_eq_zero] at hU
    exact ⟨fun _ ↦ 0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, by simp [hU]⟩
  | insert i₀ t hi₀ ih =>
    rw [Finset.sum_insert hi₀] at hU
    obtain ⟨U₁, hU₁, U₂, hU₂, rfl⟩ := exists_add_of_le_add hU
    have hU₁_rep : U₁ = Multiset.replicate U₁.card (a i₀) :=
      Multiset.eq_replicate.mpr ⟨rfl, fun _ hz ↦
        Multiset.eq_of_mem_replicate (Multiset.mem_of_le hU₁ hz)⟩
    have hU₁_le : U₁.card ≤ b i₀ := by simpa using Multiset.card_le_card hU₁
    obtain ⟨n', hn'le, hU₂_eq⟩ := ih hU₂
    refine ⟨fun i ↦ if i = i₀ then U₁.card else n' i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hit
      · simp [hU₁_le]
      · simp [show i ≠ i₀ from fun h ↦ hi₀ (h ▸ hit), hn'le i hit]
    · rw [Finset.sum_insert hi₀]
      simp only [↓reduceIte, ← hU₁_rep, hU₂_eq]
      exact congrArg (U₁ + ·) (Finset.sum_congr rfl fun i hit ↦ by
        simp [show i ≠ i₀ from fun h ↦ hi₀ (h ▸ hit)])

private lemma sum_finset_eq_sum_equiv {α β : Type*} [AddCommMonoid β]
    (F : Finset α) {n : ℕ} (e : Fin n ≃ F) (g : α → β) :
    ∑ x ∈ F, g x = ∑ i : Fin n, g (e i).1 := by
  rw [← Finset.sum_attach F g]
  exact (Equiv.sum_comp e (fun x : F ↦ g x.1)).symm

private lemma exists_isolating_nonspanning {r : ℕ} {W : Multiset (Fin r → ZMod 3)}
    (hW : W ∈ minimalZeroSumSequences (Fin r → ZMod 3))
    (S : Submodule (ZMod 3) (Fin r → ZMod 3)) (hWS_mem : ∀ x ∈ W, x ∈ S)
    (hs_lt : Module.finrank (ZMod 3) S < r)
    (ih : ∀ s < r, 1 ≤ s →
      IsMinimalDavenportSet (Fin s → ZMod 3) (minimalZeroSumSequences (Fin s → ZMod 3))) :
    ∃ T : Multiset (Fin r → ZMod 3),
      T.card = davenportConstant (Fin r → ZMod 3) ∧ W ≤ T ∧
        ∀ U ≤ T, U ∈ minimalZeroSumSequences (Fin r → ZMod 3) → U = W := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hWmin := mem_minimalZeroSumSequences.mp hW
  let s := Module.finrank (ZMod 3) S
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · have hSbot : S = ⊥ := Submodule.finrank_eq_zero.mp hs0
    obtain ⟨x, hxW⟩ := Multiset.exists_mem_of_ne_zero hWmin.ne_zero
    have h0W : (0 : Fin r → ZMod 3) ∈ W :=
      ((Submodule.mem_bot (ZMod 3)).mp (hSbot ▸ hWS_mem x hxW)) ▸ hxW
    have hWeq : ({0} : Multiset (Fin r → ZMod 3)) = W :=
      hWmin.eq_of_le (Multiset.singleton_le.mpr h0W) (Multiset.singleton_ne_zero 0) (by simp)
    exact exists_isolating_of_card_eq_one hW (by rw [← hWeq, Multiset.card_singleton])
  · let bS := Module.finBasisOfFinrankEq (ZMod 3) S (rfl : Module.finrank (ZMod 3) S = s)
    let eS : S ≃+ (Fin s → ZMod 3) := bS.equivFun.toAddEquiv
    have hMinS : IsMinimalDavenportSet S (minimalZeroSumSequences S) :=
      (isMinimalDavenportSet_minimalZeroSumSequences_iff_of_addEquiv eS).mpr (ih s hs_lt hs_pos)
    let WS : Multiset S := W.pmap Subtype.mk hWS_mem
    have hWS_map : WS.map S.toAddSubgroup.subtype = W := by
      change (W.pmap Subtype.mk hWS_mem).map Subtype.val = W
      rw [Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
    have hWS_min : WS ∈ minimalZeroSumSequences S :=
      mem_minimalZeroSumSequences.mpr ((isMinimalZeroSum_map_injective_iff
        S.toAddSubgroup.subtype Subtype.val_injective).mp (hWS_map ▸ hWmin))
    obtain ⟨TS, hTScard, hWS_le, hTS_uniq⟩ :=
      (isMinimalDavenportSet_minimalZeroSumSequences_iff_exists_isolating S).mp hMinS WS hWS_min
    have hDavS : davenportConstant S = 2 * s + 1 := by
      rw [davenportConstant_congr eS, davenportConstant_pi_zmod_three]
    obtain ⟨C, hSC⟩ := S.exists_isCompl
    have hdimC : Module.finrank (ZMod 3) C = r - s := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq S C
      rw [hSC.sup_eq_top, hSC.inf_eq_bot, finrank_top, finrank_bot,
        Module.finrank_fin_fun (ZMod 3)] at hsup
      change r + 0 = s + Module.finrank (ZMod 3) C at hsup; omega
    let bC := Module.finBasisOfFinrankEq (ZMod 3) C hdimC
    let P : Multiset (Fin r → ZMod 3) :=
      ∑ i : Fin (r - s), Multiset.replicate 2 (bC i : Fin r → ZMod 3)
    refine ⟨TS.map S.toAddSubgroup.subtype + P, ?_, ?_, fun U hUT hUmin ↦ ?_⟩
    · rw [davenportConstant_pi_zmod_three]
      have hPcard : P.card = 2 * (r - s) := by simp [P, mul_comm]
      simp only [Multiset.card_add, Multiset.card_map, hTScard, hDavS, hPcard]; omega
    · rw [← hWS_map]
      exact (Multiset.map_le_map hWS_le).trans (Multiset.le_add_right _ _)
    · obtain ⟨U₁, hU₁, U₂, hU₂, rfl⟩ := exists_add_of_le_add hUT
      obtain ⟨US, hUS_le, rfl⟩ := exists_le_and_map_eq hU₁
      obtain ⟨n, hn_le, hU₂_eq⟩ := exists_le_of_le_finset_sum_replicate Finset.univ (fun _ ↦ 2)
        (fun i : Fin (r - s) ↦ (bC i : Fin r → ZMod 3)) hU₂
      have hU := mem_minimalZeroSumSequences.mp hUmin
      have hsum₁_mem : (US.map S.toAddSubgroup.subtype).sum ∈ S := by
        rw [← map_multiset_sum S.toAddSubgroup.subtype US]; exact US.sum.2
      have hsum₂_eq : U₂.sum =
          ((∑ i : Fin (r - s), (n i : ZMod 3) • bC i : C) : Fin r → ZMod 3) := by
        rw [hU₂_eq, sum_finset_sum_replicate, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Submodule.coe_smul_of_tower, Nat.cast_smul_eq_nsmul (ZMod 3)]
      have hsum₂_memS : U₂.sum ∈ S := by
        have h0 : (US.map S.toAddSubgroup.subtype).sum + U₂.sum = 0 := by
          simpa [Multiset.sum_add] using hU.sum_eq_zero
        rw [eq_neg_of_add_eq_zero_right h0]; exact S.neg_mem hsum₁_mem
      have hsum₂_zero : U₂.sum = 0 := (Submodule.mem_bot (ZMod 3)).mp
        (hSC.inf_eq_bot ▸ ⟨hsum₂_memS, hsum₂_eq ▸ (∑ i : Fin (r - s), (n i : ZMod 3) • bC i).2⟩)
      have hcomb : ∑ i : Fin (r - s), (n i : ZMod 3) • bC i = 0 :=
        Subtype.ext (by rw [← hsum₂_eq, hsum₂_zero, Submodule.coe_zero])
      have hn_zero : ∀ i : Fin (r - s), n i = 0 := fun i ↦
        eq_zero_of_le_two_of_natCast_zmod_three_eq_zero (hn_le i (Finset.mem_univ i))
          (Fintype.linearIndependent_iff.mp bC.linearIndependent _ hcomb i)
      have hU₂_zero : U₂ = 0 := by
        rw [hU₂_eq]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hn_zero i]
      rw [hU₂_zero, add_zero] at hU ⊢
      have hUS_min : US ∈ minimalZeroSumSequences S := mem_minimalZeroSumSequences.mpr
        ((isMinimalZeroSum_map_injective_iff S.toAddSubgroup.subtype Subtype.val_injective).mp hU)
      rw [hTS_uniq US hUS_le hUS_min, hWS_map]

private lemma count_eq_one_or_two_of_spanning {r : ℕ} (hr1 : 1 ≤ r)
    {W : Multiset (Fin r → ZMod 3)} (hWmin : IsMinimalZeroSum W) (hcard : W.card ≤ 2 * r)
    (hspan : Submodule.span (ZMod 3) {x | x ∈ W} = ⊤) :
    ∀ x ∈ W.toFinset, Multiset.count x W = 1 ∨ Multiset.count x W = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro x hx
  have hx_pos : 1 ≤ Multiset.count x W :=
    Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hx)
  by_contra! hne
  have hrep_eq : Multiset.replicate 3 x = W :=
    hWmin.eq_of_le (Multiset.le_count_iff_replicate_le.mp (by omega)) (by simp)
      (by rw [Multiset.sum_replicate]; exact three_nsmul_pi_zmod_three x)
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · have hc := congrArg Multiset.card hrep_eq; rw [Multiset.card_replicate] at hc; omega
  · let fx : ZMod 3 →ₗ[ZMod 3] (Fin r → ZMod 3) :=
      { toFun := fun c ↦ c • x, map_add' := fun a b ↦ add_smul a b x
        map_smul' := fun a b ↦ by simp [mul_smul] }
    have hfx_top : LinearMap.range fx = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      intro y hy; rw [← hrep_eq] at hy
      exact ⟨1, by simp [fx, Multiset.eq_of_mem_replicate hy]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker fx
    rw [hfx_top, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrn
    omega

private lemma sum_pi_single_one_smul {m : ℕ} {M : Type*} [AddCommMonoid M] [Module (ZMod 3) M]
    (i₀ : Fin m) (f : Fin m → M) :
    ∑ i : Fin m, (Pi.single i₀ (1 : ZMod 3) : Fin m → ZMod 3) i • f i = f i₀ := by
  classical
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro hni; exact absurd (Finset.mem_univ i₀) hni

private def evalSupportLin {m m₂ r : ℕ} (u₁ : Fin m → Fin r → ZMod 3)
    (u₂ : Fin m₂ → Fin r → ZMod 3) :
    ((Fin m → ZMod 3) × (Fin m₂ → ZMod 3)) →ₗ[ZMod 3] (Fin r → ZMod 3) where
  toFun p := (∑ i : Fin m, p.1 i • u₁ i) + (∑ j : Fin m₂, p.2 j • u₂ j)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, RingHom.id_apply, smul_add]

private lemma ker_evalSupportLin_zero_one {m m₂ r : ℕ}
    {u₁ : Fin m → Fin r → ZMod 3} {u₂ : Fin m₂ → Fin r → ZMod 3}
    {W : Multiset (Fin r → ZMod 3)} (hWmin : IsMinimalZeroSum W)
    (hW_decomp : W = (∑ i : Fin m, Multiset.replicate 1 (u₁ i)) +
      (∑ j : Fin m₂, Multiset.replicate 2 (u₂ j)))
    (hW_card : W.card = m + 2 * m₂) {p : (Fin m → ZMod 3) × (Fin m₂ → ZMod 3)}
    (hp : p ∈ LinearMap.ker (evalSupportLin u₁ u₂)) (h01 : ∀ i : Fin m, p.1 i = 0 ∨ p.1 i = 1) :
    p = 0 ∨ p = (fun _ ↦ 1, fun _ ↦ 2) := by
  let n₁ : Fin m → ℕ := fun i ↦ (exists_le_two_natCast_zmod_three_eq (p.1 i)).choose
  have hn₁_spec (i : Fin m) : n₁ i ≤ 1 ∧ (n₁ i : ZMod 3) = p.1 i :=
    let hs := (exists_le_two_natCast_zmod_three_eq (p.1 i)).choose_spec
    ⟨hs.2.2 (h01 i), hs.2.1⟩
  let n₂ : Fin m₂ → ℕ := fun j ↦ (exists_le_two_natCast_zmod_three_eq (p.2 j)).choose
  have hn₂_spec (j : Fin m₂) : n₂ j ≤ 2 ∧ (n₂ j : ZMod 3) = p.2 j :=
    let hs := (exists_le_two_natCast_zmod_three_eq (p.2 j)).choose_spec
    ⟨hs.1, hs.2.1⟩
  let U : Multiset (Fin r → ZMod 3) :=
    (∑ i : Fin m, Multiset.replicate (n₁ i) (u₁ i)) +
      (∑ j : Fin m₂, Multiset.replicate (n₂ j) (u₂ j))
  have hUle : U ≤ W := by
    rw [hW_decomp]
    exact add_le_add
      (Finset.sum_le_sum fun i _ ↦ (Multiset.replicate_le_replicate _).mpr (hn₁_spec i).1)
      (Finset.sum_le_sum fun j _ ↦ (Multiset.replicate_le_replicate _).mpr (hn₂_spec j).1)
  have hUsum : U.sum = 0 := by
    rw [Multiset.sum_add, sum_finset_sum_replicate, sum_finset_sum_replicate]
    simpa only [evalSupportLin, LinearMap.coe_mk, AddHom.coe_mk, ← (hn₁_spec _).2,
      ← (hn₂_spec _).2, Nat.cast_smul_eq_nsmul (ZMod 3)] using LinearMap.mem_ker.mp hp
  by_cases hUne : U = 0
  · left
    have hcard0 : (∑ i : Fin m, n₁ i) + (∑ j : Fin m₂, n₂ j) = 0 := by
      simpa only [U, Multiset.card_add, card_finset_sum_replicate, Multiset.card_zero] using
        congrArg Multiset.card hUne
    have hn₁0 (i : Fin m) : n₁ i = 0 :=
      Finset.sum_eq_zero_iff.mp (by omega : ∑ a : Fin m, n₁ a = 0) i (Finset.mem_univ i)
    have hn₂0 (j : Fin m₂) : n₂ j = 0 :=
      Finset.sum_eq_zero_iff.mp (by omega : ∑ b : Fin m₂, n₂ b = 0) j (Finset.mem_univ j)
    exact Prod.ext (funext fun i ↦ by rw [← (hn₁_spec i).2, hn₁0 i]; rfl)
      (funext fun j ↦ by rw [← (hn₂_spec j).2, hn₂0 j]; rfl)
  · right
    have hcard_eq : (∑ i : Fin m, n₁ i) + (∑ j : Fin m₂, n₂ j) = m + 2 * m₂ := by
      have hc := congrArg Multiset.card (hWmin.eq_of_le hUle hUne hUsum)
      rw [hW_card] at hc
      simpa only [U, Multiset.card_add, card_finset_sum_replicate] using hc
    have hle1 : ∑ i : Fin m, n₁ i ≤ m := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hn₁_spec i).1
    have hle2 : ∑ j : Fin m₂, n₂ j ≤ 2 * m₂ := by
      have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hn₂_spec j).1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h; omega
    have heq1 : ∑ i : Fin m, n₁ i = ∑ _ : Fin m, 1 := by simp; omega
    have heq2 : ∑ j : Fin m₂, n₂ j = ∑ _ : Fin m₂, 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
    have hn₁1 (i : Fin m) : n₁ i = 1 :=
      (Finset.sum_eq_sum_iff_of_le fun a _ ↦ (hn₁_spec a).1).mp heq1 i (Finset.mem_univ i)
    have hn₂2 (j : Fin m₂) : n₂ j = 2 :=
      (Finset.sum_eq_sum_iff_of_le fun b _ ↦ (hn₂_spec b).1).mp heq2 j (Finset.mem_univ j)
    exact Prod.ext (funext fun i ↦ by rw [← (hn₁_spec i).2, hn₁1 i]; rfl)
      (funext fun j ↦ by rw [← (hn₂_spec j).2, hn₂2 j]; rfl)

private lemma exists_isolating_of_support_isolator {m m₂ r k : ℕ}
    (hk1 : 1 ≤ k) (hm_lo : 2 * k ≤ m) (hrk : r + k = m + m₂)
    {u₁ : Fin m → Fin r → ZMod 3} {u₂ : Fin m₂ → Fin r → ZMod 3}
    {W : Multiset (Fin r → ZMod 3)}
    (hW_decomp : W = (∑ i : Fin m, Multiset.replicate 1 (u₁ i)) +
      (∑ j : Fin m₂, Multiset.replicate 2 (u₂ j)))
    (hW_card : W.card = m + 2 * m₂)
    (hw₀_ker : ((fun _ ↦ 1, fun _ ↦ 2) : (Fin m → ZMod 3) × (Fin m₂ → ZMod 3)) ∈
      LinearMap.ker (evalSupportLin u₁ u₂))
    (hfst_inj : ∀ p q : (Fin m → ZMod 3) × (Fin m₂ → ZMod 3),
      p ∈ LinearMap.ker (evalSupportLin u₁ u₂) →
        q ∈ LinearMap.ker (evalSupportLin u₁ u₂) → p.1 = q.1 → p = q)
    (R : Finset (Fin m)) (hRcard : R.card = 2 * k - 1)
    (hRisol : ∀ c ∈ (LinearMap.ker (evalSupportLin u₁ u₂)).map
        (LinearMap.fst (ZMod 3) (Fin m → ZMod 3) (Fin m₂ → ZMod 3)),
      (∀ i ∈ R, c i = 0 ∨ c i = 1) → c = 0 ∨ c = fun _ ↦ (1 : ZMod 3)) :
    ∃ T : Multiset (Fin r → ZMod 3),
      T.card = davenportConstant (Fin r → ZMod 3) ∧ W ≤ T ∧
        ∀ U ≤ T, U ∈ minimalZeroSumSequences (Fin r → ZMod 3) → U = W := by
  let D : Multiset (Fin r → ZMod 3) := ∑ i ∈ Finset.univ \ R, Multiset.replicate 1 (u₁ i)
  let cap₁ : Fin m → ℕ := fun i ↦ if i ∈ R then 1 else 2
  have hWD_decomp : W + D = (∑ i : Fin m, Multiset.replicate (cap₁ i) (u₁ i)) +
      (∑ j : Fin m₂, Multiset.replicate 2 (u₂ j)) := by
    rw [hW_decomp, add_right_comm]; congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ R) (f := fun i ↦ Multiset.replicate 1 (u₁ i)),
      ← Finset.sum_sdiff (Finset.subset_univ R) (f := fun i ↦ Multiset.replicate (cap₁ i) (u₁ i)),
      add_right_comm, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
      (Finset.sum_congr rfl fun i hi ↦ by simp [cap₁, hi])
    simp only [cap₁, (Finset.mem_sdiff.mp hi).2, ↓reduceIte, ← Multiset.replicate_add]
  refine ⟨W + D, ?_, Multiset.le_add_right W D, fun U hUT hUmin ↦ ?_⟩
  · rw [davenportConstant_pi_zmod_three, Multiset.card_add, hW_card]
    have hDcard : D.card = m - (2 * k - 1) := by
      simp [D, Finset.card_sdiff_of_subset (Finset.subset_univ R), hRcard]
    rw [hDcard]; omega
  · have hU := mem_minimalZeroSumSequences.mp hUmin
    rw [hWD_decomp] at hUT
    obtain ⟨U₁, hU₁, U₂, hU₂, rfl⟩ := exists_add_of_le_add hUT
    obtain ⟨n₁, hn₁_le, hU₁_eq⟩ := exists_le_of_le_finset_sum_replicate Finset.univ cap₁ u₁ hU₁
    obtain ⟨n₂, hn₂_le, hU₂_eq⟩ :=
      exists_le_of_le_finset_sum_replicate Finset.univ (fun _ ↦ 2) u₂ hU₂
    let c₁ : Fin m → ZMod 3 := fun i ↦ (n₁ i : ZMod 3)
    let c₂ : Fin m₂ → ZMod 3 := fun j ↦ (n₂ j : ZMod 3)
    have hc_ker : (c₁, c₂) ∈ LinearMap.ker (evalSupportLin u₁ u₂) := by
      rw [LinearMap.mem_ker]
      have hsum0 : U₁.sum + U₂.sum = 0 := by simpa [Multiset.sum_add] using hU.sum_eq_zero
      rw [hU₁_eq, hU₂_eq, sum_finset_sum_replicate, sum_finset_sum_replicate] at hsum0
      simpa only [evalSupportLin, LinearMap.coe_mk, AddHom.coe_mk, c₁, c₂,
        Nat.cast_smul_eq_nsmul (ZMod 3)] using hsum0
    have hc₁_K : c₁ ∈ (LinearMap.ker (evalSupportLin u₁ u₂)).map
        (LinearMap.fst (ZMod 3) (Fin m → ZMod 3) (Fin m₂ → ZMod 3)) :=
      Submodule.mem_map.mpr ⟨(c₁, c₂), hc_ker, rfl⟩
    have hc₁_R (i : Fin m) (hiR : i ∈ R) : c₁ i = 0 ∨ c₁ i = 1 := by
      have hle1 : n₁ i ≤ 1 := by simpa [cap₁, hiR] using hn₁_le i (Finset.mem_univ i)
      rcases (by omega : n₁ i = 0 ∨ n₁ i = 1) with hn0 | hn1
      · exact Or.inl (by simp [c₁, hn0])
      · exact Or.inr (by simp [c₁, hn1])
    have hn₁_le2 (i : Fin m) : n₁ i ≤ 2 := by
      have h := hn₁_le i (Finset.mem_univ i)
      by_cases hiR : i ∈ R <;> simp [cap₁, hiR] at h <;> omega
    rcases hRisol c₁ hc₁_K hc₁_R with hc₁0 | hc₁1
    · have hp0 : (c₁, c₂) = 0 := hfst_inj (c₁, c₂) 0 hc_ker (Submodule.zero_mem _) hc₁0
      have hn₁0 (i : Fin m) : n₁ i = 0 := eq_zero_of_le_two_of_natCast_zmod_three_eq_zero
        (hn₁_le2 i) (congrFun (congrArg Prod.fst hp0) i)
      have hn₂0 (j : Fin m₂) : n₂ j = 0 := eq_zero_of_le_two_of_natCast_zmod_three_eq_zero
        (hn₂_le j (Finset.mem_univ j)) (congrFun (congrArg Prod.snd hp0) j)
      have hU0 : U₁ + U₂ = 0 := by
        rw [hU₁_eq, hU₂_eq, Finset.sum_eq_zero (fun i _ ↦ by simp [hn₁0 i]),
          Finset.sum_eq_zero (fun j _ ↦ by simp [hn₂0 j]), add_zero]
      exact (hU.ne_zero hU0).elim
    · have hpw₀ := hfst_inj (c₁, c₂) (fun _ ↦ 1, fun _ ↦ 2) hc_ker hw₀_ker hc₁1
      have hn₁1 (i : Fin m) : n₁ i = 1 := eq_of_le_two_of_natCast_zmod_three_eq
        (hn₁_le2 i) (by omega) (congrFun (congrArg Prod.fst hpw₀) i)
      have hn₂2 (j : Fin m₂) : n₂ j = 2 := eq_of_le_two_of_natCast_zmod_three_eq
        (hn₂_le j (Finset.mem_univ j)) (by omega) (congrFun (congrArg Prod.snd hpw₀) j)
      rw [hU₁_eq, hU₂_eq, hW_decomp]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hn₁1 i])
        (Finset.sum_congr rfl fun j _ ↦ by rw [hn₂2 j])

private lemma exists_isolating_spanning
    {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) {W : Multiset (Fin r → ZMod 3)}
    (hW : W ∈ minimalZeroSumSequences (Fin r → ZMod 3)) (hWcard_le : W.card ≤ 2 * r)
    (hspan : Submodule.span (ZMod 3) {x | x ∈ W} = ⊤) :
    ∃ T : Multiset (Fin r → ZMod 3),
      T.card = davenportConstant (Fin r → ZMod 3) ∧ W ≤ T ∧
        ∀ U ≤ T, U ∈ minimalZeroSumSequences (Fin r → ZMod 3) → U = W := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hWmin := mem_minimalZeroSumSequences.mp hW
  have hcount := count_eq_one_or_two_of_spanning hr1 hWmin hWcard_le hspan
  let F₁ : Finset (Fin r → ZMod 3) := W.toFinset.filter fun x ↦ Multiset.count x W = 1
  let F₂ : Finset (Fin r → ZMod 3) := W.toFinset.filter fun x ↦ Multiset.count x W = 2
  have hdisj : Disjoint F₁ F₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : F₁ ∪ F₂ = W.toFinset := by
    ext x; simp only [Finset.mem_union, F₁, F₂, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (hcount x hx).imp (fun h1 ↦ ⟨hx, h1⟩) (fun h2 ↦ ⟨hx, h2⟩)⟩
  let m := F₁.card
  let m₂ := F₂.card
  let v₁ : Fin m ≃ F₁ := F₁.equivFin.symm
  let v₂ : Fin m₂ ≃ F₂ := F₂.equivFin.symm
  let u₁ : Fin m → Fin r → ZMod 3 := fun i ↦ (v₁ i).1
  let u₂ : Fin m₂ → Fin r → ZMod 3 := fun j ↦ (v₂ j).1
  have hW_decomp : W = (∑ i : Fin m, Multiset.replicate 1 (u₁ i)) +
      (∑ j : Fin m₂, Multiset.replicate 2 (u₂ j)) := by
    conv_lhs => rw [multiset_eq_sum_toFinset_replicate W, ← hunion, Finset.sum_union hdisj]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← sum_finset_eq_sum_equiv F₁ v₁ (fun x ↦ Multiset.replicate 1 x)]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    · rw [← sum_finset_eq_sum_equiv F₂ v₂ (fun x ↦ Multiset.replicate 2 x)]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  have hW_card_eq : W.card = m + 2 * m₂ := by
    have hc := congrArg Multiset.card hW_decomp
    simp only [Multiset.card_add, card_finset_sum_replicate, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hc
    omega
  let Φ := evalSupportLin u₁ u₂
  have hΦ_range : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    intro x hxW
    rcases Finset.mem_union.mp (hunion ▸ Multiset.mem_toFinset.mpr hxW) with hx1 | hx2
    · let i₀ : Fin m := v₁.symm ⟨x, hx1⟩
      refine ⟨(Pi.single i₀ 1, 0), ?_⟩
      simp [Φ, evalSupportLin, u₁, i₀]
    · let j₀ : Fin m₂ := v₂.symm ⟨x, hx2⟩
      refine ⟨(0, Pi.single j₀ 1), ?_⟩
      simp [Φ, evalSupportLin, u₂, j₀]
  let k := Module.finrank (ZMod 3) (LinearMap.ker Φ)
  have hrk : r + k = m + m₂ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hΦ_range, finrank_top, Module.finrank_fin_fun, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    exact hrn
  let w₀ : (Fin m → ZMod 3) × (Fin m₂ → ZMod 3) := (fun _ ↦ 1, fun _ ↦ 2)
  have hw₀_ker : w₀ ∈ LinearMap.ker Φ := by
    rw [LinearMap.mem_ker]
    have hsumW : ((∑ i : Fin m, Multiset.replicate 1 (u₁ i)) +
        (∑ j : Fin m₂, Multiset.replicate 2 (u₂ j))).sum = 0 := hW_decomp ▸ hWmin.sum_eq_zero
    rw [Multiset.sum_add, sum_finset_sum_replicate, sum_finset_sum_replicate] at hsumW
    change (∑ i : Fin m, (1 : ZMod 3) • u₁ i) + (∑ j : Fin m₂, (2 : ZMod 3) • u₂ j) = 0
    have h1 : (∑ i : Fin m, (1 : ZMod 3) • u₁ i) = ∑ i : Fin m, 1 • u₁ i :=
      Finset.sum_congr rfl fun _ _ ↦ by simp
    have h2 : (∑ j : Fin m₂, (2 : ZMod 3) • u₂ j) = ∑ j : Fin m₂, 2 • u₂ j :=
      Finset.sum_congr rfl fun j _ ↦ Nat.cast_smul_eq_nsmul (ZMod 3) 2 (u₂ j)
    rw [h1, h2]; exact hsumW
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    rcases (by omega : 1 ≤ m ∨ 1 ≤ m₂) with hm1 | hm₂1
    · exact one_ne_zero_zmod_three (by simpa [w₀] using congrFun (congrArg Prod.fst h0) ⟨0, hm1⟩)
    · exact two_ne_zero_zmod_three (by simpa [w₀] using congrFun (congrArg Prod.snd h0) ⟨0, hm₂1⟩)
  have hk1 : 1 ≤ k := by
    by_contra! hk0
    have hbot : LinearMap.ker Φ = ⊥ := Submodule.finrank_eq_zero.mp (by omega : k = 0)
    exact hw₀_ne ((Submodule.mem_bot (ZMod 3)).mp (hbot ▸ hw₀_ker))
  let fstMap := LinearMap.fst (ZMod 3) (Fin m → ZMod 3) (Fin m₂ → ZMod 3)
  let K : Submodule (ZMod 3) (Fin m → ZMod 3) := (LinearMap.ker Φ).map fstMap
  have hfst_inj_ker : ∀ p q : (Fin m → ZMod 3) × (Fin m₂ → ZMod 3),
      p ∈ LinearMap.ker Φ → q ∈ LinearMap.ker Φ → p.1 = q.1 → p = q := fun p q hp hq hpq ↦ by
    have hdiff1 : (p - q).1 = 0 := sub_eq_zero.mpr hpq
    rcases ker_evalSupportLin_zero_one hWmin hW_decomp hW_card_eq (Submodule.sub_mem _ hp hq)
        (fun i ↦ Or.inl (by simp [hdiff1])) with h0 | hw
    · exact sub_eq_zero.mp h0
    · exact (one_ne_zero_zmod_three (by
        simpa [hdiff1, w₀] using (congrFun (congrArg Prod.fst hw) ⟨0, by omega⟩).symm)).elim
  have hrankK : Module.finrank (ZMod 3) K = k := by
    let fRes : LinearMap.ker Φ →ₗ[ZMod 3] K :=
      { toFun := fun x ↦ ⟨fstMap x.1, Submodule.mem_map_of_mem x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add fstMap x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul fstMap c x.1) }
    refine (LinearEquiv.ofBijective fRes ⟨fun x y hxy ↦ Subtype.ext (hfst_inj_ker x.1 y.1 x.2 y.2
      (congrArg Subtype.val hxy)), fun y ↦ ?_⟩).finrank_eq.symm
    obtain ⟨p, hp, hp_eq⟩ := Submodule.mem_map.mp y.2
    exact ⟨⟨p, hp⟩, Subtype.ext hp_eq⟩
  have hatomK : ∀ c ∈ K, (∀ i : Fin m, c i = 0 ∨ c i = 1) →
      c = 0 ∨ c = fun _ ↦ (1 : ZMod 3) := fun c hc h01 ↦ by
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hc
    exact (ker_evalSupportLin_zero_one hWmin hW_decomp hW_card_eq hp h01).imp
      (congrArg Prod.fst) (congrArg Prod.fst)
  have hdistinctK : k = 4 → m = 8 → ∀ a b : Fin m, a ≠ b →
      Pi.single b (1 : ZMod 3) - Pi.single a (1 : ZMod 3) ∉ K := by
    intro hk_eq hm_eq a b hab hmem
    obtain ⟨p, hp, hp1⟩ := Submodule.mem_map.mp hmem
    have hΦp : Φ p = 0 := LinearMap.mem_ker.mp hp
    have hsum2_zero : ∑ j : Fin m₂, p.2 j • u₂ j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega)
    let eb : Fin m → ZMod 3 := Pi.single b 1
    let ea : Fin m → ZMod 3 := Pi.single a 1
    have hp1' : p.1 = eb - ea := hp1
    have hsum1 : ∑ i : Fin m, p.1 i • u₁ i = u₁ b - u₁ a := by
      rw [show ∑ i : Fin m, p.1 i • u₁ i =
          (∑ i : Fin m, eb i • u₁ i) - (∑ i : Fin m, ea i • u₁ i) from by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hp1', Pi.sub_apply, sub_smul]]
      rw [sum_pi_single_one_smul b u₁, sum_pi_single_one_smul a u₁]
    change (∑ i : Fin m, p.1 i • u₁ i) + (∑ j : Fin m₂, p.2 j • u₂ j) = 0 at hΦp
    rw [hsum1, hsum2_zero, add_zero] at hΦp
    exact hab (v₁.injective (Subtype.ext (sub_eq_zero.mp hΦp))).symm
  obtain ⟨R, hRcard, hRisol⟩ := exists_isolating_finset_of_atomSubspace hk1 (by omega) (by omega)
    (by omega) K hrankK (Submodule.mem_map.mpr ⟨w₀, hw₀_ker, rfl⟩) hatomK hdistinctK
  exact exists_isolating_of_support_isolator hk1 (by omega) hrk hW_decomp hW_card_eq
    hw₀_ker hfst_inj_ker R hRcard hRisol

/-- For every rank $1 \le r \le 4$, the set $\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^r)$ of minimal
zero-sum sequences is a minimal set with respect to Davenport's constant
$\mathrm{D}((\mathbb{Z}/3\mathbb{Z})^r) = 2r + 1$. -/
theorem isMinimalDavenportSet_pi_zmod_three_of_le_four (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    IsMinimalDavenportSet (Fin r → ZMod 3) (minimalZeroSumSequences (Fin r → ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rw [isMinimalDavenportSet_minimalZeroSumSequences_iff_exists_isolating]
    intro W hW
    have hWmin := mem_minimalZeroSumSequences.mp hW
    have hWcard_dav : W.card ≤ 2 * r + 1 := by
      simpa [davenportConstant_pi_zmod_three r] using hWmin.card_le_davenportConstant
    rcases eq_or_lt_of_le hWcard_dav with hcard_eq | hcard_lt
    · exact exists_isolating_of_card_eq_davenport hW
        (by simpa [davenportConstant_pi_zmod_three r] using hcard_eq)
    · let S : Submodule (ZMod 3) (Fin r → ZMod 3) := Submodule.span (ZMod 3) {x | x ∈ W}
      have hdim_le : Module.finrank (ZMod 3) S ≤ r := by
        simpa [Module.finrank_fin_fun (ZMod 3)] using S.finrank_le
      rcases lt_or_eq_of_le hdim_le with hs_lt | hs_eq
      · exact exists_isolating_nonspanning hW S (fun _ hx ↦ Submodule.subset_span hx)
          hs_lt fun s hslt hs1 ↦ ih s hslt hs1 (by omega)
      · exact exists_isolating_spanning hr1 hr4 hW (by omega)
          (Submodule.eq_top_of_finrank_eq (hs_eq.trans (Module.finrank_fin_fun (ZMod 3)).symm))

/-- Davenport constant $\mathrm{D}((\mathbb{Z}/3\mathbb{Z})^4) = 9$ at the rank-$4$ boundary. -/
theorem davenportConstant_fin_four_zmod_three :
    davenportConstant (Fin 4 → ZMod 3) = 9 :=
  davenportConstant_pi_zmod_three 4

end ElemAbelianThree

end Papers.arxiv_2607_02132
