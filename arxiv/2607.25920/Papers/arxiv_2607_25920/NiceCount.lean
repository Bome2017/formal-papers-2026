module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Wei Chao, Zixuan Xu, Dmitrii Zakharov,
   "Asymptotically sharp bounds for affine subspace statistics in $\mathbb F_2^n$",
   arXiv:2607.25920, https://arxiv.org/abs/2607.25920. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25920.Defs
public import Papers.arxiv_2607_25920.NiceExtensions

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Nice Subspace Count and Total Affine Flat Factorization

This module formalizes the lower bound on the number of $a$-dimensional nice subspaces in the
dual $\widehat{W}$ and the exact product factorization of $|\mathrm{Aff}(d + a, d)|$, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_25920.ncard_isNiceSubspace_ge`: natural-number lower bound
  $|\mathcal{N}| \prod_{i=1}^{a-1} (2^a - 2^i) \ge (2^{d-k} - 1)
  \prod_{i=1}^{a-1} (2^{d+1} - 2^{d-k+i+1})$ on the number of nice $a$-dimensional subspaces
  $L \le \widehat{W}$.
- `Papers.arxiv_2607_25920.ncard_isNiceSubspace_ge_real`: real-valued division form of
  `ncard_isNiceSubspace_ge`.
- `Papers.arxiv_2607_25920.ncard_affSet_eq_two_pow_mul_prod`: exact factorization
  $|\mathrm{Aff}(d + a, d)| = 2^{a(d + 1)} \frac{\prod_{i=0}^{a-1} (1 - 2^{i - (d + a)})}
  {\prod_{i=1}^a (1 - 2^{-i})}$.

## Source correspondence

- `paper-v2.tex` (`arXiv:2607.25920`):
  - Section 3 (`L441-L448`, `\eqref{eq:nice-count}`): `ncard_isNiceSubspace_ge` and
    `ncard_isNiceSubspace_ge_real`.
  - Section 3 (`L460-L468`, `\eqref{eq:all-flats}`): `ncard_affSet_eq_two_pow_mul_prod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25920

/-! ### Part 1: Counting Nice Subspaces in $\widehat{W}$ -/

section NiceSubspaceCount

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [left; right] <;> rfl

private lemma zmod2_add_self_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul (ZMod 2) x

private def prefixSpan {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) (k : ℕ) : Submodule (ZMod 2) V :=
  Submodule.span (ZMod 2) {x | ∃ j : Fin m, j.1 < k ∧ v j = x}

private lemma prefixSpan_le_span {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) (k : ℕ) :
    prefixSpan v k ≤ Submodule.span (ZMod 2) (Set.range v) := by
  refine Submodule.span_mono ?_
  rintro x ⟨j, _, rfl⟩
  exact ⟨j, rfl⟩

private lemma prefixSpan_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) :
    prefixSpan v m = Submodule.span (ZMod 2) (Set.range v) := by
  apply congrArg (Submodule.span (ZMod 2))
  ext x
  exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, j.2, hj⟩⟩

private lemma mem_prefixSpan_of_lt {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} {v : Fin m → V} {k : ℕ} {j : Fin m} (hjk : j.1 < k) :
    v j ∈ prefixSpan v k :=
  Submodule.subset_span ⟨j, hjk, rfl⟩

private lemma prefixSpan_snoc {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v' : Fin m → V) (w : V) {k : ℕ} (hk : k ≤ m) :
    prefixSpan (Fin.snoc v' w) k = prefixSpan v' k := by
  apply congrArg (Submodule.span (ZMod 2))
  ext x
  constructor
  · rintro ⟨j, hjk, rfl⟩
    have hjm : j.1 < m := lt_of_lt_of_le hjk hk
    let j' : Fin m := ⟨j.1, hjm⟩
    have hj : j = j'.castSucc := Fin.ext rfl
    refine ⟨j', hjk, ?_⟩
    rw [hj, Fin.snoc_castSucc]
  · rintro ⟨j, hjk, rfl⟩
    refine ⟨j.castSucc, hjk, ?_⟩
    rw [Fin.snoc_castSucc]

private def sumSet {V : Type*} [AddCommGroup V] (A B : Set V) : Set V :=
  {z | ∃ a ∈ A, ∃ b ∈ B, z = a + b}

private lemma ncard_sumSet_le {V : Type*} [AddCommGroup V] [Finite V] (A B : Set V) :
    (sumSet A B).ncard ≤ A.ncard * B.ncard := by
  have himg : sumSet A B = (fun p : V × V ↦ p.1 + p.2) '' (A ×ˢ B) := by
    ext z
    simp only [sumSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hz.symm⟩,
      fun ⟨a, b, ⟨ha, hb⟩, hz⟩ ↦ ⟨a, ha, b, hb, hz.symm⟩⟩
  rw [himg]
  have hle : ((fun p : V × V ↦ p.1 + p.2) '' (A ×ˢ B)).ncard ≤ (A ×ˢ B).ncard :=
    Set.ncard_image_le (Set.toFinite (A ×ˢ B))
  have hprod : (A ×ˢ B).ncard = A.ncard * B.ncard := by
    rw [← Nat.card_coe_set_eq (A ×ˢ B), ← Nat.card_coe_set_eq A, ← Nat.card_coe_set_eq B,
      ← Nat.card_prod]
    exact Nat.card_congr (Equiv.Set.prod A B)
  exact hle.trans_eq hprod

private def goodPrefix {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Set V) (m : ℕ) : Set (Fin m → V) :=
  {v | (∀ h0 : 0 < m, v ⟨0, h0⟩ ∈ T \ {0}) ∧
    ∀ k : ℕ, 0 < k → ∀ hk : k < m, v ⟨k, hk⟩ ∉ sumSet T (prefixSpan v k : Set V)}

private lemma coeff_eq_zero_of_sum_eq_mem_T {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Set V} {m : ℕ} {v : Fin m → V} (hv : v ∈ goodPrefix T m)
    {t : V} (ht : t ∈ T) {c : Fin m → ZMod 2} (hsum : ∑ j : Fin m, c j • v j = t) :
    ∀ j : Fin m, 0 < j.1 → c j = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀_pos, hj₀_ne⟩ := hnot
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ c j ≠ 0)
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_ne⟩
  have hSne : S.Nonempty := ⟨j₀, hj₀S⟩
  let k : Fin m := S.max' hSne
  have hkS : k ∈ S := Finset.max'_mem S hSne
  have hck_ne : c k ≠ 0 := (Finset.mem_filter.mp hkS).2
  have hck1 : c k = 1 := (zmod2_eq_zero_or_one (c k)).resolve_left hck_ne
  have hk_pos : 0 < k.1 := lt_of_lt_of_le hj₀_pos (Finset.le_max' S j₀ hj₀S)
  have hsumS : ∑ j : Fin m, c j • v j = ∑ j ∈ S, c j • v j := by
    refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro j _ hjS
    have hcj : c j = 0 := by
      by_contra hne
      exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [hcj, zero_smul]
  rw [hsumS, ← Finset.add_sum_erase S (fun j ↦ c j • v j) hkS, hck1, one_smul] at hsum
  let u : V := ∑ j ∈ S.erase k, c j • v j
  have hvk : v k = t + u := by
    calc v k = (v k + u) + u := by rw [add_assoc, zmod2_add_self_eq_zero u, add_zero]
      _ = t + u := by rw [hsum]
  have hu_mem : u ∈ prefixSpan v k.1 := by
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ (c j) ?_
    rw [Finset.mem_erase] at hj
    have hj_lt : j < k := lt_of_le_of_ne (Finset.le_max' S j hj.2) hj.1
    exact mem_prefixSpan_of_lt hj_lt
  have hbad : v ⟨k.1, k.2⟩ ∈ sumSet T (prefixSpan v k.1 : Set V) := by
    change v k ∈ sumSet T (prefixSpan v k.1 : Set V)
    exact ⟨t, ht, u, hu_mem, hvk⟩
  exact hv.2 k.1 hk_pos k.2 hbad

private lemma linearIndependent_of_mem_goodPrefix {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Set V} (h0T : (0 : V) ∈ T) {m : ℕ} {v : Fin m → V} (hv : v ∈ goodPrefix T m) :
    LinearIndependent (ZMod 2) v := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum j
  have hpos_zero : ∀ i : Fin m, 0 < i.1 → c i = 0 :=
    coeff_eq_zero_of_sum_eq_mem_T hv h0T hsum
  cases m with
  | zero => exact Fin.elim0 j
  | succ m' =>
    have h0_lt : 0 < m' + 1 := Nat.succ_pos m'
    have hsum0 : ∑ i : Fin (m' + 1), c i • v i = c ⟨0, h0_lt⟩ • v ⟨0, h0_lt⟩ := by
      refine Finset.sum_eq_single (⟨0, h0_lt⟩ : Fin (m' + 1)) ?_ ?_
      · intro i _ hi_ne
        have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun hi0 ↦ hi_ne (Fin.ext hi0)
        rw [hpos_zero i hi_pos, zero_smul]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨0, h0_lt⟩ : Fin (m' + 1))) hmem
    rw [hsum0, smul_eq_zero] at hsum
    have hv0_ne : v ⟨0, h0_lt⟩ ≠ 0 := (hv.1 h0_lt).2
    have hc0 : c ⟨0, h0_lt⟩ = 0 := hsum.resolve_right hv0_ne
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · rw [show j = ⟨0, h0_lt⟩ from Fin.ext hj0, hc0]
    · exact hpos_zero j hj_pos

private lemma isNiceSubspace_span_of_mem_goodPrefix {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] {T : Set (Module.Dual (ZMod 2) W)}
    (h0T : (0 : Module.Dual (ZMod 2) W) ∈ T) {a : ℕ} (ha : 0 < a)
    {v : Fin a → Module.Dual (ZMod 2) W} (hv : v ∈ goodPrefix T a) :
    IsNiceSubspace a T (Submodule.span (ZMod 2) (Set.range v)) := by
  rw [isNiceSubspace_iff]
  have hli : LinearIndependent (ZMod 2) v := linearIndependent_of_mem_goodPrefix h0T hv
  refine ⟨?_, v ⟨0, ha⟩, (hv.1 ha).1, (hv.1 ha).2, ?_⟩
  · simpa using finrank_span_eq_card hli
  · ext t
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht_span, htT⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at ht_span
      obtain ⟨c, hc⟩ := ht_span
      have hpos_zero : ∀ j : Fin a, 0 < j.1 → c j = 0 :=
        coeff_eq_zero_of_sum_eq_mem_T hv htT hc
      have hsum0 : ∑ j : Fin a, c j • v j = c ⟨0, ha⟩ • v ⟨0, ha⟩ := by
        refine Finset.sum_eq_single (⟨0, ha⟩ : Fin a) ?_ ?_
        · intro j _ hj_ne
          have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun hj0 ↦ hj_ne (Fin.ext hj0)
          rw [hpos_zero j hj_pos, zero_smul]
        · intro hmem
          exact absurd (Finset.mem_univ (⟨0, ha⟩ : Fin a)) hmem
      rw [hsum0] at hc
      rcases zmod2_eq_zero_or_one (c ⟨0, ha⟩) with hc0 | hc1
      · left
        rw [← hc, hc0, zero_smul]
      · right
        rw [← hc, hc1, one_smul]
    · rintro (rfl | rfl)
      · exact ⟨Submodule.zero_mem _, h0T⟩
      · exact ⟨Submodule.subset_span ⟨⟨0, ha⟩, rfl⟩, (hv.1 ha).1⟩

private lemma ncard_goodPrefix_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Set V} :
    (goodPrefix T 1).ncard = (T \ {0}).ncard := by
  have hbij : goodPrefix T 1 ≃ (T \ {0} : Set V) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v ⟨0, Nat.one_pos⟩, hv.1 Nat.one_pos⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, ⟨fun _ ↦ hx, fun k hk0 hk1 ↦ by omega⟩⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| funext fun j ↦
        congrArg v (Fin.ext (by omega))
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext rfl }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq (T \ {0})]
  exact Nat.card_congr hbij

private lemma ncard_goodPrefix_step {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {T : Set V} (h0T : (0 : V) ∈ T)
    {d k m : ℕ} (hVdim : Module.finrank (ZMod 2) V = d + 1)
    (hkd : k ≤ d) (hThi : T.ncard ≤ 2 ^ (d + 1 - k)) (hm1 : 1 ≤ m) :
    (goodPrefix T m).ncard * (2 ^ (d + 1) - 2 ^ (d - k + m + 1)) ≤
      (goodPrefix T (m + 1)).ncard := by
  classical
  have : Finite V := Module.finite_of_finite (ZMod 2)
  let goodExt : (Fin m → V) → Set V :=
    fun v' ↦ (sumSet T (Submodule.span (ZMod 2) (Set.range v') : Set V))ᶜ
  let G' : Set ((Fin m → V) × V) := {p | p.1 ∈ goodPrefix T m ∧ p.2 ∈ goodExt p.1}
  let e : (Fin m → V) × V ≃ (Fin (m + 1) → V) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun v ↦ (Fin.init v, v (Fin.last m))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun v ↦ Fin.snoc_init_self v }
  have hsnoc_cast : ∀ (v' : Fin m → V) (w : V) (j : Fin m),
      e (v', w) j.castSucc = v' j := fun v' w j ↦ by simp [e]
  have hsnoc_last : ∀ (v' : Fin m → V) (w : V),
      e (v', w) (Fin.last m) = w := fun v' w ↦ by simp [e]
  have himg : goodPrefix T (m + 1) = e '' G' := by
    ext v
    simp only [Set.mem_image, G', goodExt]
    constructor
    · intro hv
      refine ⟨(Fin.init v, v (Fin.last m)), ⟨?_, ?_⟩, Fin.snoc_init_self v⟩
      · refine ⟨fun h0 ↦ hv.1 (Nat.succ_pos m), fun j hj0 hjm ↦ ?_⟩
        have hspan : prefixSpan (Fin.init v) j = prefixSpan v j := by
          have hsnoc := prefixSpan_snoc (Fin.init v) (v (Fin.last m)) hjm.le
          rw [Fin.snoc_init_self v] at hsnoc
          exact hsnoc.symm
        change v ⟨j, Nat.lt_succ_of_lt hjm⟩ ∉ sumSet T (prefixSpan (Fin.init v) j : Set V)
        rw [hspan]
        exact hv.2 j hj0 (Nat.lt_succ_of_lt hjm)
      · have hspan : Submodule.span (ZMod 2) (Set.range (Fin.init v)) = prefixSpan v m := by
          rw [← prefixSpan_self (Fin.init v)]
          have hsnoc := prefixSpan_snoc (Fin.init v) (v (Fin.last m)) le_rfl
          rw [Fin.snoc_init_self v] at hsnoc
          exact hsnoc.symm
        rw [Set.mem_compl_iff, hspan]
        exact hv.2 m hm1 (Nat.lt_succ_self m)
    · rintro ⟨⟨v', w⟩, ⟨hv', hw⟩, hv_eq⟩
      rw [← hv_eq]
      refine ⟨fun h0 ↦ ?_, fun j hj0 hj ↦ ?_⟩
      · have h0eq : (⟨0, h0⟩ : Fin (m + 1)) = (⟨0, hm1⟩ : Fin m).castSucc := rfl
        rw [h0eq, hsnoc_cast]
        exact hv'.1 hm1
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | hjm
        · have hjeq : (⟨j, hj⟩ : Fin (m + 1)) = (⟨j, hjm⟩ : Fin m).castSucc := rfl
          rw [hjeq, hsnoc_cast]
          have hspan : prefixSpan (e (v', w)) j = prefixSpan v' j :=
            prefixSpan_snoc v' w hjm.le
          rw [hspan]
          exact hv'.2 j hj0 hjm
        · subst j
          have hlast : (⟨m, hj⟩ : Fin (m + 1)) = Fin.last m := rfl
          rw [Set.mem_compl_iff] at hw
          rw [hlast, hsnoc_last]
          have hspan : prefixSpan (e (v', w)) m = Submodule.span (ZMod 2) (Set.range v') := by
            rw [← prefixSpan_self v']
            exact prefixSpan_snoc v' w le_rfl
          rw [hspan]
          exact hw
  have hncard_eq : (goodPrefix T (m + 1)).ncard = G'.ncard := by
    rw [himg, Set.ncard_image_of_injective _ e.injective]
  let ℱ : Finset (Fin m → V) := (Set.toFinite (goodPrefix T m)).toFinset
  let ℰ : (Fin m → V) → Finset V := fun v' ↦ (Set.toFinite (goodExt v')).toFinset
  have hsigma : G'.ncard = (ℱ.sigma ℰ).card := by
    have hbij : G' ≃ (ℱ.sigma ℰ : Finset ((v' : Fin m → V) × V)) :=
      { toFun := fun p ↦ ⟨⟨p.1.1, p.1.2⟩, Finset.mem_sigma.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr p.2.1, (Set.Finite.mem_toFinset _).mpr p.2.2⟩⟩
        invFun := fun q ↦ ⟨(q.1.1, q.1.2),
          ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_sigma.mp q.2).1,
           (Set.Finite.mem_toFinset _).mp (Finset.mem_sigma.mp q.2).2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [← Nat.card_coe_set_eq G', Nat.card_congr hbij, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have hVcard : (Set.univ : Set V).ncard = 2 ^ (d + 1) := by
    rw [Set.ncard_univ, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V),
      Nat.card_zmod, hVdim]
  have hfiber_ge : ∀ v' ∈ ℱ, 2 ^ (d + 1) - 2 ^ (d - k + m + 1) ≤ (ℰ v').card := by
    intro v' hv'
    have hv'mem : v' ∈ goodPrefix T m := (Set.Finite.mem_toFinset _).mp hv'
    have hli : LinearIndependent (ZMod 2) v' := linearIndependent_of_mem_goodPrefix h0T hv'mem
    let L' := Submodule.span (ZMod 2) (Set.range v')
    have hL'dim : Module.finrank (ZMod 2) L' = m := by
      simpa [L'] using finrank_span_eq_card hli
    have hL'card : (L' : Set V).ncard = 2 ^ m := by
      rw [← Nat.card_coe_set_eq]
      change Nat.card L' = 2 ^ m
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L'), Nat.card_zmod, hL'dim]
    have hsum_le : (sumSet T (L' : Set V)).ncard ≤ 2 ^ (d - k + m + 1) := by
      calc (sumSet T (L' : Set V)).ncard
          ≤ T.ncard * (L' : Set V).ncard := ncard_sumSet_le T (L' : Set V)
        _ ≤ 2 ^ (d + 1 - k) * 2 ^ m := Nat.mul_le_mul hThi hL'card.le
        _ = 2 ^ (d - k + m + 1) := by
            rw [← pow_add, show d + 1 - k + m = d - k + m + 1 by omega]
    have hcomp : (ℰ v').card = (Set.univ : Set V).ncard - (sumSet T (L' : Set V)).ncard := by
      rw [← Set.ncard_coe_finset]
      have hset : ((ℰ v' : Finset V) : Set V) = Set.univ \ sumSet T (L' : Set V) := by
        ext x
        simp [ℰ, goodExt, L']
      rw [hset, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _)]
    rw [hcomp, hVcard]
    exact Nat.sub_le_sub_left hsum_le (2 ^ (d + 1))
  rw [hncard_eq, hsigma, Finset.card_sigma]
  calc (goodPrefix T m).ncard * (2 ^ (d + 1) - 2 ^ (d - k + m + 1))
      = ℱ.card * (2 ^ (d + 1) - 2 ^ (d - k + m + 1)) := by
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite (goodPrefix T m))]
    _ = ∑ _v' ∈ ℱ, (2 ^ (d + 1) - 2 ^ (d - k + m + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v' ∈ ℱ, (ℰ v').card := Finset.sum_le_sum hfiber_ge

private lemma ncard_goodPrefix_ge {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {T : Set V} (h0T : (0 : V) ∈ T)
    {d k m : ℕ} (hVdim : Module.finrank (ZMod 2) V = d + 1)
    (hkd : k ≤ d) (hTlo : 2 ^ (d - k) ≤ T.ncard) (hThi : T.ncard ≤ 2 ^ (d + 1 - k))
    (hm1 : 1 ≤ m) :
    (2 ^ (d - k) - 1) *
        ∏ i ∈ Finset.Icc 1 (m - 1), (2 ^ (d + 1) - 2 ^ (d - k + i + 1)) ≤
      (goodPrefix T m).ncard := by
  have : Finite V := Module.finite_of_finite (ZMod 2)
  induction m, hm1 using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self]
    have hIcc : Finset.Icc 1 0 = ∅ := by decide
    rw [hIcc, Finset.prod_empty, mul_one, ncard_goodPrefix_one]
    have hsdiff : (T \ {0}).ncard = T.ncard - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr h0T) (Set.finite_singleton 0),
        Set.ncard_singleton]
    rw [hsdiff]
    exact Nat.sub_le_sub_right hTlo 1
  | succ m hm ih =>
    have hstep := ncard_goodPrefix_step h0T hVdim hkd hThi hm
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hm_not : m ∉ Finset.Icc 1 (m - 1) := by
      rw [Finset.mem_Icc]
      omega
    rw [Nat.add_sub_cancel, hIcc, Finset.prod_insert hm_not,
      mul_comm (2 ^ (d + 1) - 2 ^ (d - k + m + 1)), ← mul_assoc]
    exact (Nat.mul_le_mul_right _ ih).trans hstep

private lemma linearIndependent_cons_iff_quot {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]
    {γL : L} (hγL : γL ≠ 0) {m : ℕ} (w' : Fin m → L) :
    LinearIndependent (ZMod 2) (Fin.cons γL w') ↔
      LinearIndependent (ZMod 2) (fun j ↦ (Submodule.span (ZMod 2) {γL}).mkQ (w' j)) := by
  let S₀ : Submodule (ZMod 2) L := Submodule.span (ZMod 2) {γL}
  let π : L →ₗ[ZMod 2] (L ⧸ S₀) := S₀.mkQ
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hli c hc j
    have hker : ∑ x : Fin m, c x • w' x ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sum]
      simp_rw [map_smul]
      exact hc
    rw [Submodule.ker_mkQ, Submodule.mem_span_singleton] at hker
    obtain ⟨c₀, hc₀⟩ := hker
    let g : Fin (m + 1) → ZMod 2 := Fin.cons c₀ c
    let v : Fin (m + 1) → L := Fin.cons γL w'
    have hsum0 : ∑ i : Fin (m + 1), g i • v i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [g, v, Fin.cons_zero, Fin.cons_succ]
      rw [hc₀]
      exact zmod2_add_self_eq_zero _
    have hzero := hli g hsum0 j.succ
    simpa [g, Fin.cons_succ] using hzero
  · intro hliQ g hg i
    rw [Fin.sum_univ_succ, Fin.cons_zero] at hg
    simp_rw [Fin.cons_succ] at hg
    have hπ : ∑ j : Fin m, g j.succ • π (w' j) = 0 := by
      have h0 : π (g 0 • γL + ∑ j : Fin m, g j.succ • w' j) = 0 := by rw [hg, map_zero]
      rw [map_add, map_smul, map_sum] at h0
      have hπγ : π γL = 0 :=
        (Submodule.Quotient.mk_eq_zero S₀).mpr (Submodule.subset_span rfl)
      rw [hπγ, smul_zero, zero_add] at h0
      simpa only [map_smul] using h0
    have hj_zero : ∀ j : Fin m, g j.succ = 0 := hliQ (fun j ↦ g j.succ) hπ
    have hg0_smul : g 0 • γL = 0 := by
      have htail0 : ∑ j : Fin m, g j.succ • w' j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hj_zero j, zero_smul]
      rwa [htail0, add_zero] at hg
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg0_smul).resolve_right hγL
    refine Fin.cases hg0 hj_zero i

private lemma card_basis_fixing_first {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] {a : ℕ} (ha : 1 ≤ a) (hLdim : Module.finrank (ZMod 2) L = a)
    {γL : L} (hγL : γL ≠ 0) :
    Nat.card {w : Fin a → L // w ⟨0, ha⟩ = γL ∧ LinearIndependent (ZMod 2) w} =
      ∏ i ∈ Finset.Icc 1 (a - 1), (2 ^ a - 2 ^ i) := by
  classical
  have : Finite L := Module.finite_of_finite (ZMod 2)
  let m : ℕ := a - 1
  have hma : m + 1 = a := Nat.sub_add_cancel ha
  let eCast : Fin (m + 1) ≃ Fin a := Fin.castOrderIso hma |>.toEquiv
  let eDim : {w : Fin a → L // w ⟨0, ha⟩ = γL ∧ LinearIndependent (ZMod 2) w} ≃
      {w : Fin (m + 1) → L // w 0 = γL ∧ LinearIndependent (ZMod 2) w} :=
    { toFun := fun ⟨w, hw0, hli⟩ ↦ ⟨w ∘ eCast,
        by
          have h0 : eCast 0 = ⟨0, ha⟩ := Fin.ext rfl
          simpa [h0] using hw0,
        (linearIndependent_equiv eCast).mpr hli⟩
      invFun := fun ⟨w, hw0, hli⟩ ↦ ⟨w ∘ eCast.symm,
        by
          have h0 : eCast.symm ⟨0, ha⟩ = 0 := Fin.ext rfl
          simpa [h0] using hw0,
        (linearIndependent_equiv eCast.symm).mpr hli⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| funext fun j ↦ by simp
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| funext fun j ↦ by simp }
  let S₀ : Submodule (ZMod 2) L := Submodule.span (ZMod 2) {γL}
  let Q := L ⧸ S₀
  have : Finite Q := Module.finite_of_finite (ZMod 2)
  let π : L →ₗ[ZMod 2] Q := S₀.mkQ
  let sec : Q → L := Function.surjInv S₀.mkQ_surjective
  have hsec : ∀ q : Q, π (sec q) = q := Function.surjInv_eq S₀.mkQ_surjective
  have hπγ : π γL = 0 := (Submodule.Quotient.mk_eq_zero S₀).mpr (Submodule.subset_span rfl)
  have hQdim : Module.finrank (ZMod 2) Q = m := by
    have hq := Submodule.finrank_quotient_add_finrank S₀
    change Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) S₀ =
      Module.finrank (ZMod 2) L at hq
    have hs : Module.finrank (ZMod 2) S₀ = 1 := finrank_span_singleton hγL
    rw [hs, hLdim] at hq
    omega
  let eProd : {w : Fin (m + 1) → L // w 0 = γL ∧ LinearIndependent (ZMod 2) w} ≃
      {q : Fin m → Q // LinearIndependent (ZMod 2) q} × (Fin m → ZMod 2) :=
    { toFun := fun ⟨w, hw0, hli⟩ ↦
        (⟨fun j ↦ π (w j.succ), by
          have hw_eq : Fin.cons γL (Fin.tail w) = w := hw0 ▸ Fin.cons_self_tail w
          have hli' : LinearIndependent (ZMod 2) (Fin.cons γL (Fin.tail w)) := by
            simpa [hw_eq] using hli
          exact (linearIndependent_cons_iff_quot hγL (Fin.tail w)).mp hli'⟩,
         fun j ↦ if w j.succ = sec (π (w j.succ)) then 0 else 1)
      invFun := fun ⟨⟨q, hq⟩, c⟩ ↦
        ⟨Fin.cons γL (fun j ↦ sec (q j) + c j • γL), rfl, by
          rw [linearIndependent_cons_iff_quot hγL]
          have hcomp : (fun j ↦ π (sec (q j) + c j • γL)) = q := by
            funext j
            rw [map_add, map_smul, hsec, hπγ, smul_zero, add_zero]
          change LinearIndependent (ZMod 2) (fun j ↦ π (sec (q j) + c j • γL))
          rwa [hcomp]⟩
      left_inv := fun ⟨w, hw0, hli⟩ ↦ by
        apply Subtype.ext
        funext i
        refine Fin.cases hw0.symm (fun j ↦ ?_) i
        dsimp only
        rw [Fin.cons_succ]
        have hker : w j.succ - sec (π (w j.succ)) ∈ S₀ := by
          rw [← Submodule.Quotient.mk_eq_zero S₀]
          change π (w j.succ - sec (π (w j.succ))) = 0
          rw [map_sub, hsec, sub_self]
        rw [Submodule.mem_span_singleton] at hker
        obtain ⟨t, ht⟩ := hker
        rcases zmod2_eq_zero_or_one t with rfl | rfl
        · rw [zero_smul] at ht
          have heq : w j.succ = sec (π (w j.succ)) := sub_eq_zero.mp ht.symm
          split_ifs
          rw [zero_smul, add_zero, ← heq]
        · rw [one_smul] at ht
          have hne : w j.succ ≠ sec (π (w j.succ)) := fun heq ↦ by
            have h0 : w j.succ - sec (π (w j.succ)) = 0 := sub_eq_zero.mpr heq
            rw [h0] at ht
            exact hγL ht
          simp only [hne, ↓reduceIte, one_smul]
          rw [ht]
          abel
      right_inv := fun ⟨⟨q, hq⟩, c⟩ ↦ by
        ext1
        · apply Subtype.ext
          funext j
          simp [Fin.cons_succ, map_add, map_smul, hsec, hπγ]
        · funext j
          simp only [Fin.cons_succ]
          have hcomp : π (sec (q j) + c j • γL) = q j := by
            rw [map_add, map_smul, hsec, hπγ, smul_zero, add_zero]
          rw [hcomp]
          rcases zmod2_eq_zero_or_one (c j) with h0 | h1
          · simp [h0]
          · simp [h1, hγL] }
  rw [Nat.card_congr eDim, Nat.card_congr eProd, Nat.card_prod,
    card_linearIndependent (K := ZMod 2) (V := Q) (k := m) (by omega),
    Nat.card_fun, Nat.card_zmod, ZMod.card, Nat.card_fin, hQdim]
  have hpow : (∏ j : Fin m, (2 ^ m - 2 ^ j.1)) * 2 ^ m =
      (∏ j : Fin m, (2 ^ m - 2 ^ j.1)) * ∏ _j : Fin m, (2 : ℕ) := by
    rw [Finset.prod_const, Finset.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib]
  have hterm : ∏ j : Fin m, (2 ^ m - 2 ^ j.1) * 2 =
      ∏ j : Fin m, (2 ^ a - 2 ^ (j.1 + 1)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_le : j.1 ≤ m := Nat.le_of_lt j.2
    have hpow_le : 2 ^ j.1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hj_le
    zify [hpow_le, show 2 ^ (j.1 + 1) ≤ 2 ^ a from
      Nat.pow_le_pow_right (by norm_num) (by omega)]
    rw [show a = m + 1 by omega, pow_succ, pow_succ]
    ring
  rw [hterm]
  refine Finset.prod_bij (fun j _ ↦ j.1 + 1) (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
    (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Icc]
    omega
  · exact Fin.ext (Nat.succ_inj.mp h)
  · simp only [Finset.mem_Icc] at hi
    refine ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega

private lemma ncard_fiber_niceSubspace {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {T : Set V} (h0T : (0 : V) ∈ T)
    {a : ℕ} (ha : 1 ≤ a) {L : Submodule (ZMod 2) V}
    (hLdim : Module.finrank (ZMod 2) L = a)
    {γ : V} (hγT : γ ∈ T) (hγ0 : γ ≠ 0) (hLT : (L : Set V) ∩ T = {0, γ}) :
    {v : Fin a → V | v ∈ goodPrefix T a ∧ Submodule.span (ZMod 2) (Set.range v) = L}.ncard =
      ∏ i ∈ Finset.Icc 1 (a - 1), (2 ^ a - 2 ^ i) := by
  have : Finite V := Module.finite_of_finite (ZMod 2)
  have hγL : γ ∈ L := by
    have hmem : γ ∈ (L : Set V) ∩ T := by rw [hLT]; simp
    exact hmem.1
  let γL : L := ⟨γ, hγL⟩
  have hγL0 : γL ≠ 0 := fun h ↦ hγ0 (congr_arg Subtype.val h)
  have ha0 : 0 < a := ha
  have hset_eq : {v : Fin a → V | v ∈ goodPrefix T a ∧
      Submodule.span (ZMod 2) (Set.range v) = L} =
      {v : Fin a → V | v ⟨0, ha0⟩ = γ ∧ LinearIndependent (ZMod 2) v ∧ ∀ j : Fin a, v j ∈ L} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hspan⟩
      have hv0_mem : v ⟨0, ha0⟩ ∈ (L : Set V) ∩ T := by
        refine ⟨?_, (hv.1 ha0).1⟩
        rw [← hspan]
        exact Submodule.subset_span ⟨⟨0, ha0⟩, rfl⟩
      rw [hLT, Set.mem_insert_iff, Set.mem_singleton_iff] at hv0_mem
      have hv0_eq : v ⟨0, ha0⟩ = γ := hv0_mem.resolve_left (hv.1 ha0).2
      refine ⟨hv0_eq, linearIndependent_of_mem_goodPrefix h0T hv, fun j ↦ ?_⟩
      rw [← hspan]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rintro ⟨hv0, hli, hvL⟩
      refine ⟨⟨fun _ ↦ ?_, fun k hk0 hka ↦ ?_⟩, ?_⟩
      · simpa [hv0] using Set.mem_sdiff_singleton.mpr ⟨hγT, hγ0⟩
      · rintro ⟨t, htT, u, hu_mem, hvk⟩
        have huL : u ∈ L :=
          (prefixSpan_le_span v k).trans (Submodule.span_le.mpr (Set.range_subset_iff.mpr hvL))
            hu_mem
        have htL : t ∈ L := by
          have hsub : v ⟨k, hka⟩ - u ∈ L := L.sub_mem (hvL ⟨k, hka⟩) huL
          have hteq : t = v ⟨k, hka⟩ - u := eq_sub_of_add_eq hvk.symm
          rwa [hteq]
        have ht_inter : t ∈ (L : Set V) ∩ T := ⟨htL, htT⟩
        rw [hLT, Set.mem_insert_iff, Set.mem_singleton_iff] at ht_inter
        have hvk_span : v ⟨k, hka⟩ ∈ prefixSpan v k := by
          rcases ht_inter with rfl | htγ
          · simpa [hvk] using hu_mem
          · have hγ_span : γ ∈ prefixSpan v k := by
              rw [← hv0]
              exact mem_prefixSpan_of_lt hk0
            rw [hvk, htγ]
            exact (prefixSpan v k).add_mem hγ_span hu_mem
        have hle_img :
            prefixSpan v k ≤ Submodule.span (ZMod 2) (v '' {j : Fin a | j ≠ ⟨k, hka⟩}) := by
          refine Submodule.span_mono ?_
          rintro x ⟨j, hjk, rfl⟩
          refine ⟨j, ?_, rfl⟩
          intro heq
          have hj_eq : j.1 = k := congr_arg Fin.val heq
          omega
        exact hli.notMem_span_image (show ⟨k, hka⟩ ∉ {j : Fin a | j ≠ ⟨k, hka⟩} by simp)
          (hle_img hvk_span)
      · refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.range_subset_iff.mpr hvL)) ?_
        simpa [hLdim] using finrank_span_eq_card hli
  rw [hset_eq, ← Nat.card_coe_set_eq]
  let hbij : {v : Fin a → V | v ⟨0, ha0⟩ = γ ∧ LinearIndependent (ZMod 2) v ∧
      ∀ j : Fin a, v j ∈ L} ≃
      {w : Fin a → L // w ⟨0, ha0⟩ = γL ∧ LinearIndependent (ZMod 2) w} :=
    { toFun := fun ⟨v, hv0, hli, hvL⟩ ↦ ⟨fun j ↦ ⟨v j, hvL j⟩,
        Subtype.ext hv0,
        LinearIndependent.of_comp L.subtype hli⟩
      invFun := fun ⟨w, hw0, hli⟩ ↦ ⟨fun j ↦ (w j : V),
        congr_arg Subtype.val hw0,
        hli.map' L.subtype (LinearMap.ker_eq_bot.mpr L.injective_subtype),
        fun j ↦ (w j).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hbij]
  exact card_basis_fixing_first ha hLdim hγL0

private lemma cast_sub_one_two_pow (m : ℕ) :
    ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
  push_cast [h1]
  rfl

private lemma prod_cast_nice_num {d a k : ℕ} (ha2 : 2 ≤ a) (hak : a ≤ k) (hkd : k ≤ d) :
    ∏ i ∈ Finset.Icc 1 (a - 1), ((2 ^ (d + 1) - 2 ^ (d - k + i + 1) : ℕ) : ℝ) =
      ∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ (d + 1) - (2 : ℝ) ^ (d - k + i + 1)) := by
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hle : 2 ^ (d - k + i + 1) ≤ 2 ^ (d + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  push_cast [hle]
  rfl

private lemma prod_cast_nice_den (a : ℕ) :
    ∏ i ∈ Finset.Icc 1 (a - 1), ((2 ^ a - 2 ^ i : ℕ) : ℝ) =
      ∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ a - (2 : ℝ) ^ i) := by
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hle : 2 ^ i ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  push_cast [hle]
  rfl

private lemma prod_nice_den_pos (a : ℕ) :
    0 < ∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ a - (2 : ℝ) ^ i) := by
  refine Finset.prod_pos fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hlt : (2 : ℝ) ^ i < (2 : ℝ) ^ a := pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

/-- Lower bound on the number of nice $a$-dimensional subspaces $L \le \widehat{W}$ in real
division form:
$|\mathcal{N}| \ge \frac{(2^{d-k} - 1) \prod_{i=1}^{a-1} (2^{d+1} - 2^{d - k + i + 1})}
{\prod_{i=1}^{a-1} (2^a - 2^i)}$. -/
theorem ncard_isNiceSubspace_ge_real {n d a k : ℕ} (ha2 : 2 ≤ a) (hak : a ≤ k) (hkd : k ≤ d)
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWdim : Module.finrank (ZMod 2) W = d + 1)
    {T : Set (Module.Dual (ZMod 2) W)} (h0T : (0 : Module.Dual (ZMod 2) W) ∈ T)
    (hTlo : 2 ^ (d - k) ≤ T.ncard) (hThi : T.ncard ≤ 2 ^ (d + 1 - k)) :
    ((2 : ℝ) ^ (d - k) - 1) *
        (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ (d + 1) - (2 : ℝ) ^ (d - k + i + 1))) /
        (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ a - (2 : ℝ) ^ i)) ≤
      ({L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W) | IsNiceSubspace a T L}.ncard : ℝ) := by
  classical
  let V := Module.Dual (ZMod 2) W
  have : Finite V := Module.finite_of_finite (ZMod 2)
  have hVdim : Module.finrank (ZMod 2) V = d + 1 := by
    rw [Subspace.dual_finrank_eq, hWdim]
  have ha1 : 1 ≤ a := by omega
  have hlower := ncard_goodPrefix_ge h0T hVdim hkd hTlo hThi ha1
  let 𝒩 : Set (Submodule (ZMod 2) V) := {L | IsNiceSubspace a T L}
  let 𝒢 : Finset (Fin a → V) := (Set.toFinite (goodPrefix T a)).toFinset
  let 𝒩fin : Finset (Submodule (ZMod 2) V) := (Set.toFinite 𝒩).toFinset
  let φ : (Fin a → V) → Submodule (ZMod 2) V := fun v ↦ Submodule.span (ZMod 2) (Set.range v)
  have hmaps : Set.MapsTo φ (𝒢 : Set (Fin a → V)) (𝒩fin : Set (Submodule (ZMod 2) V)) := by
    intro v hv
    have hv' : v ∈ goodPrefix T a := by simpa [𝒢] using hv
    have hnice : IsNiceSubspace a T (φ v) :=
      isNiceSubspace_span_of_mem_goodPrefix h0T ha1 hv'
    simpa [𝒩fin, 𝒩] using hnice
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hterm : ∀ L ∈ 𝒩fin,
      (𝒢.filter (fun v ↦ φ v = L)).card = ∏ i ∈ Finset.Icc 1 (a - 1), (2 ^ a - 2 ^ i) := by
    intro L hL
    have hLnice : IsNiceSubspace a T L := by simpa [𝒩fin, 𝒩] using hL
    rw [isNiceSubspace_iff] at hLnice
    rcases hLnice with ⟨hLdim, γ, hγT, hγ0, hLT⟩
    have hset : ((𝒢.filter (fun v ↦ φ v = L) : Finset (Fin a → V)) : Set (Fin a → V)) =
        {v : Fin a → V | v ∈ goodPrefix T a ∧ Submodule.span (ZMod 2) (Set.range v) = L} := by
      ext v
      simp [𝒢, φ]
    rw [← Set.ncard_coe_finset, hset]
    exact ncard_fiber_niceSubspace h0T ha1 hLdim hγT hγ0 hLT
  have hcount : (goodPrefix T a).ncard =
      𝒩.ncard * ∏ i ∈ Finset.Icc 1 (a - 1), (2 ^ a - 2 ^ i) := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite (goodPrefix T a))]
    change 𝒢.card = 𝒩.ncard * ∏ i ∈ Finset.Icc 1 (a - 1), (2 ^ a - 2 ^ i)
    rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card 𝒩 (Set.toFinite 𝒩)]
  have hnat : (2 ^ (d - k) - 1) *
        ∏ i ∈ Finset.Icc 1 (a - 1), (2 ^ (d + 1) - 2 ^ (d - k + i + 1)) ≤
      𝒩.ncard * ∏ i ∈ Finset.Icc 1 (a - 1), (2 ^ a - 2 ^ i) :=
    hlower.trans_eq hcount
  have hreal :
      ((2 ^ (d - k) - 1 : ℕ) : ℝ) *
        (∏ i ∈ Finset.Icc 1 (a - 1), ((2 ^ (d + 1) - 2 ^ (d - k + i + 1) : ℕ) : ℝ)) ≤
      (𝒩.ncard : ℝ) *
        (∏ i ∈ Finset.Icc 1 (a - 1), ((2 ^ a - 2 ^ i : ℕ) : ℝ)) := by
    exact_mod_cast hnat
  rw [cast_sub_one_two_pow, prod_cast_nice_num ha2 hak hkd, prod_cast_nice_den] at hreal
  exact (div_le_iff₀ (prod_nice_den_pos a)).mpr hreal

/-- Lower bound on the number of nice $a$-dimensional subspaces $L \le \widehat{W}$:
$|\mathcal{N}| \cdot \prod_{i=1}^{a-1} (2^a - 2^i) \ge (2^{d-k} - 1)
\prod_{i=1}^{a-1} (2^{d+1} - 2^{d - k + i + 1})$. -/
theorem ncard_isNiceSubspace_ge {n d a k : ℕ} (ha2 : 2 ≤ a) (hak : a ≤ k) (hkd : k ≤ d)
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWdim : Module.finrank (ZMod 2) W = d + 1)
    {T : Set (Module.Dual (ZMod 2) W)} (h0T : (0 : Module.Dual (ZMod 2) W) ∈ T)
    (hTlo : 2 ^ (d - k) ≤ T.ncard) (hThi : T.ncard ≤ 2 ^ (d + 1 - k)) :
    (2 ^ (d - k) - 1) *
        ∏ i ∈ Finset.Icc 1 (a - 1), (2 ^ (d + 1) - 2 ^ (d - k + i + 1)) ≤
      {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W) | IsNiceSubspace a T L}.ncard *
        ∏ i ∈ Finset.Icc 1 (a - 1), (2 ^ a - 2 ^ i) := by
  have hreal := (div_le_iff₀ (prod_nice_den_pos a)).mp
    (ncard_isNiceSubspace_ge_real ha2 hak hkd hWdim h0T hTlo hThi)
  rw [← cast_sub_one_two_pow, ← prod_cast_nice_num ha2 hak hkd, ← prod_cast_nice_den] at hreal
  exact_mod_cast hreal

end NiceSubspaceCount

/-! ### Part 2: Total Affine $d$-Flats Factorization -/

section TotalAffineFlats

/-- Exact factorization of $|\mathrm{Aff}(d + a, d)|$ for $n = d + a$:
$|\mathrm{Aff}(n, d)| = 2^{a(d + 1)} \frac{\prod_{i=0}^{a-1} (1 - 2^{i - n})}
{\prod_{i=1}^a (1 - 2^{-i})}$. -/
theorem ncard_affSet_eq_two_pow_mul_prod (d a : ℕ) :
    ((affSet (d + a) d).ncard : ℝ) =
      (2 : ℝ) ^ (a * (d + 1)) *
        (∏ i ∈ Finset.range a, (1 - (2 : ℝ) ^ ((i : ℤ) - ((d + a : ℕ) : ℤ)))) /
        (∏ i ∈ Finset.Icc 1 a, (1 - (2 : ℝ) ^ (-(i : ℤ)))) := by
  rw [ncard_affSet (d + a) d, Nat.add_sub_cancel_left]
  have hsymm : qBinom 2 (d + a) d = qBinom 2 (d + a) a := by
    have h := qBinom_symm (2 : ℕ) (Nat.le_add_left a d)
    rwa [Nat.add_sub_cancel_right] at h
  rw [hsymm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, qBinom_natCast, Nat.cast_ofNat,
    qBinom_eq_pow_mul_prod_div_prod (by norm_num : (1 : ℝ) < 2) (Nat.le_add_left a d),
    Nat.add_sub_cancel_right]
  have hnum : ∏ j ∈ Finset.range a, (1 - (2 : ℝ)⁻¹ ^ (d + a - j)) =
      ∏ i ∈ Finset.range a, (1 - (2 : ℝ) ^ ((i : ℤ) - ((d + a : ℕ) : ℤ))) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hia : i < a := Finset.mem_range.mp hi
    rw [inv_pow, ← zpow_natCast (2 : ℝ) (d + a - i), ← zpow_neg]
    congr 2
    omega
  have hden : ∏ j ∈ Finset.range a, (1 - (2 : ℝ)⁻¹ ^ (j + 1)) =
      ∏ i ∈ Finset.Icc 1 a, (1 - (2 : ℝ) ^ (-(i : ℤ))) := by
    refine Finset.prod_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
      (fun i hi ↦ ?_) (fun j _ ↦ ?_)
    · simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Icc]
      omega
    · omega
    · simp only [Finset.mem_Icc] at hi
      refine ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [inv_pow, ← zpow_natCast (2 : ℝ) (j + 1), ← zpow_neg]
  rw [hnum, hden, ← mul_div_assoc', ← mul_assoc, ← pow_add,
    show a + a * d = a * (d + 1) by ring, mul_div_assoc']

end TotalAffineFlats

end Papers.arxiv_2607_25920
