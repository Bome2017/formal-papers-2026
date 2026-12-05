module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ding, Lingen Ding, "A common
   interleaver for two antichain polynomials on $[k]$$\times$ $P_{n,s}$", arXiv:2609.25717,
   https://arxiv.org/abs/2609.25717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25717.Defs

/-!
# Ferrers Shapes and Antichain Enumeration for `[k] × P_{n,s}`

Formalization of the transfer decomposition and endpoint identities from Section 2 of Jian Ding
and Lingen Ding, *"A common interleaver for two antichain polynomials on `[k] × P_{n,s}`"*
(`arXiv:2609.25717`), identifying the boundary sums `\mathcal{L}^k_{n,s}` and
`\mathcal{R}^k_{n,s}` with the antichain generating polynomials of adjacent two-row Ferrers
shapes `P_{n,s}` and `P_{n,s+1}`.

## Main declarations

- `antichainPoly_prod_chain`: transfer decomposition
  `\mathcal{N}_{[k] \times Q}(x) = \sum_{I \in J(Q)} \mathcal{N}^k_I(x)`.
- `LPoly_eq_diagF`, `RPoly_eq_diagF_sub`, `endpoint_identities`: endpoint identities
  `\mathcal{L}^k_{n,s}(x) = f^k_{n,s}(x)` and
  `\mathcal{R}^k_{n,s}(x) = f^k_{n,s+1}(x) - f^k_{n,s}(x)`.
- `coeff_LPoly_nonneg`, `coeff_RPoly_nonneg`, `coeff_one_RPoly`: coefficient nonnegativity of
  both boundary sums and linear coefficient `k` of `\mathcal{R}^k_{n,s}`.

## Source correspondence

- In `arXiv:2609.25717`
  (`A-common-interleaver-for-two-antichain-polynomials-on-__k_____P__n,s_.tex`):
  - Section 2 (`\eqref{eq:sum-transfer}`): `antichainPoly_prod_chain`.
  - Section 2 (`\label{prop:endpoint}`, `\eqref{eq:endpoint}`): `LPoly_eq_diagF`,
    `RPoly_eq_diagF_sub`, `endpoint_identities`.
  - Section 3 (`\eqref{eq:xg}`): `coeff_one_RPoly`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25717

open Polynomial

/-! ### Transfer Decomposition and Endpoint Identities -/

private lemma chain_compl_sub {k : ℕ} (p : Chain k) : k + 1 - p.1 < k + 1 := by
  have hp := chain_one_le p
  omega

private lemma chain_compl_pos {k : ℕ} (p : Chain k) : 0 < k + 1 - p.1 := by
  have hp := chain_le p
  omega

private lemma chain_compl_compl {k : ℕ} {m : ℕ} (hm0 : 0 < m) (hmk : m ≤ k) :
    k + 1 - (k + 1 - m) = m := by
  omega

private def chainToLowerSet {Q : Type*} [PartialOrder Q] (k : ℕ)
    (c : {c : Fin (k + 1) → LowerSet Q // Monotone c ∧ c 0 = ⊥}) :
    LowerSet (Chain k × Q) where
  carrier := {x | x.2 ∈ c.1 ⟨k + 1 - x.1.1, chain_compl_sub x.1⟩}
  lower' x y hyx hx := by
    change y.2 ∈ c.1 ⟨k + 1 - y.1.1, chain_compl_sub y.1⟩
    have h1 : y.1.1 ≤ x.1.1 := hyx.1
    have h2 : y.2 ≤ x.2 := hyx.2
    have hidx :
        (⟨k + 1 - x.1.1, chain_compl_sub x.1⟩ : Fin (k + 1)) ≤
          ⟨k + 1 - y.1.1, chain_compl_sub y.1⟩ := by
      simp only [Fin.mk_le_mk]
      omega
    exact (c.1 ⟨k + 1 - y.1.1, chain_compl_sub y.1⟩).lower h2 (c.2.1 hidx hx)

private def lowerSetToChain {Q : Type*} [PartialOrder Q] (k : ℕ)
    (J : LowerSet (Chain k × Q)) :
    {c : Fin (k + 1) → LowerSet Q // Monotone c ∧ c 0 = ⊥} where
  val m :=
    { carrier := if hm : 0 < m.1 then
          {q | (chainMk (m := k) (k + 1 - m.1)
            (Nat.sub_pos_of_lt (Nat.lt_succ_iff.mpr (Nat.lt_succ_iff.mp m.2)))
            (by have := m.2; omega), q) ∈ J}
        else (∅ : Set Q)
      lower' q₁ q₂ hq hq₁ := by
        by_cases hm : 0 < m.1
        · simp only [hm, ↓reduceDIte, Set.mem_ofPred_eq] at hq₁ ⊢
          exact J.lower (Prod.mk_le_mk.mpr ⟨le_rfl, hq⟩) hq₁
        · simp only [hm, ↓reduceDIte, Set.mem_empty_iff_false] at hq₁ }
  property := by
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ hm q hq
      have hm₁_le : m₁.1 ≤ k := Nat.lt_succ_iff.mp m₁.2
      have hm₂_le : m₂.1 ≤ k := Nat.lt_succ_iff.mp m₂.2
      by_cases hm₁ : 0 < m₁.1 <;> by_cases hm₂ : 0 < m₂.1
      · simp only [SetLike.mem_coe, LowerSet.mem_mk, Set.mem_ofPred_eq,
          hm₁, ↓reduceDIte, hm₂] at hq ⊢
        have hle :
            (chainMk (m := k) (k + 1 - m₂.1) (by omega) (by omega), q) ≤
              (chainMk (m := k) (k + 1 - m₁.1) (by omega) (by omega), q) := by
          refine ⟨?_, le_rfl⟩
          change k + 1 - m₂.1 ≤ k + 1 - m₁.1
          have hm' : m₁.1 ≤ m₂.1 := hm
          omega
        exact J.lower hle hq
      · exfalso
        have hm' : m₁.1 ≤ m₂.1 := hm
        omega
      · simp only [SetLike.mem_coe, LowerSet.mem_mk, hm₁, ↓reduceDIte,
          Set.mem_empty_iff_false] at hq
      · simp only [SetLike.mem_coe, LowerSet.mem_mk, hm₁, ↓reduceDIte,
          Set.mem_empty_iff_false] at hq
    · ext q
      simp

private lemma chainToLowerSet_left_inv {Q : Type*} [PartialOrder Q] (k : ℕ)
    (c : {c : Fin (k + 1) → LowerSet Q // Monotone c ∧ c 0 = ⊥}) :
    lowerSetToChain k (chainToLowerSet k c) = c := by
  ext m q
  change q ∈ (lowerSetToChain k (chainToLowerSet k c)).1 m ↔ q ∈ c.1 m
  by_cases hm : 0 < m.1
  · have hmle : m.1 ≤ k := Nat.lt_succ_iff.mp m.2
    let p : Chain k := chainMk (k + 1 - m.1) (by omega) (by omega)
    have hidx : (⟨k + 1 - p.1, chain_compl_sub p⟩ : Fin (k + 1)) = m := by
      ext
      simp only [p, chainMk_val]
      omega
    simp only [lowerSetToChain, LowerSet.mem_mk, hm, ↓reduceDIte, Set.mem_ofPred_eq,
      chainToLowerSet]
    change q ∈ c.1 ⟨k + 1 - p.1, chain_compl_sub p⟩ ↔ q ∈ c.1 m
    rw [hidx]
  · have hm0 : m = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hm0
    rw [c.2.2]
    simp [lowerSetToChain]

private lemma chainToLowerSet_right_inv {Q : Type*} [PartialOrder Q] (k : ℕ)
    (J : LowerSet (Chain k × Q)) :
    chainToLowerSet k (lowerSetToChain k J) = J := by
  ext ⟨p, q⟩
  change q ∈ (lowerSetToChain k J).1 ⟨k + 1 - p.1, chain_compl_sub p⟩ ↔ (p, q) ∈ J
  have hpos : 0 < k + 1 - p.1 := chain_compl_pos p
  have hp1 := chain_one_le p
  have hp2 := chain_le p
  have hp_eq : chainMk (m := k) (k + 1 - (k + 1 - p.1)) (by omega) (by omega) = p := by
    apply Subtype.ext
    simp only [chainMk_val]
    omega
  simp only [lowerSetToChain, LowerSet.mem_mk, hpos, ↓reduceDIte, Set.mem_ofPred_eq]
  change (chainMk (m := k) (k + 1 - (k + 1 - p.1)) _ _, q) ∈ J ↔ (p, q) ∈ J
  rw [hp_eq]

private def chainLowerSetEquiv (Q : Type*) [PartialOrder Q] (k : ℕ) :
    {c : Fin (k + 1) → LowerSet Q // Monotone c ∧ c 0 = ⊥} ≃ LowerSet (Chain k × Q) where
  toFun := chainToLowerSet k
  invFun := lowerSetToChain k
  left_inv := chainToLowerSet_left_inv k
  right_inv := chainToLowerSet_right_inv k

private lemma mem_chainToLowerSet_iff {Q : Type*} [PartialOrder Q] {k : ℕ}
    (c : {c : Fin (k + 1) → LowerSet Q // Monotone c ∧ c 0 = ⊥}) (x : Chain k × Q) :
    x ∈ chainToLowerSet k c ↔ x.2 ∈ c.1 ⟨k + 1 - x.1.1, chain_compl_sub x.1⟩ := Iff.rfl

private lemma mem_maximalAntichain_chainToLowerSet_iff {Q : Type*} [PartialOrder Q] {k : ℕ}
    (c : {c : Fin (k + 1) → LowerSet Q // Monotone c ∧ c 0 = ⊥}) (p : Chain k) (q : Q) :
    (p, q) ∈ (chainToLowerSet k c).maximalAntichain ↔
      q ∈ ((c.1 ⟨k + 1 - p.1, chain_compl_sub p⟩).maximalAntichain : Set Q) \
        (c.1 ⟨k - p.1, by omega⟩ : Set Q) := by
  rw [LowerSet.mem_maximalAntichain_iff, Set.mem_sdiff, SetLike.mem_coe,
    LowerSet.mem_maximalAntichain_iff, SetLike.mem_coe]
  have hp1 := chain_one_le p
  have hpk := chain_le p
  constructor
  · rintro ⟨hpq, hmax⟩
    rw [mem_chainToLowerSet_iff] at hpq
    refine ⟨⟨hpq, ?_⟩, ?_⟩
    · intro q' hq' hqq'
      have hle : (p, q) ≤ (p, q') := ⟨le_rfl, hqq'⟩
      have hmem : (p, q') ∈ chainToLowerSet k c := hq'
      exact (hmax hmem hle).2
    · intro hprev
      by_cases hpk_eq : p.1 = k
      · have hzero : (⟨k - p.1, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp [hpk_eq]
        rw [hzero, c.2.2] at hprev
        exact hprev
      · let p' : Chain k := chainMk (p.1 + 1) (by omega) (by omega)
        have hp'mem : (p', q) ∈ chainToLowerSet k c := by
          rw [mem_chainToLowerSet_iff]
          have hidx :
              (⟨k + 1 - p'.1, chain_compl_sub p'⟩ : Fin (k + 1)) =
                ⟨k - p.1, by omega⟩ := by
            ext
            simp only [p', chainMk_val]
            omega
          rwa [hidx]
        have hle : (p, q) ≤ (p', q) := ⟨by change p.1 ≤ p.1 + 1; omega, le_rfl⟩
        have hge := (hmax hp'mem hle).1
        change p.1 + 1 ≤ p.1 at hge
        omega
  · rintro ⟨⟨hqmem, hqmax⟩, hnotprev⟩
    refine ⟨hqmem, fun ⟨p', q'⟩ hp'q' hle ↦ ?_⟩
    have hpp' : p.1 ≤ p'.1 := hle.1
    have hqq' : q ≤ q' := hle.2
    have hp'_eq : p' = p := by
      apply Subtype.ext
      by_contra hne
      have hlt : p.1 < p'.1 := lt_of_le_of_ne hpp' (Ne.symm hne)
      have hp'1 : p.1 + 1 ≤ p'.1 := hlt
      have hidx :
          (⟨k + 1 - p'.1, chain_compl_sub p'⟩ : Fin (k + 1)) ≤ ⟨k - p.1, by omega⟩ := by
        simp only [Fin.mk_le_mk]
        omega
      change q' ∈ c.1 ⟨k + 1 - p'.1, chain_compl_sub p'⟩ at hp'q'
      exact hnotprev ((c.1 ⟨k - p.1, by omega⟩).lower hqq' (c.2.1 hidx hp'q'))
    subst hp'_eq
    exact ⟨le_rfl, hqmax hp'q' hqq'⟩

private lemma ncard_maximalAntichain_chainToLowerSet {Q : Type*} [PartialOrder Q] [Finite Q]
    {k : ℕ} (c : {c : Fin (k + 1) → LowerSet Q // Monotone c ∧ c 0 = ⊥}) :
    ((chainToLowerSet k c).maximalAntichain : Set (Chain k × Q)).ncard = transferWeight c.1 := by
  classical
  rw [transferWeight_def]
  let S : Fin k → Type _ := fun j ↦
    {q : Q // q ∈ ((c.1 j.succ).maximalAntichain : Set Q) \ (c.1 j.castSucc : Set Q)}
  have heq_S : ∀ {j₁ j₂ : Fin k} (h : j₁ = j₂) {q : Q} (h₁ : _) (h₂ : _),
      (⟨q, h₁⟩ : S j₁) ≍ (⟨q, h₂⟩ : S j₂) := by
    rintro j₁ _ rfl q h₁ h₂
    rfl
  let e : ((chainToLowerSet k c).maximalAntichain : Set (Chain k × Q)) ≃ Σ j : Fin k, S j :=
    { toFun := fun ⟨⟨p, q⟩, hpq⟩ ↦
        have hp1 := chain_one_le p
        have hpk := chain_le p
        let j : Fin k := ⟨k - p.1, by omega⟩
        have hj : (⟨k + 1 - p.1, chain_compl_sub p⟩ : Fin (k + 1)) = j.succ := by
          ext; simp [j]; omega
        have hj0 : (⟨k - p.1, by omega⟩ : Fin (k + 1)) = j.castSucc := by ext; rfl
        have hmem := (mem_maximalAntichain_chainToLowerSet_iff c p q).mp hpq
        ⟨j, ⟨q, by rwa [← hj, ← hj0]⟩⟩
      invFun := fun ⟨j, ⟨q, hq⟩⟩ ↦
        let p : Chain k := chainMk (k - j.1) (by omega) (by omega)
        have hj : (⟨k + 1 - p.1, chain_compl_sub p⟩ : Fin (k + 1)) = j.succ := by
          ext; simp [p]; omega
        have hj0 : (⟨k - p.1, by omega⟩ : Fin (k + 1)) = j.castSucc := by
          ext; simp [p]; omega
        ⟨(p, q), (mem_maximalAntichain_chainToLowerSet_iff c p q).mpr (by rwa [hj, hj0])⟩
      left_inv := fun ⟨⟨p, q⟩, _⟩ ↦ by
        ext
        · simp only [chainMk_val]
          have := chain_one_le p
          have := chain_le p
          omega
        · rfl
      right_inv := fun ⟨j, ⟨q, hq⟩⟩ ↦ by
        have hj : (⟨k - (k - j.1), by omega⟩ : Fin k) = j := by ext; simp; omega
        exact Sigma.ext hj (heq_S hj _ _) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.card_coe_set_eq]

/-- Transfer decomposition for the antichain polynomial of `[k] × Q`:
`\mathcal{N}_{[k] \times Q}(x) = \sum_{I \in J(Q)} \mathcal{N}_I^k(x)`. -/
theorem antichainPoly_prod_chain (Q : Type*) [PartialOrder Q] [Fintype Q] (k : ℕ) :
    antichainPoly (Chain k × Q) = ∑ I ∈ lowerSetFinset Q, transferPoly Q k I := by
  classical
  rw [antichainPoly_eq_sum_lowerSet]
  have hsum_I :
      ∑ I ∈ lowerSetFinset Q, transferPoly Q k I =
        ∑ x ∈ (lowerSetFinset Q).sigma (fun I ↦ chainIdeals Q k I),
          X ^ transferWeight x.2 := by
    simp_rw [transferPoly_def]
    rw [Finset.sum_sigma']
  rw [hsum_I]
  let T := Σ I : LowerSet Q, Fin (k + 1) → LowerSet Q
  refine Finset.sum_bij
    (fun (J : LowerSet (Chain k × Q)) _ ↦
      ⟨(lowerSetToChain k J).1 (Fin.last k), (lowerSetToChain k J).1⟩)
    (fun J _ ↦ Finset.mem_sigma.mpr ⟨mem_lowerSetFinset _,
      mem_chainIdeals.mpr ⟨(lowerSetToChain k J).2.1, (lowerSetToChain k J).2.2, rfl⟩⟩)
    ?_ ?_ ?_
  · intro J₁ _ J₂ _ h
    have h1 : lowerSetToChain k J₁ = lowerSetToChain k J₂ := by
      ext m q
      have hc : (lowerSetToChain k J₁).1 = (lowerSetToChain k J₂).1 := by
        simpa [T] using (Sigma.ext_iff.mp h).2
      rw [hc]
    exact (chainLowerSetEquiv Q k).symm.injective h1
  · rintro ⟨I, c⟩ hc
    rcases Finset.mem_sigma.mp hc with ⟨_, hc'⟩
    rcases mem_chainIdeals.mp hc' with ⟨hmono, hc0, hck⟩
    dsimp only at hmono hc0 hck
    refine ⟨chainToLowerSet k ⟨c, hmono, hc0⟩, mem_lowerSetFinset _, ?_⟩
    have hleft : lowerSetToChain k (chainToLowerSet k ⟨c, hmono, hc0⟩) = ⟨c, hmono, hc0⟩ :=
      chainToLowerSet_left_inv k ⟨c, hmono, hc0⟩
    have hleft1 : (lowerSetToChain k (chainToLowerSet k ⟨c, hmono, hc0⟩)).1 = c :=
      congrArg Subtype.val hleft
    refine Sigma.ext ?_ ?_
    · dsimp only
      rw [hleft1, hck]
    · exact heq_of_eq hleft1
  · intro J _
    have hw :
        transferWeight (lowerSetToChain k J).1 =
          ((chainToLowerSet k (lowerSetToChain k J)).maximalAntichain :
            Set (Chain k × Q)).ncard :=
      (ncard_maximalAntichain_chainToLowerSet (lowerSetToChain k J)).symm
    rw [chainToLowerSet_right_inv k J] at hw
    rw [hw]

private lemma chainToLowerSet_subset_prod_iff {Q : Type*} [PartialOrder Q] {k : ℕ} (hk : 1 ≤ k)
    (c : {c : Fin (k + 1) → LowerSet Q // Monotone c ∧ c 0 = ⊥}) (S : LowerSet Q) :
    (∀ x ∈ chainToLowerSet k c, x.2 ∈ S) ↔ c.1 (Fin.last k) ≤ S := by
  constructor
  · intro h q hq
    let p : Chain k := chainMk 1 (by omega) hk
    have hp_idx : (⟨k + 1 - p.1, chain_compl_sub p⟩ : Fin (k + 1)) = Fin.last k := by
      ext; simp [p]
    have hmem : (p, q) ∈ chainToLowerSet k c := by
      rw [mem_chainToLowerSet_iff, hp_idx]
      exact hq
    exact h (p, q) hmem
  · intro hS ⟨p, q⟩ hx
    rw [mem_chainToLowerSet_iff] at hx
    have hle : (⟨k + 1 - p.1, chain_compl_sub p⟩ : Fin (k + 1)) ≤ Fin.last k := Fin.le_last _
    exact hS (c.2.1 hle hx)

private lemma antichainPoly_subtype_lowerSet {Q : Type*} [PartialOrder Q] [Fintype Q]
    (k : ℕ) (S : LowerSet Q)
    [DecidablePred (fun J : LowerSet (Chain k × Q) ↦ ∀ x ∈ J, x.2 ∈ S)]
    [Fintype {x : Chain k × Q // x.2 ∈ S}] :
    antichainPoly {x : Chain k × Q // x.2 ∈ S} =
      ∑ J ∈ (lowerSetFinset (Chain k × Q)).filter (fun J ↦ ∀ x ∈ J, x.2 ∈ S),
        X ^ (J.maximalAntichain : Set (Chain k × Q)).ncard := by
  classical
  rw [antichainPoly_eq_sum_lowerSet]
  let lift : LowerSet {x : Chain k × Q // x.2 ∈ S} → LowerSet (Chain k × Q) := fun J' ↦
    { carrier := Subtype.val '' (J' : Set {x : Chain k × Q // x.2 ∈ S})
      lower' := by
        rintro x y hyx ⟨x', hx', rfl⟩
        have hyS : y.2 ∈ S := S.lower hyx.2 x'.2
        refine ⟨⟨y, hyS⟩, J'.lower (Subtype.mk_le_mk.mpr hyx) hx', rfl⟩ }
  refine Finset.sum_bij (fun J' _ ↦ lift J') ?_ ?_ ?_ ?_
  · intro J' _
    refine Finset.mem_filter.mpr ⟨mem_lowerSetFinset _, ?_⟩
    rintro x ⟨x', _, rfl⟩
    exact x'.2
  · intro J₁' _ J₂' _ h
    ext ⟨x, hx⟩
    have h' : x ∈ (lift J₁' : Set (Chain k × Q)) ↔ x ∈ (lift J₂' : Set (Chain k × Q)) := by
      rw [h]
    change (∃ x' ∈ J₁', x'.1 = x) ↔ ∃ x' ∈ J₂', x'.1 = x at h'
    constructor
    · intro h1
      obtain ⟨y, hy2, hyx⟩ := h'.mp ⟨⟨x, hx⟩, h1, rfl⟩
      have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
      rwa [← hy_eq]
    · intro h2
      obtain ⟨y, hy1, hyx⟩ := h'.mpr ⟨⟨x, hx⟩, h2, rfl⟩
      have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
      rwa [← hy_eq]
  · intro J hJ
    rw [Finset.mem_filter] at hJ
    let J' : LowerSet {x : Chain k × Q // x.2 ∈ S} :=
      { carrier := {x' | x'.1 ∈ J}
        lower' := fun x y hyx hx ↦ J.lower hyx hx }
    refine ⟨J', mem_lowerSetFinset _, ?_⟩
    ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      exact hx'
    · intro hx
      exact ⟨⟨x, hJ.2 x hx⟩, hx, rfl⟩
  · intro J' _
    congr 1
    have himg :
        ((lift J').maximalAntichain : Set (Chain k × Q)) =
          Subtype.val '' (J'.maximalAntichain : Set {x : Chain k × Q // x.2 ∈ S}) := by
      ext x
      rw [SetLike.mem_coe, LowerSet.mem_maximalAntichain_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨x', hx', rfl⟩, hmax⟩
        refine ⟨x', LowerSet.mem_maximalAntichain_iff.mpr ⟨hx', fun y' hy' hxy' ↦ ?_⟩, rfl⟩
        exact Subtype.coe_le_coe.mp (hmax (y := y'.1) ⟨y', hy', rfl⟩ (Subtype.coe_le_coe.mpr hxy'))
      · rintro ⟨x', hx', rfl⟩
        rw [SetLike.mem_coe, LowerSet.mem_maximalAntichain_iff] at hx'
        refine ⟨⟨x', hx'.1, rfl⟩, fun y ⟨y', hy', hyy'⟩ hxy ↦ ?_⟩
        subst hyy'
        exact Subtype.coe_le_coe.mpr (hx'.2 hy' (Subtype.coe_le_coe.mp hxy))
    rw [himg, Set.ncard_image_of_injective _ Subtype.coe_injective]

private lemma idealAB_eq_of_lowerSet {n : ℕ} (I : LowerSet (Chain 2 × Chain n)) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧ I = idealAB n a b := by
  classical
  let s1 : Finset ℕ := (Finset.Icc 1 n).filter fun j ↦
    ∃ hj1 : 1 ≤ j, ∃ hjn : j ≤ n,
      (chainMk (m := 2) 1 (by decide) (by decide), chainMk j hj1 hjn) ∈ I
  let s2 : Finset ℕ := (Finset.Icc 1 n).filter fun j ↦
    ∃ hj1 : 1 ≤ j, ∃ hjn : j ≤ n,
      (chainMk (m := 2) 2 (by decide) (by decide), chainMk j hj1 hjn) ∈ I
  let b : ℕ := if h : s1.Nonempty then s1.max' h else 0
  let a : ℕ := if h : s2.Nonempty then s2.max' h else 0
  have hb_le : b ≤ n := by
    dsimp [b]
    split_ifs with h
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (s1.max'_mem h)).1).2
    · exact Nat.zero_le n
  have ha_le_n : a ≤ n := by
    dsimp [a]
    split_ifs with h
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (s2.max'_mem h)).1).2
    · exact Nat.zero_le n
  have hmem1 : ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n),
      (chainMk (m := 2) 1 (by decide) (by decide), chainMk j hj1 hjn) ∈ I ↔ j ≤ b := by
    intro j hj1 hjn
    constructor
    · intro hj
      have hjs1 : j ∈ s1 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjn⟩, hj1, hjn, hj⟩
      have hne : s1.Nonempty := ⟨j, hjs1⟩
      have hmax := Finset.le_max' s1 j hjs1
      simpa [b, hne] using hmax
    · intro hjb
      have hne : s1.Nonempty := by
        by_contra hnot
        have hb0 : b = 0 := by simp [b, hnot]
        omega
      have hmaxmem := Finset.mem_filter.mp (s1.max'_mem hne)
      obtain ⟨hb1, hbn, hbmem⟩ := hmaxmem.2
      have hb_eq : b = s1.max' hne := by simp [b, hne]
      have hle : (chainMk (m := 2) 1 (by decide) (by decide), chainMk j hj1 hjn) ≤
          (chainMk (m := 2) 1 (by decide) (by decide), chainMk (s1.max' hne) hb1 hbn) :=
        ⟨le_rfl, show j ≤ s1.max' hne by omega⟩
      exact I.lower hle hbmem
  have hmem2 : ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n),
      (chainMk (m := 2) 2 (by decide) (by decide), chainMk j hj1 hjn) ∈ I ↔ j ≤ a := by
    intro j hj1 hjn
    constructor
    · intro hj
      have hjs2 : j ∈ s2 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjn⟩, hj1, hjn, hj⟩
      have hne : s2.Nonempty := ⟨j, hjs2⟩
      have hmax := Finset.le_max' s2 j hjs2
      simpa [a, hne] using hmax
    · intro hja
      have hne : s2.Nonempty := by
        by_contra hnot
        have ha0 : a = 0 := by simp [a, hnot]
        omega
      have hmaxmem := Finset.mem_filter.mp (s2.max'_mem hne)
      obtain ⟨ha1, han, hamem⟩ := hmaxmem.2
      have ha_eq : a = s2.max' hne := by simp [a, hne]
      have hle : (chainMk (m := 2) 2 (by decide) (by decide), chainMk j hj1 hjn) ≤
          (chainMk (m := 2) 2 (by decide) (by decide), chainMk (s2.max' hne) ha1 han) :=
        ⟨le_rfl, show j ≤ s2.max' hne by omega⟩
      exact I.lower hle hamem
  have hab : a ≤ b := by
    by_cases ha0 : a = 0
    · omega
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have h2a : (chainMk (m := 2) 2 (by decide) (by decide), chainMk a ha1 ha_le_n) ∈ I :=
        (hmem2 ha1 ha_le_n).mpr le_rfl
      have hle : (chainMk (m := 2) 1 (by decide) (by decide), chainMk a ha1 ha_le_n) ≤
          (chainMk (m := 2) 2 (by decide) (by decide), chainMk a ha1 ha_le_n) :=
        ⟨by change (1 : ℕ) ≤ 2; decide, le_rfl⟩
      have h1a : (chainMk (m := 2) 1 (by decide) (by decide), chainMk a ha1 ha_le_n) ∈ I :=
        I.lower hle h2a
      exact (hmem1 ha1 ha_le_n).mp h1a
  refine ⟨a, b, hab, hb_le, ?_⟩
  ext ⟨x1, x2⟩
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_idealAB_iff hab]
  have hx2_1 := chain_one_le x2
  have hx2_n := chain_le x2
  rcases chain_two_cases x1 with hx1 | hx1
  · have hx1_eq : x1 = chainMk (m := 2) 1 (by decide) (by decide) := Subtype.ext hx1
    have hx2_eq : x2 = chainMk x2.1 hx2_1 hx2_n := Subtype.ext rfl
    rw [hx1_eq, hx2_eq, hmem1 hx2_1 hx2_n]
    simp
  · have hx1_eq : x1 = chainMk (m := 2) 2 (by decide) (by decide) := Subtype.ext hx1
    have hx2_eq : x2 = chainMk x2.1 hx2_1 hx2_n := Subtype.ext rfl
    rw [hx1_eq, hx2_eq, hmem2 hx2_1 hx2_n]
    simp

private lemma idealAB_inj {n a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ n)
    (h₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ n) (h : idealAB n a₁ b₁ = idealAB n a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb_eq : b₁ = b₂ := by
    apply le_antisymm
    · by_cases hb10 : b₁ = 0
      · omega
      · have hb11 : 1 ≤ b₁ := Nat.pos_of_ne_zero hb10
        have hmem :
            (chainMk (m := 2) 1 (by decide) (by decide), chainMk b₁ hb11 hb₁) ∈
              idealAB n a₁ b₁ := by
          rw [mem_idealAB_iff h₁]
          exact Or.inl ⟨rfl, le_rfl⟩
        rw [h, mem_idealAB_iff h₂] at hmem
        rcases hmem with ⟨_, hle⟩ | ⟨h21, _⟩
        · exact hle
        · simp at h21
    · by_cases hb20 : b₂ = 0
      · omega
      · have hb21 : 1 ≤ b₂ := Nat.pos_of_ne_zero hb20
        have hmem :
            (chainMk (m := 2) 1 (by decide) (by decide), chainMk b₂ hb21 hb₂) ∈
              idealAB n a₂ b₂ := by
          rw [mem_idealAB_iff h₂]
          exact Or.inl ⟨rfl, le_rfl⟩
        rw [← h, mem_idealAB_iff h₁] at hmem
        rcases hmem with ⟨_, hle⟩ | ⟨h21, _⟩
        · exact hle
        · simp at h21
  have ha_eq : a₁ = a₂ := by
    apply le_antisymm
    · by_cases ha10 : a₁ = 0
      · omega
      · have ha11 : 1 ≤ a₁ := Nat.pos_of_ne_zero ha10
        have hmem :
            (chainMk (m := 2) 2 (by decide) (by decide), chainMk a₁ ha11 (h₁.trans hb₁)) ∈
              idealAB n a₁ b₁ := by
          rw [mem_idealAB_iff h₁]
          exact Or.inr ⟨rfl, le_rfl⟩
        rw [h, mem_idealAB_iff h₂] at hmem
        rcases hmem with ⟨h12, _⟩ | ⟨_, hle⟩
        · simp at h12
        · exact hle
    · by_cases ha20 : a₂ = 0
      · omega
      · have ha21 : 1 ≤ a₂ := Nat.pos_of_ne_zero ha20
        have hmem :
            (chainMk (m := 2) 2 (by decide) (by decide), chainMk a₂ ha21 (h₂.trans hb₂)) ∈
              idealAB n a₂ b₂ := by
          rw [mem_idealAB_iff h₂]
          exact Or.inr ⟨rfl, le_rfl⟩
        rw [← h, mem_idealAB_iff h₁] at hmem
        rcases hmem with ⟨h12, _⟩ | ⟨_, hle⟩
        · simp at h12
        · exact hle
  exact ⟨ha_eq, hb_eq⟩

private lemma idealAB_le_ferrersIdeal_iff {n s a b : ℕ} (hsn : s ≤ n) (hab : a ≤ b)
    (hbn : b ≤ n) : idealAB n a b ≤ ferrersIdeal n s ↔ a ≤ s := by
  constructor
  · intro hle
    by_cases ha0 : a = 0
    · omega
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have hmem :
          (chainMk (m := 2) 2 (by decide) (by decide), chainMk a ha1 (hab.trans hbn)) ∈
            idealAB n a b := by
        rw [mem_idealAB_iff hab]
        exact Or.inr ⟨rfl, le_rfl⟩
      have hmem' := (mem_ferrersIdeal_iff hsn _).mp (hle hmem)
      rcases hmem' with h12 | ⟨_, has⟩
      · simp at h12
      · exact has
  · intro has x hx
    change x ∈ idealAB n a b at hx
    change x ∈ ferrersIdeal n s
    rw [mem_idealAB_iff hab] at hx
    rw [mem_ferrersIdeal_iff hsn]
    rcases hx with ⟨hx1, _⟩ | ⟨hx1, hx2⟩
    · exact Or.inl hx1
    · exact Or.inr ⟨hx1, hx2.trans has⟩

private lemma LPoly_eq_diagF_of_le {k n s : ℕ} (hk : 1 ≤ k) (hsn : s ≤ n) :
    LPoly k n s = diagF k n s := by
  classical
  rw [diagF_eq_antichainPoly]
  rw [antichainPoly_subtype_lowerSet k (ferrersIdeal n s)]
  rw [LPoly_def]
  have hsum_L :
      (∑ a ∈ Finset.Icc 0 s, ∑ b ∈ Finset.Icc a n,
        transferPoly (Chain 2 × Chain n) k (idealAB n a b)) =
        ∑ p ∈ ((Finset.Icc 0 s).sigma (fun a ↦ Finset.Icc a n)).sigma
            (fun p ↦ chainIdeals (Chain 2 × Chain n) k (idealAB n p.1 p.2)),
          X ^ transferWeight p.2 := by
    simp_rw [transferPoly_def]
    rw [Finset.sum_sigma', Finset.sum_sigma']
  rw [hsum_L]
  refine Finset.sum_bij
    (fun p hp ↦ chainToLowerSet k
      ⟨p.2, (mem_chainIdeals.mp (Finset.mem_sigma.mp hp).2).1,
        (mem_chainIdeals.mp (Finset.mem_sigma.mp hp).2).2.1⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, c⟩ hc
    rcases Finset.mem_sigma.mp hc with ⟨hp, hc'⟩
    rcases Finset.mem_sigma.mp hp with ⟨ha, hb⟩
    rw [Finset.mem_Icc] at ha hb
    rcases mem_chainIdeals.mp hc' with ⟨hmono, hc0, hck⟩
    dsimp only at ha hb hmono hc0 hck
    refine Finset.mem_filter.mpr ⟨mem_lowerSetFinset _, ?_⟩
    rw [chainToLowerSet_subset_prod_iff hk ⟨c, hmono, hc0⟩ (ferrersIdeal n s)]
    dsimp only
    rw [hck]
    exact (idealAB_le_ferrersIdeal_iff hsn hb.1 hb.2).mpr ha.2
  · rintro ⟨⟨a₁, b₁⟩, c₁⟩ hc₁ ⟨⟨a₂, b₂⟩, c₂⟩ hc₂ h
    rcases Finset.mem_sigma.mp hc₁ with ⟨hp₁, hc₁'⟩
    rcases Finset.mem_sigma.mp hp₁ with ⟨ha₁, hb₁⟩
    rw [Finset.mem_Icc] at ha₁ hb₁
    rcases mem_chainIdeals.mp hc₁' with ⟨hmono₁, hc0₁, hck₁⟩
    rcases Finset.mem_sigma.mp hc₂ with ⟨hp₂, hc₂'⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨ha₂, hb₂⟩
    rw [Finset.mem_Icc] at ha₂ hb₂
    rcases mem_chainIdeals.mp hc₂' with ⟨hmono₂, hc0₂, hck₂⟩
    dsimp only at ha₁ hb₁ hmono₁ hc0₁ hck₁ ha₂ hb₂ hmono₂ hc0₂ hck₂
    have hc_eq : c₁ = c₂ := by
      have h' :
          (⟨c₁, hmono₁, hc0₁⟩ :
            {c : Fin (k + 1) → LowerSet (Chain 2 × Chain n) // Monotone c ∧ c 0 = ⊥}) =
            ⟨c₂, hmono₂, hc0₂⟩ :=
        (chainLowerSetEquiv (Chain 2 × Chain n) k).injective h
      exact congrArg Subtype.val h'
    have hI : idealAB n a₁ b₁ = idealAB n a₂ b₂ := by
      rw [← hck₁, ← hck₂, hc_eq]
    have hab_eq := idealAB_inj hb₁.1 hb₁.2 hb₂.1 hb₂.2 hI
    refine Sigma.ext ?_ ?_
    · exact Sigma.ext hab_eq.1 (heq_of_eq hab_eq.2)
    · exact heq_of_eq hc_eq
  · intro J hJ
    rw [Finset.mem_filter] at hJ
    let cl := lowerSetToChain k J
    have hle : cl.1 (Fin.last k) ≤ ferrersIdeal n s := by
      rw [← chainToLowerSet_subset_prod_iff hk cl (ferrersIdeal n s),
        chainToLowerSet_right_inv k J]
      exact hJ.2
    obtain ⟨a, b, hab, hbn, hI⟩ := idealAB_eq_of_lowerSet (cl.1 (Fin.last k))
    have has : a ≤ s := (idealAB_le_ferrersIdeal_iff hsn hab hbn).mp (hI ▸ hle)
    refine ⟨⟨⟨a, b⟩, cl.1⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr
        ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, has⟩,
          Finset.mem_Icc.mpr ⟨hab, hbn⟩⟩,
          mem_chainIdeals.mpr (by dsimp only; exact ⟨cl.2.1, cl.2.2, hI⟩)⟩
    · exact chainToLowerSet_right_inv k J
  · rintro ⟨⟨a, b⟩, c⟩ hc
    have hmono := (mem_chainIdeals.mp (Finset.mem_sigma.mp hc).2).1
    have hc0 := (mem_chainIdeals.mp (Finset.mem_sigma.mp hc).2).2.1
    dsimp only
    rw [ncard_maximalAntichain_chainToLowerSet ⟨c, hmono, hc0⟩]

/-- Endpoint identity `\mathcal{L}^k_{n,s}(x) = f^k_{n,s}(x)` for `k ≥ 1` and `s ≤ n`. -/
theorem LPoly_eq_diagF {k n s : ℕ} (hk : 1 ≤ k) (hs : s ≤ n) :
    LPoly k n s = diagF k n s :=
  LPoly_eq_diagF_of_le hk hs

/-- Endpoint identity `\mathcal{R}^k_{n,s}(x) = f^k_{n,s+1}(x) - f^k_{n,s}(x)` for `n, k ≥ 1`
and `0 ≤ s ≤ n - 1`. -/
theorem RPoly_eq_diagF_sub {k n s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : s ≤ n - 1) :
    RPoly k n s = diagF k n (s + 1) - diagF k n s := by
  rw [← LPoly_eq_diagF_of_le hk (by omega : s + 1 ≤ n),
    ← LPoly_eq_diagF_of_le hk (by omega : s ≤ n), LPoly_def, LPoly_def, RPoly_def]
  have hIcc : Finset.Icc 0 (s + 1) = insert (s + 1) (Finset.Icc 0 s) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : s + 1 ∉ Finset.Icc 0 s := by simp
  rw [hIcc, Finset.sum_insert hnot, add_sub_cancel_right]

/-- Combined endpoint identities for `\mathcal{L}^k_{n,s}` and `\mathcal{R}^k_{n,s}` when
`n, k ≥ 1` and `0 ≤ s ≤ n - 1`. -/
theorem endpoint_identities {k n s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : s ≤ n - 1) :
    LPoly k n s = diagF k n s ∧ RPoly k n s = diagF k n (s + 1) - diagF k n s :=
  ⟨LPoly_eq_diagF hk (by omega), RPoly_eq_diagF_sub hn hk hs⟩

private lemma coeff_transferPoly_nonneg (Q : Type*) [PartialOrder Q] [Fintype Q]
    (k : ℕ) (I : LowerSet Q) (q : ℕ) : 0 ≤ (transferPoly Q k I).coeff q := by
  rw [transferPoly_def, finsetSum_coeff]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  rw [coeff_X_pow]
  split_ifs <;> norm_num

/-- Every coefficient of `\mathcal{L}^k_{n,s}(x)` is nonnegative. -/
theorem coeff_LPoly_nonneg (k n s q : ℕ) : 0 ≤ (LPoly k n s).coeff q := by
  rw [LPoly_def, finsetSum_coeff]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  rw [finsetSum_coeff]
  exact Finset.sum_nonneg fun b _ ↦ coeff_transferPoly_nonneg _ _ _ _

/-- Every coefficient of `\mathcal{R}^k_{n,s}(x)` is nonnegative. -/
theorem coeff_RPoly_nonneg (k n s q : ℕ) : 0 ≤ (RPoly k n s).coeff q := by
  rw [RPoly_def, finsetSum_coeff]
  exact Finset.sum_nonneg fun b _ ↦ coeff_transferPoly_nonneg _ _ _ _

private lemma coeff_antichainPoly_one (P : Type*) [PartialOrder P] [Fintype P] :
    (antichainPoly P).coeff 1 = (Fintype.card P : ℝ) := by
  classical
  rw [coeff_antichainPoly]
  congr 1
  have hbij :
      (antichainFinset P).filter (fun A : Order.Antichain P ↦ (A : Set P).ncard = 1) =
        Finset.univ.image Order.Antichain.singleton := by
    ext A
    simp only [Finset.mem_filter, mem_antichainFinset, true_and, Finset.mem_image,
      Finset.mem_univ]
    constructor
    · intro h1
      obtain ⟨x, hx⟩ := (Set.ncard_eq_one (s := (A : Set P))).mp h1
      refine ⟨x, SetLike.coe_injective ?_⟩
      rw [hx, Order.Antichain.coe_singleton]
    · rintro ⟨x, rfl⟩
      simp
  rw [hbij, Finset.card_image_of_injective _ Order.Antichain.singleton_injective,
    Finset.card_univ]

/-- The linear coefficient of `\mathcal{R}^k_{n,s}(x)` equals `k` for `n, k ≥ 1` and
`0 ≤ s ≤ n - 1`. -/
theorem coeff_one_RPoly {k n s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : s ≤ n - 1) :
    (RPoly k n s).coeff 1 = (k : ℝ) := by
  classical
  rw [RPoly_eq_diagF_sub hn hk hs, coeff_sub, diagF_eq_antichainPoly, diagF_eq_antichainPoly,
    coeff_antichainPoly_one, coeff_antichainPoly_one]
  let E : Finset (Chain k × (Chain 2 × Chain n)) :=
    Finset.univ.filter fun x ↦ x.2 ∈ ferrersIdeal n (s + 1)
  let F : Finset (Chain k × (Chain 2 × Chain n)) :=
    Finset.univ.filter fun x ↦ x.2 ∈ ferrersIdeal n s
  have hFE : F ⊆ E := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hx' : x.2 ∈ ferrersIdeal n s := hx.2
    change x.2 ∈ ferrersIdeal n (s + 1)
    rw [mem_ferrersIdeal_iff (by omega : s + 1 ≤ n)]
    rw [mem_ferrersIdeal_iff (by omega : s ≤ n)] at hx'
    rcases hx' with h1 | ⟨h2, hle⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h2, Nat.le_succ_of_le hle⟩
  have hcardE : Fintype.card (FerrersPoset k n (s + 1)) = E.card := by
    rw [← Fintype.card_coe E]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcardF : Fintype.card (FerrersPoset k n s) = F.card := by
    rw [← Fintype.card_coe F]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hdiff : E \ F =
      Finset.univ.image (fun p : Chain k ↦
        (p, (chainMk 2 (by decide) (by decide), chainMk (s + 1) (by omega) (by omega)))) := by
    ext ⟨p, q1, q2⟩
    simp only [E, F, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    have hiff1 := mem_ferrersIdeal_iff (by omega : s + 1 ≤ n) (q1, q2)
    have hiff2 := mem_ferrersIdeal_iff (by omega : s ≤ n) (q1, q2)
    dsimp only at hiff1 hiff2
    constructor
    · rintro ⟨hq, hnot⟩
      rw [hiff1] at hq
      rw [hiff2] at hnot
      rcases hq with h1 | ⟨h2, hle⟩
      · exact False.elim (hnot (Or.inl h1))
      · have hq2 : q2.1 = s + 1 := by
          have : ¬ q2.1 ≤ s := fun hle' ↦ hnot (Or.inr ⟨h2, hle'⟩)
          omega
        refine ⟨p, Prod.ext rfl (Prod.ext (Subtype.ext h2.symm) (Subtype.ext hq2.symm))⟩
    · rintro ⟨p', hp'⟩
      have hq1 : q1.1 = 2 := by
        have := congrArg (fun x : Chain k × Chain 2 × Chain n ↦ x.2.1.1) hp'
        simpa using this.symm
      have hq2 : q2.1 = s + 1 := by
        have := congrArg (fun x : Chain k × Chain 2 × Chain n ↦ x.2.2.1) hp'
        simpa using this.symm
      rw [hiff1, hiff2]
      refine ⟨Or.inr ⟨hq1, le_of_eq hq2⟩, ?_⟩
      rintro (h1 | ⟨_, hle⟩) <;> omega
  have hcard_diff : (E \ F).card = k := by
    rw [hdiff, Finset.card_image_of_injective]
    · simp
    · intro p₁ p₂ h
      exact congrArg Prod.fst h
  have hnat : (E.card : ℝ) - (F.card : ℝ) = ((E.card - F.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Finset.card_le_card hFE)]
  rw [hcardE, hcardF, hnat, ← Finset.card_sdiff_of_subset hFE, hcard_diff]

end Papers.arxiv_2609_25717
