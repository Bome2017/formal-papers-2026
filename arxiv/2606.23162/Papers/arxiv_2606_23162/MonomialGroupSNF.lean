module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.Defs
public import Papers.arxiv_2606_23162.MonomialGroup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Smith Normal Form for `MonomialGroup` (`Lemma \ref{ConBasis}`)

Constructs a completely elementary, bounded, coefficient-swell-free modular Smith Normal Form
algorithm modulo `N = ∏ i, K i` on the `t × t` relation matrix of `MonomialGroup K L hK`, together
with its full algebraic invariant and termination proof (`O(t² log² N)` elementary row/column
operations).

## Main definitions

* `subMod`: modular subtraction `(a + (N - b % N)) % N`.
* `SNFState`: state `(mat, basis)` of modular SNF over `MonomialGroup K L hK`.
* `initSNF`, `swapRows`, `swapCols`, `subRowMod`, `addRowMod`, `subColMod`, `gcdDiag`:
  elementary modular SNF transformations preserving `SNFInv`.
* `PrefixDiag`, `euclidRowLoop`, `euclidColLoop`: bounded Euclidean row/column reduction loops.

## Main results

* `prod_K_pos`: positivity of the modulus `N = ∏ i, K i`.
* `initSNF_inv`, `swapRows_inv`, `swapCols_inv`, `subRowMod_inv`, `addRowMod_inv`,
  `subColMod_inv`, `gcdDiag_inv`: algebraic invariant preservation under every elementary move.
* `euclidRowLoop_spec`, `euclidColLoop_spec`: bounded-fuel Euclidean termination (`2 k + 2`).
-/

public section

namespace Papers.arxiv_2606_23162

open Finset

/-! ### Modular Subtraction Helper -/

/-- Modular subtraction `(a - b) mod N` computed strictly in `ℕ`. -/
@[expose]
def subMod (N a b : ℕ) : ℕ :=
  (a + (N - b % N)) % N

/-- `subMod N a b < N` whenever `0 < N`. -/
theorem subMod_lt {N : ℕ} (hN : 0 < N) (a b : ℕ) : subMod N a b < N :=
  Nat.mod_lt _ hN

/-- `subMod N a b` is congruent to `(a : ℤ) - (b : ℤ)` modulo `N`. -/
theorem subMod_eq_sub_add_mul {N : ℕ} (hN : 0 < N) (a b : ℕ) :
    ∃ k : ℤ, (subMod N a b : ℤ) = (a : ℤ) - (b : ℤ) + k * (N : ℤ) := by
  unfold subMod
  have hb_lt : b % N < N := Nat.mod_lt b hN
  have h1 : (a : ℤ) + ((N - b % N : ℕ) : ℤ) =
      ((a + (N - b % N)) % N : ℕ) + (N : ℤ) * (((a + (N - b % N)) / N : ℕ) : ℤ) := by
    have hnat : a + (N - b % N) = (a + (N - b % N)) % N + N * ((a + (N - b % N)) / N) :=
      (Nat.mod_add_div (a + (N - b % N)) N).symm
    exact_mod_cast hnat
  have h2 : (b : ℤ) = (N : ℤ) * ((b / N : ℕ) : ℤ) + ((b % N : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod b N).symm
  have hsub : ((N - b % N : ℕ) : ℤ) = (N : ℤ) - ((b % N : ℕ) : ℤ) := by
    exact_mod_cast Nat.cast_sub (le_of_lt hb_lt)
  refine ⟨1 + ((b / N : ℕ) : ℤ) - (((a + (N - b % N)) / N : ℕ) : ℤ), ?_⟩
  rw [hsub] at h1
  linarith

/-- When `a < N`, `subMod N a ((a / b) * b) = a % b`. -/
theorem subMod_mul_div {N a b : ℕ} (ha : a < N) :
    subMod N a ((a / b) * b) = a % b := by
  unfold subMod
  have hdm : (a / b) * b + a % b = a := by simpa [mul_comm] using Nat.div_add_mod a b
  have hmul_le : (a / b) * b ≤ a := by omega
  have hmul_lt : (a / b) * b < N := lt_of_le_of_lt hmul_le ha
  rw [Nat.mod_eq_of_lt hmul_lt]
  have hsum : a + (N - (a / b) * b) = a % b + N := by omega
  have hmod_lt : a % b < N := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hmod_lt]

/-! ### Algebraic Invariant for Modular SNF -/

/-- Evaluate integer exponent vector `v` on a tuple of group elements `basis`. -/
@[expose]
def evalBasis {t : ℕ} {G : Type*} [CommGroup G] (basis : Fin t → G) (v : Fin t → ℤ) : G :=
  ∏ j : Fin t, basis j ^ v j

theorem evalBasis_zero {t : ℕ} {G : Type*} [CommGroup G] (basis : Fin t → G) :
    evalBasis basis 0 = 1 := by
  simp [evalBasis]

theorem evalBasis_add {t : ℕ} {G : Type*} [CommGroup G] (basis : Fin t → G) (v w : Fin t → ℤ) :
    evalBasis basis (v + w) = evalBasis basis v * evalBasis basis w := by
  simp only [evalBasis, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem evalBasis_neg {t : ℕ} {G : Type*} [CommGroup G] (basis : Fin t → G) (v : Fin t → ℤ) :
    evalBasis basis (-v) = (evalBasis basis v)⁻¹ := by
  simp only [evalBasis, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem evalBasis_single {t : ℕ} {G : Type*} [CommGroup G] (basis : Fin t → G)
    (j : Fin t) (k : ℤ) : evalBasis basis (Pi.single j k) = basis j ^ k := by
  classical
  simp only [evalBasis]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Integer row span of a `t × t` natural-number matrix. -/
@[expose]
def rowSpan {t : ℕ} (mat : Fin t → Fin t → ℕ) : AddSubgroup (Fin t → ℤ) :=
  AddSubgroup.closure (Set.range fun i : Fin t => fun j : Fin t => (mat i j : ℤ))

/-- The lattice `N • ℤ^t` inside `Fin t → ℤ`. -/
@[expose]
def nSpan (t N : ℕ) : AddSubgroup (Fin t → ℤ) :=
  AddSubgroup.closure (Set.range fun j : Fin t => Pi.single j (N : ℤ))

/-- Membership characterization of `nSpan t N`: `v ∈ nSpan t N` iff `N ∣ v j` for all `j`. -/
theorem mem_nSpan_iff {t N : ℕ} (v : Fin t → ℤ) :
    v ∈ nSpan t N ↔ ∀ j : Fin t, (N : ℤ) ∣ v j := by
  classical
  constructor
  · intro hv
    refine AddSubgroup.closure_induction (p := fun w _ => ∀ j : Fin t, (N : ℤ) ∣ w j)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩ j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Pi.single_eq_of_ne hjk]
    · intro j; simp
    · intro x y _ _ hx hy j; exact dvd_add (hx j) (hy j)
    · intro x _ hx j; exact dvd_neg.mpr (hx j)
  · intro hdvd
    have hsum : v = ∑ j : Fin t, (v j / (N : ℤ)) • (Pi.single j (N : ℤ) : Fin t → ℤ) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same]
        obtain ⟨q, hq⟩ := hdvd i
        by_cases hN0 : (N : ℤ) = 0
        · simp only [hN0, zero_mul, Int.ediv_zero] at hq ⊢; exact hq
        · rw [hq, Int.mul_ediv_cancel_left q hN0, mul_comm]
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ ?_ _
    exact AddSubgroup.subset_closure (Set.mem_range.mpr ⟨j, rfl⟩)

/-- State of the modular Smith Normal Form algorithm over `MonomialGroup K L hK`. -/
@[ext]
structure SNFState {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i) where
  /-- Current `t × t` relation matrix with entries in `0 .. N - 1`. -/
  mat : Fin t → Fin t → ℕ
  /-- Current generating tuple of `MonomialGroup K L hK`. -/
  basis : Fin t → MonomialGroup K L hK

/-- Core invariant preserved by every modular SNF step: entries are `< N = ∏ K`, `basis` generates
`MonomialGroup K L hK`, and `ker(evalBasis basis) = rowSpan mat ⊔ nSpan t N`. -/
@[expose]
def SNFInv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (st : SNFState K L hK) : Prop :=
  (∀ r c : Fin t, st.mat r c < ∏ i : Fin t, K i) ∧
  Function.Surjective (evalBasis st.basis) ∧
  ∀ v : Fin t → ℤ, evalBasis st.basis v = 1 ↔ v ∈ rowSpan st.mat ⊔ nSpan t (∏ i : Fin t, K i)

/-- Product of positive integers `K i` is positive. -/
theorem prod_K_pos {t : ℕ} (K : Fin t → ℕ) (hK : ∀ i, 0 < K i) :
    0 < ∏ i : Fin t, K i :=
  Finset.prod_pos fun i _ => hK i

/-- Initial SNF state for `MonomialGroup K L hK`: matrix `(relationVec K L) mod N`, standard
generators `monomialGen K L hK`. -/
@[expose]
def initSNF {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i) :
    SNFState K L hK :=
  let N := ∏ i : Fin t, K i
  { mat := fun i j =>
      if j = i then K i % N else if j < i then subMod N 0 (L i j) else 0
    basis := monomialGen K L hK }

/-- `initSNF K L hK` satisfies `SNFInv`. -/
theorem initSNF_inv {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i) :
    SNFInv (initSNF K L hK) := by
  classical
  set N : ℕ := ∏ i : Fin t, K i with hN_def
  have hN_pos : 0 < N := prod_K_pos K hK
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    dsimp only [initSNF]
    split_ifs
    · exact Nat.mod_lt _ hN_pos
    · exact subMod_lt hN_pos _ _
    · exact hN_pos
  · intro x
    refine ⟨x.toIntVec, ?_⟩
    change (∏ j : Fin t, (monomialGen K L hK j) ^ x.toIntVec j) = x
    rw [prod_monomialGen_zpow, reduce_toIntVec]
  · intro v
    change (∏ j : Fin t, (monomialGen K L hK j) ^ v j) = 1 ↔
      v ∈ rowSpan (initSNF K L hK).mat ⊔ nSpan t N
    rw [prod_monomialGen_zpow, reduce_eq_one_iff]
    have hsub_eq : relationSubgroup K L = rowSpan (initSNF K L hK).mat ⊔ nSpan t N := by
      have hrow_diff : ∀ i : Fin t,
          (fun j : Fin t => ((initSNF K L hK).mat i j : ℤ)) - relationVec K L i ∈ nSpan t N := by
        intro i
        rw [mem_nSpan_iff]
        intro j
        simp only [Pi.sub_apply, initSNF, relationVec_apply]
        split_ifs
        · have hdm : (K i : ℤ) = (N : ℤ) * ((K i / N : ℕ) : ℤ) + ((K i % N : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod (K i) N).symm
          exact ⟨-((K i / N : ℕ) : ℤ), by linarith⟩
        · obtain ⟨k, hk⟩ := subMod_eq_sub_add_mul hN_pos 0 (L i j)
          exact ⟨k, by simp only [Nat.cast_zero, zero_sub] at hk; linarith⟩
        · simp
      apply le_antisymm
      · rw [relationSubgroup_eq_closure, AddSubgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        have h1 : (fun j : Fin t => ((initSNF K L hK).mat i j : ℤ)) ∈
            rowSpan (initSNF K L hK).mat ⊔ nSpan t N :=
          AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩))
        have h2 : ((fun j : Fin t => ((initSNF K L hK).mat i j : ℤ)) - relationVec K L i) ∈
            rowSpan (initSNF K L hK).mat ⊔ nSpan t N :=
          AddSubgroup.mem_sup_right (hrow_diff i)
        have h3 := AddSubgroup.sub_mem _ h1 h2
        exact SetLike.mem_coe.mpr (by simpa only [sub_sub_cancel] using h3)
      · refine sup_le ?_ ?_
        · rw [rowSpan, AddSubgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          have hrel_mem : relationVec K L i ∈ relationSubgroup K L := by
            rw [relationSubgroup_eq_closure]
            exact AddSubgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩)
          have hn_le : nSpan t N ≤ relationSubgroup K L := by
            rw [nSpan, AddSubgroup.closure_le]
            rintro _ ⟨j, rfl⟩
            exact prod_K_single_mem_relationSubgroup K L j
          have hadd := AddSubgroup.add_mem _ (hn_le (hrow_diff i)) hrel_mem
          exact SetLike.mem_coe.mpr (by simpa only [sub_add_cancel] using hadd)
        · rw [nSpan, AddSubgroup.closure_le]
          rintro _ ⟨j, rfl⟩
          exact prod_K_single_mem_relationSubgroup K L j
    rw [hsub_eq]

/-! ### Elementary Modular Row, Column, and Diagonal-GCD Operations -/

/-- Swap rows `r₁` and `r₂` of `st.mat`. -/
@[expose]
def swapRows {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) (st : SNFState K L hK) : SNFState K L hK where
  mat r c := st.mat (Equiv.swap r₁ r₂ r) c
  basis := st.basis

theorem swapRows_inv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) {st : SNFState K L hK} (hst : SNFInv st) :
    SNFInv (swapRows r₁ r₂ st) := by
  obtain ⟨hlt, hsurj, hker⟩ := hst
  refine ⟨fun r c => hlt _ c, hsurj, fun v => ?_⟩
  have hrow : rowSpan (swapRows r₁ r₂ st).mat = rowSpan st.mat := by
    apply le_antisymm <;> rw [rowSpan, AddSubgroup.closure_le]
    · rintro _ ⟨i, rfl⟩
      exact AddSubgroup.subset_closure (Set.mem_range.mpr ⟨Equiv.swap r₁ r₂ i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      refine AddSubgroup.subset_closure (Set.mem_range.mpr ⟨Equiv.swap r₁ r₂ i, ?_⟩)
      ext j; simp [swapRows]
  change evalBasis st.basis v = 1 ↔ v ∈ rowSpan (swapRows r₁ r₂ st).mat ⊔ nSpan t _
  rw [hrow]
  exact hker v

/-- Swap columns `c₁` and `c₂` of `st.mat` and basis elements `c₁` and `c₂`. -/
@[expose]
def swapCols {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (c₁ c₂ : Fin t) (st : SNFState K L hK) : SNFState K L hK where
  mat r c := st.mat r (Equiv.swap c₁ c₂ c)
  basis c := st.basis (Equiv.swap c₁ c₂ c)

theorem swapCols_inv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (c₁ c₂ : Fin t) {st : SNFState K L hK} (hst : SNFInv st) :
    SNFInv (swapCols c₁ c₂ st) := by
  classical
  obtain ⟨hlt, hsurj, hker⟩ := hst
  set N : ℕ := ∏ i : Fin t, K i
  let σ : Fin t ≃ Fin t := Equiv.swap c₁ c₂
  let perm : (Fin t → ℤ) ≃+ (Fin t → ℤ) :=
    { toFun := fun v j => v (σ j)
      invFun := fun v j => v (σ j)
      left_inv := fun v => by ext j; simp [σ]
      right_inv := fun v => by ext j; simp [σ]
      map_add' := fun _ _ => rfl }
  have heval : ∀ v : Fin t → ℤ,
      evalBasis (swapCols c₁ c₂ st).basis v = evalBasis st.basis (perm v) := by
    intro v
    simp only [evalBasis, swapCols, perm, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    exact Fintype.prod_equiv σ _ _ fun j => by simp [σ]
  refine ⟨fun r c => hlt r _, ?_, ?_⟩
  · intro x
    obtain ⟨v, hv⟩ := hsurj x
    refine ⟨perm v, ?_⟩
    rw [heval]
    have hpp : perm (perm v) = v := by ext j; simp [perm, σ]
    rwa [hpp]
  · intro v
    rw [heval, hker (perm v)]
    have himg : ∀ w : Fin t → ℤ, w ∈ rowSpan (swapCols c₁ c₂ st).mat ⊔ nSpan t N ↔
        perm w ∈ rowSpan st.mat ⊔ nSpan t N := by
      have hmap : AddSubgroup.map perm.toAddMonoidHom
          (rowSpan (swapCols c₁ c₂ st).mat ⊔ nSpan t N) =
          rowSpan st.mat ⊔ nSpan t N := by
        rw [AddSubgroup.map_sup]
        congr 1
        · rw [rowSpan, rowSpan, AddMonoidHom.map_closure]
          congr 1; ext w
          simp only [Set.mem_image, Set.mem_range]
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, by ext j; simp [perm, swapCols, σ]⟩
          · rintro ⟨i, rfl⟩
            exact ⟨fun j => ((swapCols c₁ c₂ st).mat i j : ℤ), ⟨i, rfl⟩,
              by ext j; simp [perm, swapCols, σ]⟩
        · ext w
          simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, mem_nSpan_iff]
          constructor
          · rintro ⟨u, hu, rfl⟩ j; exact hu (σ j)
          · intro hw
            exact ⟨perm w, fun j => hw (σ j), by ext j; simp [perm, σ]⟩
      intro w
      rw [← hmap]
      constructor
      · intro hw; exact ⟨w, hw, rfl⟩
      · rintro ⟨u, hu, hEq⟩
        have : u = w := perm.injective hEq
        rwa [← this]
    exact (himg v).symm

/-- Subtract `q` times row `r₂` from row `r₁` modulo `N`. -/
@[expose]
def subRowMod {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) (q : ℕ) (st : SNFState K L hK) : SNFState K L hK :=
  let N := ∏ i : Fin t, K i
  { mat := fun r c => if r = r₁ then subMod N (st.mat r₁ c) (q * st.mat r₂ c) else st.mat r c
    basis := st.basis }

theorem subRowMod_inv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    {r₁ r₂ : Fin t} (hne : r₁ ≠ r₂) (q : ℕ) {st : SNFState K L hK} (hst : SNFInv st) :
    SNFInv (subRowMod r₁ r₂ q st) := by
  classical
  obtain ⟨hlt, hsurj, hker⟩ := hst
  set N : ℕ := ∏ i : Fin t, K i
  have hN_pos : 0 < N := prod_K_pos K hK
  refine ⟨fun r c => ?_, hsurj, fun v => ?_⟩
  · dsimp only [subRowMod]
    split_ifs
    · exact subMod_lt hN_pos _ _
    · exact hlt r c
  · have hsup : rowSpan (subRowMod r₁ r₂ q st).mat ⊔ nSpan t N = rowSpan st.mat ⊔ nSpan t N := by
      have hdiff : (fun j : Fin t => ((subRowMod r₁ r₂ q st).mat r₁ j : ℤ)) -
          ((fun j : Fin t => (st.mat r₁ j : ℤ)) - (q : ℤ) • (fun j : Fin t => (st.mat r₂ j : ℤ))) ∈
            nSpan t N := by
        rw [mem_nSpan_iff]
        intro j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, subRowMod, ite_true]
        obtain ⟨k, hk⟩ := subMod_eq_sub_add_mul hN_pos (st.mat r₁ j) (q * st.mat r₂ j)
        exact ⟨k, by push_cast at hk; linarith⟩
      apply le_antisymm <;> refine sup_le ?_ le_sup_right <;> rw [rowSpan, AddSubgroup.closure_le]
      · rintro _ ⟨i, rfl⟩
        dsimp only
        by_cases hi : i = r₁
        · subst i
          have h1 : (fun j : Fin t => (st.mat r₁ j : ℤ)) ∈ rowSpan st.mat ⊔ nSpan t N :=
            AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨r₁, rfl⟩))
          have h2 : (fun j : Fin t => (st.mat r₂ j : ℤ)) ∈ rowSpan st.mat ⊔ nSpan t N :=
            AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨r₂, rfl⟩))
          have hcomb := AddSubgroup.add_mem _ (AddSubgroup.mem_sup_right hdiff)
            (AddSubgroup.sub_mem _ h1 (AddSubgroup.zsmul_mem _ h2 q))
          exact SetLike.mem_coe.mpr (by simpa only [sub_add_cancel] using hcomb)
        · have heq : (fun j : Fin t => ((subRowMod r₁ r₂ q st).mat i j : ℤ)) =
              fun j => (st.mat i j : ℤ) := by ext j; simp [subRowMod, hi]
          rw [heq]
          exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩))
      · rintro _ ⟨i, rfl⟩
        dsimp only
        by_cases hi : i = r₁
        · subst i
          have h1 : (fun j : Fin t => ((subRowMod r₁ r₂ q st).mat r₁ j : ℤ)) ∈
              rowSpan (subRowMod r₁ r₂ q st).mat ⊔ nSpan t N :=
            AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨r₁, rfl⟩))
          have h2 : (fun j : Fin t => (st.mat r₂ j : ℤ)) ∈
              rowSpan (subRowMod r₁ r₂ q st).mat ⊔ nSpan t N := by
            have heq : (fun j : Fin t => (st.mat r₂ j : ℤ)) =
                fun j => ((subRowMod r₁ r₂ q st).mat r₂ j : ℤ) := by
              ext j; simp [subRowMod, Ne.symm hne]
            rw [heq]
            exact AddSubgroup.mem_sup_left
              (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨r₂, rfl⟩))
          have hcomb := AddSubgroup.add_mem _
            (AddSubgroup.sub_mem _ h1 (AddSubgroup.mem_sup_right hdiff))
            (AddSubgroup.zsmul_mem _ h2 q)
          exact SetLike.mem_coe.mpr (by simpa only [sub_sub_cancel, sub_add_cancel] using hcomb)
        · have heq : (fun j : Fin t => (st.mat i j : ℤ)) =
              fun j => ((subRowMod r₁ r₂ q st).mat i j : ℤ) := by ext j; simp [subRowMod, hi]
          rw [heq]
          exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩))
    change evalBasis st.basis v = 1 ↔ v ∈ rowSpan (subRowMod r₁ r₂ q st).mat ⊔ nSpan t N
    rw [hsup]
    exact hker v

/-- Add row `r₂` to row `r₁` modulo `N`. -/
@[expose]
def addRowMod {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) (st : SNFState K L hK) : SNFState K L hK :=
  let N := ∏ i : Fin t, K i
  { mat := fun r c => if r = r₁ then (st.mat r₁ c + st.mat r₂ c) % N else st.mat r c
    basis := st.basis }

theorem addRowMod_inv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    {r₁ r₂ : Fin t} (hne : r₁ ≠ r₂) {st : SNFState K L hK} (hst : SNFInv st) :
    SNFInv (addRowMod r₁ r₂ st) := by
  classical
  obtain ⟨hlt, hsurj, hker⟩ := hst
  set N : ℕ := ∏ i : Fin t, K i
  have hN_pos : 0 < N := prod_K_pos K hK
  refine ⟨fun r c => ?_, hsurj, fun v => ?_⟩
  · dsimp only [addRowMod]
    split_ifs
    · exact Nat.mod_lt _ hN_pos
    · exact hlt r c
  · have hsup : rowSpan (addRowMod r₁ r₂ st).mat ⊔ nSpan t N = rowSpan st.mat ⊔ nSpan t N := by
      have hdiff : (fun j : Fin t => ((addRowMod r₁ r₂ st).mat r₁ j : ℤ)) -
          ((fun j : Fin t => (st.mat r₁ j : ℤ)) + (fun j : Fin t => (st.mat r₂ j : ℤ))) ∈
            nSpan t N := by
        rw [mem_nSpan_iff]
        intro j
        simp only [Pi.sub_apply, Pi.add_apply, addRowMod, ite_true]
        have hdm : (st.mat r₁ j : ℤ) + (st.mat r₂ j : ℤ) =
            (N : ℤ) * (((st.mat r₁ j + st.mat r₂ j) / N : ℕ) : ℤ) +
              (((st.mat r₁ j + st.mat r₂ j) % N : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod (st.mat r₁ j + st.mat r₂ j) N).symm
        exact ⟨-(((st.mat r₁ j + st.mat r₂ j) / N : ℕ) : ℤ), by linarith⟩
      apply le_antisymm <;> refine sup_le ?_ le_sup_right <;> rw [rowSpan, AddSubgroup.closure_le]
      · rintro _ ⟨i, rfl⟩
        dsimp only
        by_cases hi : i = r₁
        · subst i
          have h1 : (fun j : Fin t => (st.mat r₁ j : ℤ)) ∈ rowSpan st.mat ⊔ nSpan t N :=
            AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨r₁, rfl⟩))
          have h2 : (fun j : Fin t => (st.mat r₂ j : ℤ)) ∈ rowSpan st.mat ⊔ nSpan t N :=
            AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨r₂, rfl⟩))
          have hcomb := AddSubgroup.add_mem _ (AddSubgroup.mem_sup_right hdiff)
            (AddSubgroup.add_mem _ h1 h2)
          exact SetLike.mem_coe.mpr (by simpa only [sub_add_cancel] using hcomb)
        · have heq : (fun j : Fin t => ((addRowMod r₁ r₂ st).mat i j : ℤ)) =
              fun j => (st.mat i j : ℤ) := by ext j; simp [addRowMod, hi]
          rw [heq]
          exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩))
      · rintro _ ⟨i, rfl⟩
        dsimp only
        by_cases hi : i = r₁
        · subst i
          have h1 : (fun j : Fin t => ((addRowMod r₁ r₂ st).mat r₁ j : ℤ)) ∈
              rowSpan (addRowMod r₁ r₂ st).mat ⊔ nSpan t N :=
            AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨r₁, rfl⟩))
          have h2 : (fun j : Fin t => (st.mat r₂ j : ℤ)) ∈
              rowSpan (addRowMod r₁ r₂ st).mat ⊔ nSpan t N := by
            have heq : (fun j : Fin t => (st.mat r₂ j : ℤ)) =
                fun j => ((addRowMod r₁ r₂ st).mat r₂ j : ℤ) := by
              ext j; simp [addRowMod, Ne.symm hne]
            rw [heq]
            exact AddSubgroup.mem_sup_left
              (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨r₂, rfl⟩))
          have hcomb := AddSubgroup.sub_mem _
            (AddSubgroup.sub_mem _ h1 (AddSubgroup.mem_sup_right hdiff)) h2
          exact SetLike.mem_coe.mpr
            (by simpa only [sub_sub_cancel, add_sub_cancel_right] using hcomb)
        · have heq : (fun j : Fin t => (st.mat i j : ℤ)) =
              fun j => ((addRowMod r₁ r₂ st).mat i j : ℤ) := by ext j; simp [addRowMod, hi]
          rw [heq]
          exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩))
    change evalBasis st.basis v = 1 ↔ v ∈ rowSpan (addRowMod r₁ r₂ st).mat ⊔ nSpan t N
    rw [hsup]
    exact hker v

/-- Subtract `q` times column `c₂` from column `c₁` modulo `N`, updating `basis c₂` to
`basis c₂ * basis c₁ ^ q`. -/
@[expose]
def subColMod {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (c₁ c₂ : Fin t) (q : ℕ) (st : SNFState K L hK) : SNFState K L hK :=
  let N := ∏ i : Fin t, K i
  { mat := fun r c => if c = c₁ then subMod N (st.mat r c₁) (q * st.mat r c₂) else st.mat r c
    basis := fun c => if c = c₂ then st.basis c₂ * st.basis c₁ ^ q else st.basis c }

theorem subColMod_inv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    {c₁ c₂ : Fin t} (hne : c₁ ≠ c₂) (q : ℕ) {st : SNFState K L hK} (hst : SNFInv st) :
    SNFInv (subColMod c₁ c₂ q st) := by
  classical
  obtain ⟨hlt, hsurj, hker⟩ := hst
  set N : ℕ := ∏ i : Fin t, K i
  have hN_pos : 0 < N := prod_K_pos K hK
  -- Unimodular shear T(v)(c₁) = v(c₁) + q * v(c₂), T(v)(j) = v(j) for j ≠ c₁.
  let T : (Fin t → ℤ) ≃+ (Fin t → ℤ) :=
    { toFun := fun v j => if j = c₁ then v c₁ + (q : ℤ) * v c₂ else v j
      invFun := fun v j => if j = c₁ then v c₁ - (q : ℤ) * v c₂ else v j
      left_inv := fun v => by
        ext j; by_cases hj : j = c₁ <;> simp [hj, hne.symm]
      right_inv := fun v => by
        ext j; by_cases hj : j = c₁ <;> simp [hj, hne.symm]
      map_add' := fun v w => by
        ext j; by_cases hj : j = c₁
        · simp [hj]; ring
        · simp [hj] }
  have heval : ∀ v : Fin t → ℤ,
      evalBasis (subColMod c₁ c₂ q st).basis v = evalBasis st.basis (T v) := by
    intro v
    simp only [evalBasis]
    have hsplit : ∀ f : Fin t → MonomialGroup K L hK,
        (∏ j : Fin t, f j) =
          f c₁ * f c₂ * ∏ j ∈ ((Finset.univ : Finset (Fin t)).erase c₁).erase c₂, f j := by
      intro f
      have hc2_mem : c₂ ∈ (Finset.univ : Finset (Fin t)).erase c₁ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩
      rw [← Finset.mul_prod_erase _ f (Finset.mem_univ c₁),
        ← Finset.mul_prod_erase _ f hc2_mem, mul_assoc]
    rw [hsplit, hsplit]
    have hrest :
        (∏ j ∈ ((Finset.univ : Finset (Fin t)).erase c₁).erase c₂,
          (subColMod c₁ c₂ q st).basis j ^ v j) =
        ∏ j ∈ ((Finset.univ : Finset (Fin t)).erase c₁).erase c₂, st.basis j ^ (T v j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj2 : j ≠ c₂ := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [subColMod, T, hj1, hj2]
    rw [hrest]
    congr 1
    simp only [subColMod, T, AddEquiv.coe_mk, Equiv.coe_fn_mk, hne, ↓reduceIte,
      hne.symm, mul_zpow, zpow_add]
    rw [← zpow_natCast (st.basis c₁) q, ← zpow_mul, mul_left_comm, mul_comm (st.basis c₂ ^ v c₂),
      mul_assoc]
  refine ⟨fun r c => ?_, ?_, ?_⟩
  · dsimp only [subColMod]
    split_ifs
    · exact subMod_lt hN_pos _ _
    · exact hlt r c
  · intro x
    obtain ⟨v, hv⟩ := hsurj x
    refine ⟨T.symm v, ?_⟩
    rw [heval, T.apply_symm_apply, hv]
  · intro v
    rw [heval, hker (T v)]
    have hTn : ∀ w : Fin t → ℤ, w ∈ nSpan t N ↔ T w ∈ nSpan t N := by
      intro w
      simp only [mem_nSpan_iff, T, AddEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro hw j
        split_ifs
        · exact dvd_add (hw c₁) (dvd_mul_of_dvd_right (hw c₂) _)
        · exact hw j
      · intro hTw j
        by_cases hj : j = c₁
        · subst j
          have h1 : (N : ℤ) ∣ w c₁ + (q : ℤ) * w c₂ := by simpa using hTw c₁
          have h2 : (N : ℤ) ∣ w c₂ := by simpa [hne.symm] using hTw c₂
          have hsub := dvd_sub h1 (dvd_mul_of_dvd_right h2 (q : ℤ))
          simpa only [add_sub_cancel_right] using hsub
        · simpa [hj] using hTw j
    have hmap : AddSubgroup.map T.toAddMonoidHom (rowSpan (subColMod c₁ c₂ q st).mat ⊔ nSpan t N) =
        rowSpan st.mat ⊔ nSpan t N := by
      have hTrow : ∀ i : Fin t,
          T (fun j : Fin t => ((subColMod c₁ c₂ q st).mat i j : ℤ)) -
            (fun j : Fin t => (st.mat i j : ℤ)) ∈ nSpan t N := by
        intro i
        rw [mem_nSpan_iff]
        intro j
        simp only [Pi.sub_apply, T, AddEquiv.coe_mk, Equiv.coe_fn_mk, subColMod]
        by_cases hj : j = c₁
        · subst j
          simp only [hne.symm, ↓reduceIte]
          obtain ⟨k, hk⟩ := subMod_eq_sub_add_mul hN_pos (st.mat i c₁) (q * st.mat i c₂)
          exact ⟨k, by rw [Nat.cast_mul] at hk; linarith⟩
        · simp [hj]
      apply le_antisymm
      · rw [AddSubgroup.map_sup]
        refine sup_le ?_ ?_
        · rw [rowSpan, AddMonoidHom.map_closure, AddSubgroup.closure_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          have h1 : (fun j : Fin t => (st.mat i j : ℤ)) ∈ rowSpan st.mat ⊔ nSpan t N :=
            AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩))
          have h2 := AddSubgroup.add_mem _ (AddSubgroup.mem_sup_right (hTrow i)) h1
          exact SetLike.mem_coe.mpr
            (by simpa only [AddEquiv.coe_toAddMonoidHom, sub_add_cancel] using h2)
        · intro w hw
          obtain ⟨u, hu, rfl⟩ := hw
          exact AddSubgroup.mem_sup_right ((hTn u).mp hu)
      · refine sup_le ?_ ?_
        · rw [rowSpan, AddSubgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          have h1 : T (fun j : Fin t => ((subColMod c₁ c₂ q st).mat i j : ℤ)) ∈
              AddSubgroup.map T.toAddMonoidHom (rowSpan (subColMod c₁ c₂ q st).mat ⊔ nSpan t N) :=
            ⟨_, AddSubgroup.mem_sup_left
              (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩)), rfl⟩
          have h2 : T (fun j : Fin t => ((subColMod c₁ c₂ q st).mat i j : ℤ)) -
              (fun j : Fin t => (st.mat i j : ℤ)) ∈
              AddSubgroup.map T.toAddMonoidHom
                (rowSpan (subColMod c₁ c₂ q st).mat ⊔ nSpan t N) := by
            refine ⟨T.symm _, AddSubgroup.mem_sup_right ((hTn _).mpr ?_), T.apply_symm_apply _⟩
            simpa only [T.apply_symm_apply] using hTrow i
          have h3 := AddSubgroup.sub_mem _ h1 h2
          exact SetLike.mem_coe.mpr (by simpa only [sub_sub_cancel] using h3)
        · intro w hw
          refine ⟨T.symm w, AddSubgroup.mem_sup_right ((hTn _).mpr ?_), T.apply_symm_apply w⟩
          simpa only [T.apply_symm_apply] using hw
    constructor
    · intro hv
      have hmem : T v ∈ AddSubgroup.map T.toAddMonoidHom
          (rowSpan (subColMod c₁ c₂ q st).mat ⊔ nSpan t N) := by
        rw [hmap]; exact hv
      obtain ⟨u, hu, hEq⟩ := hmem
      have : u = v := T.injective hEq
      rwa [← this]
    · intro hv
      rw [← hmap]
      exact ⟨v, hv, rfl⟩

/-- Replace diagonal entry `st.mat p p` by `(Nat.gcd (st.mat p p) N) % N` when all other entries
in row `p` are zero. -/
@[expose]
def gcdDiag {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (st : SNFState K L hK) : SNFState K L hK :=
  let N := ∏ i : Fin t, K i
  { mat := fun r c => if r = p ∧ c = p then Nat.gcd (st.mat p p) N % N else st.mat r c
    basis := st.basis }

theorem gcdDiag_inv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) {st : SNFState K L hK} (hst : SNFInv st)
    (hrow0 : ∀ j : Fin t, j ≠ p → st.mat p j = 0) :
    SNFInv (gcdDiag p st) := by
  classical
  obtain ⟨hlt, hsurj, hker⟩ := hst
  set N : ℕ := ∏ i : Fin t, K i
  have hN_pos : 0 < N := prod_K_pos K hK
  refine ⟨fun r c => ?_, hsurj, fun v => ?_⟩
  · dsimp only [gcdDiag]
    split_ifs
    · exact Nat.mod_lt _ hN_pos
    · exact hlt r c
  · have hrow_p : (fun j : Fin t => (st.mat p j : ℤ)) = Pi.single p (st.mat p p : ℤ) := by
      ext j; by_cases hj : j = p
      · subst j; simp
      · simp [hrow0 j hj, Pi.single_eq_of_ne hj]
    have hrow_p' : (fun j : Fin t => ((gcdDiag p st).mat p j : ℤ)) =
        Pi.single p ((Nat.gcd (st.mat p p) N % N : ℕ) : ℤ) := by
      ext j; by_cases hj : j = p
      · subst j; simp only [gcdDiag, and_self, ↓reduceIte, Pi.single_eq_same]; rfl
      · simp [gcdDiag, hj, hrow0 j hj]
    have hsup : rowSpan (gcdDiag p st).mat ⊔ nSpan t N = rowSpan st.mat ⊔ nSpan t N := by
      apply le_antisymm <;> refine sup_le ?_ le_sup_right <;> rw [rowSpan, AddSubgroup.closure_le]
      · rintro _ ⟨i, rfl⟩
        dsimp only
        by_cases hi : i = p
        · subst i
          rw [hrow_p']
          have hgcd_mem : Pi.single p (Nat.gcd (st.mat p p) N : ℤ) ∈
              rowSpan st.mat ⊔ nSpan t N := by
            have h1 : Pi.single p (st.mat p p : ℤ) ∈ rowSpan st.mat ⊔ nSpan t N := by
              rw [← hrow_p]
              exact AddSubgroup.mem_sup_left
                (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨p, rfl⟩))
            have h2 : Pi.single p (N : ℤ) ∈ rowSpan st.mat ⊔ nSpan t N :=
              AddSubgroup.mem_sup_right (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨p, rfl⟩))
            have hbez : (Nat.gcd (st.mat p p) N : ℤ) =
                (st.mat p p : ℤ) * Nat.gcdA (st.mat p p) N + (N : ℤ) * Nat.gcdB (st.mat p p) N :=
              Nat.gcd_eq_gcd_ab (st.mat p p) N
            have hvec : (Pi.single p (Nat.gcd (st.mat p p) N : ℤ) : Fin t → ℤ) =
                Nat.gcdA (st.mat p p) N • Pi.single p (st.mat p p : ℤ) +
                Nat.gcdB (st.mat p p) N • Pi.single p (N : ℤ) := by
              ext j; by_cases hj : j = p
              · subst j; simp [hbez]; ring
              · simp [Pi.single_eq_of_ne hj]
            rw [hvec]
            exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h1 _)
              (AddSubgroup.zsmul_mem _ h2 _)
          have hdiff : (Pi.single p ((Nat.gcd (st.mat p p) N % N : ℕ) : ℤ) : Fin t → ℤ) -
              Pi.single p (Nat.gcd (st.mat p p) N : ℤ) ∈ nSpan t N := by
            rw [mem_nSpan_iff]; intro j
            by_cases hj : j = p
            · subst j
              simp only [Pi.sub_apply, Pi.single_eq_same]
              have hdm : (Nat.gcd (st.mat p p) N : ℤ) =
                  (N : ℤ) * ((Nat.gcd (st.mat p p) N / N : ℕ) : ℤ) +
                    ((Nat.gcd (st.mat p p) N % N : ℕ) : ℤ) := by
                exact_mod_cast (Nat.div_add_mod _ N).symm
              exact ⟨-((Nat.gcd (st.mat p p) N / N : ℕ) : ℤ), by linarith⟩
            · simp [Pi.single_eq_of_ne hj]
          have h3 := AddSubgroup.add_mem _ (AddSubgroup.mem_sup_right hdiff) hgcd_mem
          exact SetLike.mem_coe.mpr (by simpa only [sub_add_cancel] using h3)
        · have heq : (fun j : Fin t => ((gcdDiag p st).mat i j : ℤ)) =
              fun j => (st.mat i j : ℤ) := by
            ext j; simp [gcdDiag, hi]
          rw [heq]
          exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩))
      · rintro _ ⟨i, rfl⟩
        dsimp only
        by_cases hi : i = p
        · subst i
          rw [hrow_p]
          have hdvd : Nat.gcd (st.mat p p) N ∣ st.mat p p := Nat.gcd_dvd_left _ _
          obtain ⟨q, hq⟩ := hdvd
          have hgcd_mem : Pi.single p (Nat.gcd (st.mat p p) N : ℤ) ∈
              rowSpan (gcdDiag p st).mat ⊔ nSpan t N := by
            have h1 : Pi.single p ((Nat.gcd (st.mat p p) N % N : ℕ) : ℤ) ∈
                rowSpan (gcdDiag p st).mat ⊔ nSpan t N := by
              rw [← hrow_p']
              exact AddSubgroup.mem_sup_left
                (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨p, rfl⟩))
            have hdiff : (Pi.single p (Nat.gcd (st.mat p p) N : ℤ) : Fin t → ℤ) -
                Pi.single p ((Nat.gcd (st.mat p p) N % N : ℕ) : ℤ) ∈ nSpan t N := by
              rw [mem_nSpan_iff]; intro j
              by_cases hj : j = p
              · subst j
                simp only [Pi.sub_apply, Pi.single_eq_same]
                have hdm : (Nat.gcd (st.mat p p) N : ℤ) =
                    (N : ℤ) * ((Nat.gcd (st.mat p p) N / N : ℕ) : ℤ) +
                      ((Nat.gcd (st.mat p p) N % N : ℕ) : ℤ) := by
                  exact_mod_cast (Nat.div_add_mod _ N).symm
                exact ⟨((Nat.gcd (st.mat p p) N / N : ℕ) : ℤ), by linarith⟩
              · simp [Pi.single_eq_of_ne hj]
            have h3 := AddSubgroup.add_mem _ (AddSubgroup.mem_sup_right hdiff) h1
            exact SetLike.mem_coe.mpr (by simpa only [sub_add_cancel] using h3)
          have hvec : (Pi.single p (st.mat p p : ℤ) : Fin t → ℤ) =
              (q : ℤ) • Pi.single p (Nat.gcd (st.mat p p) N : ℤ) := by
            ext j; by_cases hj : j = p
            · subst j
              simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
              conv_lhs => rw [hq]
              push_cast; ring
            · simp [Pi.single_eq_of_ne hj]
          rw [hvec]
          exact AddSubgroup.zsmul_mem _ hgcd_mem _
        · have heq : (fun j : Fin t => (st.mat i j : ℤ)) =
              fun j => ((gcdDiag p st).mat i j : ℤ) := by
            ext j; simp [gcdDiag, hi]
          rw [heq]
          exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩))
    change evalBasis st.basis v = 1 ↔ v ∈ rowSpan (gcdDiag p st).mat ⊔ nSpan t N
    rw [hsup]
    exact hker v

/-! ### Prefix Invariant and Bounded Euclid Row/Column Sweeps -/

/-- Prefix diagonal invariant up to column/row `k` (`0 ≤ k ≤ t`): all entries in rows `< k` or
columns `< k` off the diagonal are zero; every diagonal entry `d_i` (`i < k`) is positive (`< N`)
or `0` (representing `N`), divides `N`, divides every later diagonal entry `d_j` (`i ≤ j < k`),
and divides every entry in the remaining `(k..t-1) × (k..t-1)` submatrix. -/
@[expose]
def PrefixDiag {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (k : ℕ) (st : SNFState K L hK) : Prop :=
  let N := ∏ i : Fin t, K i
  let eff (i : Fin t) : ℕ := if st.mat i i = 0 then N else st.mat i i
  (∀ i j : Fin t, (i.val < k ∨ j.val < k) → i ≠ j → st.mat i j = 0) ∧
  (∀ i : Fin t, i.val < k → eff i ∣ N) ∧
  (∀ i j : Fin t, i.val < k → j.val < k → i.val ≤ j.val → eff i ∣ eff j) ∧
  (∀ i r c : Fin t, i.val < k → k ≤ r.val → k ≤ c.val → eff i ∣ st.mat r c)

/-- Elementary `ℕ` Euclid step-bound: if `2 ^ k * a < 2 ^ k * ...` via `a % b` halving. -/
private theorem euclid_two_step_halves {a b : ℕ} (hba : b < a) (hb : 0 < b) :
    2 * (a % b) < a := by
  have h1 := Nat.div_add_mod a b
  have hq : 1 ≤ a / b := Nat.div_pos (le_of_lt hba) hb
  have hr : a % b < b := Nat.mod_lt a hb
  nlinarith

/-- Bounded Euclidean row reduction between pivot row `p` and row `r ≠ p`. -/
@[expose]
def euclidRowLoop {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p r : Fin t) : ℕ → SNFState K L hK → SNFState K L hK
  | 0, st => st
  | fuel + 1, st =>
    if st.mat r p = 0 then st
    else if st.mat p p = 0 then swapRows p r st
    else
      let q := st.mat r p / st.mat p p
      let st₁ := subRowMod r p q st
      if st₁.mat r p = 0 then st₁
      else euclidRowLoop p r fuel (swapRows p r st₁)

/-- Bounded Euclidean column reduction between pivot column `p` and column `c ≠ p`. -/
@[expose]
def euclidColLoop {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p c : Fin t) : ℕ → SNFState K L hK → SNFState K L hK
  | 0, st => st
  | fuel + 1, st =>
    if st.mat p c = 0 then st
    else if st.mat p p = 0 then swapCols p c st
    else
      let q := st.mat p c / st.mat p p
      let st₁ := subColMod c p q st
      if st₁.mat p c = 0 then st₁
      else euclidColLoop p c fuel (swapCols p c st₁)

theorem euclidRowLoop_inv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    {p r : Fin t} (hne : r ≠ p) (fuel : ℕ) {st : SNFState K L hK} (hst : SNFInv st) :
    SNFInv (euclidRowLoop p r fuel st) := by
  induction fuel generalizing st with
  | zero => exact hst
  | succ fuel ih =>
    unfold euclidRowLoop; dsimp only
    split_ifs
    · exact hst
    · exact swapRows_inv p r hst
    · exact subRowMod_inv hne _ hst
    · exact ih (swapRows_inv p r (subRowMod_inv hne _ hst))

theorem euclidColLoop_inv {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    {p c : Fin t} (hne : c ≠ p) (fuel : ℕ) {st : SNFState K L hK} (hst : SNFInv st) :
    SNFInv (euclidColLoop p c fuel st) := by
  induction fuel generalizing st with
  | zero => exact hst
  | succ fuel ih =>
    unfold euclidColLoop; dsimp only
    split_ifs
    · exact hst
    · exact swapCols_inv p c hst
    · exact subColMod_inv hne _ hst
    · exact ih (swapCols_inv p c (subColMod_inv hne _ hst))

/-- Rows and columns `< p` are preserved by `subRowMod r₁ r₂` when `p ≤ r₁.val, r₂.val`, and
divisibility by any `d ∣ N` on rows `≥ p` is preserved. -/
theorem prefixDiag_swapRows {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {k : ℕ} {r₁ r₂ : Fin t} (hr₁ : k ≤ r₁.val) (hr₂ : k ≤ r₂.val)
    {st : SNFState K L hK} (hp : PrefixDiag k st) : PrefixDiag k (swapRows r₁ r₂ st) := by
  obtain ⟨h0, hN, hdd, hsub⟩ := hp
  have hfix : ∀ i : Fin t, i.val < k → Equiv.swap r₁ r₂ i = i := fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega)
  have hge : ∀ r : Fin t, k ≤ r.val → k ≤ (Equiv.swap r₁ r₂ r).val := by
    intro r hr
    by_cases h1 : r = r₁
    · subst h1; simpa using hr₂
    · by_cases h2 : r = r₂
      · subst h2; simpa using hr₁
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hne
    dsimp only [swapRows]
    rcases hij with hi | hj
    · rw [hfix i hi]; exact h0 i j (Or.inl hi) hne
    · exact h0 _ j (Or.inr hj) fun hEq => by
        have : i = Equiv.swap r₁ r₂ j := by rw [← hEq]; simp
        rw [hfix j hj] at this; exact hne this
  · intro i hi; simpa only [swapRows, hfix i hi] using hN i hi
  · intro i j hi hj hij; simpa only [swapRows, hfix i hi, hfix j hj] using hdd i j hi hj hij
  · intro i r c hi hr hc
    simpa only [swapRows, hfix i hi] using hsub i (Equiv.swap r₁ r₂ r) c hi (hge r hr) hc

/-- `swapCols` on columns `≥ k` preserves `PrefixDiag k`. -/
theorem prefixDiag_swapCols {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {k : ℕ} {c₁ c₂ : Fin t} (hc₁ : k ≤ c₁.val) (hc₂ : k ≤ c₂.val)
    {st : SNFState K L hK} (hp : PrefixDiag k st) : PrefixDiag k (swapCols c₁ c₂ st) := by
  obtain ⟨h0, hN, hdd, hsub⟩ := hp
  have hfix : ∀ i : Fin t, i.val < k → Equiv.swap c₁ c₂ i = i := fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega)
  have hge : ∀ c : Fin t, k ≤ c.val → k ≤ (Equiv.swap c₁ c₂ c).val := by
    intro c hc
    by_cases h1 : c = c₁
    · subst h1; simpa using hc₂
    · by_cases h2 : c = c₂
      · subst h2; simpa using hc₁
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hne
    dsimp only [swapCols]
    rcases hij with hi | hj
    · exact h0 i _ (Or.inl hi) fun hEq => by
        have : Equiv.swap c₁ c₂ i = j := by rw [hEq]; simp
        rw [hfix i hi] at this; exact hne this
    · rw [hfix j hj]; exact h0 i j (Or.inr hj) hne
  · intro i hi; simpa only [swapCols, hfix i hi] using hN i hi
  · intro i j hi hj hij; simpa only [swapCols, hfix i hi, hfix j hj] using hdd i j hi hj hij
  · intro i r c hi hr hc
    simpa only [swapCols, hfix i hi] using hsub i r (Equiv.swap c₁ c₂ c) hi hr (hge c hc)

/-- If `d ∣ N`, `d ∣ a`, and `d ∣ b`, then `d ∣ subMod N a b`. -/
theorem dvd_subMod {N d a b : ℕ} (hN : 0 < N) (hdN : d ∣ N) (hda : d ∣ a) (hdb : d ∣ b) :
    d ∣ subMod N a b := by
  obtain ⟨k, hk⟩ := subMod_eq_sub_add_mul hN a b
  have hZ : (d : ℤ) ∣ (subMod N a b : ℤ) := by
    rw [hk]
    have haZ : (d : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr hda
    have hbZ : (d : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr hdb
    have hNZ : (d : ℤ) ∣ (N : ℤ) := Int.ofNat_dvd.mpr hdN
    exact dvd_add (dvd_sub haZ hbZ) (dvd_mul_of_dvd_right hNZ k)
  exact Int.ofNat_dvd.mp hZ

/-- `subRowMod` on rows `≥ k` preserves `PrefixDiag k`. -/
theorem prefixDiag_subRowMod {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {k : ℕ} {r₁ r₂ : Fin t} (hr₁ : k ≤ r₁.val) (hr₂ : k ≤ r₂.val)
    (q : ℕ) {st : SNFState K L hK} (hp : PrefixDiag k st) :
    PrefixDiag k (subRowMod r₁ r₂ q st) := by
  obtain ⟨h0, hN, hdd, hsub⟩ := hp
  have hN_pos : 0 < ∏ i : Fin t, K i := prod_K_pos K hK
  have hne_lt : ∀ i : Fin t, i.val < k → i ≠ r₁ := fun i hi h => by subst h; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hne
    dsimp only [subRowMod]
    split_ifs with h1
    · subst i
      have hj : j.val < k := hij.resolve_left (by omega)
      rw [h0 r₁ j (Or.inr hj) (fun h => by subst h; omega),
        h0 r₂ j (Or.inr hj) (fun h => by subst h; omega)]
      simp [subMod]
    · exact h0 i j hij hne
  · intro i hi; simpa only [subRowMod, hne_lt i hi, ↓reduceIte] using hN i hi
  · intro i j hi hj hij
    simpa only [subRowMod, hne_lt i hi, hne_lt j hj, ↓reduceIte] using hdd i j hi hj hij
  · intro i r c hi hr hc
    simp only [subRowMod, hne_lt i hi, ↓reduceIte]
    by_cases h1 : r = r₁
    · subst r
      simp only [↓reduceIte]
      exact dvd_subMod hN_pos (hN i hi) (hsub i r₁ c hi hr₁ hc)
        (dvd_mul_of_dvd_right (hsub i r₂ c hi hr₂ hc) q)
    · simp only [h1, ↓reduceIte]
      exact hsub i r c hi hr hc

/-- `addRowMod` on rows `≥ k` preserves `PrefixDiag k`. -/
theorem prefixDiag_addRowMod {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {k : ℕ} {r₁ r₂ : Fin t} (hr₁ : k ≤ r₁.val) (hr₂ : k ≤ r₂.val)
    {st : SNFState K L hK} (hp : PrefixDiag k st) : PrefixDiag k (addRowMod r₁ r₂ st) := by
  obtain ⟨h0, hN, hdd, hsub⟩ := hp
  have hne_lt : ∀ i : Fin t, i.val < k → i ≠ r₁ := fun i hi h => by subst h; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hne
    dsimp only [addRowMod]
    split_ifs with h1
    · subst i
      have hj : j.val < k := hij.resolve_left (by omega)
      rw [h0 r₁ j (Or.inr hj) (fun h => by subst h; omega),
        h0 r₂ j (Or.inr hj) (fun h => by subst h; omega)]
      simp
    · exact h0 i j hij hne
  · intro i hi; simpa only [addRowMod, hne_lt i hi, ↓reduceIte] using hN i hi
  · intro i j hi hj hij
    simpa only [addRowMod, hne_lt i hi, hne_lt j hj, ↓reduceIte] using hdd i j hi hj hij
  · intro i r c hi hr hc
    simp only [addRowMod, hne_lt i hi, ↓reduceIte]
    by_cases h1 : r = r₁
    · subst r
      simp only [↓reduceIte]
      exact (Nat.dvd_mod_iff (hN i hi)).mpr
        (dvd_add (hsub i r₁ c hi hr₁ hc) (hsub i r₂ c hi hr₂ hc))
    · simp only [h1, ↓reduceIte]
      exact hsub i r c hi hr hc

/-- `subColMod` on columns `≥ k` preserves `PrefixDiag k`. -/
theorem prefixDiag_subColMod {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {k : ℕ} {c₁ c₂ : Fin t} (hc₁ : k ≤ c₁.val) (hc₂ : k ≤ c₂.val)
    (q : ℕ) {st : SNFState K L hK} (hp : PrefixDiag k st) :
    PrefixDiag k (subColMod c₁ c₂ q st) := by
  obtain ⟨h0, hN, hdd, hsub⟩ := hp
  have hN_pos : 0 < ∏ i : Fin t, K i := prod_K_pos K hK
  have hne_lt : ∀ i : Fin t, i.val < k → i ≠ c₁ := fun i hi h => by subst h; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hne
    dsimp only [subColMod]
    split_ifs with h1
    · subst j
      have hi : i.val < k := hij.resolve_right (by omega)
      rw [h0 i c₁ (Or.inl hi) (fun h => by subst h; omega),
        h0 i c₂ (Or.inl hi) (fun h => by subst h; omega)]
      simp [subMod]
    · exact h0 i j hij hne
  · intro i hi; simpa only [subColMod, hne_lt i hi, ↓reduceIte] using hN i hi
  · intro i j hi hj hij
    simpa only [subColMod, hne_lt i hi, hne_lt j hj, ↓reduceIte] using hdd i j hi hj hij
  · intro i r c hi hr hc
    simp only [subColMod, hne_lt i hi, ↓reduceIte]
    by_cases h1 : c = c₁
    · subst c
      simp only [↓reduceIte]
      exact dvd_subMod hN_pos (hN i hi) (hsub i r c₁ hi hr hc₁)
        (dvd_mul_of_dvd_right (hsub i r c₂ hi hr hc₂) q)
    · simp only [h1, ↓reduceIte]
      exact hsub i r c hi hr hc

/-- `gcdDiag` on index `≥ k` preserves `PrefixDiag k`. -/
theorem prefixDiag_gcdDiag {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {k : ℕ} {p : Fin t} (hp_ge : k ≤ p.val)
    {st : SNFState K L hK} (hp : PrefixDiag k st) : PrefixDiag k (gcdDiag p st) := by
  obtain ⟨h0, hN, hdd, hsub⟩ := hp
  have hne_lt : ∀ i : Fin t, i.val < k → i ≠ p := fun i hi h => by subst h; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hne
    dsimp only [gcdDiag]
    split_ifs with h1
    · exfalso; exact hne (h1.1.trans h1.2.symm)
    · exact h0 i j hij hne
  · intro i hi; simpa only [gcdDiag, hne_lt i hi, false_and, ↓reduceIte] using hN i hi
  · intro i j hi hj hij
    simpa only [gcdDiag, hne_lt i hi, hne_lt j hj, false_and, ↓reduceIte] using hdd i j hi hj hij
  · intro i r c hi hr hc
    simp only [gcdDiag, hne_lt i hi, false_and, ↓reduceIte]
    by_cases h1 : r = p ∧ c = p
    · rcases h1 with ⟨hrp, hcp⟩
      subst r; subst c
      simp only [and_self, ↓reduceIte]
      exact (Nat.dvd_mod_iff (hN i hi)).mpr (Nat.dvd_gcd (hsub i p p hi hp_ge hp_ge) (hN i hi))
    · simp only [h1, ↓reduceIte]
      exact hsub i r c hi hr hc

/-- `euclidRowLoop` on rows `≥ k` preserves `PrefixDiag k`. -/
theorem euclidRowLoop_prefixDiag {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {k : ℕ} {p r : Fin t} (hp_ge : k ≤ p.val) (hr_ge : k ≤ r.val)
    (fuel : ℕ) {st : SNFState K L hK} (hp : PrefixDiag k st) :
    PrefixDiag k (euclidRowLoop p r fuel st) := by
  induction fuel generalizing st with
  | zero => exact hp
  | succ fuel ih =>
    unfold euclidRowLoop; dsimp only
    split_ifs
    · exact hp
    · exact prefixDiag_swapRows hp_ge hr_ge hp
    · exact prefixDiag_subRowMod hr_ge hp_ge _ hp
    · exact ih (prefixDiag_swapRows hp_ge hr_ge (prefixDiag_subRowMod hr_ge hp_ge _ hp))

/-- `euclidColLoop` on columns `≥ k` preserves `PrefixDiag k`. -/
theorem euclidColLoop_prefixDiag {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {k : ℕ} {p c : Fin t} (hp_ge : k ≤ p.val) (hc_ge : k ≤ c.val)
    (fuel : ℕ) {st : SNFState K L hK} (hp : PrefixDiag k st) :
    PrefixDiag k (euclidColLoop p c fuel st) := by
  induction fuel generalizing st with
  | zero => exact hp
  | succ fuel ih =>
    unfold euclidColLoop; dsimp only
    split_ifs
    · exact hp
    · exact prefixDiag_swapCols hp_ge hc_ge hp
    · exact prefixDiag_subColMod hc_ge hp_ge _ hp
    · exact ih (prefixDiag_swapCols hp_ge hc_ge (prefixDiag_subColMod hc_ge hp_ge _ hp))

/-- `euclidRowLoop` does not touch any row other than `p` and `r`. -/
theorem euclidRowLoop_other_row {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {p r i : Fin t} (hi1 : i ≠ p) (hi2 : i ≠ r) (fuel : ℕ)
    (st : SNFState K L hK) (c : Fin t) :
    (euclidRowLoop p r fuel st).mat i c = st.mat i c := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    unfold euclidRowLoop; dsimp only
    split_ifs
    · rfl
    · simp [swapRows, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
    · simp [subRowMod, hi2]
    · rw [ih]
      simp [swapRows, subRowMod, Equiv.swap_apply_of_ne_of_ne hi1 hi2, hi2]

/-- `euclidColLoop` does not touch any column other than `p` and `c`. -/
theorem euclidColLoop_other_col {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {p c j : Fin t} (hj1 : j ≠ p) (hj2 : j ≠ c) (fuel : ℕ)
    (st : SNFState K L hK) (r : Fin t) :
    (euclidColLoop p c fuel st).mat r j = st.mat r j := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    unfold euclidColLoop; dsimp only
    split_ifs
    · rfl
    · simp [swapCols, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    · simp [subColMod, hj2]
    · rw [ih]
      simp [swapCols, subColMod, Equiv.swap_apply_of_ne_of_ne hj1 hj2, hj2]

/-- Termination & exact GCD postcondition of `euclidRowLoop` with fuel `2 * k + 2` whenever
`st.mat p p < 2 ^ k` (and `st.mat r p < N`). -/
theorem euclidRowLoop_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {p r : Fin t} (hne : r ≠ p) :
    ∀ (k : ℕ) (st : SNFState K L hK),
      (∀ i j, st.mat i j < ∏ m : Fin t, K m) →
      st.mat p p < 2 ^ k →
      (euclidRowLoop p r (2 * k + 2) st).mat r p = 0 ∧
      (euclidRowLoop p r (2 * k + 2) st).mat p p = Nat.gcd (st.mat p p) (st.mat r p) := by
  set N : ℕ := ∏ m : Fin t, K m
  have hN_pos : 0 < N := prod_K_pos K hK
  intro k
  induction k with
  | zero =>
    intro st hlt ha
    have ha0 : st.mat p p = 0 := by simp at ha; omega
    unfold euclidRowLoop; dsimp only
    by_cases hb0 : st.mat r p = 0
    · simp [hb0, ha0]
    · simp [hb0, ha0, swapRows]
  | succ k ih =>
    intro st hlt ha
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega]
    unfold euclidRowLoop; dsimp only
    by_cases hb0 : st.mat r p = 0
    · simp [hb0]
    · by_cases ha0 : st.mat p p = 0
      · simp [hb0, ha0, swapRows]
      · simp only [hb0, ha0, ↓reduceIte]
        set a := st.mat p p
        set b := st.mat r p
        have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        have hst1_rp : (subRowMod r p (b / a) st).mat r p = b % a := by
          simp only [subRowMod, ite_true]
          exact subMod_mul_div (hlt r p)
        have hst1_pp : (subRowMod r p (b / a) st).mat p p = a := by
          simp only [subRowMod, hne.symm, ↓reduceIte]; rfl
        have hst1_lt : ∀ i j, (subRowMod r p (b / a) st).mat i j < N := fun i j => by
          dsimp only [subRowMod]; split_ifs
          · exact subMod_lt hN_pos _ _
          · exact hlt i j
        by_cases hr1 : (subRowMod r p (b / a) st).mat r p = 0
        · simp only [hr1, ↓reduceIte]
          have hmod0 : b % a = 0 := by rwa [hst1_rp] at hr1
          rw [hst1_pp, Nat.gcd_rec, hmod0, Nat.gcd_zero_left]
          exact ⟨trivial, rfl⟩
        · simp only [hr1, ↓reduceIte]
          -- Second step!
          set st2 := swapRows p r (subRowMod r p (b / a) st)
          have hst2_pp : st2.mat p p = b % a := by simp [st2, swapRows, hst1_rp]
          have hst2_rp : st2.mat r p = a := by simp [st2, swapRows, hst1_pp]
          have hst2_lt : ∀ i j, st2.mat i j < N := fun i j => hst1_lt _ j
          have hr1_pos : 0 < b % a := Nat.pos_of_ne_zero (by rwa [hst1_rp] at hr1)
          have hr1_lt : b % a < a := Nat.mod_lt b ha_pos
          unfold euclidRowLoop; dsimp only
          have hst2_rp_ne : st2.mat r p ≠ 0 := by rw [hst2_rp]; exact ha0
          have hst2_pp_ne : st2.mat p p ≠ 0 := by rw [hst2_pp]; exact Nat.ne_of_gt hr1_pos
          simp only [hst2_rp_ne, hst2_pp_ne, ↓reduceIte]
          set st3 := subRowMod r p (st2.mat r p / st2.mat p p) st2
          have hst3_rp : st3.mat r p = a % (b % a) := by
            simp only [st3, subRowMod, ite_true, hst2_rp, hst2_pp]
            exact subMod_mul_div (hlt p p)
          have hst3_pp : st3.mat p p = b % a := by
            simp only [st3, subRowMod, hne.symm, ↓reduceIte, hst2_pp]
          have hst3_lt : ∀ i j, st3.mat i j < N := fun i j => by
            dsimp only [st3, subRowMod]; split_ifs
            · exact subMod_lt hN_pos _ _
            · exact hst2_lt i j
          by_cases hr2 : st3.mat r p = 0
          · simp only [hr2, ↓reduceIte]
            have hmod2 : a % (b % a) = 0 := by rwa [hst3_rp] at hr2
            have hgcd : Nat.gcd a b = b % a := by
              rw [Nat.gcd_rec a b, Nat.gcd_rec (b % a) a, hmod2, Nat.gcd_zero_left]
            exact ⟨trivial, hst3_pp.trans hgcd.symm⟩
          · simp only [hr2, ↓reduceIte]
            set st4 := swapRows p r st3
            have hst4_pp : st4.mat p p = a % (b % a) := by simp [st4, swapRows, hst3_rp]
            have hst4_rp : st4.mat r p = b % a := by simp [st4, swapRows, hst3_pp]
            have hhalf : 2 * st4.mat p p < a := by
              rw [hst4_pp]; exact euclid_two_step_halves hr1_lt hr1_pos
            have hlt_pow : st4.mat p p < 2 ^ k := by
              rw [pow_succ'] at ha; omega
            obtain ⟨hzero, hgcd4⟩ := ih st4 (fun i j => hst3_lt _ j) hlt_pow
            refine ⟨hzero, ?_⟩
            rw [hgcd4, hst4_pp, hst4_rp]
            have h1 : Nat.gcd (a % (b % a)) (b % a) = Nat.gcd (b % a) a :=
              (Nat.gcd_rec (b % a) a).symm
            have h2 : Nat.gcd (b % a) a = Nat.gcd a b :=
              (Nat.gcd_rec a b).symm
            exact h1.trans h2

/-- Termination & exact GCD postcondition of `euclidColLoop`. -/
theorem euclidColLoop_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {p c : Fin t} (hne : c ≠ p) :
    ∀ (k : ℕ) (st : SNFState K L hK),
      (∀ i j, st.mat i j < ∏ m : Fin t, K m) →
      st.mat p p < 2 ^ k →
      (euclidColLoop p c (2 * k + 2) st).mat p c = 0 ∧
      (euclidColLoop p c (2 * k + 2) st).mat p p = Nat.gcd (st.mat p p) (st.mat p c) := by
  set N : ℕ := ∏ m : Fin t, K m
  have hN_pos : 0 < N := prod_K_pos K hK
  intro k
  induction k with
  | zero =>
    intro st hlt ha
    have ha0 : st.mat p p = 0 := by simp at ha; omega
    unfold euclidColLoop; dsimp only
    by_cases hb0 : st.mat p c = 0
    · simp [hb0, ha0]
    · simp [hb0, ha0, swapCols]
  | succ k ih =>
    intro st hlt ha
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega]
    unfold euclidColLoop; dsimp only
    by_cases hb0 : st.mat p c = 0
    · simp [hb0]
    · by_cases ha0 : st.mat p p = 0
      · simp [hb0, ha0, swapCols]
      · simp only [hb0, ha0, ↓reduceIte]
        set a := st.mat p p
        set b := st.mat p c
        have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        have hst1_pc : (subColMod c p (b / a) st).mat p c = b % a := by
          simp only [subColMod, ite_true]
          exact subMod_mul_div (hlt p c)
        have hst1_pp : (subColMod c p (b / a) st).mat p p = a := by
          simp only [subColMod, hne.symm, ↓reduceIte]; rfl
        have hst1_lt : ∀ i j, (subColMod c p (b / a) st).mat i j < N := fun i j => by
          dsimp only [subColMod]; split_ifs
          · exact subMod_lt hN_pos _ _
          · exact hlt i j
        by_cases hr1 : (subColMod c p (b / a) st).mat p c = 0
        · simp only [hr1, ↓reduceIte]
          have hmod0 : b % a = 0 := by rwa [hst1_pc] at hr1
          rw [hst1_pp, Nat.gcd_rec, hmod0, Nat.gcd_zero_left]
          exact ⟨trivial, rfl⟩
        · simp only [hr1, ↓reduceIte]
          set st2 := swapCols p c (subColMod c p (b / a) st)
          have hst2_pp : st2.mat p p = b % a := by simp [st2, swapCols, hst1_pc]
          have hst2_pc : st2.mat p c = a := by simp [st2, swapCols, hst1_pp]
          have hst2_lt : ∀ i j, st2.mat i j < N := fun i j => hst1_lt i _
          have hr1_pos : 0 < b % a := Nat.pos_of_ne_zero (by rwa [hst1_pc] at hr1)
          have hr1_lt : b % a < a := Nat.mod_lt b ha_pos
          unfold euclidColLoop; dsimp only
          have hst2_pc_ne : st2.mat p c ≠ 0 := by rw [hst2_pc]; exact ha0
          have hst2_pp_ne : st2.mat p p ≠ 0 := by rw [hst2_pp]; exact Nat.ne_of_gt hr1_pos
          simp only [hst2_pc_ne, hst2_pp_ne, ↓reduceIte]
          set st3 := subColMod c p (st2.mat p c / st2.mat p p) st2
          have hst3_pc : st3.mat p c = a % (b % a) := by
            simp only [st3, subColMod, ite_true, hst2_pc, hst2_pp]
            exact subMod_mul_div (hlt p p)
          have hst3_pp : st3.mat p p = b % a := by
            simp only [st3, subColMod, hne.symm, ↓reduceIte, hst2_pp]
          have hst3_lt : ∀ i j, st3.mat i j < N := fun i j => by
            dsimp only [st3, subColMod]; split_ifs
            · exact subMod_lt hN_pos _ _
            · exact hst2_lt i j
          by_cases hr2 : st3.mat p c = 0
          · simp only [hr2, ↓reduceIte]
            have hmod2 : a % (b % a) = 0 := by rwa [hst3_pc] at hr2
            have hgcd : Nat.gcd a b = b % a := by
              rw [Nat.gcd_rec a b, Nat.gcd_rec (b % a) a, hmod2, Nat.gcd_zero_left]
            exact ⟨trivial, hst3_pp.trans hgcd.symm⟩
          · simp only [hr2, ↓reduceIte]
            set st4 := swapCols p c st3
            have hst4_pp : st4.mat p p = a % (b % a) := by simp [st4, swapCols, hst3_pc]
            have hst4_pc : st4.mat p c = b % a := by simp [st4, swapCols, hst3_pp]
            have hhalf : 2 * st4.mat p p < a := by
              rw [hst4_pp]; exact euclid_two_step_halves hr1_lt hr1_pos
            have hlt_pow : st4.mat p p < 2 ^ k := by
              rw [pow_succ'] at ha; omega
            obtain ⟨hzero, hgcd4⟩ := ih st4 (fun i j => hst3_lt i _) hlt_pow
            refine ⟨hzero, ?_⟩
            rw [hgcd4, hst4_pp, hst4_pc]
            have h1 : Nat.gcd (a % (b % a)) (b % a) = Nat.gcd (b % a) a :=
              (Nat.gcd_rec (b % a) a).symm
            have h2 : Nat.gcd (b % a) a = Nat.gcd a b :=
              (Nat.gcd_rec a b).symm
            exact h1.trans h2

/-! ### Public Projection & Equation API Lemmas -/

/-- Formula for `subMod`. -/
theorem subMod_eq (N a b : ℕ) : subMod N a b = (a + (N - b % N)) % N := rfl

/-- Formula for `evalBasis`. -/
theorem evalBasis_eq {t : ℕ} {G : Type*} [CommGroup G] (basis : Fin t → G) (v : Fin t → ℤ) :
    evalBasis basis v = ∏ j : Fin t, basis j ^ v j := rfl

/-- Closure characterization of `rowSpan`. -/
theorem rowSpan_eq_closure {t : ℕ} (mat : Fin t → Fin t → ℕ) :
    rowSpan mat = AddSubgroup.closure (Set.range fun i : Fin t => fun j : Fin t => (mat i j : ℤ)) :=
  rfl

/-- Closure characterization of `nSpan`. -/
theorem nSpan_eq_closure (t N : ℕ) :
    nSpan t N = AddSubgroup.closure (Set.range fun j : Fin t => Pi.single j (N : ℤ)) := rfl

/-- Matrix entries of `initSNF`. -/
theorem initSNF_mat {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i)
    (i j : Fin t) :
    (initSNF K L hK).mat i j =
      if j = i then K i % (∏ m : Fin t, K m)
      else if j < i then subMod (∏ m : Fin t, K m) 0 (L i j) else 0 := rfl

/-- Basis of `initSNF`. -/
theorem initSNF_basis {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i) :
    (initSNF K L hK).basis = monomialGen K L hK := rfl

/-- Matrix entries of `swapRows`. -/
theorem swapRows_mat {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) (st : SNFState K L hK) (r c : Fin t) :
    (swapRows r₁ r₂ st).mat r c = st.mat (Equiv.swap r₁ r₂ r) c := rfl

/-- Basis of `swapRows`. -/
theorem swapRows_basis {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) (st : SNFState K L hK) :
    (swapRows r₁ r₂ st).basis = st.basis := rfl

/-- Matrix entries of `swapCols`. -/
theorem swapCols_mat {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (c₁ c₂ : Fin t) (st : SNFState K L hK) (r c : Fin t) :
    (swapCols c₁ c₂ st).mat r c = st.mat r (Equiv.swap c₁ c₂ c) := rfl

/-- Basis of `swapCols`. -/
theorem swapCols_basis {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (c₁ c₂ : Fin t) (st : SNFState K L hK) (c : Fin t) :
    (swapCols c₁ c₂ st).basis c = st.basis (Equiv.swap c₁ c₂ c) := rfl

/-- Matrix entries of `subRowMod`. -/
theorem subRowMod_mat {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) (q : ℕ) (st : SNFState K L hK) (r c : Fin t) :
    (subRowMod r₁ r₂ q st).mat r c =
      if r = r₁ then subMod (∏ i : Fin t, K i) (st.mat r₁ c) (q * st.mat r₂ c)
      else st.mat r c := rfl

/-- Basis of `subRowMod`. -/
theorem subRowMod_basis {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) (q : ℕ) (st : SNFState K L hK) :
    (subRowMod r₁ r₂ q st).basis = st.basis := rfl

/-- Matrix entries of `addRowMod`. -/
theorem addRowMod_mat {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) (st : SNFState K L hK) (r c : Fin t) :
    (addRowMod r₁ r₂ st).mat r c =
      if r = r₁ then (st.mat r₁ c + st.mat r₂ c) % (∏ i : Fin t, K i) else st.mat r c := rfl

/-- Basis of `addRowMod`. -/
theorem addRowMod_basis {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) (st : SNFState K L hK) :
    (addRowMod r₁ r₂ st).basis = st.basis := rfl

/-- Matrix entries of `subColMod`. -/
theorem subColMod_mat {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (c₁ c₂ : Fin t) (q : ℕ) (st : SNFState K L hK) (r c : Fin t) :
    (subColMod c₁ c₂ q st).mat r c =
      if c = c₁ then subMod (∏ i : Fin t, K i) (st.mat r c₁) (q * st.mat r c₂)
      else st.mat r c := rfl

/-- Basis of `subColMod`. -/
theorem subColMod_basis {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (c₁ c₂ : Fin t) (q : ℕ) (st : SNFState K L hK) (c : Fin t) :
    (subColMod c₁ c₂ q st).basis c =
      if c = c₂ then st.basis c₂ * st.basis c₁ ^ q else st.basis c := rfl

/-- Matrix entries of `gcdDiag`. -/
theorem gcdDiag_mat {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (st : SNFState K L hK) (r c : Fin t) :
    (gcdDiag p st).mat r c =
      if r = p ∧ c = p then Nat.gcd (st.mat p p) (∏ i : Fin t, K i) % (∏ i : Fin t, K i)
      else st.mat r c := rfl

/-- Basis of `gcdDiag`. -/
theorem gcdDiag_basis {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (st : SNFState K L hK) :
    (gcdDiag p st).basis = st.basis := rfl

/-- Zero-fuel step of `euclidRowLoop`. -/
theorem euclidRowLoop_zero {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p r : Fin t) (st : SNFState K L hK) : euclidRowLoop p r 0 st = st := rfl

/-- Successor-fuel step of `euclidRowLoop`. -/
theorem euclidRowLoop_succ {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p r : Fin t) (fuel : ℕ) (st : SNFState K L hK) :
    euclidRowLoop p r (fuel + 1) st =
      if st.mat r p = 0 then st
      else if st.mat p p = 0 then swapRows p r st
      else
        let q := st.mat r p / st.mat p p
        let st₁ := subRowMod r p q st
        if st₁.mat r p = 0 then st₁
        else euclidRowLoop p r fuel (swapRows p r st₁) := rfl

/-- Zero-fuel step of `euclidColLoop`. -/
theorem euclidColLoop_zero {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p c : Fin t) (st : SNFState K L hK) : euclidColLoop p c 0 st = st := rfl

/-- Successor-fuel step of `euclidColLoop`. -/
theorem euclidColLoop_succ {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p c : Fin t) (fuel : ℕ) (st : SNFState K L hK) :
    euclidColLoop p c (fuel + 1) st =
      if st.mat p c = 0 then st
      else if st.mat p p = 0 then swapCols p c st
      else
        let q := st.mat p c / st.mat p p
        let st₁ := subColMod c p q st
        if st₁.mat p c = 0 then st₁
        else euclidColLoop p c fuel (swapCols p c st₁) := rfl

end Papers.arxiv_2606_23162
