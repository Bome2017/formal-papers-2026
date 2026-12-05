module

public import PaperLib.Algebra.Semiring.LimitVariety
public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Chain
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2610_23478.CyclicSemirings
public import Papers.arxiv_2610_23478.GraphIntervals
public import Papers.arxiv_2610_23478.LinearWordEmbeddings

import Mathlib.Data.Nat.Prime.Infinite
import Papers.arxiv_2610_23478.MirrorWordChains

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Zero-Extension and Limit Continuum Intervals via Cyclic Semirings (`§4.3`)

This module formalizes the cyclic separating endpoint and continuum-interval theorems of Section 4.3
of `arXiv:2610.23478`:

1. **Cyclic identity verification**: `mirrorWordFlat_satisfies_cyclicIdentity` and
   `mirrorWordFlat_satisfies_cyclicAbsorbFinEq` (`A_n ⊨ ε_p` for all `n : ℕ` and `p ≥ 2`).
2. **Permutation-identity refutation**: `hatMirrorWord_two_refutes_permIdentities` showing that
   `Â_2` refutes `xyz ≈ yxz`, `xyz ≈ xzy`, and `xyz ≈ zyx`.
3. **Endpoint & continuum theorems (`lem:SG-cyclic-endpoints`, `cor:zero-extension-continuum`,
   `cor:large-interval-continuum`, `cor:infinite-continuum`)**: unconditional proofs via
   `CyclicSemirings` (`shaoGaoCyclic_exists`) that `[V_n, W_n]` (`n ≥ 2`), `[V_n, W_∞]`
   (`n ≥ 2`), and the subvariety lattice of `W_∞` all have cardinality `2^{ℵ₀}`, with
   `(Set ℕ, ⊆) ↪o [V_n, W_n]` and continuum-sized chains and antichains in `[V_n, W_∞]`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Zero-Extension and Limit Intervals via Cyclic Semirings (`§4.3`) -/

section CyclicIntervals

/-- Alphabet `x_i, y_i` (`i ∈ Fin p`), `z_0, z_1` (`Bool`) for the cyclic identity `ε_p`. -/
abbrev CyclicVar (p : ℕ) : Type := Fin p ⊕ Fin p ⊕ Bool

/-- Cyclic successor `i + 1 mod p` on `Fin p` (`0 < p`). -/
def finSuccMod {p : ℕ} (hp : 0 < p) (i : Fin p) : Fin p :=
  ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩

/-- Set of cubic monomials in the cyclic premise `c_p`. -/
noncomputable def cyclicWords (p : ℕ) (hp : 2 ≤ p) : Finset (FreeSemigroup (CyclicVar p)) :=
  (Finset.univ : Finset (Fin p)).biUnion fun i ↦
    {FreeSemigroup.of (.inl i) * FreeSemigroup.of (.inr (.inl i)) *
        FreeSemigroup.of (.inr (.inr false)),
     FreeSemigroup.of (.inl i) * FreeSemigroup.of (.inr (.inl (finSuccMod (by omega) i))) *
        FreeSemigroup.of (.inr (.inr true))}

/-- The set of cubic monomials in `c_p` (`p ≥ 2`) is nonempty. -/
theorem cyclicWords_nonempty (p : ℕ) (hp : 2 ≤ p) : (cyclicWords p hp).Nonempty := by
  let i₀ : Fin p := ⟨0, by omega⟩
  refine ⟨_, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Finset.mem_insert_self _ _⟩⟩

/-- Premise term `c_p = ∑_{i ∈ Fin p} (x_i y_i z_0 + x_i y_{i+1} z_1)`. -/
noncomputable def cyclicPremise (p : ℕ) (hp : 2 ≤ p) : addIdempSemiring.Term (CyclicVar p) :=
  finsetToTerm (cyclicWords p hp) (cyclicWords_nonempty p hp)

/-- Query word `q_p = x_0 y_0 z_1`. -/
def cyclicQueryWord (p : ℕ) (hp : 2 ≤ p) : FreeSemigroup (CyclicVar p) :=
  let i₀ : Fin p := ⟨0, by omega⟩
  FreeSemigroup.of (.inl i₀) * FreeSemigroup.of (.inr (.inl i₀)) *
    FreeSemigroup.of (.inr (.inr true))

/-- Separating cyclic absorption identity `ε_p : c_p ≈ c_p + q_p` as a `FinEquation`. -/
noncomputable def cyclicIdentity (p : ℕ) (hp : 2 ≤ p) : addIdempSemiring.FinEquation :=
  let lhs := cyclicPremise p hp
  let rhs := addTerm lhs (cyclicQueryWord p hp).toTerm
  let e := Fintype.equivFin (CyclicVar p)
  ⟨Fintype.card (CyclicVar p), lhs.relabel e, rhs.relabel e⟩

/-- Unconditional verification of `A_n ⊨ ε_p` for all `n : ℕ` and `p ≥ 2`
(`lem:SG-cyclic-endpoints`, flat-semiring half). -/
theorem mirrorWordFlat_satisfies_cyclicIdentity (n : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    SatisfiesEquation (MirrorWordFlatSemiring n)
      (cyclicIdentity p hp).2.1 (cyclicIdentity p hp).2.2 := by
  dsimp only [cyclicIdentity]
  rw [satisfiesEquation_relabel_equiv]
  intro v
  rw [realize_addTerm, cyclicPremise, realize_finsetToTerm, FreeSemigroup.realize_toTerm]
  cases hf : finsetSum (cyclicWords p hp) (cyclicWords_nonempty p hp) (FreeSemigroup.lift v) with
  | zero =>
    let _ : IsFlatSemiring (MirrorWordFlatSemiring n) := mirrorWordFlat_isFlatSemiring n
    rw [FlatWordSemiring.zero_eq,
      ← FlatWordSemiring.flatZero_eq ⟨mirrorWord n, Set.mem_singleton _⟩, flatZero_add]
  | word w hw =>
    have hsat_w : ∀ q ∈ cyclicWords p hp, FreeSemigroup.lift v q = FlatWordSemiring.word w hw := by
      intro q hq
      have hle : natLE (FreeSemigroup.lift v q) (FlatWordSemiring.word w hw) := by
        rw [← hf]; exact natLE_finsetSum (cyclicWords_nonempty p hp) _ hq
      exact flatWord_eq_of_natLE_word hle
    have hword₁ : ∀ i : Fin p,
        v (.inl i) * v (.inr (.inl i)) * v (.inr (.inr false)) = FlatWordSemiring.word w hw := by
      intro i
      have h := hsat_w _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)
      simpa only [map_mul, FreeSemigroup.lift_of] using h
    have hword₂ : ∀ i : Fin p,
        v (.inl i) * v (.inr (.inl (finSuccMod (by omega) i))) * v (.inr (.inr true)) =
          FlatWordSemiring.word w hw := by
      intro i
      have h := hsat_w _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      simpa only [map_mul, FreeSemigroup.lift_of] using h
    have hnz_mul : ∀ a b c : MirrorWordFlatSemiring n,
        a * b * c = FlatWordSemiring.word w hw →
        (∃ ua hua, a = FlatWordSemiring.word ua hua) ∧
        (∃ ub hub, b = FlatWordSemiring.word ub hub) ∧
        (∃ uc huc, c = FlatWordSemiring.word uc huc) := by
      intro a b c habc
      cases a with
      | zero => rw [FlatWordSemiring.zero_eq, zero_mul, zero_mul] at habc; cases habc
      | word ua hua =>
        cases b with
        | zero => rw [FlatWordSemiring.zero_eq, mul_zero, zero_mul] at habc; cases habc
        | word ub hub =>
          cases c with
          | zero => rw [FlatWordSemiring.zero_eq, mul_zero] at habc; cases habc
          | word uc huc => exact ⟨⟨ua, hua, rfl⟩, ⟨ub, hub, rfl⟩, ⟨uc, huc, rfl⟩⟩
    have hU : ∀ i : Fin p, ∃ u hu, v (.inl i) = FlatWordSemiring.word u hu := fun i ↦
      (hnz_mul _ _ _ (hword₁ i)).1
    have hV : ∀ i : Fin p, ∃ u hu, v (.inr (.inl i)) = FlatWordSemiring.word u hu := fun i ↦
      (hnz_mul _ _ _ (hword₁ i)).2.1
    have hZ₀ : ∃ u hu, v (.inr (.inr false)) = FlatWordSemiring.word u hu :=
      (hnz_mul _ _ _ (hword₁ ⟨0, by omega⟩)).2.2
    have hZ₁ : ∃ u hu, v (.inr (.inr true)) = FlatWordSemiring.word u hu :=
      (hnz_mul _ _ _ (hword₂ ⟨0, by omega⟩)).2.2
    choose U hU_sub hU_eq using hU
    choose V hV_sub hV_eq using hV
    obtain ⟨Z₀, hZ₀_sub, hZ₀_eq⟩ := hZ₀
    obtain ⟨Z₁, hZ₁_sub, hZ₁_eq⟩ := hZ₁
    have mul_word_eq : ∀ {a b c : FreeSemigroup ℕ}
        {ha : a ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))}
        {hb : b ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))}
        {hc : c ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))},
        FlatWordSemiring.word a ha * FlatWordSemiring.word b hb * FlatWordSemiring.word c hc =
          FlatWordSemiring.word w hw →
        a * b * c = w := by
      intro a b c ha hb hc habc
      by_cases hab : a * b ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))
      · rw [FlatWordSemiring.mul_word_word_of_mem ha hb hab] at habc
        by_cases hfull : a * b * c ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))
        · rw [FlatWordSemiring.mul_word_word_of_mem hab hc hfull, FlatWordSemiring.word_inj] at habc
          exact habc
        · rw [FlatWordSemiring.mul_word_word_of_notMem hab hc hfull] at habc; cases habc
      · rw [FlatWordSemiring.mul_word_word_of_notMem ha hb hab, zero_mul] at habc
        cases habc
    have hrel : ∀ i : Fin p, U i * V i * Z₀ = U i * V (finSuccMod (by omega) i) * Z₁ := fun i ↦ by
      have h1 := hword₁ i; have h2 := hword₂ i
      rw [hU_eq i, hV_eq i, hZ₀_eq] at h1
      rw [hU_eq i, hV_eq (finSuccMod (by omega) i), hZ₁_eq] at h2
      exact (mul_word_eq h1).trans (mul_word_eq h2).symm
    have hlen_step : ∀ i : Fin p,
        (V i).toList.length + Z₀.toList.length =
          (V (finSuccMod (by omega) i)).toList.length + Z₁.toList.length := fun i ↦ by
      have hl := congrArg (fun x : FreeSemigroup ℕ ↦ x.toList.length) (hrel i)
      simp only [FreeSemigroup.toList_mul, List.length_append] at hl
      omega
    have hlen_walk : ∀ k : ℕ,
        (V ⟨k % p, Nat.mod_lt k (by omega)⟩).toList.length + k * Z₁.toList.length =
          (V ⟨0, by omega⟩).toList.length + k * Z₀.toList.length := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hlen_step ⟨k % p, Nat.mod_lt k (by omega)⟩
        have hmod : finSuccMod (by omega) ⟨k % p, Nat.mod_lt k (by omega)⟩ =
            ⟨(k + 1) % p, Nat.mod_lt (k + 1) (by omega)⟩ := by
          ext; simp [finSuccMod, Nat.add_mod]
        rw [hmod] at hstep
        simp only [Nat.add_one_mul]
        omega
    have hlen_p := hlen_walk p
    have hmod0 : (⟨p % p, Nat.mod_lt p (by omega)⟩ : Fin p) = ⟨0, by omega⟩ :=
      Fin.ext (Nat.mod_self p)
    rw [hmod0] at hlen_p
    have hZ_len : Z₀.toList.length = Z₁.toList.length := by
      have hmul : p * Z₁.toList.length = p * Z₀.toList.length := by omega
      exact (Nat.mul_left_cancel (by omega : 0 < p) hmul).symm
    have hrel0 := congrArg FreeSemigroup.toList (hrel ⟨0, by omega⟩)
    simp only [FreeSemigroup.toList_mul] at hrel0
    have hZ_list : Z₀.toList = Z₁.toList :=
      (List.append_inj' (by simpa [List.append_assoc] using hrel0) hZ_len).2
    have hZ_eq : Z₀ = Z₁ := FreeSemigroup.toList_injective hZ_list
    have hvz : v (.inr (.inr true)) = v (.inr (.inr false)) := by
      rw [hZ₁_eq, hZ₀_eq, FlatWordSemiring.word_inj]
      exact hZ_eq.symm
    have hq_val : FreeSemigroup.lift v (cyclicQueryWord p hp) = FlatWordSemiring.word w hw := by
      dsimp only [cyclicQueryWord]
      rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
        hvz]
      exact hword₁ ⟨0, by omega⟩
    rw [hq_val, add_self]

/-- **Permutation-identity refutation in `Â_2`**: `HatMirrorWordSemiring 2` refutes all three
permutation identities `xyz ≈ yxz`, `xyz ≈ xzy`, and `xyz ≈ zyx` (`lem:SG-cyclic-endpoints`). -/
theorem hatMirrorWord_two_refutes_permIdentities :
    ¬ SatisfiesEquation (HatMirrorWordSemiring 2)
        (mulTerm (mulTerm (.var (0 : Fin 3)) (.var 1)) (.var 2))
        (mulTerm (mulTerm (.var (1 : Fin 3)) (.var 0)) (.var 2)) ∧
    ¬ SatisfiesEquation (HatMirrorWordSemiring 2)
        (mulTerm (mulTerm (.var (0 : Fin 3)) (.var 1)) (.var 2))
        (mulTerm (mulTerm (.var (0 : Fin 3)) (.var 2)) (.var 1)) ∧
    ¬ SatisfiesEquation (HatMirrorWordSemiring 2)
        (mulTerm (mulTerm (.var (0 : Fin 3)) (.var 1)) (.var 2))
        (mulTerm (mulTerm (.var (2 : Fin 3)) (.var 1)) (.var 0)) := by
  let a : HatMirrorWordSemiring 2 := ZeroAdjunction.of
    (FlatWordSemiring.word (FreeSemigroup.of 0)
      (mirrorWord_letter_mem_wordSubwords (by omega : 1 ≤ 2) (by omega)))
  let b : HatMirrorWordSemiring 2 := ZeroAdjunction.of
    (FlatWordSemiring.word (FreeSemigroup.of 1)
      (mirrorWord_letter_mem_wordSubwords (by omega : 1 ≤ 2) (by omega)))
  have hsub2 {l : List ℕ} (hne : l ≠ []) (h : l <:+: [0, 1, 1, 0]) :
      FreeSemigroup.ofList l hne ∈ wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) :=
    ⟨mirrorWord 2, Set.mem_singleton _, by
      rwa [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList, toList_mirrorWord,
        mirrorWordList_eq_of_pos (by omega : 1 ≤ 2)]⟩
  have h011_mem := hsub2 (l := [0, 1, 1]) (by simp) ⟨[], [0], by decide⟩
  have h110_mem := hsub2 (l := [1, 1, 0]) (by simp) ⟨[0], [], by decide⟩
  have h01_mem := hsub2 (l := [0, 1]) (by simp) ⟨[], [1, 0], by decide⟩
  have h10_mem := hsub2 (l := [1, 0]) (by simp) ⟨[0, 1], [], by decide⟩
  have h11_mem := hsub2 (l := [1, 1]) (by simp) ⟨[0], [0], by decide⟩
  have h101_not : FreeSemigroup.ofList [1, 0, 1] (by simp) ∉
      wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) := by
    rintro ⟨w, hw, hsub⟩; rw [Set.mem_singleton_iff] at hw; subst hw
    rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList, toList_mirrorWord,
      mirrorWordList_eq_of_pos (by omega : 1 ≤ 2)] at hsub
    revert hsub; decide
  have habb : a * b * b = ZeroAdjunction.of
      (FlatWordSemiring.word (FreeSemigroup.ofList [0, 1, 1] (by simp)) h011_mem) := by
    have h01' : FreeSemigroup.of 0 * FreeSemigroup.of 1 ∈
        wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) := by
      convert h01_mem using 1; exact FreeSemigroup.toList_injective (by simp)
    have h011' : FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 1 ∈
        wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) := by
      convert h011_mem using 1; exact FreeSemigroup.toList_injective (by simp)
    dsimp only [a, b]
    rw [ZeroAdjunction.of_mul_of, ZeroAdjunction.of_mul_of,
      FlatWordSemiring.mul_word_word_of_mem _ _ h01',
      FlatWordSemiring.mul_word_word_of_mem _ _ h011', ZeroAdjunction.of_inj,
      FlatWordSemiring.word_inj]
    exact FreeSemigroup.toList_injective (by simp)
  have hbab : b * a * b = ZeroAdjunction.of FlatWordSemiring.zero := by
    have h10' : FreeSemigroup.of 1 * FreeSemigroup.of 0 ∈
        wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) := by
      convert h10_mem using 1; exact FreeSemigroup.toList_injective (by simp)
    have h101' : FreeSemigroup.of 1 * FreeSemigroup.of 0 * FreeSemigroup.of 1 ∉
        wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) := by
      rw [show FreeSemigroup.of 1 * FreeSemigroup.of 0 * FreeSemigroup.of 1 =
          FreeSemigroup.ofList [1, 0, 1] (by simp) from FreeSemigroup.toList_injective (by simp)]
      exact h101_not
    dsimp only [a, b]
    rw [ZeroAdjunction.of_mul_of, ZeroAdjunction.of_mul_of,
      FlatWordSemiring.mul_word_word_of_mem _ _ h10',
      FlatWordSemiring.mul_word_word_of_notMem _ _ h101']; rfl
  have hbba : b * b * a = ZeroAdjunction.of
      (FlatWordSemiring.word (FreeSemigroup.ofList [1, 1, 0] (by simp)) h110_mem) := by
    have h11' : FreeSemigroup.of 1 * FreeSemigroup.of 1 ∈
        wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) := by
      convert h11_mem using 1; exact FreeSemigroup.toList_injective (by simp)
    have h110' : FreeSemigroup.of 1 * FreeSemigroup.of 1 * FreeSemigroup.of 0 ∈
        wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) := by
      convert h110_mem using 1; exact FreeSemigroup.toList_injective (by simp)
    dsimp only [a, b]
    rw [ZeroAdjunction.of_mul_of, ZeroAdjunction.of_mul_of,
      FlatWordSemiring.mul_word_word_of_mem _ _ h11',
      FlatWordSemiring.mul_word_word_of_mem _ _ h110', ZeroAdjunction.of_inj,
      FlatWordSemiring.word_inj]
    exact FreeSemigroup.toList_injective (by simp)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := h ![a, b, b]
    simp only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hv
    rw [habb, hbab, ZeroAdjunction.of_inj] at hv
    exact FlatWordSemiring.word_ne_zero _ h011_mem hv
  · have hv := h ![b, b, a]
    simp only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hv
    rw [hbba, hbab, ZeroAdjunction.of_inj] at hv
    exact FlatWordSemiring.word_ne_zero _ h110_mem hv
  · have hv := h ![a, b, b]
    simp only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hv
    rw [habb, hbba, ZeroAdjunction.of_inj, FlatWordSemiring.word_inj] at hv
    have hl := congrArg FreeSemigroup.toList hv; simp at hl

private lemma cyclicFinsetSum_eq_listSum {S : Type*} [AddIdempSemiring S] {p : ℕ} (hp : 2 ≤ p)
    (x y : Fin p → S) (z₀ z₁ : S) :
    let v : CyclicVar p → S
      | .inl i => x i | .inr (.inl i) => y i | .inr (.inr b) => if b then z₁ else z₀
    finsetSum (cyclicWords p hp) (cyclicWords_nonempty p hp) (FreeSemigroup.lift v) =
      listSum ((List.finRange p).map fun i : Fin p ↦
        x i * y i * z₀ + x i * y ⟨(i.1 + 1) % p, Nat.mod_lt _ (by omega)⟩ * z₁)
        (by intro h; have := congrArg List.length h; simp at this; omega) := by
  intro v
  have hne : ((List.finRange p).map fun i : Fin p ↦
      x i * y i * z₀ + x i * y ⟨(i.1 + 1) % p, Nat.mod_lt _ (by omega)⟩ * z₁) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  refine natLE_antisymm ((finsetSum_natLE_iff _ _).mpr fun q hq ↦ ?_)
    (listSum_natLE_of_forall hne fun t ht ↦ ?_)
  · rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩
    have hi_le : natLE (x i * y i * z₀ + x i * y ⟨(i.1 + 1) % p, Nat.mod_lt _ (by omega)⟩ * z₁)
        (listSum _ hne) :=
      natLE_listSum_of_mem hne (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    rcases Finset.mem_insert.mp hqi with rfl | hqi
    · simpa [v] using natLE_trans (natLE_add_left _ _) hi_le
    · rw [Finset.mem_singleton] at hqi; subst hqi
      simpa [v, finSuccMod] using natLE_trans (natLE_add_right _ _) hi_le
  · rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
    refine add_natLE_iff.mpr ⟨?_, ?_⟩
    · simpa [v] using natLE_finsetSum (cyclicWords_nonempty p hp) (FreeSemigroup.lift v)
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)
    · simpa [v, finSuccMod] using natLE_finsetSum (cyclicWords_nonempty p hp)
        (FreeSemigroup.lift v) (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)

/-- Unconditional verification of `A_n ⊨ cyclicAbsorbFinEq p hp` for all `n : ℕ` and `p ≥ 2`. -/
theorem mirrorWordFlat_satisfies_cyclicAbsorbFinEq (n : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    SatisfiesEquation (MirrorWordFlatSemiring n)
      (cyclicAbsorbFinEq p hp).2.1 (cyclicAbsorbFinEq p hp).2.2 := by
  rw [satisfies_cyclicAbsorbFinEq_iff]
  intro x y z₀ z₁
  let v : CyclicVar p → MirrorWordFlatSemiring n
    | .inl i => x i | .inr (.inl i) => y i | .inr (.inr b) => if b then z₁ else z₀
  have hcyc := mirrorWordFlat_satisfies_cyclicIdentity n hp
  dsimp only [cyclicIdentity] at hcyc
  have hv := (satisfiesEquation_relabel_equiv (Fintype.equivFin (CyclicVar p))).mp hcyc v
  rw [realize_addTerm, cyclicPremise, realize_finsetToTerm, FreeSemigroup.realize_toTerm,
    cyclicFinsetSum_eq_listSum hp x y z₀ z₁] at hv
  simpa [cyclicQueryWord, v] using hv

/-- **Lemma `lem:SG-cyclic-endpoints` (unconditional)**: the cyclic semirings `E_p` belong to
`W_n` for all `n ≥ 2` and `p ≥ 2` (via `V(R_3) ⊆ W_n`) and separate `cyclicAbsorbFinEq` by
divisibility, while `A_n ⊨ cyclicAbsorbFinEq` holds unconditionally. -/
theorem sg_cyclic_endpoints :
    ∃ (E : ℕ → Type) (_ : ∀ m, AddIdempSemiring (E m)) (_ : ∀ m, Finite (E m)),
      (∀ n p, 2 ≤ n → 2 ≤ p → bundled (E p) ∈ varietyW n) ∧
      (∀ m p (_ : 2 ≤ m) (hp : 2 ≤ p),
        SatisfiesEquation (E m) (cyclicAbsorbFinEq p hp).2.1 (cyclicAbsorbFinEq p hp).2.2 ↔
          ¬ m ∣ p) ∧
      (∀ n p (hp : 2 ≤ p),
        SatisfiesEquation (MirrorWordFlatSemiring n)
          (cyclicAbsorbFinEq p hp).2.1 (cyclicAbsorbFinEq p hp).2.2) := by
  obtain ⟨E, inst1, inst2, hR3, hsep⟩ := shaoGaoCyclic_exists
  exact ⟨E, inst1, inst2,
    fun n p hn hp ↦ variety_r3Semiring_subset_varietyW hn (hR3 p hp),
    hsep, fun n p hp ↦ mirrorWordFlat_satisfies_cyclicAbsorbFinEq n hp⟩

/-- Strictly increasing sequence of prime numbers starting at `2`. -/
noncomputable def strictPrimeSeq : ℕ → ℕ
  | 0 => 2
  | k + 1 => (Nat.exists_infinite_primes (strictPrimeSeq k + 1)).choose

private lemma strictPrimeSeq_prime (k : ℕ) : (strictPrimeSeq k).Prime := by
  cases k with
  | zero => exact Nat.prime_two
  | succ k => exact (Nat.exists_infinite_primes (strictPrimeSeq k + 1)).choose_spec.2

private lemma strictPrimeSeq_strictMono : StrictMono strictPrimeSeq :=
  strictMono_nat_of_lt_succ fun k ↦
    (Nat.exists_infinite_primes (strictPrimeSeq k + 1)).choose_spec.1

/-- **Corollary `cor:zero-extension-continuum` (order embedding, unconditional)**: for every
`n ≥ 2` there is an order embedding `(Set ℕ, ⊆) ↪o [V_n, W_n]`. -/
noncomputable def zeroExtension_varietyInterval_orderEmbedding {n : ℕ} (hn : 2 ≤ n) :
    Set ℕ ↪o varietyInterval (varietyV n) (varietyW n) := by
  let hSG' := shaoGaoCyclic_exists
  let E := Classical.choose hSG'
  let inst1 := Classical.choose (Classical.choose_spec hSG')
  let inst2 := Classical.choose (Classical.choose_spec (Classical.choose_spec hSG'))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hSG'))
  let hR3 := hspec.1
  let hsep := hspec.2
  let K : Set ℕ → Set (Bundled.{0} addIdempSemiring.Structure) := fun J ↦
    varietyJoin (varietyV n)
      (varietyiSup fun j : J ↦ AddIdempSemiring.variety (E (strictPrimeSeq j.1)))
  have hmem : ∀ J, K J ∈ varietyInterval (varietyV n) (varietyW n) := fun J ↦ by
    refine ⟨isEquationalVariety_varietyJoin _ _, subset_varietyJoin_left _ _, ?_⟩
    rw [varietyJoin_subset_iff (isEquationalVariety_varietyW n)]
    refine ⟨varietyV_subset_varietyW n, ?_⟩
    rw [varietyiSup_subset_iff (isEquationalVariety_varietyW n)]
    intro j
    have hp2 : 2 ≤ strictPrimeSeq j.1 := (strictPrimeSeq_prime j.1).two_le
    exact variety_subset_of_mem (isEquationalVariety_varietyW n)
      (variety_r3Semiring_subset_varietyW hn (hR3 _ hp2))
  have hsub_imp : ∀ A B, K A ⊆ K B → A ⊆ B := fun A B hAB i hiA ↦ by
    by_contra hiB
    have hpi2 : 2 ≤ strictPrimeSeq i := (strictPrimeSeq_prime i).two_le
    let ε := cyclicAbsorbFinEq (strictPrimeSeq i) hpi2
    have hB_sat : ∀ A' ∈ K B, SatisfiesEquation A' ε.2.1 ε.2.2 := by
      rw [satisfiesEquation_varietyJoin_iff, satisfiesEquation_varietyiSup_iff]
      refine ⟨fun A' hA' ↦ ?_, fun ⟨j, hjB⟩ A' hA' ↦ ?_⟩
      · exact (mem_variety_iff.mp hA') ε (mirrorWordFlat_satisfies_cyclicAbsorbFinEq n hpi2)
      · have hpj2 : 2 ≤ strictPrimeSeq j := (strictPrimeSeq_prime j).two_le
        have hne : strictPrimeSeq j ≠ strictPrimeSeq i := fun heq ↦
          hiB ((strictPrimeSeq_strictMono.injective heq) ▸ hjB)
        have hndvd : ¬ strictPrimeSeq j ∣ strictPrimeSeq i := fun hdvd ↦
          hne ((Nat.prime_dvd_prime_iff_eq (strictPrimeSeq_prime j)
            (strictPrimeSeq_prime i)).mp hdvd)
        have hEsat := (hsep (strictPrimeSeq j) (strictPrimeSeq i) hpj2 hpi2).mpr hndvd
        exact (mem_variety_iff.mp hA') ε hEsat
    have hEi_mem : bundled (E (strictPrimeSeq i)) ∈ K A :=
      subset_varietyJoin_right _ _ (subset_varietyiSup _ ⟨i, hiA⟩ (bundled_mem_variety _))
    have hEi_sat : SatisfiesEquation (E (strictPrimeSeq i)) ε.2.1 ε.2.2 :=
      satisfiesEquation_bundled_iff.mp (hB_sat _ (hAB hEi_mem))
    have hdvd := (hsep (strictPrimeSeq i) (strictPrimeSeq i) hpi2 hpi2).mp hEi_sat
    exact hdvd (dvd_refl _)
  refine ⟨⟨fun J ↦ ⟨K J, hmem J⟩, fun J₁ J₂ h ↦ ?_⟩, @fun J₁ J₂ ↦ ?_⟩
  · have heq : K J₁ = K J₂ := congrArg Subtype.val h
    exact le_antisymm (hsub_imp J₁ J₂ heq.subset) (hsub_imp J₂ J₁ heq.symm.subset)
  · change K J₁ ⊆ K J₂ ↔ J₁ ⊆ J₂
    refine ⟨hsub_imp J₁ J₂, fun hsub ↦ ?_⟩
    rw [varietyJoin_subset_iff (isEquationalVariety_varietyJoin _ _)]
    refine ⟨subset_varietyJoin_left _ _, ?_⟩
    rw [varietyiSup_subset_iff (isEquationalVariety_varietyJoin _ _)]
    intro ⟨j, hj⟩
    exact (subset_varietyiSup
      (fun x : J₂ ↦ AddIdempSemiring.variety (E (strictPrimeSeq x.1)))
      ⟨j, hsub hj⟩).trans (subset_varietyJoin_right _ _)

/-- **Corollary `cor:zero-extension-continuum` (unconditional)**: for every `n ≥ 2` the interval
`[V_n, W_n]` has cardinality `2^{ℵ₀}`. -/
theorem card_zeroExtension_varietyInterval_eq_continuum {n : ℕ} (hn : 2 ≤ n) :
    Cardinal.mk (varietyInterval (varietyV n) (varietyW n)) = Cardinal.continuum := by
  refine le_antisymm (card_subvarieties_le_continuum _ fun _ h ↦ h.1) ?_
  have hle := Cardinal.lift_mk_le_lift_mk_of_injective
    (zeroExtension_varietyInterval_orderEmbedding hn).injective
  simpa [Cardinal.mk_set_nat] using hle

private noncomputable def intervalInclEmbedding {n : ℕ} (hn : 2 ≤ n) :
    varietyInterval (varietyW n) (varietyW (n + 1)) ↪o varietyInterval (varietyV n) varietyWInf :=
  ⟨⟨fun K ↦ ⟨K.1, K.2.1, (varietyV_subset_varietyW n).trans K.2.2.1,
      K.2.2.2.trans (varietyW_le_varietyWInf (by omega : 2 ≤ n + 1))⟩,
    fun _ _ h ↦ Subtype.ext
      (congrArg (fun x : varietyInterval (varietyV n) varietyWInf ↦ x.1) h)⟩, Iff.rfl⟩

/-- **Corollary `cor:large-interval-continuum` (cardinality)**: unconditionally for every `n ≥ 2`,
the interval `[V_n, W_∞]` has cardinality `2^{ℵ₀}`. -/
theorem largeInterval_card_eq_continuum {n : ℕ} (hn : 2 ≤ n) :
    Cardinal.mk (varietyInterval (varietyV n) varietyWInf) = Cardinal.continuum := by
  refine le_antisymm (card_subvarieties_le_continuum _ fun _ h ↦ h.1) ?_
  have φ := (adjacent_varietyInterval_orderEmbedding (by omega : 1 ≤ n)).trans
    (intervalInclEmbedding hn)
  have hle := Cardinal.lift_mk_le_lift_mk_of_injective φ.injective
  simpa [Cardinal.mk_set_nat] using hle

/-- **Corollary `cor:large-interval-continuum` (chain)**: unconditionally for every `n ≥ 2`, the
interval `[V_n, W_∞]` contains a chain of cardinality `2^{ℵ₀}`. -/
theorem largeInterval_exists_chain_continuum {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : Set (varietyInterval (varietyV n) varietyWInf),
      IsChain (· ≤ ·) C ∧ Cardinal.mk C = Cardinal.continuum := by
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (Σ k : ℕ, Fin k → Bool)
  let lexCut : (ℕ → Bool) → Set (Σ k : ℕ, Fin k → Bool) := fun f ↦
    { p | ∃ i : Fin p.1,
      (∀ j : Fin i.1, p.2 ⟨j.1, lt_trans j.2 i.2⟩ = f j.1) ∧ p.2 i = false ∧ f i.1 = true }
  let chainSet : (ℕ → Bool) → Set ℕ := fun f ↦ code '' lexCut f
  have hlex_step : ∀ {f g : ℕ → Bool} {m : ℕ},
      (∀ i < m, f i = g i) → f m = false → g m = true →
      lexCut f ⊆ lexCut g ∧ lexCut f ≠ lexCut g := by
    intro f g m heq hf hg
    refine ⟨?_, fun heq_cut ↦ ?_⟩
    · rintro p ⟨i, hpre, hpi, hfi⟩
      rcases lt_trichotomy i.1 m with hlt | rfl | hgt
      · refine ⟨i, fun j ↦ ?_, hpi, ?_⟩
        · rw [hpre j, heq j.1 (lt_trans j.2 hlt)]
        · rw [← heq i.1 hlt]; exact hfi
      · rw [hf] at hfi; cases hfi
      · refine ⟨⟨m, lt_trans hgt i.2⟩, fun j ↦ ?_, ?_, hg⟩
        · rw [hpre ⟨j.1, lt_trans j.2 hgt⟩, heq j.1 j.2]
        · rw [hpre ⟨m, hgt⟩]; exact hf
    · let p₀ : Σ k : ℕ, Fin k → Bool := ⟨m + 1, fun i ↦ if i.1 < m then f i.1 else false⟩
      have hp₀g : p₀ ∈ lexCut g := by
        refine ⟨⟨m, Nat.lt_succ_self m⟩, fun j ↦ ?_, ?_, hg⟩
        · simp [p₀, j.2, heq j.1 j.2]
        · simp [p₀]
      have hp₀f : p₀ ∈ lexCut f := heq_cut ▸ hp₀g
      obtain ⟨i, _, hpi, hfi⟩ := hp₀f
      by_cases him : i.1 < m
      · simp [p₀, him, hfi] at hpi
      · have hi : i.1 < m + 1 := i.2
        have hieq : i.1 = m := by omega
        rw [hieq, hf] at hfi
        cases hfi
  have hfirst_diff : ∀ {f g : ℕ → Bool}, f ≠ g →
      ∃ m, (∀ i < m, f i = g i) ∧ f m ≠ g m := by
    intro f g hfg
    have hex : ∃ m, f m ≠ g m := by
      by_contra hall; push Not at hall; exact hfg (funext hall)
    classical
    exact ⟨Nat.find hex, fun i hi ↦ not_not.mp (Nat.find_min hex hi), Nat.find_spec hex⟩
  have hchain_sub : IsChain (· ⊆ ·) (Set.range chainSet) := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne
    obtain ⟨m, hmin, hneq⟩ := hfirst_diff (fun h ↦ hne (congrArg chainSet h))
    cases hf : f m <;> cases hg : g m
    · exact absurd (hf.trans hg.symm) hneq
    · exact Or.inl (Set.image_mono (hlex_step hmin hf hg).1)
    · exact Or.inr (Set.image_mono (hlex_step (fun i hi ↦ (hmin i hi).symm) hg hf).1)
    · exact absurd (hf.trans hg.symm) hneq
  have hinj_chain : Function.Injective chainSet := by
    intro f g hfg
    by_contra hne
    obtain ⟨m, hmin, hneq⟩ := hfirst_diff hne
    have hcut : lexCut f = lexCut g := Set.image_injective.mpr hcode hfg
    cases hf : f m <;> cases hg : g m
    · exact absurd (hf.trans hg.symm) hneq
    · exact (hlex_step hmin hf hg).2 hcut
    · exact (hlex_step (fun i hi ↦ (hmin i hi).symm) hg hf).2 hcut.symm
    · exact absurd (hf.trans hg.symm) hneq
  let φ := (adjacent_varietyInterval_orderEmbedding (by omega : 1 ≤ n)).trans
    (intervalInclEmbedding hn)
  refine ⟨φ '' Set.range chainSet, (IsChain.image_embedding_iff (φ := φ)).mpr hchain_sub, ?_⟩
  have hmk_range : Cardinal.mk (Set.range chainSet) = Cardinal.continuum.{0} := by
    rw [Cardinal.mk_range_eq _ hinj_chain, Cardinal.mk_arrow, Cardinal.mk_bool]
    simp [Cardinal.two_power_aleph0]
  have hmk_img := Cardinal.mk_image_embedding_lift φ.toEmbedding (Set.range chainSet)
  rw [hmk_range, Cardinal.lift_continuum] at hmk_img
  simpa using hmk_img

/-- **Corollary `cor:large-interval-continuum` (antichain)**: unconditionally for every `n ≥ 2`,
the interval `[V_n, W_∞]` contains an antichain of cardinality `2^{ℵ₀}`. -/
theorem largeInterval_exists_antichain_continuum {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Set (varietyInterval (varietyV n) varietyWInf),
      IsAntichain (· ≤ ·) A ∧ Cardinal.mk A = Cardinal.continuum := by
  let splitSet : Set ℕ → Set ℕ := fun S ↦
    (fun k ↦ 2 * k) '' S ∪ (fun k ↦ 2 * k + 1) '' Sᶜ
  have hsub_eq : ∀ {S₁ S₂ : Set ℕ}, splitSet S₁ ⊆ splitSet S₂ → S₁ = S₂ := by
    intro S₁ S₂ hsub
    ext k
    constructor
    · intro hk
      have hmem : 2 * k ∈ splitSet S₂ := hsub (Or.inl ⟨k, hk, rfl⟩)
      dsimp only [splitSet] at hmem
      rcases hmem with ⟨j, hj, hj2⟩ | ⟨j, _, hj2⟩
      · dsimp only at hj2; exact (by omega : k = j) ▸ hj
      · dsimp only at hj2; omega
    · intro hk
      by_contra hnk
      have hmem : 2 * k + 1 ∈ splitSet S₂ := hsub (Or.inr ⟨k, hnk, rfl⟩)
      dsimp only [splitSet] at hmem
      rcases hmem with ⟨j, _, hj2⟩ | ⟨j, hj, hj2⟩
      · dsimp only at hj2; omega
      · dsimp only at hj2; exact hj ((by omega : k = j) ▸ hk)
  have hinj : Function.Injective splitSet := fun S₁ S₂ h ↦ hsub_eq h.subset
  have hant : IsAntichain (· ⊆ ·) (Set.range splitSet) := by
    rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩ hne hsub
    exact hne (congrArg splitSet (hsub_eq hsub))
  let φ := (adjacent_varietyInterval_orderEmbedding (by omega : 1 ≤ n)).trans
    (intervalInclEmbedding hn)
  refine ⟨φ '' Set.range splitSet, hant.image_embedding φ, ?_⟩
  have hmk_range : Cardinal.mk (Set.range splitSet) = Cardinal.continuum.{0} := by
    rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_set_nat]
  have hmk_img := Cardinal.mk_image_embedding_lift φ.toEmbedding (Set.range splitSet)
  rw [hmk_range, Cardinal.lift_continuum] at hmk_img
  simpa using hmk_img

/-- **Corollary `cor:infinite-continuum`**: unconditionally, the subvariety lattice of `W_∞`
has cardinality `2^{ℵ₀}`. -/
theorem card_subvarieties_varietyWInf_eq_continuum :
    Cardinal.mk { K : Set (Bundled.{0} addIdempSemiring.Structure) //
      IsEquationalVariety K ∧ K ⊆ varietyWInf } = Cardinal.continuum := by
  refine le_antisymm (card_subvarieties_le_continuum _ fun _ h ↦ h.1) ?_
  let emb : varietyInterval (varietyW 2) (varietyW 3) ↪
      { K : Set (Bundled.{0} addIdempSemiring.Structure) //
        IsEquationalVariety K ∧ K ⊆ varietyWInf } :=
    ⟨fun K ↦ ⟨K.1, K.2.1, K.2.2.2.trans (varietyW_le_varietyWInf (by omega : 2 ≤ 3))⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : { K // IsEquationalVariety K ∧
        K ⊆ varietyWInf } ↦ x.1) h)⟩
  have hle := Cardinal.lift_mk_le_lift_mk_of_injective emb.injective
  have hcard := card_adjacent_varietyInterval_eq_continuum (n := 2) (by omega)
  simpa [hcard] using hle

end CyclicIntervals

end Papers.arxiv_2610_23478
