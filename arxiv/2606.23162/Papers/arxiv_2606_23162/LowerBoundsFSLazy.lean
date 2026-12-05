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

public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Lazy Random-Bijection Simulation for FS-Model Lower Bounds

Defines the test groups `Z4Pow m = ℤ_4^m` and `Z4Z2 m = ℤ_4^{m-1} × ℤ_2^2`, partial-bijection
tables (`ValidTbl`, `lookupL`, `lookupG`, `unseenL`, `unseenG`), and the lazy random-bijection
FS-model oracle handler `lazyBijHandler`, proving that averaging `fsEval P (transportOp (· * ·) e)`
over a uniformly random bijection `e : G ≃ Fin N` equals running `lazyBijHandler G` from `[]`.

## Main definitions

* `Z4Pow`, `Z4Z2`, `ValidTbl`, `lookupL`, `lookupG`, `unseenL`, `unseenG`,
  `resolveLabelLazy`, `resolveElemLazy`, `lazyBijHandler`.

## Main results

* `card_z4Pow`, `card_z4Z2`, `z4Pow_pow_four`, `z4Z2_pow_four`,
  `card_sq_eq_one_z4Pow`, `card_sq_eq_one_z4Z2`.
* `avgBijection_eq_lazyBij`: exact equivalence between uniform-bijection averaging and
  `lazyBijHandler`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Carriers `H₁ = ℤ_4^m` and `H₂ = ℤ_4^{m-1} × ℤ_2^2` -/

/-- The group `H₁ = ℤ_4^m` of order `4^m`. -/
abbrev Z4Pow (m : ℕ) : Type :=
  Fin m → Multiplicative (ZMod 4)

/-- The group `H₂ = ℤ_4^{m-1} × ℤ_2^2` of order `4^m` (`m ≥ 1`). -/
abbrev Z4Z2 (m : ℕ) : Type :=
  (Fin (m - 1) → Multiplicative (ZMod 4)) × (Fin 2 → Multiplicative (ZMod 2))

/-- Cardinality of `Z4Pow m` is `4 ^ m`. -/
theorem card_z4Pow (m : ℕ) : Fintype.card (Z4Pow m) = 4 ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- Cardinality of `Z4Z2 m` is `4 ^ m` for `m ≥ 1`. -/
theorem card_z4Z2 {m : ℕ} (hm : 1 ≤ m) : Fintype.card (Z4Z2 m) = 4 ^ m := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
    ZMod.card, ZMod.card]
  have h4 : (2 : ℕ) ^ 2 = 4 := by decide
  rw [h4, ← pow_succ, Nat.sub_add_cancel hm]

/-- `Z4Pow m` has exponent dividing `4`. -/
theorem z4Pow_pow_four {m : ℕ} (x : Z4Pow m) : x ^ 4 = 1 := by
  ext j
  apply Multiplicative.toAdd.injective
  simp only [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one]
  have h : ∀ z : ZMod 4, (4 : ℕ) • z = 0 := by decide
  exact h _

/-- `Z4Z2 m` has exponent dividing `4`. -/
theorem z4Z2_pow_four {m : ℕ} (x : Z4Z2 m) : x ^ 4 = 1 := by
  apply Prod.ext
  · ext j
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd ((x.1 j) ^ 4) = Multiplicative.toAdd 1
    simp only [toAdd_pow, toAdd_one]
    have h : ∀ z : ZMod 4, (4 : ℕ) • z = 0 := by decide
    exact h _
  · ext j
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd ((x.2 j) ^ 4) = Multiplicative.toAdd 1
    simp only [toAdd_pow, toAdd_one]
    have h : ∀ z : ZMod 2, (4 : ℕ) • z = 0 := by decide
    exact h _

/-- The `2`-torsion subgroup of `Z4Pow m` has size `2 ^ m`. -/
theorem card_sq_eq_one_z4Pow (m : ℕ) :
    (Finset.univ.filter fun x : Z4Pow m => x ^ 2 = 1).card = 2 ^ m := by
  have hbij : (Finset.univ.filter fun x : Z4Pow m => x ^ 2 = 1).card =
      Fintype.card (Fin m → Fin 2) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun x _ => fun j => ⟨(Multiplicative.toAdd (x j)).val / 2,
        by have := ZMod.val_lt (Multiplicative.toAdd (x j)); omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      ext j
      apply Multiplicative.toAdd.injective
      have hj1 : (2 : ℕ) • Multiplicative.toAdd (x₁ j) = 0 := by
        simpa [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one] using
          congrArg (fun f : Z4Pow m => Multiplicative.toAdd (f j)) h1
      have hj2 : (2 : ℕ) • Multiplicative.toAdd (x₂ j) = 0 := by
        simpa [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one] using
          congrArg (fun f : Z4Pow m => Multiplicative.toAdd (f j)) h2
      have hv : (Multiplicative.toAdd (x₁ j)).val / 2 =
          (Multiplicative.toAdd (x₂ j)).val / 2 := congrArg Fin.val (congrFun hEq j)
      have hdec : ∀ a b : ZMod 4, (2 : ℕ) • a = 0 → (2 : ℕ) • b = 0 →
          a.val / 2 = b.val / 2 → a = b := by decide
      exact hdec _ _ hj1 hj2 hv
    · intro bits _
      refine ⟨fun j => Multiplicative.ofAdd (((2 * (bits j).val : ℕ) : ZMod 4)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext j
        apply Multiplicative.toAdd.injective
        simp only [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one, toAdd_ofAdd]
        have hb : (bits j).val = 0 ∨ (bits j).val = 1 := by have := (bits j).isLt; omega
        rcases hb with h | h <;> rw [h] <;> decide
      · ext j
        change (((2 * (bits j).val : ℕ) : ZMod 4).val / 2) = (bits j).val
        have hlt : 2 * (bits j).val < 4 := by have := (bits j).isLt; omega
        rw [ZMod.val_natCast_of_lt hlt]; omega
  rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The `2`-torsion subgroup of `Z4Z2 m` has size `2 ^ (m + 1)`. -/
theorem card_sq_eq_one_z4Z2 {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun x : Z4Z2 m => x ^ 2 = 1).card = 2 ^ (m + 1) := by
  have hprod : (Finset.univ.filter fun x : Z4Z2 m => x ^ 2 = 1) =
      (Finset.univ.filter fun a : Z4Pow (m - 1) => a ^ 2 = 1) ×ˢ
        (Finset.univ : Finset (Fin 2 → Multiplicative (ZMod 2))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
      Prod.ext_iff, Prod.fst_one, Prod.snd_one]
    have ha : ((a, b) ^ 2).1 = a ^ 2 := rfl
    have hb : ((a, b) ^ 2).2 = b ^ 2 := rfl
    rw [ha, hb]
    have hb2 : b ^ 2 = 1 := by
      ext j; apply Multiplicative.toAdd.injective
      simp only [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one]
      have h : ∀ z : ZMod 2, (2 : ℕ) • z = 0 := by decide
      exact h _
    simp [hb2]
  rw [hprod, Finset.card_product, card_sq_eq_one_z4Pow (m - 1), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card,
    ← pow_add, show m - 1 + 2 = m + 1 by omega]

/-! ### Uniform Fiber Partition and Lazy Random-Bijection Handler -/

private theorem uniformOfFinset_fiber_bind {α β : Type*} [DecidableEq β]
    (S : Finset α) (hS : S.Nonempty) (T : Finset β) (hT : T.Nonempty)
    (f : α → β) (hfMem : ∀ a ∈ S, f a ∈ T)
    (hFiberEq : ∀ b₁ ∈ T, ∀ b₂ ∈ T,
      (S.filter fun a => f a = b₁).card = (S.filter fun a => f a = b₂).card)
    (hFiberNE : ∀ b ∈ T, (S.filter fun a => f a = b).Nonempty) :
    Probability.PMF.uniformOfFinset S hS =
      (Probability.PMF.uniformOfFinset T hT).bind fun b =>
        if hb : b ∈ T then
          Probability.PMF.uniformOfFinset (S.filter fun a => f a = b) (hFiberNE b hb)
        else PMF.pure hS.choose := by
  classical
  have ⟨b₀, hb₀⟩ := hT
  have hS_card : S.card = T.card * (S.filter fun a => f a = b₀).card := by
    rw [Finset.card_eq_sum_card_fiberwise hfMem]
    have hcon : ∀ b ∈ T, (S.filter fun a => f a = b).card = (S.filter fun a => f a = b₀).card :=
      fun b hb => hFiberEq b hb b₀ hb₀
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
  ext a
  rw [Probability.PMF.uniformOfFinset_apply, PMF.bind_apply]
  by_cases haS : a ∈ S
  · have hfaT : f a ∈ T := hfMem a haS
    have hterm : ∀ b : β,
        Probability.PMF.uniformOfFinset T hT b *
          (if hb : b ∈ T then
            Probability.PMF.uniformOfFinset (S.filter fun x => f x = b) (hFiberNE b hb)
          else PMF.pure hS.choose) a =
        if b = f a then (S.card : ENNReal)⁻¹ else 0 := fun b => by
      rw [Probability.PMF.uniformOfFinset_apply]
      by_cases hbT : b ∈ T
      · simp only [hbT, ↓reduceIte, ↓reduceDIte, Probability.PMF.uniformOfFinset_apply,
          Finset.mem_filter, haS, true_and]
        by_cases hbf : b = f a
        · subst hbf
          simp only [↓reduceIte]
          rw [hFiberEq (f a) hfaT b₀ hb₀, hS_card, Nat.cast_mul, ENNReal.mul_inv
            (Or.inl (Nat.cast_ne_zero.mpr (ne_of_gt (Finset.Nonempty.card_pos hT))))
            (Or.inl (ENNReal.natCast_ne_top _))]
        · have hne : f a ≠ b := Ne.symm hbf
          simp [hne, hbf]
      · have hbf : b ≠ f a := fun h => hbT (h ▸ hfaT)
        simp [hbT, hbf]
    simp only [haS, ↓reduceIte]
    rw [tsum_congr hterm, tsum_ite_eq]
  · have hzero : ∀ b : β,
        Probability.PMF.uniformOfFinset T hT b *
          (if hb : b ∈ T then
            Probability.PMF.uniformOfFinset (S.filter fun x => f x = b) (hFiberNE b hb)
          else PMF.pure hS.choose) a = 0 := fun b => by
      rw [Probability.PMF.uniformOfFinset_apply]
      by_cases hbT : b ∈ T
      · simp [Probability.PMF.uniformOfFinset_apply, hbT, haS]
      · simp [hbT]
    simp only [haS, ↓reduceIte]
    rw [tsum_congr hzero, tsum_zero]

/-- A list of pairs represents a partial bijection (both projections nodup). -/
@[expose] def ValidTbl {α β : Type*} (tbl : List (α × β)) : Prop :=
  (tbl.map Prod.fst).Nodup ∧ (tbl.map Prod.snd).Nodup

/-- Look up the right entry paired with `a` in a partial-bijection table. -/
def lookupL {α β : Type*} [DecidableEq α] (a : α) (tbl : List (α × β)) : Option β :=
  (tbl.find? fun p => p.1 == a).map Prod.snd

/-- Look up the left entry paired with `b` in a partial-bijection table. -/
def lookupG {α β : Type*} [DecidableEq β] (b : β) (tbl : List (α × β)) : Option α :=
  (tbl.find? fun p => p.2 == b).map Prod.fst

/-- Characterization of `lookupL a tbl = some b` when keys are nodup. -/
theorem lookupL_eq_some_iff {α β : Type*} [DecidableEq α] {a : α} {b : β}
    {tbl : List (α × β)} (hNodup : (tbl.map Prod.fst).Nodup) :
    lookupL a tbl = some b ↔ (a, b) ∈ tbl := by
  unfold lookupL
  constructor
  · intro h
    cases hf : tbl.find? (fun p => p.1 == a) with
    | none => simp [hf] at h
    | some p =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have hmem : p ∈ tbl := List.mem_of_find?_eq_some hf
      have hpred : (p.1 == a) = true := List.find?_some (p := fun x : α × β => x.1 == a) hf
      rw [beq_iff_eq] at hpred
      rcases p with ⟨a', b'⟩
      dsimp only at h hpred
      subst h hpred; exact hmem
  · intro hmem
    have hex : ∃ p ∈ tbl, (p.1 == a) = true := ⟨(a, b), hmem, beq_self_eq_true a⟩
    obtain ⟨p, hfp⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hpMem : p ∈ tbl := List.mem_of_find?_eq_some hfp
    have hpEq : p.1 = a := beq_iff_eq.mp (List.find?_some (p := fun x : α × β => x.1 == a) hfp)
    have hpb : p = (a, b) := by
      rcases p with ⟨a', b'⟩
      dsimp only at hpEq; subst hpEq
      obtain ⟨i, hi, hti⟩ := List.getElem_of_mem hpMem
      obtain ⟨j, hj, htj⟩ := List.getElem_of_mem hmem
      have hij : i = j := by
        have h1 : (tbl.map Prod.fst)[i]'(by simpa using hi) =
            (tbl.map Prod.fst)[j]'(by simpa using hj) := by
          simp only [List.getElem_map, hti, htj]
        exact (List.Nodup.getElem_inj_iff hNodup).mp h1
      subst hij
      rw [← hti, htj]
    simp [hfp, hpb]

/-- Characterization of `lookupL a tbl = none`. -/
theorem lookupL_eq_none_iff {α β : Type*} [DecidableEq α] {a : α}
    {tbl : List (α × β)} :
    lookupL a tbl = none ↔ a ∉ tbl.map Prod.fst := by
  unfold lookupL
  simp only [Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq, List.mem_map, not_exists,
    not_and]

/-- Characterization of `lookupG b tbl = some a` when values are nodup. -/
theorem lookupG_eq_some_iff {α β : Type*} [DecidableEq β] {a : α} {b : β}
    {tbl : List (α × β)} (hNodup : (tbl.map Prod.snd).Nodup) :
    lookupG b tbl = some a ↔ (a, b) ∈ tbl := by
  unfold lookupG
  constructor
  · intro h
    cases hf : tbl.find? (fun p => p.2 == b) with
    | none => simp [hf] at h
    | some p =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have hmem : p ∈ tbl := List.mem_of_find?_eq_some hf
      have hpred : (p.2 == b) = true := List.find?_some (p := fun x : α × β => x.2 == b) hf
      rw [beq_iff_eq] at hpred
      rcases p with ⟨a', b'⟩
      dsimp only at h hpred
      subst h hpred; exact hmem
  · intro hmem
    have hex : ∃ p ∈ tbl, (p.2 == b) = true := ⟨(a, b), hmem, beq_self_eq_true b⟩
    obtain ⟨p, hfp⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hpMem : p ∈ tbl := List.mem_of_find?_eq_some hfp
    have hpEq : p.2 = b := beq_iff_eq.mp (List.find?_some (p := fun x : α × β => x.2 == b) hfp)
    have hpa : p = (a, b) := by
      rcases p with ⟨a', b'⟩
      dsimp only at hpEq; subst hpEq
      obtain ⟨i, hi, hti⟩ := List.getElem_of_mem hpMem
      obtain ⟨j, hj, htj⟩ := List.getElem_of_mem hmem
      have hij : i = j := by
        have h1 : (tbl.map Prod.snd)[i]'(by simpa using hi) =
            (tbl.map Prod.snd)[j]'(by simpa using hj) := by
          simp only [List.getElem_map, hti, htj]
        exact (List.Nodup.getElem_inj_iff hNodup).mp h1
      subst hij
      rw [← hti, htj]
    simp [hfp, hpa]

/-- Characterization of `lookupG b tbl = none`. -/
theorem lookupG_eq_none_iff {α β : Type*} [DecidableEq β] {b : β}
    {tbl : List (α × β)} :
    lookupG b tbl = none ↔ b ∉ tbl.map Prod.snd := by
  unfold lookupG
  simp only [Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq, List.mem_map, not_exists,
    not_and]

/-- Labels in `Fin N` not yet present in `tbl`. -/
@[expose] def unseenL {N : ℕ} {β : Type*} (tbl : List (Fin N × β)) : Finset (Fin N) :=
  Finset.univ.filter fun u : Fin N => u ∉ tbl.map Prod.fst

/-- Characterization of `unseenL`. -/
theorem unseenL_eq_filter {N : ℕ} {β : Type*} (tbl : List (Fin N × β)) :
    unseenL tbl = Finset.univ.filter (fun u : Fin N => u ∉ tbl.map Prod.fst) := rfl

/-- Elements of `G` not yet present in `tbl`. -/
@[expose] def unseenG {N : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (tbl : List (Fin N × G)) : Finset G :=
  Finset.univ.filter fun g : G => g ∉ tbl.map Prod.snd

/-- Cardinality of `unseenL tbl` when keys are nodup. -/
theorem card_unseenL {N : ℕ} {β : Type*} {tbl : List (Fin N × β)}
    (hNodup : (tbl.map Prod.fst).Nodup) :
    (unseenL tbl).card = N - tbl.length := by
  have h1 : (Finset.univ.filter fun u : Fin N => u ∈ tbl.map Prod.fst).card = tbl.length := by
    have hEq : (Finset.univ.filter fun u : Fin N => u ∈ tbl.map Prod.fst) =
        (tbl.map Prod.fst).toFinset := by
      ext u; simp
    rw [hEq, List.toFinset_card_of_nodup hNodup, List.length_map]
  have hpart : (unseenL tbl).card +
      (Finset.univ.filter fun u : Fin N => u ∈ tbl.map Prod.fst).card = N := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : unseenL tbl ∪ (Finset.univ.filter fun u : Fin N => u ∈ tbl.map Prod.fst) =
          Finset.univ := by
        ext u; simp only [unseenL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact (em (u ∈ tbl.map Prod.fst)).symm
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  omega

/-- Cardinality of `unseenG tbl` when values are nodup. -/
theorem card_unseenG {N : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {tbl : List (Fin N × G)} (hNodup : (tbl.map Prod.snd).Nodup) :
    (unseenG tbl).card = Fintype.card G - tbl.length := by
  have h1 : (Finset.univ.filter fun g : G => g ∈ tbl.map Prod.snd).card = tbl.length := by
    have hEq : (Finset.univ.filter fun g : G => g ∈ tbl.map Prod.snd) =
        (tbl.map Prod.snd).toFinset := by
      ext g; simp
    rw [hEq, List.toFinset_card_of_nodup hNodup, List.length_map]
  have hpart : (unseenG tbl).card +
      (Finset.univ.filter fun g : G => g ∈ tbl.map Prod.snd).card = Fintype.card G := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : unseenG tbl ∪ (Finset.univ.filter fun g : G => g ∈ tbl.map Prod.snd) =
          Finset.univ := by
        ext g; simp only [unseenG, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact (em (g ∈ tbl.map Prod.snd)).symm
      rw [hun, Finset.card_univ]
    · rw [Finset.disjoint_left]; intro g h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  omega

/-- Appending a fresh pair preserves `ValidTbl`. -/
theorem validTbl_append {α β : Type*} {tbl : List (α × β)} (hV : ValidTbl tbl)
    {a : α} {b : β} (ha : a ∉ tbl.map Prod.fst) (hb : b ∉ tbl.map Prod.snd) :
    ValidTbl (tbl ++ [(a, b)]) := by
  constructor
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    exact ⟨hV.1, List.nodup_singleton a, fun x hx y hy hxy => by
      rw [List.mem_singleton.mp hy] at hxy; rw [hxy] at hx; exact ha hx⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    exact ⟨hV.2, List.nodup_singleton b, fun x hx y hy hxy => by
      rw [List.mem_singleton.mp hy] at hxy; rw [hxy] at hx; exact hb hx⟩

/-- Lazy bijection step resolving the preimage of label `u`. -/
@[expose] noncomputable def resolveLabelLazy {N : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    [CommGroup G] (u : Fin N) (tbl : List (Fin N × G)) : PMF (G × List (Fin N × G)) :=
  match lookupL u tbl with
  | some g => PMF.pure (g, tbl)
  | none =>
    if h : (unseenG tbl).Nonempty then
      (Probability.PMF.uniformOfFinset (unseenG tbl) h).map fun g => (g, tbl ++ [(u, g)])
    else PMF.pure (1, tbl)

/-- Lazy bijection step resolving the image of group element `g`. -/
@[expose] noncomputable def resolveElemLazy {N : ℕ} [NeZero N] {G : Type}
    [DecidableEq G] (g : G) (tbl : List (Fin N × G)) : PMF (Fin N × List (Fin N × G)) :=
  match lookupG g tbl with
  | some w => PMF.pure (w, tbl)
  | none =>
    if h : (unseenL tbl).Nonempty then
      (Probability.PMF.uniformOfFinset (unseenL tbl) h).map fun w => (w, tbl ++ [(w, g)])
    else PMF.pure (0, tbl)

/-- Lazy random-bijection handler for a finite abelian group `G` of size `N`. -/
@[expose] noncomputable def lazyBijHandler {N : ℕ} [NeZero N] (G : Type) [Fintype G]
    [DecidableEq G] [CommGroup G] :
    (q : Fin N × Fin N) → StateT (List (Fin N × G)) PMF (fsSpec N q) :=
  fun (u, v) tbl =>
    (resolveLabelLazy u tbl).bind fun x₁ =>
      (resolveLabelLazy v x₁.2).bind fun x₂ =>
        resolveElemLazy (x₁.1 * x₂.1) x₂.2

/-- Characterization of `resolveLabelLazy`. -/
theorem resolveLabelLazy_eq {N : ℕ} {G : Type} [Fintype G] [DecidableEq G] [CommGroup G]
    (u : Fin N) (tbl : List (Fin N × G)) :
    resolveLabelLazy u tbl =
      match lookupL u tbl with
      | some g => PMF.pure (g, tbl)
      | none =>
        if h : (unseenG tbl).Nonempty then
          (Probability.PMF.uniformOfFinset (unseenG tbl) h).map fun g => (g, tbl ++ [(u, g)])
        else PMF.pure (1, tbl) := rfl

/-- Characterization of `resolveElemLazy`. -/
theorem resolveElemLazy_eq {N : ℕ} [NeZero N] {G : Type} [DecidableEq G]
    (g : G) (tbl : List (Fin N × G)) :
    resolveElemLazy g tbl =
      match lookupG g tbl with
      | some w => PMF.pure (w, tbl)
      | none =>
        if h : (unseenL tbl).Nonempty then
          (Probability.PMF.uniformOfFinset (unseenL tbl) h).map fun w => (w, tbl ++ [(w, g)])
        else PMF.pure (0, tbl) := rfl

/-- Evaluation of `lazyBijHandler` on a multiplication query `(u, v)`. -/
theorem lazyBijHandler_apply {N : ℕ} [NeZero N] (G : Type) [Fintype G] [DecidableEq G]
    [CommGroup G] (u v : Fin N) (tbl : List (Fin N × G)) :
    lazyBijHandler G (u, v) tbl =
      (resolveLabelLazy u tbl).bind fun x₁ =>
        (resolveLabelLazy v x₁.2).bind fun x₂ =>
          resolveElemLazy (x₁.1 * x₂.1) x₂.2 := rfl

private def extSet {N : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (tbl : List (Fin N × G)) : Finset (G ≃ Fin N) :=
  Finset.univ.filter fun e : G ≃ Fin N => ∀ p ∈ tbl, e p.2 = p.1

private theorem extSet_append_eq_filter_symm {N : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (tbl : List (Fin N × G)) (u : Fin N) (g : G) :
    extSet (tbl ++ [(u, g)]) = (extSet tbl).filter fun e => e.symm u = g := by
  ext e
  simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
    List.mem_singleton]
  constructor
  · intro h
    refine ⟨fun p hp => h p (Or.inl hp), ?_⟩
    have h1 := h (u, g) (Or.inr rfl)
    exact e.symm_apply_eq.mpr h1.symm
  · rintro ⟨h1, h2⟩ p (hp | rfl)
    · exact h1 p hp
    · exact (e.symm_apply_eq.mp h2).symm

private theorem extSet_append_eq_filter_apply {N : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (tbl : List (Fin N × G)) (w : Fin N) (g : G) :
    extSet (tbl ++ [(w, g)]) = (extSet tbl).filter fun e => e g = w := by
  ext e
  simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
    List.mem_singleton]
  constructor
  · intro h; exact ⟨fun p hp => h p (Or.inl hp), h (w, g) (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ p (hp | rfl)
    · exact h1 p hp
    · exact h2

private theorem extSet_card_eq_symm {N : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (tbl : List (Fin N × G)) (u : Fin N) {g₁ g₂ : G}
    (hg₁ : g₁ ∈ unseenG tbl) (hg₂ : g₂ ∈ unseenG tbl) :
    (extSet (tbl ++ [(u, g₁)])).card = (extSet (tbl ++ [(u, g₂)])).card := by
  have h1 : g₁ ∉ tbl.map Prod.snd := (Finset.mem_filter.mp hg₁).2
  have h2 : g₂ ∉ tbl.map Prod.snd := (Finset.mem_filter.mp hg₂).2
  refine Finset.card_bij (fun e _ => (Equiv.swap g₁ g₂).trans e) ?_ ?_ ?_
  · intro e he
    rw [extSet_append_eq_filter_symm] at he ⊢
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨fun p hp => ?_, ?_⟩
    · have hne1 : p.2 ≠ g₁ := fun h => h1 (List.mem_map.mpr ⟨p, hp, h⟩)
      have hne2 : p.2 ≠ g₂ := fun h => h2 (List.mem_map.mpr ⟨p, hp, h⟩)
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact he.1 p hp
    · simp only [Equiv.symm_trans_apply, he.2, Equiv.symm_swap, Equiv.swap_apply_left]
  · intro e₁ _ e₂ _ hEq
    refine Equiv.ext fun x => ?_
    have h := congrFun (congrArg DFunLike.coe hEq) (Equiv.swap g₁ g₂ x)
    simpa using h
  · intro e he
    refine ⟨(Equiv.swap g₁ g₂).trans e, ?_, by ext x; simp⟩
    rw [extSet_append_eq_filter_symm] at he ⊢
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨fun p hp => ?_, ?_⟩
    · have hne1 : p.2 ≠ g₁ := fun h => h1 (List.mem_map.mpr ⟨p, hp, h⟩)
      have hne2 : p.2 ≠ g₂ := fun h => h2 (List.mem_map.mpr ⟨p, hp, h⟩)
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact he.1 p hp
    · simp only [Equiv.symm_trans_apply, he.2, Equiv.symm_swap, Equiv.swap_apply_right]

private theorem extSet_card_eq_apply {N : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (tbl : List (Fin N × G)) (g : G) {w₁ w₂ : Fin N}
    (hw₁ : w₁ ∈ unseenL tbl) (hw₂ : w₂ ∈ unseenL tbl) :
    (extSet (tbl ++ [(w₁, g)])).card = (extSet (tbl ++ [(w₂, g)])).card := by
  have h1 : w₁ ∉ tbl.map Prod.fst := (Finset.mem_filter.mp hw₁).2
  have h2 : w₂ ∉ tbl.map Prod.fst := (Finset.mem_filter.mp hw₂).2
  refine Finset.card_bij (fun e _ => e.trans (Equiv.swap w₁ w₂)) ?_ ?_ ?_
  · intro e he
    rw [extSet_append_eq_filter_apply] at he ⊢
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨fun p hp => ?_, ?_⟩
    · have hne1 : p.1 ≠ w₁ := fun h => h1 (List.mem_map.mpr ⟨p, hp, h⟩)
      have hne2 : p.1 ≠ w₂ := fun h => h2 (List.mem_map.mpr ⟨p, hp, h⟩)
      simp only [Equiv.trans_apply, he.1 p hp, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [Equiv.trans_apply, he.2, Equiv.swap_apply_left]
  · intro e₁ _ e₂ _ hEq
    refine Equiv.ext fun x => ?_
    have h := congrArg (Equiv.swap w₁ w₂) (congrFun (congrArg DFunLike.coe hEq) x)
    simpa using h
  · intro e he
    refine ⟨e.trans (Equiv.swap w₁ w₂), ?_, by ext x; simp⟩
    rw [extSet_append_eq_filter_apply] at he ⊢
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨fun p hp => ?_, ?_⟩
    · have hne1 : p.1 ≠ w₁ := fun h => h1 (List.mem_map.mpr ⟨p, hp, h⟩)
      have hne2 : p.1 ≠ w₂ := fun h => h2 (List.mem_map.mpr ⟨p, hp, h⟩)
      simp only [Equiv.trans_apply, he.1 p hp, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [Equiv.trans_apply, he.2, Equiv.swap_apply_right]

private theorem ext_resolveLabel_bind {N : ℕ} {G : Type} [Fintype G] [DecidableEq G] [CommGroup G]
    (tbl : List (Fin N × G)) (hV : ValidTbl tbl) (hExt : (extSet tbl).Nonempty)
    (u : Fin N) {β : Type} (F : G → (G ≃ Fin N) → PMF β) :
    (Probability.PMF.uniformOfFinset (extSet tbl) hExt).bind (fun e => F (e.symm u) e) =
      (resolveLabelLazy u tbl).bind fun x =>
        if hx : (extSet x.2).Nonempty then
          (Probability.PMF.uniformOfFinset (extSet x.2) hx).bind fun e => F x.1 e
        else PMF.pure (hExt.choose.symm u) >>= fun g => F g hExt.choose := by
  unfold resolveLabelLazy
  cases hL : lookupL u tbl with
  | some g =>
    have hmem : (u, g) ∈ tbl := (lookupL_eq_some_iff hV.1).mp hL
    simp only [PMF.pure_bind, hExt, ↓reduceDIte]
    ext b; rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun e => ?_
    by_cases he : e ∈ extSet tbl
    · have heg : e.symm u = g :=
        e.symm_apply_eq.mpr ((Finset.mem_filter.mp he).2 (u, g) hmem).symm
      rw [heg]
    · simp [Probability.PMF.uniformOfFinset_apply, he]
  | none =>
    have huNot : u ∉ tbl.map Prod.fst := lookupL_eq_none_iff.mp hL
    have hfMem : ∀ e ∈ extSet tbl, e.symm u ∈ unseenG tbl := fun e he => by
      simp only [unseenG, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
      rintro ⟨p, hp, hpEq⟩
      have heu : e p.2 = p.1 := (Finset.mem_filter.mp he).2 p hp
      rw [hpEq, Equiv.apply_symm_apply] at heu
      exact huNot (List.mem_map.mpr ⟨p, hp, heu.symm⟩)
    obtain ⟨e₀, he₀⟩ := hExt
    have hUG : (unseenG tbl).Nonempty := ⟨e₀.symm u, hfMem e₀ he₀⟩
    have hFiberNE : ∀ g ∈ unseenG tbl, ((extSet tbl).filter fun e => e.symm u = g).Nonempty := by
      intro g hg
      have h0 : ((extSet tbl).filter fun e => e.symm u = e₀.symm u).Nonempty :=
        ⟨e₀, Finset.mem_filter.mpr ⟨he₀, rfl⟩⟩
      have hcard := extSet_card_eq_symm tbl u (hfMem e₀ he₀) hg
      rw [extSet_append_eq_filter_symm, extSet_append_eq_filter_symm] at hcard
      exact Finset.card_pos.mp (hcard ▸ Finset.Nonempty.card_pos h0)
    have hFiberEq : ∀ g₁ ∈ unseenG tbl, ∀ g₂ ∈ unseenG tbl,
        ((extSet tbl).filter fun e => e.symm u = g₁).card =
        ((extSet tbl).filter fun e => e.symm u = g₂).card := fun g₁ hg₁ g₂ hg₂ => by
      rw [← extSet_append_eq_filter_symm, ← extSet_append_eq_filter_symm]
      exact extSet_card_eq_symm tbl u hg₁ hg₂
    have hPart := uniformOfFinset_fiber_bind (extSet tbl) ⟨e₀, he₀⟩ (unseenG tbl) hUG
      (fun e => e.symm u) hfMem hFiberEq hFiberNE
    simp only [hUG, ↓reduceDIte, PMF.bind_map]
    rw [hPart, PMF.bind_bind]
    ext b; rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun g => ?_
    by_cases hg : g ∈ unseenG tbl
    · have hExt' : (extSet (tbl ++ [(u, g)])).Nonempty := by
        rw [extSet_append_eq_filter_symm]; exact hFiberNE g hg
      simp only [hg, ↓reduceDIte, Function.comp_apply, hExt']
      congr 1
      have hEqSet : (extSet tbl).filter (fun e => e.symm u = g) = extSet (tbl ++ [(u, g)]) :=
        (extSet_append_eq_filter_symm tbl u g).symm
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun e => ?_
      by_cases he : e ∈ extSet (tbl ++ [(u, g)])
      · have hsymm : e.symm u = g := by
          rw [extSet_append_eq_filter_symm] at he; exact (Finset.mem_filter.mp he).2
        simp only [hEqSet, hsymm]
      · simp only [hEqSet, Probability.PMF.uniformOfFinset_apply, he, ↓reduceIte, zero_mul]
    · simp [Probability.PMF.uniformOfFinset_apply, hg]

private theorem ext_resolveElem_bind {N : ℕ} [NeZero N] {G : Type} [Fintype G] [DecidableEq G]
    (tbl : List (Fin N × G)) (hV : ValidTbl tbl) (hExt : (extSet tbl).Nonempty)
    (g : G) {β : Type} (F : Fin N → (G ≃ Fin N) → PMF β) :
    (Probability.PMF.uniformOfFinset (extSet tbl) hExt).bind (fun e => F (e g) e) =
      (resolveElemLazy g tbl).bind fun x =>
        if hx : (extSet x.2).Nonempty then
          (Probability.PMF.uniformOfFinset (extSet x.2) hx).bind fun e => F x.1 e
        else PMF.pure (hExt.choose g) >>= fun w => F w hExt.choose := by
  unfold resolveElemLazy
  cases hG : lookupG g tbl with
  | some w =>
    have hmem : (w, g) ∈ tbl := (lookupG_eq_some_iff hV.2).mp hG
    simp only [PMF.pure_bind, hExt, ↓reduceDIte]
    ext b; rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun e => ?_
    by_cases he : e ∈ extSet tbl
    · have hew : e g = w := (Finset.mem_filter.mp he).2 (w, g) hmem
      rw [hew]
    · simp [Probability.PMF.uniformOfFinset_apply, he]
  | none =>
    have hgNot : g ∉ tbl.map Prod.snd := lookupG_eq_none_iff.mp hG
    have hfMem : ∀ e ∈ extSet tbl, e g ∈ unseenL tbl := fun e he => by
      simp only [unseenL, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
      rintro ⟨p, hp, hpEq⟩
      have hew : e p.2 = p.1 := (Finset.mem_filter.mp he).2 p hp
      have hpg : p.2 = g := e.injective (hew.trans hpEq)
      exact hgNot (List.mem_map.mpr ⟨p, hp, hpg⟩)
    obtain ⟨e₀, he₀⟩ := hExt
    have hUL : (unseenL tbl).Nonempty := ⟨e₀ g, hfMem e₀ he₀⟩
    have hFiberNE : ∀ w ∈ unseenL tbl, ((extSet tbl).filter fun e => e g = w).Nonempty := by
      intro w hw
      have h0 : ((extSet tbl).filter fun e => e g = e₀ g).Nonempty :=
        ⟨e₀, Finset.mem_filter.mpr ⟨he₀, rfl⟩⟩
      have hcard := extSet_card_eq_apply tbl g (hfMem e₀ he₀) hw
      rw [extSet_append_eq_filter_apply, extSet_append_eq_filter_apply] at hcard
      exact Finset.card_pos.mp (hcard ▸ Finset.Nonempty.card_pos h0)
    have hFiberEq : ∀ w₁ ∈ unseenL tbl, ∀ w₂ ∈ unseenL tbl,
        ((extSet tbl).filter fun e => e g = w₁).card =
        ((extSet tbl).filter fun e => e g = w₂).card := fun w₁ hw₁ w₂ hw₂ => by
      rw [← extSet_append_eq_filter_apply, ← extSet_append_eq_filter_apply]
      exact extSet_card_eq_apply tbl g hw₁ hw₂
    have hPart := uniformOfFinset_fiber_bind (extSet tbl) ⟨e₀, he₀⟩ (unseenL tbl) hUL
      (fun e => e g) hfMem hFiberEq hFiberNE
    simp only [hUL, ↓reduceDIte, PMF.bind_map]
    rw [hPart, PMF.bind_bind]
    ext b; rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun w => ?_
    by_cases hw : w ∈ unseenL tbl
    · have hExt' : (extSet (tbl ++ [(w, g)])).Nonempty := by
        rw [extSet_append_eq_filter_apply]; exact hFiberNE w hw
      simp only [hw, ↓reduceDIte, Function.comp_apply, hExt']
      congr 1
      have hEqSet : (extSet tbl).filter (fun e => e g = w) = extSet (tbl ++ [(w, g)]) :=
        (extSet_append_eq_filter_apply tbl w g).symm
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun e => ?_
      by_cases he : e ∈ extSet (tbl ++ [(w, g)])
      · have hew : e g = w := by
          rw [extSet_append_eq_filter_apply] at he; exact (Finset.mem_filter.mp he).2
        simp only [hEqSet, hew]
      · simp only [hEqSet, Probability.PMF.uniformOfFinset_apply, he, ↓reduceIte, zero_mul]
    · simp [Probability.PMF.uniformOfFinset_apply, hw]

private theorem resolveLabelLazy_support {N : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    [CommGroup G] (tbl : List (Fin N × G)) (hV : ValidTbl tbl) (hExt : (extSet tbl).Nonempty)
    (u : Fin N) {g : G} {tbl' : List (Fin N × G)}
    (hm : (g, tbl') ∈ (resolveLabelLazy u tbl).support) :
    ValidTbl tbl' ∧ (extSet tbl').Nonempty := by
  unfold resolveLabelLazy at hm
  cases hL : lookupL u tbl with
  | some g₀ =>
    simp only [hL, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm; exact ⟨hV, hExt⟩
  | none =>
    have huNot : u ∉ tbl.map Prod.fst := lookupL_eq_none_iff.mp hL
    obtain ⟨e₀, he₀⟩ := hExt
    have hfMem : e₀.symm u ∈ unseenG tbl := by
      simp only [unseenG, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
      rintro ⟨p, hp, hpEq⟩
      have heu : e₀ p.2 = p.1 := (Finset.mem_filter.mp he₀).2 p hp
      rw [hpEq, Equiv.apply_symm_apply] at heu
      exact huNot (List.mem_map.mpr ⟨p, hp, heu.symm⟩)
    have hUG : (unseenG tbl).Nonempty := ⟨e₀.symm u, hfMem⟩
    simp only [hL, hUG, ↓reduceDIte, PMF.mem_support_map_iff,
      Probability.PMF.mem_support_uniformOfFinset_iff, Prod.mk.injEq] at hm
    obtain ⟨g₁, hg₁, rfl, rfl⟩ := hm
    refine ⟨validTbl_append hV huNot (Finset.mem_filter.mp hg₁).2, ?_⟩
    have hcard := extSet_card_eq_symm tbl u hfMem hg₁
    have h0 : (extSet (tbl ++ [(u, e₀.symm u)])).Nonempty := by
      rw [extSet_append_eq_filter_symm]; exact ⟨e₀, Finset.mem_filter.mpr ⟨he₀, rfl⟩⟩
    exact Finset.card_pos.mp (hcard ▸ Finset.Nonempty.card_pos h0)

private theorem resolveElemLazy_support {N : ℕ} [NeZero N] {G : Type} [Fintype G] [DecidableEq G]
    (tbl : List (Fin N × G)) (hV : ValidTbl tbl) (hExt : (extSet tbl).Nonempty)
    (g : G) {w : Fin N} {tbl' : List (Fin N × G)}
    (hm : (w, tbl') ∈ (resolveElemLazy g tbl).support) :
    ValidTbl tbl' ∧ (extSet tbl').Nonempty := by
  unfold resolveElemLazy at hm
  cases hG : lookupG g tbl with
  | some w₀ =>
    simp only [hG, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm; exact ⟨hV, hExt⟩
  | none =>
    have hgNot : g ∉ tbl.map Prod.snd := lookupG_eq_none_iff.mp hG
    obtain ⟨e₀, he₀⟩ := hExt
    have hfMem : e₀ g ∈ unseenL tbl := by
      simp only [unseenL, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
      rintro ⟨p, hp, hpEq⟩
      have hew : e₀ p.2 = p.1 := (Finset.mem_filter.mp he₀).2 p hp
      exact hgNot (List.mem_map.mpr ⟨p, hp, e₀.injective (hew.trans hpEq)⟩)
    have hUL : (unseenL tbl).Nonempty := ⟨e₀ g, hfMem⟩
    simp only [hG, hUL, ↓reduceDIte, PMF.mem_support_map_iff,
      Probability.PMF.mem_support_uniformOfFinset_iff, Prod.mk.injEq] at hm
    obtain ⟨w₁, hw₁, rfl, rfl⟩ := hm
    refine ⟨validTbl_append hV (Finset.mem_filter.mp hw₁).2 hgNot, ?_⟩
    have hcard := extSet_card_eq_apply tbl g hfMem hw₁
    have h0 : (extSet (tbl ++ [(e₀ g, g)])).Nonempty := by
      rw [extSet_append_eq_filter_apply]; exact ⟨e₀, Finset.mem_filter.mpr ⟨he₀, rfl⟩⟩
    exact Finset.card_pos.mp (hcard ▸ Finset.Nonempty.card_pos h0)

/-- Exact equivalence between averaging `fsEval P (transportOp (· * ·) e)` over extensions
`e ∈ extSet tbl` and running `lazyBijHandler G` from `tbl`. -/
private theorem avgBijection_ext_eq_lazyBij {N : ℕ} [NeZero N] (G : Type) [Fintype G]
    [DecidableEq G] [CommGroup G] {α : Type} (P : ProbOracleComp (fsSpec N) α) :
    ∀ (tbl : List (Fin N × G)), ValidTbl tbl → (hExt : (extSet tbl).Nonempty) →
      (Probability.PMF.uniformOfFinset (extSet tbl) hExt).bind
        (fun e => fsEval P (transportOp (fun x y : G => x * y) e)) =
      (ProbOracleComp.runWith (lazyBijHandler G) P tbl).map Prod.fst := by
  induction P using ProbOracleComp.induction with
  | pure a =>
    intro tbl _ hExt
    simp [fsEval_pure, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind]
  | sample_bind m cont ih =>
    intro tbl hV hExt
    simp_rw [fsEval_bind, fsEval_sample]
    rw [PMF.bind_comm, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    congr 1; funext i
    exact ih i tbl hV hExt
  | query_bind q cont ih =>
    rcases q with ⟨u, v⟩
    intro tbl hV hExt
    have hStep : ∀ e : G ≃ Fin N,
        fsEval (ProbOracleComp.query (u, v) >>= cont) (transportOp (fun x y : G => x * y) e) =
          fsEval (cont (e (e.symm u * e.symm v))) (transportOp (fun x y : G => x * y) e) :=
      fun e => by simp [fsEval_bind, fsEval_query, transportOp_apply]
    simp_rw [hStep]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    dsimp only [lazyBijHandler]
    rw [PMF.bind_bind]
    rw [ext_resolveLabel_bind tbl hV hExt u
      (fun g₁ e => fsEval (cont (e (g₁ * e.symm v))) (transportOp (fun x y : G => x * y) e))]
    ext a; rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun ⟨g₁, tbl₁⟩ => ?_
    by_cases hm1 : (g₁, tbl₁) ∈ (resolveLabelLazy u tbl).support
    · obtain ⟨hV₁, hExt₁⟩ := resolveLabelLazy_support tbl hV hExt u hm1
      simp only [hExt₁, ↓reduceDIte]
      congr 1
      rw [ext_resolveLabel_bind tbl₁ hV₁ hExt₁ v
        (fun g₂ e => fsEval (cont (e (g₁ * g₂))) (transportOp (fun x y : G => x * y) e)),
        PMF.bind_bind, PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun ⟨g₂, tbl₂⟩ => ?_
      by_cases hm2 : (g₂, tbl₂) ∈ (resolveLabelLazy v tbl₁).support
      · obtain ⟨hV₂, hExt₂⟩ := resolveLabelLazy_support tbl₁ hV₁ hExt₁ v hm2
        simp only [hExt₂, ↓reduceDIte]
        congr 1
        rw [ext_resolveElem_bind tbl₂ hV₂ hExt₂ (g₁ * g₂)
          (fun w e => fsEval (cont w) (transportOp (fun x y : G => x * y) e)),
          PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun ⟨w, tbl₃⟩ => ?_
        by_cases hm3 : (w, tbl₃) ∈ (resolveElemLazy (g₁ * g₂) tbl₂).support
        · obtain ⟨hV₃, hExt₃⟩ := resolveElemLazy_support tbl₂ hV₂ hExt₂ (g₁ * g₂) hm3
          simp only [hExt₃, ↓reduceDIte]
          congr 1
          exact congrFun (congrArg DFunLike.coe (ih w tbl₃ hV₃ hExt₃)) a
        · rw [PMF.mem_support_iff, not_not] at hm3; simp [hm3]
      · rw [PMF.mem_support_iff, not_not] at hm2; simp [hm2]
    · rw [PMF.mem_support_iff, not_not] at hm1; simp [hm1]

/-- Averaging `fsEval P` over a uniformly random bijection `e : G ≃ Fin N` equals running
`lazyBijHandler G` from `[]`. -/
theorem avgBijection_eq_lazyBij {N : ℕ} [NeZero N] (G : Type) [Fintype G]
    [DecidableEq G] [CommGroup G] [Nonempty (G ≃ Fin N)] (hCard : Fintype.card G = N)
    {α : Type} (P : ProbOracleComp (fsSpec N) α) :
    ((Probability.PMF.uniformOfFintype (G ≃ Fin N)).bind
        (fun e => fsEval P (transportOp (fun x y : G => x * y) e))) =
      (ProbOracleComp.runWith (lazyBijHandler G) P []).map Prod.fst := by
  have hExt0 : (extSet (N := N) (G := G) []).Nonempty :=
    ⟨Fintype.equivFinOfCardEq hCard, by simp [extSet]⟩
  have hUnif : Probability.PMF.uniformOfFintype (G ≃ Fin N) =
      Probability.PMF.uniformOfFinset (extSet (N := N) (G := G) []) hExt0 := by
    ext e
    have hEq : extSet (N := N) (G := G) [] = Finset.univ := by ext x; simp [extSet]
    simp [Probability.PMF.uniformOfFintype_apply, Probability.PMF.uniformOfFinset_apply, hEq]
  rw [hUnif]
  exact avgBijection_ext_eq_lazyBij G P [] ⟨List.nodup_nil, List.nodup_nil⟩ hExt0


end Papers.arxiv_2606_23162
