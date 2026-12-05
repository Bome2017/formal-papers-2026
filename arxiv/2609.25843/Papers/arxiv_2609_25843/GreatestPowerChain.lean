module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25843.GreatestSubtermClassification
public import Papers.arxiv_2609_25843.Truncations
public import Mathlib.Data.Fintype.Card

/-!
# The Strict Chain `varW k`, Its Join `varM`, and Multiplicative Nilpotency

This module constructs the positive truncation subsemirings `PositiveTruncation k` separating
`varW k < varW (k + 1)` (`k ≥ 1`), the subdirect embedding `maxPlusTailZeroPosTruncEmbedding` of
`MaxPlusTail 0` into the product of `PositiveTruncation k` (`k ≥ 2`) yielding
`⨆_{k ≥ 2} varW k = varM`, multiplicative nilpotency of every nonempty finite member of `varW k`
(`k ≥ 1`) with nilpotency bound `(k - 1) * (m - 1) + 1`, and the finite truncated vector semirings
`TruncVecSemiring n` (`Q_n`) in `varW 2` having exact nilpotency index `n + 1` (`n ≥ 1`), all
proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.PositiveTruncation`,
  `Papers.arxiv_2609_25843.bundled_positiveTruncation_mem_varW`,
  `Papers.arxiv_2609_25843.not_bundled_positiveTruncation_succ_mem_varW`,
  `Papers.arxiv_2609_25843.varW_lt_varW_succ`,
  `Papers.arxiv_2609_25843.strictMonoOn_varW`,
  `Papers.arxiv_2609_25843.maxPlusTailZeroPosTruncEmbedding`,
  `Papers.arxiv_2609_25843.iSup_varW_eq_varM`.
- `Papers.arxiv_2609_25843.IsMulZero`,
  `Papers.arxiv_2609_25843.IsNilpotentMulAt`,
  `Papers.arxiv_2609_25843.IsNilpotentMul`,
  `Papers.arxiv_2609_25843.isNilpotentMulAt_of_finite_mem_varW`,
  `Papers.arxiv_2609_25843.isNilpotentMul_of_finite_mem_varW`,
  `Papers.arxiv_2609_25843.isNilpotentMul_bundled_of_finite_mem_varW`.
- `Papers.arxiv_2609_25843.TruncVecSemiring`,
  `Papers.arxiv_2609_25843.bundled_truncVecSemiring_mem_varW_two`,
  `Papers.arxiv_2609_25843.isNilpotentMulAt_truncVecSemiring_iff`,
  `Papers.arxiv_2609_25843.not_exists_uniform_nilpotencyIndex_varW_two`.

## Source correspondence

- Source file: `SY.tex`, Section 9 (, lines
  868–886), Proposition 9.4.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Positive Truncations, Strict Chain `varW k`, and Join `varM` -/

section PositiveTruncationsAndJoin

/-- Positive-element subsemiring `{1, ..., k}` of `Truncation k` as an
`addIdempSemiring.Substructure`. -/
def PositiveTruncation (k : ℕ) : addIdempSemiring.Substructure (Truncation k) where
  carrier := {x : Truncation k | 1 ≤ x.val.1}
  fun_mem f xs hxs := by
    cases f
    · have h0 : 1 ≤ (xs 0).val.1 := hxs 0
      change 1 ≤ max (xs 0).val.1 (xs 1).val.1; omega
    · have h0 : 1 ≤ (xs 0).val.1 := hxs 0
      have hlt : (xs 0).val.1 < k + 1 := (xs 0).val.2
      change 1 ≤ min ((xs 0).val.1 + (xs 1).val.1) k; omega

/-- Underlying carrier of `PositiveTruncation k`. -/
theorem coe_positiveTruncation (k : ℕ) :
    (PositiveTruncation k : Set (Truncation k)) = {x : Truncation k | 1 ≤ x.val.1} := rfl

/-- Membership in `PositiveTruncation k` holds iff `1 ≤ x.val.1`. -/
@[simp, grind =] theorem mem_positiveTruncation_iff {k : ℕ} {x : Truncation k} :
    x ∈ PositiveTruncation k ↔ 1 ≤ x.val.1 := Iff.rfl

/-- `IsCommMul` instance on `PositiveTruncation k`. -/
instance instIsCommMulPositiveTruncation (k : ℕ) : IsCommMul (PositiveTruncation k) :=
  ⟨fun a b ↦ Subtype.ext (mul_comm a.1 b.1)⟩

private lemma coe_powPos_positiveTruncation {k : ℕ} (x : PositiveTruncation k) :
    ∀ m : ℕ, ((powPos x m : PositiveTruncation k) : Truncation k) = powPos x.1 m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [powPos_succ x (Nat.succ_pos m), powPos_succ x.1 (Nat.succ_pos m),
      AddIdempSemiring.coe_substructure_mul, coe_powPos_positiveTruncation x (m + 1)]

private lemma bundled_positiveTruncation_mem_varM (k : ℕ) :
    AddIdempSemiring.bundled (PositiveTruncation k) ∈ varM := by
  rw [AddIdempSemiring.bundled_substructure_eq]
  exact (isEquationalVariety_iff_closed.mp varM.isEquationalVariety).2.1
    ⟨AddIdempSemiring.bundled (Truncation k), bundled_truncation_mem_varM k,
      ⟨(PositiveTruncation k).subtype⟩⟩

/-- For every `k ≥ 1`, `PositiveTruncation k` belongs to `varW k`. -/
theorem bundled_positiveTruncation_mem_varW {k : ℕ} (hk : 1 ≤ k) :
    AddIdempSemiring.bundled (PositiveTruncation k) ∈ varW k := by
  rw [varW_def, AiVariety.mem_iff, AiVariety.coe_inf, coe_aiVarietyModels]
  refine ⟨bundled_positiveTruncation_mem_varM k, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp he]
  refine (satisfiesEquation_greatestPowEq_iff (S := PositiveTruncation k) k).mpr fun x z ↦ ?_
  apply Subtype.ext; apply Truncation.ext; apply Fin.ext
  rw [AddIdempSemiring.coe_substructure_add, Truncation.val_add, coe_powPos_positiveTruncation,
    Truncation.val_powPos x.1 hk]
  have hx1 : 1 ≤ x.1.val.1 := x.2
  have hkx : k ≤ k * x.1.val.1 := Nat.le_mul_of_pos_right k hx1
  have hz_le : z.1.val.1 ≤ k := Nat.lt_succ_iff.mp z.1.val.2
  omega

/-- For every `k ≥ 1`, `PositiveTruncation (k + 1)` does not belong to `varW k`. -/
theorem not_bundled_positiveTruncation_succ_mem_varW {k : ℕ} (hk : 1 ≤ k) :
    AddIdempSemiring.bundled (PositiveTruncation (k + 1)) ∉ varW k := by
  intro hmem
  rw [varW_def, AiVariety.mem_iff, AiVariety.coe_inf, coe_aiVarietyModels] at hmem
  have hsat := (mem_modelsFinEquations_iff.mp hmem.2) (greatestPowEq k) rfl
  let one : PositiveTruncation (k + 1) :=
    ⟨⟨⟨1, by omega⟩⟩, mem_positiveTruncation_iff.mpr le_rfl⟩
  let top : PositiveTruncation (k + 1) :=
    ⟨Truncation.top (k + 1), mem_positiveTruncation_iff.mpr (by simp)⟩
  have heq := congrArg (fun t : PositiveTruncation (k + 1) ↦ t.1.val.1)
    ((satisfiesEquation_greatestPowEq_iff (S := PositiveTruncation (k + 1)) k).mp hsat one top)
  rw [AddIdempSemiring.coe_substructure_add, Truncation.val_add, coe_powPos_positiveTruncation,
    Truncation.val_powPos one.1 hk] at heq
  change max (min (k * 1) (k + 1)) (k + 1) = min (k * 1) (k + 1) at heq
  omega

/-- For every `k ≥ 1`, `varW k < varW (k + 1)` strictly. -/
theorem varW_lt_varW_succ {k : ℕ} (hk : 1 ≤ k) : varW k < varW (k + 1) :=
  lt_of_le_not_ge (varW_le_varW_succ hk) fun hle ↦
    not_bundled_positiveTruncation_succ_mem_varW hk
      (AiVariety.le_iff.mp hle (bundled_positiveTruncation_mem_varW (by omega)))

private lemma varW_lt_varW_add_succ {a : ℕ} (ha : 1 ≤ a) (d : ℕ) :
    varW a < varW (a + (d + 1)) := by
  induction d with
  | zero => exact varW_lt_varW_succ ha
  | succ d ih =>
    rw [show a + (d + 1 + 1) = (a + (d + 1)) + 1 by omega]
    exact ih.trans (varW_lt_varW_succ (by omega))

/-- The chain `varW` is strictly increasing on `{k : ℕ | 1 ≤ k}`. -/
theorem strictMonoOn_varW : StrictMonoOn varW (Set.Ici 1) := by
  intro a ha b _ hab
  rw [show b = a + ((b - a - 1) + 1) by omega]
  exact varW_lt_varW_add_succ ha (b - a - 1)

/-- Subdirect `addIdempSemiring`-embedding of `MaxPlusTail 0` (the positive-integer max-plus
semiring) into `∏_{k ≥ 2} PositiveTruncation k`. -/
def maxPlusTailZeroPosTruncEmbedding :
    MaxPlusTail 0 ↪[addIdempSemiring] (∀ k : {k : ℕ // 2 ≤ k}, PositiveTruncation k.1) where
  toFun a k := ⟨Truncation.ofMaxPlusHom k.1 a.1, by
    have ha : 1 ≤ a.1.val := a.2
    have hk : 2 ≤ k.1 := k.2
    rw [mem_positiveTruncation_iff, Truncation.val_ofMaxPlusHom]
    omega⟩
  inj' a b hab := by
    let k0 : {k : ℕ // 2 ≤ k} := ⟨max a.1.val b.1.val + 2, by omega⟩
    have h := congrArg (fun t : PositiveTruncation k0.1 ↦ t.1.val.1) (congrFun hab k0)
    change min a.1.val (max a.1.val b.1.val + 2) = min b.1.val (max a.1.val b.1.val + 2) at h
    exact Subtype.ext (MaxPlusNat.ext (by omega))
  map_fun' f x := funext fun k ↦ by
    have hmap := (Truncation.ofMaxPlusHom k.1).map_fun f (fun i ↦ (x i).1)
    exact Subtype.ext hmap
  map_rel' r := r.elim

/-- Coordinate evaluation of `maxPlusTailZeroPosTruncEmbedding`. -/
@[simp, grind =] theorem maxPlusTailZeroPosTruncEmbedding_apply (a : MaxPlusTail 0)
    (k : {k : ℕ // 2 ≤ k}) :
    (maxPlusTailZeroPosTruncEmbedding a k).1 = Truncation.ofMaxPlusHom k.1 a.1 := rfl

/-- The join `⨆_{k ≥ 2} varW k` in `AiVariety` equals the max-plus variety `varM`. -/
theorem iSup_varW_eq_varM : (⨆ (k : ℕ) (_ : 2 ≤ k), varW k) = varM := by
  refine le_antisymm (iSup₂_le fun k _ ↦ varW_def k ▸ inf_le_left) ?_
  let U : AiVariety := ⨆ (k : ℕ) (_ : 2 ≤ k), varW k
  change varM ≤ U
  have htail_le : aiVarietyOf (MaxPlusTail 0) ≤ U ↔
      AddIdempSemiring.bundled (MaxPlusTail 0) ∈ U := by
    rw [AiVariety.le_iff, coe_aiVarietyOf, AddIdempSemiring.variety_def]
    have hcl := isEquationalVariety_iff_closed.mp U.isEquationalVariety
    rw [classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.singleton_subset_iff]
    rfl
  rw [← aiVarietyOf_maxPlusTail 0, htail_le, AiVariety.mem_iff,
    isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp U.isEquationalVariety,
    mem_modelsFinEquations_iff, AddIdempSemiring.bundled_substructure_eq (MaxPlusTail 0)]
  refine fun e he ↦ maxPlusTailZeroPosTruncEmbedding.satisfiesEquation
    (SatisfiesEquation.pi fun k ↦ ?_)
  have hk_mem : Bundled.of (c := addIdempSemiring.Structure) (PositiveTruncation k.1) ∈
      (U : AiClass) := by
    rw [← AddIdempSemiring.bundled_substructure_eq (PositiveTruncation k.1)]
    exact AiVariety.le_iff.mp (le_iSup₂ (f := fun m _ ↦ varW m) k.1 k.2)
      (bundled_positiveTruncation_mem_varW (by omega))
  exact he _ hk_mem

end PositiveTruncationsAndJoin

/-! ### Multiplicative Nilpotency of Finite Members of `varW k` -/

section MultiplicativeNilpotency

/-- An element `b : S` is a multiplicative absorbing zero if `b * x = b` and `x * b = b` for all
`x : S`. -/
def IsMulZero {S : Type*} [Mul S] (b : S) : Prop :=
  ∀ x : S, b * x = b ∧ x * b = b

/-- Definitional equality for `IsMulZero`. -/
theorem isMulZero_def {S : Type*} [Mul S] (b : S) :
    IsMulZero b = ∀ x : S, b * x = b ∧ x * b = b := rfl

/-- Characterization of `IsMulZero`. -/
@[simp, grind =] theorem isMulZero_iff {S : Type*} [Mul S] {b : S} :
    IsMulZero b ↔ ∀ x : S, b * x = b ∧ x * b = b := Iff.rfl

/-- Any two multiplicative absorbing zeros coincide. -/
theorem IsMulZero.eq {S : Type*} [Mul S] {b₁ b₂ : S} (h₁ : IsMulZero b₁) (h₂ : IsMulZero b₂) :
    b₁ = b₂ :=
  (h₁ b₂).1.symm.trans (h₂ b₁).2

/-- The multiplicative magma `(S, *)` is nilpotent of index at most `n` (`1 ≤ n`) if there exists a
multiplicative zero `b : S` such that every nonempty product of length at least `n` equals `b`. -/
def IsNilpotentMulAt {S : Type*} [Mul S] (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ b : S, IsMulZero b ∧
    ∀ (l : List S) (hl : l ≠ []), n ≤ l.length → AddIdempSemiring.listProd l hl = b

/-- Definitional equality for `IsNilpotentMulAt`. -/
theorem isNilpotentMulAt_def {S : Type*} [Mul S] (n : ℕ) :
    IsNilpotentMulAt (S := S) n = (1 ≤ n ∧ ∃ b : S, IsMulZero b ∧
      ∀ (l : List S) (hl : l ≠ []), n ≤ l.length → AddIdempSemiring.listProd l hl = b) := rfl

/-- Characterization of `IsNilpotentMulAt`. -/
@[simp, grind =] theorem isNilpotentMulAt_iff {S : Type*} [Mul S] {n : ℕ} :
    IsNilpotentMulAt (S := S) n ↔ 1 ≤ n ∧ ∃ b : S, IsMulZero b ∧
      ∀ (l : List S) (hl : l ≠ []), n ≤ l.length → AddIdempSemiring.listProd l hl = b := Iff.rfl

/-- The multiplicative magma `(S, *)` is nilpotent if it satisfies `IsNilpotentMulAt n` for some
`n : ℕ`. -/
def IsNilpotentMul (S : Type*) [Mul S] : Prop :=
  ∃ n : ℕ, IsNilpotentMulAt (S := S) n

/-- Definitional equality for `IsNilpotentMul`. -/
theorem isNilpotentMul_def (S : Type*) [Mul S] :
    IsNilpotentMul S = ∃ n : ℕ, IsNilpotentMulAt (S := S) n := rfl

/-- Characterization of `IsNilpotentMul`. -/
@[simp, grind =] theorem isNilpotentMul_iff (S : Type*) [Mul S] :
    IsNilpotentMul S ↔ ∃ n : ℕ, IsNilpotentMulAt (S := S) n := Iff.rfl

private lemma listProd_eq_commWord_eval {S : Type*} [Semigroup S] [IsCommMul S] :
    ∀ (l : List S) (hl : l ≠ []),
      AddIdempSemiring.listProd l hl =
        (⟨(l : Multiset S), by simpa using hl⟩ : CommWord S).eval id
  | [a], _ => by
    rw [AddIdempSemiring.listProd_singleton]
    have hcw : (⟨(([a] : List S) : Multiset S), by simp⟩ : CommWord S) = CommWord.of a :=
      CommWord.ext (by simp)
    rw [hcw, CommWord.eval_of]; rfl
  | a :: b :: t, _ => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have hcw : (⟨((a :: b :: t : List S) : Multiset S), by simp⟩ : CommWord S) =
        CommWord.of a * ⟨((b :: t : List S) : Multiset S), by simp⟩ :=
      CommWord.ext (Multiset.singleton_add a ((b :: t : List S) : Multiset S)).symm
    rw [AddIdempSemiring.listProd_cons_cons, listProd_eq_commWord_eval (b :: t) hbt, hcw,
      CommWord.eval_mul, CommWord.eval_of]; rfl

private lemma eval_replicate_eq_powPos {S : Type*} [Semigroup S] [IsCommMul S] (x : S) :
    ∀ (k : ℕ) (hk : 1 ≤ k),
      (⟨Multiset.replicate k x, by
        intro h; have hc := congrArg Multiset.card h; simp at hc; omega⟩ : CommWord S).eval id =
        powPos x k
  | 0, hk => by omega
  | 1, _ => by
    have hcw : (⟨Multiset.replicate 1 x, by simp⟩ : CommWord S) = CommWord.of x :=
      CommWord.ext (by simp)
    rw [hcw, CommWord.eval_of, id_eq, powPos_one]
  | k + 2, _ => by
    have hcw : (⟨Multiset.replicate (k + 2) x, by simp⟩ : CommWord S) =
        ⟨Multiset.replicate (k + 1) x, by simp⟩ * CommWord.of x := by
      apply CommWord.ext
      change Multiset.replicate (k + 2) x = Multiset.replicate (k + 1) x + {x}
      rw [Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
    rw [hcw, CommWord.eval_mul, CommWord.eval_of, id_eq,
      eval_replicate_eq_powPos x (k + 1) (Nat.succ_pos k), powPos_succ x (Nat.succ_pos k)]

private lemma listProd_eq_of_mem_isMulZero {S : Type*} [Mul S] {b : S} (hb : IsMulZero b) :
    ∀ (l : List S) (hl : l ≠ []), b ∈ l → AddIdempSemiring.listProd l hl = b
  | [a], _, hmem => by
    rw [AddIdempSemiring.listProd_singleton]
    exact (List.mem_singleton.mp hmem).symm
  | a :: c :: t, _, hmem => by
    rw [AddIdempSemiring.listProd_cons_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact (hb _).1
    · rw [listProd_eq_of_mem_isMulZero hb (c :: t) (List.cons_ne_nil c t) htail]
      exact (hb a).2

/-- Every nonempty finite `AddIdempSemiring S` in `varW k` (`k ≥ 1`) has nilpotent multiplicative
reduct of index at most `(k - 1) * (Fintype.card S - 1) + 1`. -/
theorem isNilpotentMulAt_of_finite_mem_varW {S : Type} [AddIdempSemiring S] [Fintype S]
    [Nonempty S] {k : ℕ} (hk : 1 ≤ k) (hSW : AddIdempSemiring.bundled S ∈ varW k) :
    IsNilpotentMulAt (S := S) ((k - 1) * (Fintype.card S - 1) + 1) := by
  classical
  have hSM : AddIdempSemiring.bundled S ∈ varM := (varW_def k ▸ hSW).1
  have hSA : AddIdempSemiring.bundled S ∈ varA := varM_le_varA hSM
  rw [AiVariety.mem_iff, varA_def, coe_aiVarietyModels, mem_modelsFinEquations_iff,
    sigmaA_def] at hSA
  have hA_sat : SatisfiesEquation S eqA.2.1 eqA.2.2 :=
    hSA eqA (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hcomm_sat : SatisfiesEquation S mulCommEq.2.1 mulCommEq.2.2 :=
    hSA mulCommEq (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (commAiAxioms_def ▸ Finset.mem_insert_self _ _))))
  have _ : IsCommMul S := ⟨fun x y ↦ by
    simpa [mulCommEq_def] using hcomm_sat (![x, y] : Fin 2 → S)⟩
  have hA : ∀ x y : S, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hA_sat
  have hk_sat : SatisfiesEquation S (greatestPowEq k).2.1 (greatestPowEq k).2.2 := by
    rw [varW_def, AiVariety.mem_iff, AiVariety.coe_inf, coe_aiVarietyModels] at hSW
    exact (mem_modelsFinEquations_iff.mp hSW.2) (greatestPowEq k) rfl
  have hk' : ∀ x z : S, powPos x k + z = powPos x k :=
    (satisfiesEquation_greatestPowEq_iff k).mp hk_sat
  let x₀ : S := Classical.arbitrary S
  let b : S := powPos x₀ k
  have hnat_le_pow : ∀ x z : S, AddIdempSemiring.natLE z (powPos x k) := fun x z ↦ by
    rw [AddIdempSemiring.natLE_iff, add_comm]; exact hk' x z
  have hpow_eq : ∀ x : S, powPos x k = b := fun x ↦
    AddIdempSemiring.natLE_antisymm (hnat_le_pow x₀ (powPos x k)) (hnat_le_pow x b)
  have hb_top : ∀ z : S, AddIdempSemiring.natLE z b := fun z ↦ hnat_le_pow x₀ z
  have hb_zero : IsMulZero b := fun x ↦ by
    have hbx : b * x = b := AddIdempSemiring.natLE_antisymm (hb_top (b * x))
      (by rw [AddIdempSemiring.natLE_iff, add_comm]; exact hA b x)
    exact ⟨hbx, (IsCommMul.mul_comm x b).trans hbx⟩
  refine ⟨Nat.succ_pos _, b, hb_zero, fun l hl hlen ↦ ?_⟩
  by_cases hbl : b ∈ l
  · exact listProd_eq_of_mem_isMulZero hb_zero l hl hbl
  · let w : CommWord S := ⟨(l : Multiset S), by simpa using hl⟩
    have hw_sub : w.content ⊆ Finset.univ.erase b := fun s hs ↦
      Finset.mem_erase.mpr ⟨fun hEq ↦ hbl (by
        rw [CommWord.mem_content] at hs
        simpa [w, ← hEq] using hs), Finset.mem_univ s⟩
    have hex_ge : ∃ s ∈ Finset.univ.erase b, k ≤ w.count s := by
      by_contra hall
      push Not at hall
      have hsum_le : ∑ s ∈ Finset.univ.erase b, w.count s ≤
          (Finset.univ.erase b).card * (k - 1) := by
        calc
          ∑ s ∈ Finset.univ.erase b, w.count s ≤ ∑ _ ∈ Finset.univ.erase b, (k - 1) :=
            Finset.sum_le_sum fun s hs ↦ Nat.lt_succ_iff.mp (by
              have := hall s hs; omega)
          _ = (Finset.univ.erase b).card * (k - 1) := by
            simp [Finset.sum_const, smul_eq_mul]
      have hlen_le : l.length ≤ ∑ s ∈ Finset.univ.erase b, w.count s := by
        have hw_len : w.length = l.length := by simp [w, CommWord.length_def]
        rw [← hw_len, ← w.sum_count_eq_length]
        exact Finset.sum_le_sum_of_subset hw_sub
      have hcard_erase : (Finset.univ.erase b).card = Fintype.card S - 1 :=
        Finset.card_erase_of_mem (Finset.mem_univ b)
      rw [hcard_erase, Nat.mul_comm] at hsum_le
      omega
    obtain ⟨s, _, hks⟩ := hex_ge
    let ps : CommWord S := ⟨Multiset.replicate k s, by
      intro h; have hc := congrArg Multiset.card h; simp at hc; omega⟩
    have hfac : ps.IsFactorOf w := Multiset.le_iff_count.mpr fun a ↦ by
      change (Multiset.replicate k s).count a ≤ w.count a
      rw [Multiset.count_replicate]
      split_ifs with ha
      · subst ha; exact hks
      · exact Nat.zero_le _
    have hle_b : AddIdempSemiring.natLE b (w.eval id) := by
      have hsub := factor_eval_natLE hA hfac id
      rwa [eval_replicate_eq_powPos s k hk, hpow_eq s] at hsub
    rw [listProd_eq_commWord_eval l hl]
    exact AddIdempSemiring.natLE_antisymm (hb_top (w.eval id)) hle_b

/-- Every nonempty finite `AddIdempSemiring S` in `varW k` (`k ≥ 1`) has nilpotent multiplicative
reduct. -/
theorem isNilpotentMul_of_finite_mem_varW {S : Type} [AddIdempSemiring S] [Finite S] [Nonempty S]
    {k : ℕ} (hk : 1 ≤ k) (hSW : AddIdempSemiring.bundled S ∈ varW k) :
    IsNilpotentMul S := by
  let _ : Fintype S := Fintype.ofFinite S
  exact ⟨(k - 1) * (Fintype.card S - 1) + 1, isNilpotentMulAt_of_finite_mem_varW hk hSW⟩

/-- Bundled formulation: every finite nonempty member `B ∈ varW k` (`k ≥ 1`) has nilpotent
multiplicative reduct. -/
theorem isNilpotentMul_bundled_of_finite_mem_varW (B : Bundled.{0} addIdempSemiring.Structure)
    [Finite B] [Nonempty B] {k : ℕ} (hk : 1 ≤ k) (hBW : B ∈ varW k) :
    @IsNilpotentMul B ⟨fun x y ↦ B.str.funMap addIdempMulFunc ![x, y]⟩ := by
  rcases exists_addIdempSemiring_of_mem_varM (varW_def k ▸ hBW).1 with ⟨inst1, _, hstr, _⟩
  rcases B with ⟨S, str⟩
  dsimp only at inst1 hstr hBW ⊢
  subst hstr
  let _ := inst1
  exact isNilpotentMul_of_finite_mem_varW hk hBW

end MultiplicativeNilpotency

/-! ### Unbounded Nilpotency Index in `varW 2` via `TruncVecSemiring n` (`Q_n`) -/

section TruncVecSemirings

/-- Finite truncated vector semiring `Q_n = ({0, 1}^n \ {0}) ∪ {∞}`, representing nonzero `{0, 1}`
vectors by their nonempty support `s : Finset (Fin n)` together with the absorbing top element
`top`. -/
inductive TruncVecSemiring (n : ℕ) : Type
  /-- Nonzero `{0, 1}`-vector encoded by its nonempty coordinate support `s ⊆ Fin n`. -/
  | elem (s : Finset (Fin n)) (hs : s.Nonempty)
  /-- Absorbing top element `∞` collapsing all vectors with some coordinate at least `2`. -/
  | top
  deriving DecidableEq

namespace TruncVecSemiring

/-- Bijection between `TruncVecSemiring n` and `Finset (Fin n)` sending `top` to `∅`. -/
def equivFinset (n : ℕ) : TruncVecSemiring n ≃ Finset (Fin n) where
  toFun
    | elem s _ => s
    | top => ∅
  invFun s := if hs : s.Nonempty then elem s hs else top
  left_inv x := by
    cases x with
    | elem s hs => exact dite_eq_left hs
    | top => exact dite_eq_right Finset.not_nonempty_empty
  right_inv s := by
    by_cases hs : s.Nonempty
    · simp [hs]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- `Fintype` instance on `TruncVecSemiring n`. -/
instance instFintype (n : ℕ) : Fintype (TruncVecSemiring n) :=
  Fintype.ofEquiv (Finset (Fin n)) (equivFinset n).symm

/-- `Nonempty` instance on `TruncVecSemiring n`, witnessed by `top`. -/
instance instNonempty (n : ℕ) : Nonempty (TruncVecSemiring n) := ⟨top⟩

/-- Cardinality of `TruncVecSemiring n` equals `2 ^ n`. -/
@[simp] theorem card_truncVecSemiring (n : ℕ) :
    Fintype.card (TruncVecSemiring n) = 2 ^ n := by
  rw [Fintype.card_congr (equivFinset n), Fintype.card_finset, Fintype.card_fin]

/-- Addition on `TruncVecSemiring n`: union on nonempty supports, with `top` absorbing. -/
def addOp {n : ℕ} : TruncVecSemiring n → TruncVecSemiring n → TruncVecSemiring n
  | elem s₁ hs₁, elem s₂ _ => elem (s₁ ∪ s₂) (hs₁.mono Finset.subset_union_left)
  | _, _ => top

/-- Multiplication on `TruncVecSemiring n`: disjoint union on disjoint supports, `top` on overlap
or with `top`. -/
def mulOp {n : ℕ} : TruncVecSemiring n → TruncVecSemiring n → TruncVecSemiring n
  | elem s₁ hs₁, elem s₂ _ =>
    if Disjoint s₁ s₂ then elem (s₁ ∪ s₂) (hs₁.mono Finset.subset_union_left) else top
  | _, _ => top

/-- `Add` instance on `TruncVecSemiring n`, given by `addOp`. -/
instance instAdd (n : ℕ) : Add (TruncVecSemiring n) := ⟨addOp⟩

/-- `Mul` instance on `TruncVecSemiring n`, given by `mulOp`. -/
instance instMul (n : ℕ) : Mul (TruncVecSemiring n) := ⟨mulOp⟩

/-- `AddIdempSemiring` instance on `TruncVecSemiring n`. -/
instance instAddIdempSemiring (n : ℕ) : AddIdempSemiring (TruncVecSemiring n) where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [HAdd.hAdd, Add.add, addOp,
    Finset.union_assoc]
  add_comm a b := by cases a <;> cases b <;> simp [HAdd.hAdd, Add.add, addOp, Finset.union_comm]
  add_self a := by cases a <;> simp [HAdd.hAdd, Add.add, addOp]
  mul_assoc a b c := by
    cases a with
    | top => cases b <;> cases c <;> rfl
    | elem s₁ hs₁ =>
      cases b with
      | top => cases c <;> rfl
      | elem s₂ hs₂ =>
        cases c with
        | top =>
          change mulOp (mulOp _ _) top = mulOp _ (mulOp _ top)
          dsimp [mulOp]; split_ifs <;> rfl
        | elem s₃ hs₃ =>
          change mulOp (mulOp _ _) _ = mulOp _ (mulOp _ _)
          dsimp only [mulOp]
          by_cases h12 : Disjoint s₁ s₂ <;> by_cases h23 : Disjoint s₂ s₃ <;>
            by_cases h13 : Disjoint s₁ s₃ <;>
            simp [h12, h23, h13, Finset.union_assoc]
  left_distrib a b c := by
    cases a with
    | top => cases b <;> cases c <;> rfl
    | elem s₁ hs₁ =>
      cases b with
      | top => cases c <;> rfl
      | elem s₂ hs₂ =>
        cases c with
        | top =>
          change mulOp _ (addOp _ top) = addOp (mulOp _ _) (mulOp _ top)
          dsimp [addOp, mulOp]; split_ifs <;> rfl
        | elem s₃ hs₃ =>
          change mulOp _ (addOp _ _) = addOp (mulOp _ _) (mulOp _ _)
          dsimp only [addOp, mulOp]
          by_cases h12 : Disjoint s₁ s₂ <;> by_cases h13 : Disjoint s₁ s₃ <;>
            simp only [Finset.disjoint_union_right, h12, h13, and_self, and_true, and_false,
              ↓reduceIte]
          congr 1; ext i; simp [Finset.mem_union]; tauto
  right_distrib a b c := by
    cases a with
    | top => cases b <;> cases c <;> rfl
    | elem s₁ hs₁ =>
      cases b with
      | top =>
        cases c with
        | top => rfl
        | elem s₃ hs₃ =>
          change mulOp (addOp _ top) _ = addOp (mulOp _ _) (mulOp top _)
          dsimp [addOp, mulOp]; split_ifs <;> rfl
      | elem s₂ hs₂ =>
        cases c with
        | top => rfl
        | elem s₃ hs₃ =>
          change mulOp (addOp _ _) _ = addOp (mulOp _ _) (mulOp _ _)
          dsimp only [addOp, mulOp]
          by_cases h13 : Disjoint s₁ s₃ <;> by_cases h23 : Disjoint s₂ s₃ <;>
            simp only [Finset.disjoint_union_left, h13, h23, and_self, and_true, and_false,
              ↓reduceIte]
          congr 1; ext i; simp [Finset.mem_union]

/-- `CommSemigroup` instance on `TruncVecSemiring n`. -/
instance instCommSemigroup (n : ℕ) : CommSemigroup (TruncVecSemiring n) where
  toSemigroup := (instAddIdempSemiring n).toSemigroup
  mul_comm a b := by
    cases a with
    | top => cases b <;> rfl
    | elem s₁ hs₁ =>
      cases b with
      | top => rfl
      | elem s₂ hs₂ =>
        change mulOp (elem s₁ hs₁) (elem s₂ hs₂) = mulOp (elem s₂ hs₂) (elem s₁ hs₁)
        simp only [mulOp, disjoint_comm]
        split_ifs <;> simp [Finset.union_comm]

/-- Right additive absorption of `top` in `TruncVecSemiring n`. -/
@[simp] theorem add_top {n : ℕ} (x : TruncVecSemiring n) : x + top = top := by
  cases x <;> rfl

/-- Left additive absorption of `top` in `TruncVecSemiring n`. -/
@[simp] theorem top_add {n : ℕ} (x : TruncVecSemiring n) : top + x = top := by
  cases x <;> rfl

/-- Right multiplicative absorption of `top` in `TruncVecSemiring n`. -/
@[simp] theorem mul_top {n : ℕ} (x : TruncVecSemiring n) : x * top = top := by
  cases x <;> rfl

/-- Left multiplicative absorption of `top` in `TruncVecSemiring n`. -/
@[simp] theorem top_mul {n : ℕ} (x : TruncVecSemiring n) : top * x = top := by
  cases x <;> rfl

/-- Every square in `TruncVecSemiring n` equals `top`. -/
@[simp] theorem mul_self {n : ℕ} (x : TruncVecSemiring n) : x * x = top := by
  cases x with
  | top => rfl
  | elem s hs =>
    change (if Disjoint s s then elem (s ∪ s) _ else top) = top
    have hnd : ¬ Disjoint s s := fun hd ↦ hs.ne_empty (disjoint_self.mp hd)
    rw [ite_eq_right hnd]

/-- `TruncVecSemiring.top` is a multiplicative absorbing zero. -/
theorem isMulZero_top (n : ℕ) : IsMulZero (top : TruncVecSemiring n) := fun x ↦
  ⟨top_mul x, mul_top x⟩

end TruncVecSemiring

@[ext]
private structure MaxPlusVecPos (n : ℕ) : Type where
  val : Fin n → MaxPlusNat
  nonzero : ∃ i : Fin n, 1 ≤ (val i).val

private instance instAddIdempSemiringMaxPlusVecPos (n : ℕ) :
    AddIdempSemiring (MaxPlusVecPos n) where
  add a b := ⟨fun i ↦ a.val i + b.val i, by
    obtain ⟨i, hi⟩ := a.nonzero
    exact ⟨i, by rw [MaxPlusNat.val_add]; omega⟩⟩
  mul a b := ⟨fun i ↦ a.val i * b.val i, by
    obtain ⟨i, hi⟩ := a.nonzero
    exact ⟨i, by rw [MaxPlusNat.val_mul]; omega⟩⟩
  add_assoc a b c := MaxPlusVecPos.ext (funext fun i ↦ add_assoc _ _ _)
  add_comm a b := MaxPlusVecPos.ext (funext fun i ↦ add_comm _ _)
  add_self a := MaxPlusVecPos.ext (funext fun i ↦ AddIdempSemiring.add_self _)
  mul_assoc a b c := MaxPlusVecPos.ext (funext fun i ↦ mul_assoc _ _ _)
  left_distrib a b c := MaxPlusVecPos.ext (funext fun i ↦ AddIdempSemiring.left_distrib _ _ _)
  right_distrib a b c := MaxPlusVecPos.ext (funext fun i ↦ AddIdempSemiring.right_distrib _ _ _)

private lemma realize_maxPlusVecPos {n : ℕ} {α : Type*} (t : addIdempSemiring.Term α)
    (v : α → MaxPlusVecPos n) (i : Fin n) :
    (t.realize v).val i = t.realize (fun a ↦ (v a).val i) := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl
  | add _ _ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_addTerm, ← ih₁, ← ih₂]; rfl
  | mul _ _ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_mulTerm, ← ih₁, ← ih₂]; rfl

private lemma filter_val_eq_one_nonempty {n : ℕ} (v : MaxPlusVecPos n)
    (h : ∀ i : Fin n, (v.val i).val ≤ 1) :
    (Finset.univ.filter fun i ↦ (v.val i).val = 1).Nonempty := by
  obtain ⟨i, hi⟩ := v.nonzero
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by have := h i; omega⟩⟩

private def truncVecMap {n : ℕ} (v : MaxPlusVecPos n) : TruncVecSemiring n :=
  if h : ∀ i : Fin n, (v.val i).val ≤ 1 then
    .elem (Finset.univ.filter fun i ↦ (v.val i).val = 1) (filter_val_eq_one_nonempty v h)
  else .top

private def truncVecHom (n : ℕ) : MaxPlusVecPos n →[addIdempSemiring] TruncVecSemiring n :=
  AddIdempSemiring.mkHom truncVecMap
    (fun a b ↦ by
      dsimp only [truncVecMap]
      by_cases ha : ∀ i : Fin n, (a.val i).val ≤ 1 <;>
        by_cases hb : ∀ i : Fin n, (b.val i).val ≤ 1
      · have hab : ∀ i : Fin n, ((a + b).val i).val ≤ 1 := fun i ↦ by
          change (a.val i + b.val i).val ≤ 1
          rw [MaxPlusNat.val_add]; have := ha i; have := hb i; omega
        rw [dite_eq_left hab, dite_eq_left ha, dite_eq_left hb]
        change TruncVecSemiring.elem _ _ = TruncVecSemiring.elem _ _
        congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        change (a.val i + b.val i).val = 1 ↔ (a.val i).val = 1 ∨ (b.val i).val = 1
        rw [MaxPlusNat.val_add]; have := ha i; have := hb i; omega
      · have hnot : ¬ ∀ i : Fin n, ((a + b).val i).val ≤ 1 := by
          push Not at hb ⊢; obtain ⟨i, hi⟩ := hb
          exact ⟨i, by change (a.val i + b.val i).val > 1; rw [MaxPlusNat.val_add]; omega⟩
        rw [dite_eq_right hnot, dite_eq_left ha, dite_eq_right hb]; rfl
      · have hnot : ¬ ∀ i : Fin n, ((a + b).val i).val ≤ 1 := by
          push Not at ha ⊢; obtain ⟨i, hi⟩ := ha
          exact ⟨i, by change (a.val i + b.val i).val > 1; rw [MaxPlusNat.val_add]; omega⟩
        rw [dite_eq_right hnot, dite_eq_right ha, dite_eq_left hb]; rfl
      · have hnot : ¬ ∀ i : Fin n, ((a + b).val i).val ≤ 1 := by
          push Not at ha ⊢; obtain ⟨i, hi⟩ := ha
          exact ⟨i, by change (a.val i + b.val i).val > 1; rw [MaxPlusNat.val_add]; omega⟩
        rw [dite_eq_right hnot, dite_eq_right ha, dite_eq_right hb]; rfl)
    (fun a b ↦ by
      dsimp only [truncVecMap]
      by_cases ha : ∀ i : Fin n, (a.val i).val ≤ 1 <;>
        by_cases hb : ∀ i : Fin n, (b.val i).val ≤ 1
      · by_cases hab : ∀ i : Fin n, ((a * b).val i).val ≤ 1
        · have hdisj : Disjoint (Finset.univ.filter fun i ↦ (a.val i).val = 1)
              (Finset.univ.filter fun i ↦ (b.val i).val = 1) :=
            Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by
              have hi : (a.val i * b.val i).val ≤ 1 := hab i
              rw [MaxPlusNat.val_mul] at hi; omega
          rw [dite_eq_left hab, dite_eq_left ha, dite_eq_left hb]
          change _ = TruncVecSemiring.mulOp _ _
          rw [TruncVecSemiring.mulOp, ite_eq_left hdisj]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          change (a.val i * b.val i).val = 1 ↔ (a.val i).val = 1 ∨ (b.val i).val = 1
          have h12 : (a.val i * b.val i).val ≤ 1 := hab i
          rw [MaxPlusNat.val_mul] at h12 ⊢
          have := ha i; have := hb i; omega
        · have hndisj : ¬ Disjoint (Finset.univ.filter fun i ↦ (a.val i).val = 1)
              (Finset.univ.filter fun i ↦ (b.val i).val = 1) := by
            push Not at hab; obtain ⟨i, hi⟩ := hab
            change (a.val i * b.val i).val > 1 at hi
            rw [MaxPlusNat.val_mul] at hi
            have ha1 := ha i; have hb1 := hb i
            exact Finset.not_disjoint_iff.mpr ⟨i,
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
          rw [dite_eq_right hab, dite_eq_left ha, dite_eq_left hb]
          change TruncVecSemiring.top = TruncVecSemiring.mulOp _ _
          rw [TruncVecSemiring.mulOp, ite_eq_right hndisj]
      · have hnot : ¬ ∀ i : Fin n, ((a * b).val i).val ≤ 1 := by
          push Not at hb ⊢; obtain ⟨i, hi⟩ := hb
          exact ⟨i, by change (a.val i * b.val i).val > 1; rw [MaxPlusNat.val_mul]; omega⟩
        rw [dite_eq_right hnot, dite_eq_left ha, dite_eq_right hb]; rfl
      · have hnot : ¬ ∀ i : Fin n, ((a * b).val i).val ≤ 1 := by
          push Not at ha ⊢; obtain ⟨i, hi⟩ := ha
          exact ⟨i, by change (a.val i * b.val i).val > 1; rw [MaxPlusNat.val_mul]; omega⟩
        rw [dite_eq_right hnot, dite_eq_right ha, dite_eq_left hb]; rfl
      · have hnot : ¬ ∀ i : Fin n, ((a * b).val i).val ≤ 1 := by
          push Not at ha ⊢; obtain ⟨i, hi⟩ := ha
          exact ⟨i, by change (a.val i * b.val i).val > 1; rw [MaxPlusNat.val_mul]; omega⟩
        rw [dite_eq_right hnot, dite_eq_right ha, dite_eq_right hb]; rfl)

private lemma truncVecHom_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (truncVecHom n) := by
  intro y
  cases y with
  | elem s hs =>
    let v : MaxPlusVecPos n := ⟨fun i ↦ if i ∈ s then ⟨1⟩ else ⟨0⟩, by
      obtain ⟨i, hi⟩ := hs; exact ⟨i, by simp [hi]⟩⟩
    refine ⟨v, ?_⟩
    have hv : ∀ i : Fin n, (v.val i).val ≤ 1 := fun i ↦ by dsimp [v]; split_ifs <;> decide
    change truncVecMap v = TruncVecSemiring.elem s hs
    rw [truncVecMap, dite_eq_left hv]
    congr 1; ext i; by_cases hi : i ∈ s <;> simp [v, hi]
  | top =>
    let v : MaxPlusVecPos n := ⟨fun _ ↦ ⟨2⟩, ⟨⟨0, hn⟩, by decide⟩⟩
    refine ⟨v, ?_⟩
    have hv : ¬ ∀ i : Fin n, (v.val i).val ≤ 1 := fun h ↦ by
      have := h ⟨0, hn⟩; change 2 ≤ 1 at this; omega
    change truncVecMap v = TruncVecSemiring.top
    rw [truncVecMap, dite_eq_right hv]

/-- For every `n : ℕ`, the finite semiring `TruncVecSemiring n` (`Q_n`) belongs to `varW 2`. -/
theorem bundled_truncVecSemiring_mem_varW_two (n : ℕ) :
    AddIdempSemiring.bundled (TruncVecSemiring n) ∈ varW 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (AddIdempSemiring.bundled (TruncVecSemiring 0)) := ⟨fun a b ↦ by
      cases a with
      | top =>
        cases b with
        | top => rfl
        | elem s hs => obtain ⟨i, _⟩ := hs; exact Fin.elim0 i
      | elem s hs => obtain ⟨i, _⟩ := hs; exact Fin.elim0 i⟩
    have htriv : AddIdempSemiring.bundled (TruncVecSemiring 0) ∈ trivialAiVariety :=
      mem_trivialAiVariety_iff.mpr hsub
    exact AiVariety.le_iff.mp (bot_le : trivialAiVariety ≤ varW 2) htriv
  · have hM : AddIdempSemiring.bundled (TruncVecSemiring n) ∈ varM := by
      rw [varM_def, AiVariety.mem_iff, coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff]
      intro e he
      have hsub : SatisfiesEquation (MaxPlusVecPos n) e.2.1 e.2.2 := fun v ↦
        MaxPlusVecPos.ext (funext fun i ↦
          (realize_maxPlusVecPos e.2.1 v i).trans
            ((he fun a ↦ (v a).val i).trans (realize_maxPlusVecPos e.2.2 v i).symm))
      exact SatisfiesEquation.of_surjective (truncVecHom n) (truncVecHom_surjective hn) hsub
    rw [varW_def, AiVariety.mem_iff, AiVariety.coe_inf, coe_aiVarietyModels]
    refine ⟨hM, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp he]
    refine (satisfiesEquation_greatestPowEq_iff (S := TruncVecSemiring n) 2).mpr fun x z ↦ ?_
    rw [powPos_two, TruncVecSemiring.mul_self, TruncVecSemiring.top_add]

private lemma listProd_basis_truncVec {n : ℕ} :
    ∀ (L : List (Fin n)) (hL : L ≠ []) (hnd : L.Nodup),
      AddIdempSemiring.listProd
        (L.map fun i ↦ TruncVecSemiring.elem {i} (Finset.singleton_nonempty i))
        (by simpa using hL) =
      TruncVecSemiring.elem L.toFinset (by
        obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hL
        exact ⟨a, by simp⟩)
  | [a], _, _ => by simp
  | a :: b :: t, _, hnd => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have hnd' : (b :: t).Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ b :: t := (List.nodup_cons.mp hnd).1
    have hmap : ((a :: b :: t).map fun i ↦
          TruncVecSemiring.elem ({i} : Finset (Fin n)) (Finset.singleton_nonempty i)) =
        TruncVecSemiring.elem {a} (Finset.singleton_nonempty a) ::
          TruncVecSemiring.elem {b} (Finset.singleton_nonempty b) ::
          t.map fun i ↦ TruncVecSemiring.elem {i} (Finset.singleton_nonempty i) := rfl
    have hmap' : ((b :: t).map fun i ↦
          TruncVecSemiring.elem ({i} : Finset (Fin n)) (Finset.singleton_nonempty i)) =
        TruncVecSemiring.elem {b} (Finset.singleton_nonempty b) ::
          t.map fun i ↦ TruncVecSemiring.elem {i} (Finset.singleton_nonempty i) := rfl
    have hih := listProd_basis_truncVec (b :: t) hbt hnd'
    rw [AddIdempSemiring.listProd_eq_of_eq hmap _ (List.cons_ne_nil _ _),
      AddIdempSemiring.listProd_cons_cons,
      AddIdempSemiring.listProd_eq_of_eq hmap'.symm _ (by simp), hih]
    have hdisj : Disjoint ({a} : Finset (Fin n)) (b :: t).toFinset :=
      Finset.disjoint_singleton_left.mpr (by simpa using ha_not)
    change TruncVecSemiring.mulOp _ _ = _
    rw [TruncVecSemiring.mulOp, ite_eq_left hdisj]
    congr 1; simp [Finset.insert_comm]

private lemma truncVec_listProd_ne_top_card {n : ℕ} :
    ∀ (l : List (TruncVecSemiring n)) (hl : l ≠ []),
      AddIdempSemiring.listProd l hl ≠ TruncVecSemiring.top →
      ∃ s : Finset (Fin n), ∃ hs : s.Nonempty,
        AddIdempSemiring.listProd l hl = TruncVecSemiring.elem s hs ∧ l.length ≤ s.card
  | [a], _, hne => by
    cases a with
    | top => exact (hne rfl).elim
    | elem s hs => exact ⟨s, hs, rfl, by simpa using hs.card_pos⟩
  | a :: b :: t, _, hne => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    rw [AddIdempSemiring.listProd_cons_cons] at hne ⊢
    cases a with
    | top =>
      rw [TruncVecSemiring.top_mul] at hne
      exact (hne rfl).elim
    | elem s₁ hs₁ =>
      have hbt_ne : AddIdempSemiring.listProd (b :: t) hbt ≠ TruncVecSemiring.top := fun h0 ↦ by
        rw [h0, TruncVecSemiring.mul_top] at hne
        exact hne rfl
      obtain ⟨s₂, hs₂, heq, hlen⟩ := truncVec_listProd_ne_top_card (b :: t) hbt hbt_ne
      rw [heq] at hne ⊢
      change TruncVecSemiring.mulOp (TruncVecSemiring.elem s₁ hs₁) (TruncVecSemiring.elem s₂ hs₂) ≠
        TruncVecSemiring.top at hne
      rw [TruncVecSemiring.mulOp] at hne
      have hdisj : Disjoint s₁ s₂ := by
        by_contra hnd
        rw [ite_eq_right hnd] at hne
        exact hne rfl
      refine ⟨s₁ ∪ s₂, hs₁.mono Finset.subset_union_left, ?_, ?_⟩
      · change TruncVecSemiring.mulOp _ _ = _
        rw [TruncVecSemiring.mulOp, ite_eq_left hdisj]
      · rw [Finset.card_union_of_disjoint hdisj]
        have h1 : 1 ≤ s₁.card := hs₁.card_pos
        simp only [List.length_cons] at hlen ⊢
        omega

/-- For `n ≥ 1`, `TruncVecSemiring n` (`Q_n`) is multiplicatively nilpotent at index `m` if and
only if `n + 1 ≤ m` (so its exact nilpotency index is `n + 1`). -/
theorem isNilpotentMulAt_truncVecSemiring_iff {n m : ℕ} (hn : 1 ≤ n) :
    IsNilpotentMulAt (S := TruncVecSemiring n) m ↔ n + 1 ≤ m := by
  refine ⟨fun ⟨_, b, hb, hprod⟩ ↦ ?_, fun hm ↦ ?_⟩
  · have hbt : b = TruncVecSemiring.top := hb.eq (TruncVecSemiring.isMulZero_top n)
    subst hbt
    by_contra hlt
    have hmn : m ≤ n := by omega
    let l₀ : List (TruncVecSemiring n) :=
      (List.finRange n).map fun i ↦ TruncVecSemiring.elem {i} (Finset.singleton_nonempty i)
    have hfin_ne : List.finRange n ≠ [] := List.length_pos_iff_ne_nil.mp (by simp; omega)
    have hl₀_ne : l₀ ≠ [] := by simpa [l₀] using hfin_ne
    have hl₀_len : m ≤ l₀.length := by simp [l₀, hmn]
    have htop := hprod l₀ hl₀_ne hl₀_len
    have hbas := listProd_basis_truncVec (List.finRange n) hfin_ne (List.nodup_finRange n)
    change AddIdempSemiring.listProd l₀ hl₀_ne = _ at hbas
    rw [htop] at hbas
    cases hbas
  · refine ⟨by omega, TruncVecSemiring.top, TruncVecSemiring.isMulZero_top n,
      fun l hl hlen ↦ ?_⟩
    by_contra hne
    obtain ⟨s, _, _, hcard⟩ := truncVec_listProd_ne_top_card l hl hne
    have hs_le : s.card ≤ n := by
      simpa using Finset.card_le_univ s
    omega

/-- Even among finite nonempty members of `varW 2`, there is no uniform upper bound on
multiplicative nilpotency index. -/
theorem not_exists_uniform_nilpotencyIndex_varW_two :
    ¬ ∃ N : ℕ, ∀ (S : Type) [AddIdempSemiring S] [Finite S] [Nonempty S],
      AddIdempSemiring.bundled S ∈ varW 2 → IsNilpotentMulAt (S := S) N := by
  rintro ⟨N, hN⟩
  have hQ := hN (TruncVecSemiring (N + 1)) (bundled_truncVecSemiring_mem_varW_two (N + 1))
  rw [isNilpotentMulAt_truncVecSemiring_iff (Nat.succ_pos N)] at hQ
  omega

end TruncVecSemirings

end Papers.arxiv_2609_25843
