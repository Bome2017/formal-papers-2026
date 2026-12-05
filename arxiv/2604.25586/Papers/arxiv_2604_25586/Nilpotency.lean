module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Nilpotency and
   Frattini theory for transposed Poisson algebras", arXiv:2604.25586 (v2),
   https://arxiv.org/abs/2604.25586, DOI: https://doi.org/10.1142/s0219498828500144. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.25586/README.md.
-/

public import Papers.arxiv_2604_25586.BasicProperties
public import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Engel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Algebra.Lie.Nilradical

/-!
# Nilpotency and Engel's Theorem for Transposed Poisson Algebras

This module formalizes the Engel theorem, nilpotent ideal sums, and finite-dimensional idempotent
results from Section 3.1 of Jin and Hong (`arXiv:2604.25586v2`) under standard Lean axioms.

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`, §3.1):
- Theorem `\label{Engelthm}` (L567–569): `isDialgebraNilpotent_iff_assoc_and_lie`,
  `isDialgebraNilpotent_subalgebra_iff_assoc_and_lie`.
- Corollary `\label{realEngelthm}` (L592–594): `LieOfBracket`,
  `isLieNilpotent_iff_forall_leftBrOp_nilpotent`, `isAssocNilpotent_iff_forall_leftMulOp_nilpotent`,
  `isDialgebraNilpotent_iff_forall_ops_nilpotent`.
- Corollary (L606–608): `isDialgebraNilpotent_sup_ideals`, `isDialgebraNilpotent_nilRadical`,
  `existsUnique_max_nilpotent_ideal`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

private lemma map_eq_bot_iff_of_inj {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : M →ₗ[K] N} (hf : Function.Injective f)
    (S : Submodule K M) : S.map f = ⊥ ↔ S = ⊥ :=
  ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr (hf <| by
      rw [map_zero]
      exact (Submodule.mem_bot K).mp (h ▸ Submodule.mem_map_of_mem hx)),
   fun h ↦ by rw [h, Submodule.map_bot]⟩

/-! ### 1. Series Comparison and Theorem `Engelthm` -/

section SeriesComparison

/-- `lieLowerCentralSeries B U` is antitone whenever `U` is closed under `B`. -/
theorem lieLowerCentralSeries_antitone {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]
    {B : P →ₗ[K] P →ₗ[K] P} {U : Submodule K P} (hU : ∀ x ∈ U, ∀ y ∈ U, B x y ∈ U) :
    Antitone (lieLowerCentralSeries B U) :=
  antitone_nat_of_succ_le fun n ↦ by
    induction n with
    | zero =>
      rw [lieLowerCentralSeries_succ, lieLowerCentralSeries_zero, bilinSpan_le_iff]
      exact hU
    | succ m ihm =>
      rw [lieLowerCentralSeries_succ B U (m + 1)]
      nth_rw 2 [lieLowerCentralSeries_succ B U m]
      exact bilinSpan_mono le_rfl ihm

variable {K P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

/-- Every term of `assocLowerCentralSeries` is contained in `lowerCentralSeries`. -/
theorem assocLowerCentralSeries_le_lowerCentralSeries (B : P →ₗ[K] P →ₗ[K] P)
    (U : Submodule K P) :
    ∀ n : ℕ, assocLowerCentralSeries K U n ≤ lowerCentralSeries (LinearMap.mul K P) B U n
  | 0 => by simp
  | n + 1 => by
      rw [assocLowerCentralSeries_succ, lowerCentralSeries_succ]
      refine le_iSup_of_le ⟨0, Nat.zero_lt_succ n⟩ ?_
      simp only [Nat.sub_zero, lowerCentralSeries_zero]
      exact le_sup_of_le_left
        (bilinSpan_mono le_rfl (assocLowerCentralSeries_le_lowerCentralSeries B U n))

/-- Every term of `lieLowerCentralSeries` is contained in `lowerCentralSeries`. -/
theorem lieLowerCentralSeries_le_lowerCentralSeries (B : P →ₗ[K] P →ₗ[K] P)
    (U : Submodule K P) :
    ∀ n : ℕ, lieLowerCentralSeries B U n ≤ lowerCentralSeries (LinearMap.mul K P) B U n
  | 0 => by simp
  | n + 1 => by
      rw [lieLowerCentralSeries_succ, lowerCentralSeries_succ]
      refine le_iSup_of_le ⟨0, Nat.zero_lt_succ n⟩ ?_
      simp only [Nat.sub_zero, lowerCentralSeries_zero]
      exact le_sup_of_le_right
        (bilinSpan_mono le_rfl (lieLowerCentralSeries_le_lowerCentralSeries B U n))

/-- Monotonicity of `assocLowerCentralSeries` in the initial submodule. -/
theorem assocLowerCentralSeries_mono {U V : Submodule K P} (h : U ≤ V) :
    ∀ n : ℕ, assocLowerCentralSeries K U n ≤ assocLowerCentralSeries K V n
  | 0 => by simpa only [assocLowerCentralSeries_zero] using h
  | n + 1 => by
      rw [assocLowerCentralSeries_succ, assocLowerCentralSeries_succ]
      exact bilinSpan_mono h (assocLowerCentralSeries_mono h n)

/-- `assocLowerCentralSeries K U` is antitone whenever `U` is closed under multiplication. -/
theorem assocLowerCentralSeries_antitone {U : Submodule K P}
    (hU : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U) : Antitone (assocLowerCentralSeries K U) :=
  antitone_nat_of_succ_le fun n ↦ by
    induction n with
    | zero =>
      rw [assocLowerCentralSeries_succ, assocLowerCentralSeries_zero, bilinSpan_le_iff]
      exact hU
    | succ m ihm =>
      rw [assocLowerCentralSeries_succ U (m + 1)]
      nth_rw 2 [assocLowerCentralSeries_succ U m]
      exact bilinSpan_mono le_rfl ihm

/-- Product of two terms of `assocLowerCentralSeries` of `⊤`: `P_A^a · P_A^b = P_A^(a+b+1)`. -/
theorem bilinSpan_mul_assocLowerCentralSeries (a b : ℕ) :
    bilinSpan (LinearMap.mul K P) (assocLowerCentralSeries K (⊤ : Submodule K P) a)
      (assocLowerCentralSeries K (⊤ : Submodule K P) b) =
      assocLowerCentralSeries K (⊤ : Submodule K P) (a + b + 1) := by
  induction a with
  | zero => simp only [assocLowerCentralSeries_zero, zero_add, assocLowerCentralSeries_succ]
  | succ m ihm =>
    refine le_antisymm ?_ ?_
    · rw [assocLowerCentralSeries_succ, bilinSpan_le_iff]
      intro u hu v hv
      refine bilinSpan_induction (motive := fun y ↦ y * v ∈ assocLowerCentralSeries K ⊤
        (m + 1 + b + 1)) hu ?_ (by simp)
        (fun a₁ a₂ hx hy ↦ add_mul a₁ a₂ v ▸ Submodule.add_mem _ hx hy)
        (fun c a₁ hx ↦ smul_mul_assoc c a₁ v ▸ Submodule.smul_mem _ c hx)
      intro x hx w hw
      change (x * w) * v ∈ assocLowerCentralSeries K ⊤ (m + 1 + b + 1)
      rw [mul_assoc, show m + 1 + b + 1 = (m + b + 1) + 1 by omega, assocLowerCentralSeries_succ]
      exact apply_mem_bilinSpan hx (ihm ▸ apply_mem_bilinSpan hw hv)
    · rw [show m + 1 + b + 1 = (m + b + 1) + 1 by omega, assocLowerCentralSeries_succ, ← ihm,
        bilinSpan_le_iff]
      intro x hx z hz
      set W := bilinSpan (LinearMap.mul K P) (assocLowerCentralSeries K ⊤ (m + 1))
        (assocLowerCentralSeries K ⊤ b)
      refine bilinSpan_induction (motive := fun y ↦ x * y ∈ W) hz ?_ (by simp)
        (fun a₁ a₂ hu hv ↦ mul_add x a₁ a₂ ▸ W.add_mem hu hv)
        (fun c a₁ hu ↦ mul_smul_comm c x a₁ ▸ W.smul_mem c hu)
      intro w hw v hv
      change x * (w * v) ∈ W
      rw [← mul_assoc]
      exact apply_mem_bilinSpan
        (by
          rw [assocLowerCentralSeries_succ]
          exact apply_mem_bilinSpan hx hw) hv

/-- Pushforward of `lowerCentralSeries` from a subalgebra subtype to the ambient algebra. -/
theorem map_lowerCentralSeries_subtype {B : P →ₗ[K] P →ₗ[K] P}
    (A : DialgebraSubalgebra (LinearMap.mul K P) B) :
    ∀ n : ℕ,
      (lowerCentralSeries A.restrictMul A.restrictBr (⊤ : Submodule K ↥A) n).map
        A.toSubmodule.subtype =
      lowerCentralSeries (LinearMap.mul K P) B A.toSubmodule n
  | 0 => by simp only [lowerCentralSeries_zero, Submodule.map_top, Submodule.range_subtype]
  | n + 1 => by
      rw [lowerCentralSeries_succ, lowerCentralSeries_succ, Submodule.map_iSup]
      refine iSup_congr fun i ↦ by
        rw [Submodule.map_sup,
          map_bilinSpan_of_intertwine A.toSubmodule.subtype A.restrictMul (LinearMap.mul K P)
            (fun x y ↦ (A.coe_restrictMul x y).symm),
          map_bilinSpan_of_intertwine A.toSubmodule.subtype A.restrictBr B
            (fun x y ↦ (A.coe_restrictBr x y).symm),
          map_lowerCentralSeries_subtype A i.val, map_lowerCentralSeries_subtype A (n - i.val)]

/-- Pushforward of `assocLowerCentralSeries` from a subalgebra subtype to the ambient algebra. -/
theorem map_assocLowerCentralSeries_subtype {B : P →ₗ[K] P →ₗ[K] P}
    (A : DialgebraSubalgebra (LinearMap.mul K P) B) :
    ∀ n : ℕ,
      (assocLowerCentralSeries K (⊤ : Submodule K ↥A) n).map A.toSubmodule.subtype =
        assocLowerCentralSeries K A.toSubmodule n
  | 0 => by simp only [assocLowerCentralSeries_zero, Submodule.map_top, Submodule.range_subtype]
  | n + 1 => by
      rw [assocLowerCentralSeries_succ, assocLowerCentralSeries_succ,
        map_bilinSpan_of_intertwine A.toSubmodule.subtype (LinearMap.mul K ↥A)
          (LinearMap.mul K P) (fun x y ↦ (DialgebraSubalgebra.coe_mul A x y).symm),
        Submodule.map_top, Submodule.range_subtype, map_assocLowerCentralSeries_subtype A n]

/-- Pushforward of `lieLowerCentralSeries` from a subalgebra subtype to the ambient algebra. -/
theorem map_lieLowerCentralSeries_subtype {B : P →ₗ[K] P →ₗ[K] P}
    (A : DialgebraSubalgebra (LinearMap.mul K P) B) :
    ∀ n : ℕ,
      (lieLowerCentralSeries A.restrictBr (⊤ : Submodule K ↥A) n).map A.toSubmodule.subtype =
        lieLowerCentralSeries B A.toSubmodule n
  | 0 => by simp only [lieLowerCentralSeries_zero, Submodule.map_top, Submodule.range_subtype]
  | n + 1 => by
      rw [lieLowerCentralSeries_succ, lieLowerCentralSeries_succ,
        map_bilinSpan_of_intertwine A.toSubmodule.subtype A.restrictBr B
          (fun x y ↦ (A.coe_restrictBr x y).symm),
        Submodule.map_top, Submodule.range_subtype, map_lieLowerCentralSeries_subtype A n]

end SeriesComparison

section EngelTheoremHelpers

variable {K P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

private inductive OpStep (P : Type*) | mul (x : P) (d : ℕ) | br (x : P) (d : ℕ)
private def OpStep.weight {P : Type*} : OpStep P → ℕ | .mul _ d | .br _ d => d
private def OpStep.isBr {P : Type*} : OpStep P → ℕ | .mul _ _ => 0 | .br _ _ => 1
private def OpStep.isMul {P : Type*} : OpStep P → ℕ | .mul _ _ => 1 | .br _ _ => 0
private def OpStep.eval (B : P →ₗ[K] P →ₗ[K] P) : OpStep P → Module.End K P
  | .mul x _ => leftMulOp K x | .br x _ => leftBrOp B x
variable (K) in
private def OpStep.Valid : OpStep P → Prop
  | .mul x d | .br x d => 1 ≤ d ∧ x ∈ assocLowerCentralSeries K (⊤ : Submodule K P) (d - 1)
private def evalWord (B : P →ₗ[K] P →ₗ[K] P) : List (OpStep P) → Module.End K P
  | [] => LinearMap.id | s :: ws => s.eval B ∘ₗ evalWord B ws
private def wordWeight {P : Type*} (w : List (OpStep P)) : ℕ := (w.map OpStep.weight).sum
private def mulCount {P : Type*} (w : List (OpStep P)) : ℕ := (w.map OpStep.isMul).sum
private def brCount {P : Type*} (w : List (OpStep P)) : ℕ := (w.map OpStep.isBr).sum
private def invCount {P : Type*} : List (OpStep P) → ℕ
  | [] => 0 | .mul _ _ :: ws => invCount ws | .br _ _ :: ws => mulCount ws + invCount ws

private lemma evalWord_append (B : P →ₗ[K] P →ₗ[K] P) (w₁ w₂ : List (OpStep P)) :
    evalWord B (w₁ ++ w₂) = evalWord B w₁ ∘ₗ evalWord B w₂ := by
  induction w₁ with
  | nil => simp [evalWord]
  | cons _ _ ih => simp only [List.cons_append, evalWord, ih, LinearMap.comp_assoc]

private lemma invCount_append {P : Type*} (w₁ w₂ : List (OpStep P)) :
    invCount (w₁ ++ w₂) = invCount w₁ + brCount w₁ * mulCount w₂ + invCount w₂ := by
  induction w₁ with
  | nil => simp [invCount, brCount]
  | cons s _ ih =>
    cases s with
    | mul x d =>
      simp only [List.cons_append, invCount, brCount, mulCount, List.map_cons,
        List.sum_cons, OpStep.isBr, zero_add, ih]
    | br x d =>
      simp only [List.cons_append, invCount, brCount, mulCount, List.map_cons,
        List.sum_cons, List.map_append, List.sum_append, OpStep.isBr, ih]
      ring

private lemma leftBrOp_comp_leftMulOp {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (x y : P) :
    leftBrOp B x ∘ₗ leftMulOp K y =
      (2 : ℕ) • (leftMulOp K y ∘ₗ leftBrOp B x) - leftBrOp B (x * y) := by
  ext z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    leftBrOp_apply, leftMulOp_apply]
  have htl := hB.transposedLeibniz x z y
  rw [mul_comm y x] at htl
  exact eq_sub_of_add_eq' htl.symm

private lemma exists_adjacent_inv {P : Type*} :
    ∀ (w : List (OpStep P)), 0 < invCount w →
      ∃ (pre suf : List (OpStep P)) (x y : P) (dx dy : ℕ),
        w = pre ++ [OpStep.br x dx, OpStep.mul y dy] ++ suf
  | [], h => by simp [invCount] at h
  | .mul x d :: ws, h => by
      rcases exists_adjacent_inv ws h with ⟨pre, suf, a, b, da, db, rfl⟩
      exact ⟨.mul x d :: pre, suf, a, b, da, db, rfl⟩
  | .br _ _ :: [], h => by simp [invCount, mulCount] at h
  | .br x dx :: .mul y dy :: ts, _ => ⟨[], ts, x, y, dx, dy, rfl⟩
  | .br x dx :: .br y dy :: ts, h => by
      have hpos : 0 < invCount (OpStep.br y dy :: ts) := by
        simp only [invCount, mulCount, List.map_cons, List.sum_cons, OpStep.isMul, zero_add] at h ⊢
        omega
      rcases exists_adjacent_inv (OpStep.br y dy :: ts) hpos with ⟨p, s, a, b, da, db, heq⟩
      exact ⟨.br x dx :: p, s, a, b, da, db, by simp [heq]⟩

private lemma split_of_invCount_zero {P : Type*} :
    ∀ (w : List (OpStep P)), invCount w = 0 →
      ∃ (muls brs : List (OpStep P)), w = muls ++ brs ∧
        (∀ s ∈ muls, ∃ x d, s = OpStep.mul x d) ∧ (∀ s ∈ brs, ∃ x d, s = OpStep.br x d)
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | .mul x d :: ws, h => by
      rcases split_of_invCount_zero ws h with ⟨m, b, rfl, hm, hb⟩
      exact ⟨.mul x d :: m, b, rfl, fun s hs ↦
        (List.mem_cons.mp hs).elim (fun e ↦ ⟨x, d, e⟩) (hm s), hb⟩
  | .br x d :: ws, h => by
      simp only [invCount, Nat.add_eq_zero_iff] at h
      have hallbr : ∀ (l : List (OpStep P)), mulCount l = 0 →
          ∀ s ∈ l, ∃ a da, s = OpStep.br a da := fun l ↦ by
        induction l with
        | nil => simp
        | cons t ts ih =>
          intro hm0 s hs
          cases t with
          | mul => simp [mulCount, OpStep.isMul] at hm0
          | br a da =>
            simp only [mulCount, List.map_cons, List.sum_cons, OpStep.isMul, zero_add] at hm0
            exact (List.mem_cons.mp hs).elim (fun e ↦ ⟨a, da, e⟩) (ih hm0 s)
      exact ⟨[], .br x d :: ws, rfl, by simp, fun s hs ↦
        (List.mem_cons.mp hs).elim (fun e ↦ ⟨x, d, e⟩) (hallbr ws h.1 s)⟩

private lemma evalWord_brs_mem (B : P →ₗ[K] P →ₗ[K] P) :
    ∀ (brs : List (OpStep P)), (∀ s ∈ brs, ∃ x d, s = OpStep.br x d) →
      ∀ v : P, evalWord B brs v ∈ lieLowerCentralSeries B (⊤ : Submodule K P) brs.length
  | [], _, _ => by simp [evalWord]
  | s :: ws, hbr, v => by
      rcases hbr s (List.mem_cons_self ..) with ⟨x, d, rfl⟩
      have hws := evalWord_brs_mem B ws (fun t ht ↦ hbr t (List.mem_cons_of_mem _ ht)) v
      simp only [evalWord, LinearMap.comp_apply, OpStep.eval, leftBrOp_apply, List.length_cons,
        lieLowerCentralSeries_succ]
      exact apply_mem_bilinSpan trivial hws

private lemma evalWord_muls_mem (B : P →ₗ[K] P →ₗ[K] P) :
    ∀ (muls : List (OpStep P)),
      (∀ s ∈ muls, ∃ x d, s = OpStep.mul x d) → (∀ s ∈ muls, OpStep.Valid K s) →
      ∀ v : P, evalWord B muls v ∈ assocLowerCentralSeries K (⊤ : Submodule K P) (wordWeight muls)
  | [], _, _, _ => by simp [evalWord, wordWeight]
  | s :: ws, hmul, hval, v => by
      rcases hmul s (List.mem_cons_self ..) with ⟨x, d, rfl⟩
      have hsd := hval (.mul x d) (List.mem_cons_self ..)
      have hws := evalWord_muls_mem B ws (fun t ht ↦ hmul t (List.mem_cons_of_mem _ ht))
        (fun t ht ↦ hval t (List.mem_cons_of_mem _ ht)) v
      simp only [evalWord, LinearMap.comp_apply, OpStep.eval, leftMulOp_apply, wordWeight,
        List.map_cons, List.sum_cons, OpStep.weight]
      have hmem : x * evalWord B ws v ∈ assocLowerCentralSeries K ⊤ (d - 1 + wordWeight ws + 1) :=
        bilinSpan_mul_assocLowerCentralSeries (K := K) (P := P) (d - 1) (wordWeight ws) ▸
          apply_mem_bilinSpan hsd.2 hws
      rwa [show d - 1 + wordWeight ws + 1 = d + (ws.map OpStep.weight).sum by
        simp only [wordWeight]
        have := hsd.1
        omega] at hmem

private lemma evalWord_eq_zero_of_step_zero (B : P →ₗ[K] P →ₗ[K] P)
    (w : List (OpStep P)) (s : OpStep P) (hs : s ∈ w) (h0 : s.eval B = 0) :
    evalWord B w = 0 := by
  induction w with
  | nil => cases hs
  | cons t ts ih =>
    rcases List.mem_cons.mp hs with rfl | hts
    · simp [evalWord, h0]
    · simp [evalWord, ih hts]

private lemma wordWeight_le_of_bound {P : Type*} (r : ℕ) :
    ∀ (w : List (OpStep P)), (∀ s ∈ w, s.weight ≤ r) → wordWeight w ≤ w.length * r
  | [], _ => by simp [wordWeight]
  | s :: ws, h => by
      have hs := h s (List.mem_cons_self ..)
      have hws := wordWeight_le_of_bound r ws (fun t ht ↦ h t (List.mem_cons_of_mem _ ht))
      simp only [wordWeight, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hws ⊢
      omega

private lemma evalWord_eq_zero_of_nilpotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) {r s : ℕ}
    (hr : assocLowerCentralSeries K (⊤ : Submodule K P) r = ⊥)
    (hs : lieLowerCentralSeries B (⊤ : Submodule K P) s = ⊥) :
    ∀ (n : ℕ) (w : List (OpStep P)), invCount w = n →
      (∀ t ∈ w, OpStep.Valid K t) → r * s ≤ wordWeight w → evalWord B w = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hinv hval hwt
    by_cases hn : n = 0
    · subst hn
      rcases split_of_invCount_zero w hinv with ⟨muls, brs, rfl, hm, hb⟩
      have hval_m : ∀ t ∈ muls, OpStep.Valid K t := fun t ht ↦ hval t (List.mem_append_left _ ht)
      have hval_b : ∀ t ∈ brs, OpStep.Valid K t := fun t ht ↦ hval t (List.mem_append_right _ ht)
      by_cases hlen : s ≤ brs.length
      · ext v
        rw [evalWord_append, LinearMap.comp_apply, LinearMap.zero_apply]
        have h0 : evalWord B brs v = 0 := (Submodule.mem_bot K).mp (hs ▸
          lieLowerCentralSeries_antitone (B := B) (U := ⊤) (fun _ _ _ _ ↦ trivial) hlen
            (evalWord_brs_mem B brs hb v))
        rw [h0, map_zero]
      · by_cases hbig : ∃ t ∈ brs, r + 1 ≤ t.weight
        · rcases hbig with ⟨t, ht, htw⟩
          rcases hb t ht with ⟨z, d, rfl⟩
          have hz0 : z = 0 := (Submodule.mem_bot K).mp (hr ▸ assocLowerCentralSeries_antitone
            (K := K) (U := (⊤ : Submodule K P)) (fun _ _ _ _ ↦ trivial)
            (show r ≤ d - 1 by
              simp only [OpStep.weight] at htw
              omega) (hval_b (.br z d) ht).2)
          exact evalWord_eq_zero_of_step_zero B (muls ++ brs) (.br z d)
            (List.mem_append_right _ ht) (by
              ext v
              simp [OpStep.eval, hz0])
        · push Not at hbig
          have hbr_wt := wordWeight_le_of_bound r brs fun t ht ↦ Nat.le_of_lt_succ (hbig t ht)
          have hm_wt : r ≤ wordWeight muls := by
            simp only [wordWeight, List.map_append, List.sum_append] at hwt
            have : brs.length * r + r ≤ s * r :=
              (show brs.length * r + r = (brs.length + 1) * r by ring) ▸
                Nat.mul_le_mul_right r (by omega)
            rw [Nat.mul_comm] at hwt
            simp only [wordWeight] at hbr_wt ⊢
            omega
          ext v
          rw [evalWord_append, LinearMap.comp_apply, LinearMap.zero_apply]
          exact (Submodule.mem_bot K).mp (hr ▸ assocLowerCentralSeries_antitone (K := K)
            (U := (⊤ : Submodule K P)) (fun _ _ _ _ ↦ trivial) hm_wt
            (evalWord_muls_mem B muls hm hval_m (evalWord B brs v)))
    · rcases exists_adjacent_inv w (by omega) with ⟨pre, suf, x, y, dx, dy, rfl⟩
      set w₁ := pre ++ [OpStep.mul y dy, OpStep.br x dx] ++ suf
      set w₂ := pre ++ [OpStep.br (x * y) (dx + dy)] ++ suf
      have hval_x : OpStep.Valid K (.br x dx) := hval _ (by simp)
      have hval_y : OpStep.Valid K (.mul y dy) := hval _ (by simp)
      have hval_xy : OpStep.Valid K (.br (x * y) (dx + dy)) := ⟨by
        have := hval_x.1
        omega, by
        have hmem : x * y ∈ assocLowerCentralSeries K ⊤ (dx - 1 + (dy - 1) + 1) :=
          bilinSpan_mul_assocLowerCentralSeries (K := K) (P := P) (dx - 1) (dy - 1) ▸
            apply_mem_bilinSpan hval_x.2 hval_y.2
        rwa [show dx - 1 + (dy - 1) + 1 = dx + dy - 1 by
          have := hval_x.1
          have := hval_y.1
          omega] at hmem⟩
      have hval₁ : ∀ t ∈ w₁, OpStep.Valid K t := fun t ht ↦ by
        simp only [w₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with (h | rfl | rfl) | h
        · exact hval t (by simp [h])
        · exact hval_y
        · exact hval_x
        · exact hval t (by simp [h])
      have hval₂ : ∀ t ∈ w₂, OpStep.Valid K t := fun t ht ↦ by
        simp only [w₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with (h | rfl) | h
        · exact hval t (by simp [h])
        · exact hval_xy
        · exact hval t (by simp [h])
      have hwt₁ : wordWeight w₁ = wordWeight (pre ++ [.br x dx, .mul y dy] ++ suf) := by
        simp only [w₁, wordWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, OpStep.weight]
        omega
      have hwt₂ : wordWeight w₂ = wordWeight (pre ++ [.br x dx, .mul y dy] ++ suf) := by
        simp only [w₂, wordWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, OpStep.weight]
        omega
      have hinv_orig : invCount (pre ++ [.br x dx, .mul y dy] ++ suf) =
          invCount pre + brCount pre * (1 + mulCount suf) + (1 + mulCount suf) + invCount suf := by
        simp only [invCount_append, invCount, mulCount, brCount, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, OpStep.isMul, OpStep.isBr]
        ring
      have hinv₁ : invCount w₁ < n := by
        have : invCount w₁ = invCount pre + brCount pre * (1 + mulCount suf) + mulCount suf +
            invCount suf := by
          simp only [w₁, invCount_append, invCount, mulCount, brCount, List.map_append,
            List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
            OpStep.isMul, OpStep.isBr]
          ring
        omega
      have hinv₂ : invCount w₂ < n := by
        have : invCount w₂ = invCount pre + brCount pre * mulCount suf + mulCount suf +
            invCount suf := by
          simp only [w₂, invCount_append, invCount, mulCount, brCount, List.map_append,
            List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
            OpStep.isMul, OpStep.isBr]
          ring
        have := Nat.mul_le_mul_left (brCount pre) (show mulCount suf ≤ 1 + mulCount suf by omega)
        omega
      have hrew : evalWord B (pre ++ [.br x dx, .mul y dy] ++ suf) =
          (2 : ℕ) • evalWord B w₁ - evalWord B w₂ := by
        have hmid : evalWord B [.br x dx, .mul y dy] =
            (2 : ℕ) • evalWord B [.mul y dy, .br x dx] - evalWord B [.br (x * y) (dx + dy)] := by
          simp only [evalWord, OpStep.eval, LinearMap.comp_id]
          exact leftBrOp_comp_leftMulOp hB x y
        simp only [w₁, w₂, evalWord_append, hmid]
        ext v
        simp [LinearMap.comp_apply, map_sub, map_nsmul]
      rw [hrew, ih _ hinv₁ w₁ rfl hval₁ (hwt₁ ▸ hwt), ih _ hinv₂ w₂ rfl hval₂ (hwt₂ ▸ hwt),
        smul_zero, sub_zero]

end EngelTheoremHelpers

section EngelTheorem

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

private lemma lowerCentralSeries_le_iSup_evalWord {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) :
    ∀ k : ℕ,
      lowerCentralSeries (LinearMap.mul K P) B (⊤ : Submodule K P) k ≤
        ⨆ (w : List (OpStep P)) (_ : ∀ t ∈ w, OpStep.Valid K t) (_ : wordWeight w = k),
          LinearMap.range (evalWord B w)
  | 0 => by
      rw [lowerCentralSeries_zero]
      exact le_iSup_of_le [] (le_iSup_of_le (by simp) (le_iSup_of_le rfl (by simp [evalWord])))
  | k + 1 => by
      have hsucc := lowerCentralSeries_succ_eq hB (⊤ : DialgebraSubalgebra (LinearMap.mul K P) B) k
      rw [DialgebraSubalgebra.toSubmodule_top] at hsucc
      rw [hsucc]
      set R := ⨆ (w : List (OpStep P)) (_ : ∀ t ∈ w, OpStep.Valid K t) (_ : wordWeight w = k + 1),
        LinearMap.range (evalWord B w)
      have hstep : ∀ s : OpStep P, OpStep.Valid K s → s.weight = 1 →
          (⨆ (w : List (OpStep P)) (_ : ∀ t ∈ w, OpStep.Valid K t) (_ : wordWeight w = k),
            LinearMap.range (evalWord B w)).map (s.eval B) ≤ R := fun s hs hsw ↦ by
        simp only [Submodule.map_iSup]
        refine iSup_le fun w ↦ iSup_le fun hval ↦ iSup_le fun hwt ↦ ?_
        rw [← LinearMap.range_comp]
        refine le_iSup_of_le (s :: w) (le_iSup_of_le
          (fun t ht ↦ (List.mem_cons.mp ht).elim (fun e ↦ e ▸ hs) (hval t))
          (le_iSup_of_le (by
            simp only [wordWeight, List.map_cons, List.sum_cons, hsw]
            simp only [wordWeight] at hwt
            omega) le_rfl))
      refine sup_le ?_ ?_
      · rw [bilinSpan_le_iff]
        intro a _ y hy
        simpa only [OpStep.eval, leftMulOp_apply, LinearMap.mul_apply'] using
          hstep (.mul a 1) ⟨le_rfl, by simp⟩ rfl (Submodule.mem_map_of_mem
            (f := (OpStep.mul a 1).eval B) (lowerCentralSeries_le_iSup_evalWord hB k hy))
      · rw [bilinSpan_le_iff]
        intro a _ y hy
        simpa only [OpStep.eval, leftBrOp_apply] using
          hstep (.br a 1) ⟨le_rfl, by simp⟩ rfl (Submodule.mem_map_of_mem
            (f := (OpStep.br a 1).eval B) (lowerCentralSeries_le_iSup_evalWord hB k hy))

/-- **Theorem `Engelthm`** (L567–569): a transposed Poisson algebra `(P, ·, B)` over a field of
characteristic `≠ 2` is nilpotent iff both `P_A` and `P_L` are nilpotent. -/
theorem isDialgebraNilpotent_iff_assoc_and_lie {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) :
    IsDialgebraNilpotent (LinearMap.mul K P) B (⊤ : Submodule K P) ↔
      IsAssocNilpotent K (⊤ : Submodule K P) ∧ IsLieNilpotent B (⊤ : Submodule K P) := by
  simp only [isDialgebraNilpotent_iff, isAssocNilpotent_iff, isLieNilpotent_iff]
  refine ⟨fun ⟨m, hm⟩ ↦
      ⟨⟨m, eq_bot_iff.mpr ((assocLowerCentralSeries_le_lowerCentralSeries B ⊤ m).trans hm.le)⟩,
       ⟨m, eq_bot_iff.mpr ((lieLowerCentralSeries_le_lowerCentralSeries B ⊤ m).trans hm.le)⟩⟩,
    fun ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ ↦
      ⟨r * s, eq_bot_iff.mpr ((lowerCentralSeries_le_iSup_evalWord hB (r * s)).trans <|
        iSup_le fun w ↦ iSup_le fun hval ↦ iSup_le fun hwt ↦ by
          simp [evalWord_eq_zero_of_nilpotent hB hr hs (invCount w) w rfl hval hwt.ge])⟩⟩

/-- Subalgebra version of Theorem `Engelthm`: a subalgebra `A` of a transposed Poisson algebra
`(P, ·, B)` is nilpotent iff both `A_A` and `A_L` are nilpotent. -/
theorem isDialgebraNilpotent_subalgebra_iff_assoc_and_lie {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (A : DialgebraSubalgebra (LinearMap.mul K P) B) :
    IsDialgebraNilpotent (LinearMap.mul K P) B A.toSubmodule ↔
      IsAssocNilpotent K A.toSubmodule ∧ IsLieNilpotent B A.toSubmodule := by
  have h1 : IsDialgebraNilpotent (LinearMap.mul K P) B A.toSubmodule ↔
      IsDialgebraNilpotent (LinearMap.mul K ↥A) A.restrictBr (⊤ : Submodule K ↥A) := by
    simp only [isDialgebraNilpotent_iff, DialgebraSubalgebra.linearMap_mul_eq_restrictMul]
    exact exists_congr fun n ↦ by
      rw [← map_lowerCentralSeries_subtype A n, map_eq_bot_iff_of_inj Subtype.val_injective]
  have h2 : IsAssocNilpotent K A.toSubmodule ↔ IsAssocNilpotent K (⊤ : Submodule K ↥A) := by
    simp only [isAssocNilpotent_iff]
    exact exists_congr fun n ↦ by
      rw [← map_assocLowerCentralSeries_subtype A n, map_eq_bot_iff_of_inj Subtype.val_injective]
  have h3 : IsLieNilpotent B A.toSubmodule ↔ IsLieNilpotent A.restrictBr (⊤ : Submodule K ↥A) := by
    simp only [isLieNilpotent_iff]
    exact exists_congr fun n ↦ by
      rw [← map_lieLowerCentralSeries_subtype A n, map_eq_bot_iff_of_inj Subtype.val_injective]
  rw [h1, h2, h3]
  exact isDialgebraNilpotent_iff_assoc_and_lie (A.isTransposedPoissonBracket_restrictBr hB)

end EngelTheorem

/-! ### 2. Lie Bridge, Engel's Theorems, Idempotents, and `assocNilRadical` -/

section LieBridge

variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]

/-- Wrapper equipping a `K`-module `P` with a `LieRing` and `LieAlgebra K` structure from a
bilinear Lie bracket `B : P →ₗ[K] P →ₗ[K] P`. -/
structure LieOfBracket {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsLieBracket) where
  /-- Underlying element of `P`. -/
  val : P

namespace LieOfBracket

variable {B : P →ₗ[K] P →ₗ[K] P} {hB : B.IsLieBracket}

/-- Extensionality for `LieOfBracket`. -/
@[ext] theorem ext {x y : LieOfBracket hB} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

/-- `AddCommGroup` structure on `LieOfBracket hB`. -/
instance instAddCommGroup : AddCommGroup (LieOfBracket hB) :=
  { add := fun x y ↦ ⟨x.val + y.val⟩, zero := ⟨0⟩, neg := fun x ↦ ⟨-x.val⟩,
    sub := fun x y ↦ ⟨x.val - y.val⟩, nsmul := fun n x ↦ ⟨n • x.val⟩,
    zsmul := fun n x ↦ ⟨n • x.val⟩,
    add_assoc := fun x y z ↦ ext (add_assoc x.val y.val z.val),
    zero_add := fun x ↦ ext (zero_add x.val), add_zero := fun x ↦ ext (add_zero x.val),
    nsmul_zero := fun x ↦ ext (zero_nsmul x.val), nsmul_succ := fun n x ↦ ext (succ_nsmul x.val n),
    zsmul_zero' := fun x ↦ ext (zero_zsmul x.val),
    zsmul_succ' := fun n x ↦ ext (by
      change ((n : ℤ) + 1) • x.val = (n : ℤ) • x.val + x.val
      rw [add_zsmul, one_zsmul]),
    zsmul_neg' := fun n x ↦ ext (by
      change Int.negSucc n • x.val = -(((n : ℤ) + 1) • x.val)
      rw [negSucc_zsmul, ← natCast_zsmul]
      norm_cast),
    sub_eq_add_neg := fun x y ↦ ext (sub_eq_add_neg x.val y.val),
    neg_add_cancel := fun x ↦ ext (neg_add_cancel x.val),
    add_comm := fun x y ↦ ext (add_comm x.val y.val) }

/-- `Module K` structure on `LieOfBracket hB`. -/
instance instModule : Module K (LieOfBracket hB) :=
  { smul := fun c x ↦ ⟨c • x.val⟩, one_smul := fun x ↦ ext (one_smul K x.val),
    mul_smul := fun c₁ c₂ x ↦ ext (mul_smul c₁ c₂ x.val), smul_zero := fun c ↦ ext (smul_zero c),
    smul_add := fun c x y ↦ ext (smul_add c x.val y.val),
    add_smul := fun c₁ c₂ x ↦ ext (add_smul c₁ c₂ x.val),
    zero_smul := fun x ↦ ext (zero_smul K x.val) }

/-- Lie bracket on `LieOfBracket hB`. -/
instance instBracket : Bracket (LieOfBracket hB) (LieOfBracket hB) :=
  ⟨fun x y ↦ ⟨B x.val y.val⟩⟩

/-- `LieRing` structure on `LieOfBracket hB`. -/
instance instLieRing : LieRing (LieOfBracket hB) where
  add_lie x y z := ext (by
    change B (x.val + y.val) z.val = _
    rw [map_add, LinearMap.add_apply]
    rfl)
  lie_add x y z := ext (by
    change B x.val (y.val + z.val) = _
    rw [map_add]
    rfl)
  lie_self x := ext ((LinearMap.isLieBracket_iff.mp hB).1 x.val)
  leibniz_lie x y z := ext <| by
    have ⟨hself, hjac⟩ := LinearMap.isLieBracket_iff.mp hB
    have hskew : ∀ a b : P, B a b = -B b a := fun a b ↦ by
      have h := hself (a + b)
      simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    change B x.val (B y.val z.val) = B (B x.val y.val) z.val + B y.val (B x.val z.val)
    have hj := hjac x.val y.val z.val
    rw [hskew z.val (B x.val y.val), hskew z.val x.val, map_neg] at hj
    exact eq_of_sub_eq_zero (by
      calc B x.val (B y.val z.val) - (B (B x.val y.val) z.val + B y.val (B x.val z.val))
          = B x.val (B y.val z.val) + -B y.val (B x.val z.val) + -B (B x.val y.val) z.val := by abel
        _ = 0 := hj)

/-- `LieAlgebra K` structure on `LieOfBracket hB`. -/
instance instLieAlgebra : LieAlgebra K (LieOfBracket hB) where
  lie_smul c x y := ext (by
    change B x.val (c • y.val) = c • B x.val y.val
    rw [map_smul])

/-- Canonical `K`-linear equivalence `LieOfBracket hB ≃ₗ[K] P`. -/
def toLinearEquiv (hB : B.IsLieBracket) : LieOfBracket hB ≃ₗ[K] P :=
  { toFun := LieOfBracket.val, invFun := LieOfBracket.mk,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Evaluation of `toLinearEquiv`. -/
@[simp] theorem toLinearEquiv_apply (hB : B.IsLieBracket) (x : LieOfBracket hB) :
    toLinearEquiv hB x = x.val := rfl

/-- Evaluation of `(toLinearEquiv hB).symm`. -/
@[simp] theorem toLinearEquiv_symm_apply (hB : B.IsLieBracket) (x : P) :
    ((toLinearEquiv hB).symm x).val = x := rfl

/-- Zero underlying value in `LieOfBracket hB`. -/
@[simp] theorem val_zero : (0 : LieOfBracket hB).val = 0 := rfl

/-- Evaluation of bracket in `LieOfBracket hB`. -/
@[simp] theorem val_lie (x y : LieOfBracket hB) : (⁅x, y⁆ : LieOfBracket hB).val = B x.val y.val :=
  rfl

/-- Lower central series of `LieOfBracket hB` corresponds to `lieLowerCentralSeries B ⊤`. -/
theorem map_lowerCentralSeries_toLinearEquiv (hB : B.IsLieBracket) :
    ∀ k : ℕ,
      (LieModule.lowerCentralSeries K (LieOfBracket hB) (LieOfBracket hB) k).toSubmodule.map
        (toLinearEquiv hB).toLinearMap =
      lieLowerCentralSeries B (⊤ : Submodule K P) k
  | 0 => by
      simp only [LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule,
        Submodule.map_top, LinearEquiv.range, lieLowerCentralSeries_zero]
  | k + 1 => by
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
        lieLowerCentralSeries_succ, ← map_lowerCentralSeries_toLinearEquiv hB k, bilinSpan_def,
        Submodule.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, LieSubmodule.mem_top, true_and,
        Submodule.mem_top, LinearEquiv.coe_coe, toLinearEquiv_apply, Submodule.mem_map]
      exact ⟨fun ⟨_, ⟨a, b, hb, h1⟩, h2⟩ ↦ ⟨a.val, b.val, ⟨b, hb, rfl⟩, h2 ▸ congr_arg val h1⟩,
        fun ⟨u, _, ⟨b, hb, h1⟩, h2⟩ ↦
          ⟨⁅(toLinearEquiv hB).symm u, b⁆, ⟨(toLinearEquiv hB).symm u, b, hb, rfl⟩, by
            simp [← h2, ← h1]⟩⟩

/-- `LieOfBracket hB` is nilpotent iff `(P, B)` is Lie-nilpotent. -/
theorem isLieNilpotent_iff_lieRing_isNilpotent (hB : B.IsLieBracket) :
    IsLieNilpotent B (⊤ : Submodule K P) ↔ LieRing.IsNilpotent (LieOfBracket hB) := by
  dsimp only [LieRing.IsNilpotent]
  rw [isLieNilpotent_iff, LieModule.isNilpotent_iff K]
  exact exists_congr fun k ↦ by
    rw [← map_lowerCentralSeries_toLinearEquiv hB k,
      map_eq_bot_iff_of_inj (toLinearEquiv hB).injective, LieSubmodule.toSubmodule_eq_bot]

/-- Adjoint action on `LieOfBracket hB` is nilpotent iff `leftBrOp B x.val` is nilpotent. -/
theorem isNilpotent_ad_iff (hB : B.IsLieBracket) (x : LieOfBracket hB) :
    IsNilpotent (LieAlgebra.ad K (LieOfBracket hB) x) ↔ IsNilpotent (leftBrOp B x.val) := by
  have hconj : ∀ (n : ℕ) (y : LieOfBracket hB),
      ((LieAlgebra.ad K (LieOfBracket hB) x ^ n) y).val = (leftBrOp B x.val ^ n) y.val := fun n ↦ by
    induction n with
    | zero =>
      intro y
      rfl
    | succ m ihm =>
      intro y
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        LieAlgebra.ad_apply, val_lie, ihm y, leftBrOp_apply]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, by
      ext v
      have h0 := congr_arg val (LinearMap.congr_fun hn ((toLinearEquiv hB).symm v))
      rw [hconj n] at h0
      simpa using h0⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, by
      ext y
      change ((LieAlgebra.ad K (LieOfBracket hB) x ^ n) y).val = 0
      rw [hconj n y, hn]
      rfl⟩⟩

end LieOfBracket

end LieBridge

/-- **Lie Engel's theorem** for `(P, B)`: if `P` is finite-dimensional over a field `K` and `B` is
a Lie bracket, then `(P, B)` is Lie-nilpotent iff `Q_x` is nilpotent for every `x ∈ P`. -/
theorem isLieNilpotent_iff_forall_leftBrOp_nilpotent {K P : Type*} [Field K] [AddCommGroup P]
    [Module K P] [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsLieBracket) :
    IsLieNilpotent B (⊤ : Submodule K P) ↔ ∀ x : P, IsNilpotent (leftBrOp B x) := by
  have _ : FiniteDimensional K (LieOfBracket hB) :=
    LinearEquiv.finiteDimensional (LieOfBracket.toLinearEquiv hB).symm
  rw [LieOfBracket.isLieNilpotent_iff_lieRing_isNilpotent hB,
    LieAlgebra.isNilpotent_iff_forall (R := K)]
  exact ⟨fun h x ↦ (LieOfBracket.isNilpotent_ad_iff hB ((LieOfBracket.toLinearEquiv hB).symm x)).mp
      (h _),
    fun h x ↦ (LieOfBracket.isNilpotent_ad_iff hB x).mpr (h x.val)⟩



section AssocEngelAndIdempotents

variable {K P : Type*} [Field K] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

private lemma leftMulOp_commute (x y : P) : Commute (leftMulOp K x) (leftMulOp K y) := by
  ext z
  simp only [mul_apply_eq_comp, leftMulOp_apply, mul_left_comm]

private lemma list_prod_leftMulOp_factor {d : ℕ} (b : Fin d → P) (i : Fin d) :
    ∀ l : List (Fin d), ∃ R : Module.End K P,
      (l.map (fun j ↦ leftMulOp K (b j))).prod = leftMulOp K (b i) ^ l.count i * R
  | [] => ⟨1, by simp⟩
  | j :: ls => by
      rcases list_prod_leftMulOp_factor b i ls with ⟨R, hR⟩
      by_cases hji : j = i
      · subst hji
        exact ⟨R, by
          simp only [List.map_cons, List.prod_cons, hR, List.count_cons_self, pow_succ', mul_assoc]⟩
      · refine ⟨leftMulOp K (b j) * R, ?_⟩
        simp only [List.map_cons, List.prod_cons, hR, List.count_cons, beq_iff_eq, hji, ite_false,
          add_zero]
        rw [← mul_assoc, ((leftMulOp_commute (b j) (b i)).pow_right _).eq, mul_assoc]

private lemma assocLowerCentralSeries_le_iSup_basis_prod {d : ℕ} (b : Module.Basis (Fin d) K P) :
    ∀ k : ℕ, assocLowerCentralSeries K (⊤ : Submodule K P) k ≤
      ⨆ (l : List (Fin d)) (_ : l.length = k),
        LinearMap.range ((l.map (fun i ↦ leftMulOp K (b i))).prod)
  | 0 => by
      rw [assocLowerCentralSeries_zero]
      exact le_iSup_of_le [] (le_iSup_of_le rfl (by simp [Module.End.one_eq_id]))
  | k + 1 => by
      rw [assocLowerCentralSeries_succ, bilinSpan_le_iff]
      set R := ⨆ (l : List (Fin d)) (_ : l.length = k + 1),
        LinearMap.range ((l.map (fun i ↦ leftMulOp K (b i))).prod)
      intro a _ y hy
      have hy' := assocLowerCentralSeries_le_iSup_basis_prod b k hy
      refine Submodule.span_induction (p := fun x _ ↦ x * y ∈ R) ?_ (by simp)
        (fun a₁ a₂ _ _ hu hv ↦ add_mul a₁ a₂ y ▸ R.add_mem hu hv)
        (fun c a₁ _ hu ↦ smul_mul_assoc c a₁ y ▸ R.smul_mem c hu)
        (show a ∈ Submodule.span K (Set.range b) by
          rw [b.span_eq]
          trivial)
      rintro _ ⟨i, rfl⟩
      have hmap : (⨆ (l : List (Fin d)) (_ : l.length = k),
          LinearMap.range ((l.map (fun j ↦ leftMulOp K (b j))).prod)).map (leftMulOp K (b i)) ≤
          R := by
        simp only [Submodule.map_iSup]
        refine iSup_le fun l ↦ iSup_le fun hl ↦ ?_
        rw [← LinearMap.range_comp]
        exact le_iSup_of_le (i :: l)
          (le_iSup_of_le (by simp [hl]) (by simp [Module.End.mul_eq_comp]))
      simpa only [leftMulOp_apply] using
        hmap (Submodule.mem_map_of_mem (f := leftMulOp K (b i)) hy')

/-- **Associative Engel's theorem** for finite-dimensional commutative associative algebras:
`(P, ·)` is associative-nilpotent iff `P_x` is nilpotent for every `x ∈ P`. -/
theorem isAssocNilpotent_iff_forall_leftMulOp_nilpotent [FiniteDimensional K P] :
    IsAssocNilpotent K (⊤ : Submodule K P) ↔ ∀ x : P, IsNilpotent (leftMulOp K x) := by
  rw [isAssocNilpotent_iff]
  constructor
  · rintro ⟨m, hm⟩ x
    refine ⟨m, ?_⟩
    ext y
    have hmem : ∀ n : ℕ, (leftMulOp K x ^ n) y ∈ assocLowerCentralSeries K (⊤ : Submodule K P) n :=
      fun n ↦ by
        induction n with
        | zero =>
          simp only [pow_zero, one_apply_eq_self, assocLowerCentralSeries_zero (K := K)]
          trivial
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, leftMulOp_apply, assocLowerCentralSeries_succ]
          exact apply_mem_bilinSpan trivial ih
    exact (Submodule.mem_bot K).mp (hm ▸ hmem m)
  · intro hnil
    classical
    let b := Module.finBasis K P
    choose exp hexp using fun i : Fin (Module.finrank K P) ↦ hnil (b i)
    let N := (∑ i : Fin (Module.finrank K P), exp i) + 1
    refine ⟨N, eq_bot_iff.mpr ((assocLowerCentralSeries_le_iSup_basis_prod b N).trans <|
      iSup_le fun l ↦ iSup_le fun hl ↦ ?_)⟩
    have hsum : ∑ i : Fin (Module.finrank K P), l.count i = l.length := by
      clear hl
      induction l with
      | nil => simp
      | cons j _ ih =>
        simp only [List.count_cons, List.length_cons]
        rw [Finset.sum_add_distrib, ih,
          show (∑ i : Fin (Module.finrank K P), if (j == i) then 1 else 0) = 1 by simp]
    have hex : ∃ i : Fin (Module.finrank K P), exp i < l.count i := by
      by_contra h
      push Not at h
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h i
      omega
    rcases hex with ⟨i, hi⟩
    rcases list_prod_leftMulOp_factor (K := K) b i l with ⟨R, hR⟩
    have hpow0 : leftMulOp K (b i) ^ l.count i = 0 := by
      rw [show l.count i = (l.count i - exp i) + exp i by omega, pow_add, hexp i, mul_zero]
    rw [hR, hpow0, zero_mul, LinearMap.range_zero]

/-- **Corollary `realEngelthm`** (L592–594): a finite-dimensional transposed Poisson algebra
`(P, ·, B)` over a field of characteristic `≠ 2` is nilpotent iff `P_x` and `Q_x` are nilpotent
for every `x ∈ P`. -/
theorem isDialgebraNilpotent_iff_forall_ops_nilpotent [NeZero (2 : K)] [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket) :
    IsDialgebraNilpotent (LinearMap.mul K P) B (⊤ : Submodule K P) ↔
      ∀ x : P, IsNilpotent (leftMulOp K x) ∧ IsNilpotent (leftBrOp B x) := by
  rw [isDialgebraNilpotent_iff_assoc_and_lie hB, isAssocNilpotent_iff_forall_leftMulOp_nilpotent,
    isLieNilpotent_iff_forall_leftBrOp_nilpotent hB.isLieBracket, forall_and]

/-- Every non-nilpotent finite-dimensional commutative associative algebra contains a nonzero
idempotent element. -/
theorem exists_nonzero_idempotent_of_not_isAssocNilpotent [FiniteDimensional K P]
    (hnot : ¬ IsAssocNilpotent K (⊤ : Submodule K P)) :
    ∃ e : P, IsIdempotentElem e ∧ e ≠ 0 := by
  classical
  rw [isAssocNilpotent_iff_forall_leftMulOp_nilpotent] at hnot
  push Not at hnot
  rcases hnot with ⟨x, hx⟩
  let xpow : ℕ → P := fun k ↦ (leftMulOp K x ^ k) x
  have hxpow_mul : ∀ (k : ℕ) (z : P), xpow k * z = (leftMulOp K x ^ (k + 1)) z := fun k ↦ by
    induction k with
    | zero =>
      intro z
      simp [xpow]
    | succ m ihm =>
      intro z
      simp only [xpow, pow_succ', mul_apply_eq_comp, leftMulOp_apply] at ihm ⊢
      rw [mul_assoc, ihm z]
  have hxpow_ne : ∀ k : ℕ, xpow k ≠ 0 := fun k h0 ↦ hx ⟨k + 1, by
    ext z
    rw [← hxpow_mul k z, h0, zero_mul, LinearMap.zero_apply]⟩
  have hrange_anti : Antitone fun k : ℕ ↦ LinearMap.range (leftMulOp K x ^ k) :=
    antitone_nat_of_succ_le fun k _ ⟨y, hy⟩ ↦ by
      rw [pow_succ, mul_apply_eq_comp, leftMulOp_apply] at hy
      exact ⟨x * y, hy⟩
  let f : ℕ → ℕ := fun k ↦ Module.finrank K ↥(LinearMap.range (leftMulOp K x ^ k))
  obtain ⟨_, ⟨m, rfl⟩, hm_min⟩ := WellFounded.has_min Nat.lt_wfRel.wf (Set.range f) ⟨f 0, 0, rfl⟩
  have hrange_eq : LinearMap.range (leftMulOp K x ^ (2 * m + 2)) =
      LinearMap.range (leftMulOp K x ^ m) :=
    Submodule.eq_of_le_of_finrank_le (hrange_anti (by omega))
      (Nat.le_of_not_lt fun hlt ↦ hm_min (f (2 * m + 2)) ⟨2 * m + 2, rfl⟩ hlt)
  rcases (show xpow m ∈ LinearMap.range (leftMulOp K x ^ (2 * m + 2)) from
    hrange_eq ▸ ⟨x, rfl⟩) with ⟨y, hy⟩
  let e : P := (leftMulOp K x ^ (m + 1)) y
  have he_eq : e = xpow m * y := (hxpow_mul m y).symm
  have hxpow_e : xpow m * e = xpow m := by
    rw [hxpow_mul m e]
    change (leftMulOp K x ^ (m + 1)) ((leftMulOp K x ^ (m + 1)) y) = xpow m
    rw [← mul_apply_eq_comp, ← pow_add, show (m + 1) + (m + 1) = 2 * m + 2 by omega, hy]
  refine ⟨e, ?_, fun he0 ↦ hxpow_ne m (by rw [← hxpow_e, he0, mul_zero])⟩
  change e * e = e
  calc e * e = (xpow m * y) * e := by rw [he_eq]
    _ = (xpow m * e) * y := by rw [mul_right_comm]
    _ = e := by rw [hxpow_e, ← he_eq]

/-- Every non-nilpotent finite-dimensional commutative associative algebra contains a principal
idempotent. -/
theorem exists_principal_idempotent_of_not_isAssocNilpotent [FiniteDimensional K P]
    (hnot : ¬ IsAssocNilpotent K (⊤ : Submodule K P)) :
    ∃ e : P, IsPrincipalIdempotent e := by
  classical
  let S : Finset ℕ := (Finset.range (Module.finrank K P + 1)).filter fun d ↦
    ∃ e : P, IsIdempotentElem e ∧ e ≠ 0 ∧
      Module.finrank K ↥(LinearMap.range (leftMulOp K e)) = d
  have hS_ne : S.Nonempty := by
    rcases exists_nonzero_idempotent_of_not_isAssocNilpotent hnot with ⟨e, he, hne⟩
    exact ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)), e, he, hne, rfl⟩⟩
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2 with ⟨e, he, hne, hdim⟩
  refine ⟨e, isPrincipalIdempotent_iff.mpr ⟨he, hne, fun u hu hue ↦ ?_⟩⟩
  by_contra hu_ne
  let f : P := e + u
  have heu : e * u = 0 := by rw [mul_comm, hue]
  have hf_idem : IsIdempotentElem f := by
    change (e + u) * (e + u) = e + u
    rw [mul_add, add_mul, add_mul, he.eq, hu.eq, hue, heu, add_zero, zero_add]
  have hf_ne : f ≠ 0 := fun hf0 ↦ hu_ne <| by
    have hmul : u * f = 0 := by rw [hf0, mul_zero]
    simpa [f, mul_add, hue, hu.eq] using hmul
  have hle : LinearMap.range (leftMulOp K e) ≤ LinearMap.range (leftMulOp K f) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨e * x, by simp [leftMulOp_apply, f, add_mul, ← mul_assoc, he.eq, hue]⟩
  have hu_mem : u ∈ LinearMap.range (leftMulOp K f) :=
    ⟨u, by simp [leftMulOp_apply, f, add_mul, heu, hu.eq]⟩
  have hu_not : u ∉ LinearMap.range (leftMulOp K e) := fun ⟨x, hx⟩ ↦ hu_ne <| by
    have h1 : u * u = 0 := by
      nth_rw 2 [← hx]
      rw [leftMulOp_apply, ← mul_assoc, hue, zero_mul]
    rwa [hu.eq] at h1
  have hdim_lt : S.max' hS_ne < Module.finrank K ↥(LinearMap.range (leftMulOp K f)) :=
    hdim ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun heq ↦ hu_not (heq ▸ hu_mem))
  exact Nat.not_lt_of_ge (Finset.le_max' S _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)),
      f, hf_idem, hf_ne, rfl⟩)) hdim_lt

variable (K P) in
private def assocNilSubmodule : Submodule K P where
  carrier := {x : P | IsNilpotent (leftMulOp K x)}
  zero_mem' := ⟨1, by
    ext y
    simp⟩
  add_mem' {x y} hx hy := by
    have hadd : leftMulOp K (x + y) = leftMulOp K x + leftMulOp K y := by
      ext z
      simp [add_mul]
    change IsNilpotent (leftMulOp K (x + y))
    rw [hadd]
    exact (leftMulOp_commute x y).isNilpotent_add hx hy
  smul_mem' c {x} hx := by
    rcases hx with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hsm : leftMulOp K (c • x) = c • leftMulOp K x := by
      ext z
      simp [smul_mul_assoc]
    rw [hsm, smul_pow, hn, smul_zero]

private lemma assocNilSubmodule_mul_mem (p x : P) (hx : x ∈ assocNilSubmodule K P) :
    p * x ∈ assocNilSubmodule K P := by
  rcases hx with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hmul : leftMulOp K (p * x) = leftMulOp K p * leftMulOp K x := by
    ext z
    simp [mul_apply_eq_comp, mul_assoc]
  rw [hmul, (leftMulOp_commute p x).mul_pow, hn, mul_zero]

private lemma assocNilSubmodule_isAssocNilpotent [FiniteDimensional K P] :
    IsAssocNilpotent K (assocNilSubmodule K P) := by
  let A : DialgebraSubalgebra (LinearMap.mul K P) (0 : P →ₗ[K] P →ₗ[K] P) :=
    { toSubmodule := assocNilSubmodule K P, mul_mem' := fun _ hy ↦ assocNilSubmodule_mul_mem _ _ hy,
      br_mem' := fun _ _ ↦ (assocNilSubmodule K P).zero_mem }
  let eA : ↥A ≃ₗ[K] ↥A.toSubmodule :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional K ↥A := LinearEquiv.finiteDimensional eA.symm
  have hsub : IsAssocNilpotent K (⊤ : Submodule K ↥A) := by
    rw [isAssocNilpotent_iff_forall_leftMulOp_nilpotent]
    rintro ⟨x, hx⟩
    rcases (show IsNilpotent (leftMulOp K x) from hx) with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    ext ⟨y, hy⟩
    have hcoe : ∀ k : ℕ, (((leftMulOp K (⟨x, hx⟩ : ↥A) ^ k) ⟨y, hy⟩ : ↥A) : P) =
        (leftMulOp K x ^ k) y := fun k ↦ by
      induction k with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, leftMulOp_apply,
          DialgebraSubalgebra.coe_mul, ihm, leftMulOp_apply]
    change (((leftMulOp K (⟨x, hx⟩ : ↥A) ^ n) ⟨y, hy⟩ : ↥A) : P) = 0
    rw [hcoe n, hn]
    rfl
  rcases isAssocNilpotent_iff.mp hsub with ⟨m, hm⟩
  exact isAssocNilpotent_iff.mpr ⟨m, by
    have hmap := map_assocLowerCentralSeries_subtype A m
    rw [hm, Submodule.map_bot] at hmap
    exact hmap.symm⟩

private lemma assocNilRadical_eq_assocNilSubmodule [FiniteDimensional K P] :
    assocNilRadical K P = assocNilSubmodule K P := by
  rw [assocNilRadical_def]
  refine le_antisymm (sSup_le ?_)
    (le_sSup ⟨assocNilSubmodule_mul_mem, assocNilSubmodule_isAssocNilpotent⟩)
  rintro I ⟨hI_ideal, hI_nil⟩ x hx
  rcases isAssocNilpotent_iff.mp hI_nil with ⟨m, hm⟩
  refine ⟨m + 1, ?_⟩
  ext y
  have hxy : x * y ∈ I := mul_comm x y ▸ hI_ideal y x hx
  have hpow : ∀ k : ℕ, (leftMulOp K x ^ k) (x * y) ∈ assocLowerCentralSeries K I k := fun k ↦ by
    induction k with
    | zero => simpa only [pow_zero, one_apply_eq_self, assocLowerCentralSeries_zero] using hxy
    | succ n ihn =>
      rw [pow_succ', mul_apply_eq_comp, leftMulOp_apply, assocLowerCentralSeries_succ]
      exact apply_mem_bilinSpan hx ihn
  rw [pow_succ, mul_apply_eq_comp, leftMulOp_apply]
  exact (Submodule.mem_bot K).mp (hm ▸ hpow m)

/-- In a finite-dimensional commutative associative algebra `(P, ·)`, `x ∈ Nil_A(P)` iff `P_x` is
nilpotent. -/
theorem mem_assocNilRadical_iff_isNilpotent [FiniteDimensional K P] {x : P} :
    x ∈ assocNilRadical K P ↔ IsNilpotent (leftMulOp K x) := by
  rw [assocNilRadical_eq_assocNilSubmodule]
  rfl

/-- `Nil_A(P)` is an associative ideal of `(P, ·)`. -/
theorem assocNilRadical_mul_mem [FiniteDimensional K P] (p x : P)
    (hx : x ∈ assocNilRadical K P) : p * x ∈ assocNilRadical K P := by
  rw [assocNilRadical_eq_assocNilSubmodule] at hx ⊢
  exact assocNilSubmodule_mul_mem p x hx

/-- In a finite-dimensional commutative associative algebra `(P, ·)`, `Nil_A(P)` is associative-
nilpotent. -/
theorem isAssocNilpotent_assocNilRadical [FiniteDimensional K P] :
    IsAssocNilpotent K (assocNilRadical K P) := by
  rw [assocNilRadical_eq_assocNilSubmodule]
  exact assocNilSubmodule_isAssocNilpotent

end AssocEngelAndIdempotents

/-! ### 3. Sums of Nilpotent Ideals and Maximal Nilpotent Ideal -/

section NilpotentIdealSum

variable {K P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

private lemma assocLowerCentralSeries_ideal {I : Submodule K P} (hI : ∀ p x, x ∈ I → p * x ∈ I) :
    ∀ k : ℕ, ∀ p x, x ∈ assocLowerCentralSeries K I k → p * x ∈ assocLowerCentralSeries K I k
  | 0 => by simpa only [assocLowerCentralSeries_zero] using hI
  | k + 1 => fun p x hx ↦ by
      rw [assocLowerCentralSeries_succ] at hx ⊢
      refine bilinSpan_induction (motive := fun y ↦ p * y ∈ _) hx ?_ (by simp)
        (fun a₁ a₂ ha hb ↦ mul_add p a₁ a₂ ▸ Submodule.add_mem _ ha hb)
        (fun c a₁ ha ↦ mul_smul_comm c p a₁ ▸ Submodule.smul_mem _ c ha)
      intro u hu v hv
      change p * (u * v) ∈ _
      rw [← mul_assoc]
      exact apply_mem_bilinSpan (hI p u hu) hv

private def shiftedAssocSeries (I : Submodule K P) : ℕ → Submodule K P
  | 0 => ⊤ | k + 1 => assocLowerCentralSeries K I k

/-- The sum of two associative-nilpotent ideals of `(P, ·)` is associative-nilpotent. -/
theorem isAssocNilpotent_sup_ideals {I J : Submodule K P}
    (hI_id : ∀ p x, x ∈ I → p * x ∈ I) (hJ_id : ∀ p x, x ∈ J → p * x ∈ J)
    (hI : IsAssocNilpotent K I) (hJ : IsAssocNilpotent K J) :
    IsAssocNilpotent K (I ⊔ J) := by
  rcases isAssocNilpotent_iff.mp hI with ⟨r, hr⟩
  rcases isAssocNilpotent_iff.mp hJ with ⟨s, hs⟩
  have hF_step : ∀ (L : Submodule K P), (∀ p x, x ∈ L → p * x ∈ L) →
      ∀ (a : ℕ) (u : P), u ∈ L → ∀ v ∈ shiftedAssocSeries L a,
        u * v ∈ shiftedAssocSeries L (a + 1) := fun L hL a u hu v hv ↦ by
    cases a with
    | zero =>
      rw [shiftedAssocSeries, assocLowerCentralSeries_zero, mul_comm]
      exact hL v u hu
    | succ =>
      rw [shiftedAssocSeries, assocLowerCentralSeries_succ]
      exact apply_mem_bilinSpan hu hv
  have hF_ideal : ∀ (L : Submodule K P), (∀ p x, x ∈ L → p * x ∈ L) →
      ∀ (a : ℕ) (p x : P), x ∈ shiftedAssocSeries L a → p * x ∈ shiftedAssocSeries L a :=
    fun L hL a p x hx ↦ by
      cases a with
      | zero => trivial
      | succ n => exact assocLowerCentralSeries_ideal hL n p x hx
  let G : ℕ → ℕ → Submodule K P := fun a b ↦ shiftedAssocSeries I a ⊓ shiftedAssocSeries J b
  have hstep : ∀ k : ℕ,
      assocLowerCentralSeries K (I ⊔ J) k ≤ ⨆ a : Fin (k + 2), G a.val (k + 1 - a.val) := fun k ↦ by
    induction k with
    | zero =>
      rw [assocLowerCentralSeries_zero]
      exact sup_le (le_iSup_of_le (⟨1, by omega⟩ : Fin 2) (by simp [G, shiftedAssocSeries]))
        (le_iSup_of_le (⟨0, by omega⟩ : Fin 2) (by simp [G, shiftedAssocSeries]))
    | succ m ihm =>
      rw [assocLowerCentralSeries_succ]
      refine (bilinSpan_mono le_rfl ihm).trans (bilinSpan_le_iff.mpr fun u hu v hv ↦ ?_)
      rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      have hle_m : (⨆ a : Fin (m + 2), G a.val (m + 1 - a.val)).map (leftMulOp K (u₁ + u₂)) ≤
          ⨆ a : Fin (m + 3), G a.val (m + 2 - a.val) := by
        rw [Submodule.map_iSup]
        refine iSup_le fun a _ ⟨z, hz, hzEq⟩ ↦ ?_
        rw [← hzEq, leftMulOp_apply, add_mul]
        refine Submodule.add_mem _
          (Submodule.mem_iSup_of_mem (⟨a.val + 1, by omega⟩ : Fin (m + 3)) (by
            have hmem : u₁ * z ∈ G (a.val + 1) (m + 1 - a.val) :=
              Submodule.mem_inf.mpr
                ⟨hF_step I hI_id a.val u₁ hu₁ z hz.1, hF_ideal J hJ_id _ u₁ z hz.2⟩
            simpa [show m + 2 - (a.val + 1) = m + 1 - a.val by omega] using hmem))
          (Submodule.mem_iSup_of_mem (⟨a.val, by omega⟩ : Fin (m + 3)) (by
            have hmem : u₂ * z ∈ G a.val (m + 1 - a.val + 1) :=
              Submodule.mem_inf.mpr
                ⟨hF_ideal I hI_id _ u₂ z hz.1, hF_step J hJ_id _ u₂ hu₂ z hz.2⟩
            simpa [show m + 2 - a.val = m + 1 - a.val + 1 by omega] using hmem))
      simpa only [LinearMap.mul_apply', leftMulOp_apply] using
        hle_m (Submodule.mem_map_of_mem (f := leftMulOp K (u₁ + u₂)) hv)
  refine isAssocNilpotent_iff.mpr
    ⟨r + s, eq_bot_iff.mpr ((hstep (r + s)).trans (iSup_le fun a ↦ ?_))⟩
  by_cases ha : r + 1 ≤ a.val
  · have hI0 : shiftedAssocSeries I a.val = ⊥ := by
      rw [show a.val = (a.val - 1) + 1 by omega, shiftedAssocSeries]
      exact eq_bot_iff.mpr ((assocLowerCentralSeries_antitone (fun _ _ _ hy ↦ hI_id _ _ hy)
        (by omega)).trans hr.le)
    simp [G, hI0]
  · have hJ0 : shiftedAssocSeries J (r + s + 1 - a.val) = ⊥ := by
      rw [show r + s + 1 - a.val = (r + s - a.val) + 1 by omega, shiftedAssocSeries]
      exact eq_bot_iff.mpr ((assocLowerCentralSeries_antitone (fun _ _ _ hy ↦ hJ_id _ _ hy)
        (by omega)).trans hs.le)
    simp [G, hJ0]

end NilpotentIdealSum

section LieIdealSum

variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]

private def lieIdealOfSubmodule {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsLieBracket)
    (I : Submodule K P) (hI : ∀ p x, x ∈ I → B p x ∈ I) : LieIdeal K (LieOfBracket hB) where
  toSubmodule := I.comap (LieOfBracket.toLinearEquiv hB).toLinearMap
  lie_mem {p x} hx := hI p.val x.val hx

private lemma isLieNilpotent_iff_lieIdeal_isNilpotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsLieBracket) (I : Submodule K P) (hI : ∀ p x, x ∈ I → B p x ∈ I) :
    IsLieNilpotent B I ↔ LieRing.IsNilpotent (lieIdealOfSubmodule hB I hI) := by
  let L := lieIdealOfSubmodule hB I hI
  let f : ↥L →ₗ[K] P := (LieOfBracket.toLinearEquiv hB).toLinearMap.comp L.toSubmodule.subtype
  have hf_inj : Function.Injective f :=
    (LieOfBracket.toLinearEquiv hB).injective.comp Subtype.val_injective
  have hmap : ∀ k : ℕ,
      (LieModule.lowerCentralSeries K ↥L ↥L k).toSubmodule.map f = lieLowerCentralSeries B I k := by
    intro k
    induction k with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule,
        Submodule.map_top, lieLowerCentralSeries_zero]
      ext x
      simp only [LinearMap.mem_range, f, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LieOfBracket.toLinearEquiv_apply]
      exact ⟨fun ⟨⟨_, ha⟩, hEq⟩ ↦ hEq ▸ ha,
        fun hx ↦ ⟨⟨(LieOfBracket.toLinearEquiv hB).symm x, hx⟩, rfl⟩⟩
    | succ m ihm =>
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
        lieLowerCentralSeries_succ, ← ihm, bilinSpan_def, Submodule.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, LieSubmodule.mem_top, true_and,
        Submodule.mem_map]
      exact ⟨fun ⟨_, ⟨a, b, hb, h1⟩, h2⟩ ↦ ⟨f a, a.2, f b, ⟨b, hb, rfl⟩, h2 ▸ congr_arg f h1⟩,
        fun ⟨u, hu, _, ⟨b, hb, h1⟩, h2⟩ ↦
          ⟨⁅(⟨(LieOfBracket.toLinearEquiv hB).symm u, hu⟩ : ↥L), b⁆,
            ⟨⟨(LieOfBracket.toLinearEquiv hB).symm u, hu⟩, b, hb, rfl⟩, by
              rw [← h2, ← h1]
              rfl⟩⟩
  dsimp only [LieRing.IsNilpotent]
  rw [isLieNilpotent_iff, LieModule.isNilpotent_iff K]
  exact exists_congr fun k ↦ by
    rw [← hmap k, map_eq_bot_iff_of_inj hf_inj, LieSubmodule.toSubmodule_eq_bot]

/-- Fitting's theorem for Lie ideals of `(P, B)`: the sum of two Lie-nilpotent Lie ideals is
Lie-nilpotent. -/
theorem isLieNilpotent_sup_lieIdeals {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsLieBracket)
    {I J : Submodule K P} (hI_id : ∀ p x, x ∈ I → B p x ∈ I)
    (hJ_id : ∀ p x, x ∈ J → B p x ∈ J) (hI : IsLieNilpotent B I) (hJ : IsLieNilpotent B J) :
    IsLieNilpotent B (I ⊔ J) := by
  have hIJ_id : ∀ p x, x ∈ I ⊔ J → B p x ∈ I ⊔ J := fun p x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hI_id p a ha) (hJ_id p b hb)
  have _ : LieRing.IsNilpotent (lieIdealOfSubmodule hB I hI_id) :=
    (isLieNilpotent_iff_lieIdeal_isNilpotent hB I hI_id).mp hI
  have _ : LieRing.IsNilpotent (lieIdealOfSubmodule hB J hJ_id) :=
    (isLieNilpotent_iff_lieIdeal_isNilpotent hB J hJ_id).mp hJ
  have hsup_eq : lieIdealOfSubmodule hB (I ⊔ J) hIJ_id =
      lieIdealOfSubmodule hB I hI_id ⊔ lieIdealOfSubmodule hB J hJ_id := by
    ext x
    change x.val ∈ I ⊔ J ↔ x ∈ (lieIdealOfSubmodule hB I hI_id).toSubmodule ⊔
      (lieIdealOfSubmodule hB J hJ_id).toSubmodule
    simp only [Submodule.mem_sup]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦
        ⟨(LieOfBracket.toLinearEquiv hB).symm a, ha, (LieOfBracket.toLinearEquiv hB).symm b, hb,
          LieOfBracket.ext hab⟩,
      fun ⟨a, ha, b, hb, hEq⟩ ↦ ⟨a.val, ha, b.val, hb, congr_arg LieOfBracket.val hEq⟩⟩
  rw [isLieNilpotent_iff_lieIdeal_isNilpotent hB (I ⊔ J) hIJ_id, hsup_eq]
  infer_instance

end LieIdealSum

section TransposedPoissonNilRadical

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

/-- **Corollary 3.4** (`Jin_Hong_4_27__arxiv.tex:L606-608`, part 1): the sum `I ⊔ J` of two
nilpotent ideals of a transposed Poisson algebra is a nilpotent ideal. -/
theorem isDialgebraNilpotent_sup_ideals {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (I J : DialgebraIdeal (LinearMap.mul K P) B)
    (hI : IsDialgebraNilpotent (LinearMap.mul K P) B I.toSubmodule)
    (hJ : IsDialgebraNilpotent (LinearMap.mul K P) B J.toSubmodule) :
    IsDialgebraNilpotent (LinearMap.mul K P) B (I ⊔ J).toSubmodule := by
  have hI' := (isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hB I.toSubalgebra).mp
    (by rwa [DialgebraIdeal.toSubalgebra_toSubmodule])
  have hJ' := (isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hB J.toSubalgebra).mp
    (by rwa [DialgebraIdeal.toSubalgebra_toSubmodule])
  rw [DialgebraIdeal.toSubalgebra_toSubmodule] at hI' hJ'
  rw [← DialgebraIdeal.toSubalgebra_toSubmodule,
    isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hB,
    DialgebraIdeal.toSubalgebra_toSubmodule, DialgebraIdeal.toSubmodule_sup]
  exact ⟨isAssocNilpotent_sup_ideals (fun p _ hx ↦ I.mul_mem_left p hx)
      (fun p _ hx ↦ J.mul_mem_left p hx) hI'.1 hJ'.1,
    isLieNilpotent_sup_lieIdeals hB.isLieBracket (fun p _ hx ↦ I.br_mem_left p hx)
      (fun p _ hx ↦ J.br_mem_left p hx) hI'.2 hJ'.2⟩

/-- **Corollary 3.4** (`Jin_Hong_4_27__arxiv.tex:L606-608`, part 2a): in a finite-dimensional
transposed Poisson algebra, `nilRadical` is nilpotent. -/
theorem isDialgebraNilpotent_nilRadical [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) :
    IsDialgebraNilpotent (LinearMap.mul K P) B (nilRadical (LinearMap.mul K P) B).toSubmodule := by
  classical
  let S : Finset ℕ := (Finset.range (Module.finrank K P + 1)).filter fun d ↦
    ∃ I : DialgebraIdeal (LinearMap.mul K P) B,
      IsDialgebraNilpotent (LinearMap.mul K P) B I.toSubmodule ∧
        Module.finrank K ↥I.toSubmodule = d
  have hS_ne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ⊥,
      isDialgebraNilpotent_iff.mpr ⟨0, by simp⟩, by simp⟩⟩
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2 with ⟨M, hM_nil, hM_dim⟩
  have hM_max : ∀ I : DialgebraIdeal (LinearMap.mul K P) B,
      IsDialgebraNilpotent (LinearMap.mul K P) B I.toSubmodule → I ≤ M := fun I hI_nil ↦ by
    have hmem : Module.finrank K ↥(M ⊔ I).toSubmodule ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)),
        M ⊔ I, isDialgebraNilpotent_sup_ideals hB M I hM_nil hI_nil, rfl⟩
    exact le_sup_right.trans (DialgebraIdeal.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_le (le_sup_left : M ≤ M ⊔ I)
        (hM_dim ▸ Finset.le_max' S _ hmem)).symm).le
  have hrad_eq : nilRadical (LinearMap.mul K P) B = M :=
    le_antisymm (by
      rw [nilRadical_def]
      exact sSup_le hM_max)
      (le_nilRadical_of_isDialgebraNilpotent hM_nil)
  rwa [hrad_eq]

/-- **Corollary 3.4** (`Jin_Hong_4_27__arxiv.tex:L606-608`, part 2b): every finite-dimensional
transposed Poisson algebra possesses a unique maximal nilpotent ideal (namely `nilRadical`). -/
theorem existsUnique_max_nilpotent_ideal [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) :
    ∃! M : DialgebraIdeal (LinearMap.mul K P) B,
      IsDialgebraNilpotent (LinearMap.mul K P) B M.toSubmodule ∧
        ∀ I : DialgebraIdeal (LinearMap.mul K P) B,
          IsDialgebraNilpotent (LinearMap.mul K P) B I.toSubmodule → I ≤ M :=
  ⟨nilRadical (LinearMap.mul K P) B,
    ⟨isDialgebraNilpotent_nilRadical hB, fun _ hI ↦ le_nilRadical_of_isDialgebraNilpotent hI⟩,
    fun _ ⟨hM_nil, hM_max⟩ ↦
      le_antisymm (le_nilRadical_of_isDialgebraNilpotent hM_nil)
        (hM_max _ (isDialgebraNilpotent_nilRadical hB))⟩

end TransposedPoissonNilRadical

end Papers.arxiv_2604_25586
