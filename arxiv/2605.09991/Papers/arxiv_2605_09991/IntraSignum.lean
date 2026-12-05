module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhao Zhang, Sungyoon Kim, Erica Zhang,
   Yiqi Jiang, Mert Pilanci, "Optimizer-Induced Mode Connectivity: From AdamW to Muon",
   arXiv:2605.09991 (v1), https://arxiv.org/abs/2605.09991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09991.Defs
public import Papers.arxiv_2605_09991.IntraRot

import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
import Mathlib.Topology.Connected.PathConnected

/-!
# Intra-Optimizer Connectivity for Signum and AdamW (`arXiv:2605.09991v1`)

Dickson's lemma on minimal convexified supports, lifting minimal supports to equalized solutions,
the $\ell_1$-reduction path to sparse equalized solutions, and intra-optimizer connectivity for
Signum and AdamW (`maxRegNorm`) for Fangzhao Zhang, Sungyoon Kim, Erica Zhang, Yiqi Jiang, and
Mert Pilanci, *Optimizer-Induced Mode Connectivity: From AdamW to Muon* (`arXiv:2605.09991v1`),
formalized under standard Lean axioms.

## Main declarations

- `convexifiedNonemptySet`, `minimalConvexifiedParams`, `prop5_dickson`: finiteness and downward
  domination of minimal `(t, s)` count pairs via Dickson's lemma.
- `prop4_connectPandTh`: lifting minimal `(t, s)` pairs to nonempty equalized solution sets.
- `signumCritWidth`, `signumSparseSet`, `prop6_l1reduction_card`, `prop6_l1reduction_path`:
  sparsity bound and continuous reduction path into `signumSparseSet`.
- `joinedIn_twoLayerRegSolSet_maxRegNorm_of_ge`,
  `isPreconnected_twoLayerRegSolSet_maxRegNorm_of_ge`,
  `isPreconnected_regSolSet_maxRegNorm_of_ge`, `thm2_intra_signum`: intra-optimizer connectivity
  for Signum and AdamW when `signumCritWidth X y lam ≤ m`.

## Source correspondence

- `neurips_2026.tex`, `\label{Prop5:Dickson}` (lines 1262–1269),
  `\label{prop4:connectPandTh}` (lines 1271–1291), `\label{Prop6:l1reduction}` (lines 571–578)
  and `\label{AppxProp6:l1reduction}` (lines 1293–1366), `\label{t2:intra_signum_32}`
  (lines 580–583) and `\label{Appxt2:intra_signum}` (lines 1368–1374).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_09991

open Set
open scoped Matrix

/-! ### 1. Dickson's Lemma on Convexified Supports -/

section Dickson

/-- Set `Z` of `(t, s)` count pairs with nonempty `convexifiedSet X y lam ts`. -/
noncomputable def convexifiedNonemptySet {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (lam : ℝ) :
    Set ((Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)) :=
  {ts | (convexifiedSet X y lam ts).Nonempty}

/-- Definitional expansion of `convexifiedNonemptySet`. -/
theorem convexifiedNonemptySet_def {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (lam : ℝ) :
    convexifiedNonemptySet X y lam = {ts | (convexifiedSet X y lam ts).Nonempty} := rfl

@[simp, grind =] theorem mem_convexifiedNonemptySet_iff {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {lam : ℝ}
    {ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)} :
    ts ∈ convexifiedNonemptySet X y lam ↔ (convexifiedSet X y lam ts).Nonempty := Iff.rfl

/-- Set `Z_A` of minimal elements of `convexifiedNonemptySet X y lam`. -/
noncomputable def minimalConvexifiedParams {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (lam : ℝ) :
    Set ((Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)) :=
  {ts | Minimal (· ∈ convexifiedNonemptySet X y lam) ts}

/-- Definitional expansion of `minimalConvexifiedParams`. -/
theorem minimalConvexifiedParams_def {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (lam : ℝ) : minimalConvexifiedParams X y lam =
      {ts | Minimal (· ∈ convexifiedNonemptySet X y lam) ts} := rfl

@[simp, grind =] theorem mem_minimalConvexifiedParams_iff {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {lam : ℝ}
    {ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)} :
    ts ∈ minimalConvexifiedParams X y lam ↔ Minimal (· ∈ convexifiedNonemptySet X y lam) ts :=
  Iff.rfl

/-- `minimalConvexifiedParams X y lam` is finite and dominates every element of
`convexifiedNonemptySet X y lam` from below. -/
theorem prop5_dickson {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (lam : ℝ) :
    (minimalConvexifiedParams X y lam).Finite ∧
      ∀ p ∈ convexifiedNonemptySet X y lam, ∃ m ∈ minimalConvexifiedParams X y lam, m ≤ p := by
  have hpwo : (convexifiedNonemptySet X y lam).IsPWO := Set.isPWO_of_wellQuasiOrderedLE _
  refine ⟨(setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
    (hpwo.mono fun _ h ↦ h.prop), fun p hp ↦ ?_⟩
  obtain ⟨m, hmle, hm⟩ := hpwo.exists_le_minimal hp; exact ⟨m, hm, hmle⟩

end Dickson

/-! ### 2. Lifting Minimal Supports to Equalized Weights (`prop4:connectPandTh`) -/

section LiftingConvexified

private lemma sum_bool_eq {α : Type*} [AddCommMonoid α] (f : Bool → α) :
    (∑ b : Bool, f b) = f true + f false := by simp

private lemma minimalConvexifiedParams_ne_zero {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {lam : ℝ}
    {ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)}
    (hts : ts ∈ minimalConvexifiedParams X y lam)
    {uv : (Fin (patternCount X) → ιD → ℝ) × (Fin (patternCount X) → ιD → ℝ)}
    (huv : uv ∈ convexifiedSet X y lam ts) (b : Bool) {q : Fin (patternCount X)}
    (hq : cond b ts.1 ts.2 q ≠ 0) : cond b uv.1 uv.2 q ≠ 0 := by
  classical
  rw [mem_minimalConvexifiedParams_iff] at hts; rw [mem_convexifiedSet_iff] at huv
  intro h0; cases b <;> dsimp only [cond] at hq h0
  · have hm : uv ∈ convexifiedSet X y lam (ts.1, Function.update ts.2 q 0) :=
      (mem_convexifiedSet_iff).mpr ⟨huv.1, fun p ↦ ⟨(huv.2.1 p).1, by
        rcases eq_or_ne p q with rfl | hp <;> simp [*, (huv.2.1 p).2]⟩, huv.2.2⟩
    exact hq (Nat.eq_zero_of_le_zero (by simpa using (hts.2 ⟨uv, hm⟩
      ⟨le_rfl, fun p ↦ by rcases eq_or_ne p q with rfl | hp <;> simp [*]⟩).2 q))
  · have hm : uv ∈ convexifiedSet X y lam (Function.update ts.1 q 0, ts.2) :=
      (mem_convexifiedSet_iff).mpr ⟨huv.1, fun p ↦ ⟨by
        rcases eq_or_ne p q with rfl | hp <;> simp [*, (huv.2.1 p).1], (huv.2.1 p).2⟩, huv.2.2⟩
    exact hq (Nat.eq_zero_of_le_zero (by simpa using (hts.2 ⟨uv, hm⟩
      ⟨fun p ↦ by rcases eq_or_ne p q with rfl | hp <;> simp [*], le_rfl⟩).1 q))

private lemma twoLayerReLU_eq_convexified_sum {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (W : Matrix ιD (Fin m) ℝ) (α : Fin m → ℝ)
    (B : Bool → Fin (patternCount X) → Finset (Fin m))
    (ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ))
    (uv : (Fin (patternCount X) → ιD → ℝ) × (Fin (patternCount X) → ιD → ℝ))
    (hcard : ∀ b : Bool, ∀ q, (B b q).card = cond b ts.1 ts.2 q)
    (hdisj : Pairwise fun p₁ p₂ : Bool × Fin (patternCount X) ↦
      Disjoint (B p₁.1 p₁.2) (B p₂.1 p₂.2))
    (hw0 : ∀ b : Bool, ∀ q, cond b ts.1 ts.2 q = 0 → cond b uv.1 uv.2 q = 0)
    (hwpat : ∀ b : Bool, ∀ q, cond b uv.1 uv.2 q ≠ 0 →
      actPattern X (cond b uv.1 uv.2 q) = patternVec X q)
    (hcol : ∀ b : Bool, ∀ q, cond b ts.1 ts.2 q ≠ 0 → ∀ i ∈ B b q,
      weightCol W i = (lam / (cond b ts.1 ts.2 q : ℝ)) • cond b uv.1 uv.2 q ∧
        α i = cond b (1 / lam) (-(1 / lam))) (hout : ∀ i, (∀ b : Bool, ∀ q, i ∉ B b q) → α i = 0) :
    twoLayerReLU X W α =
      ∑ q : Fin (patternCount X), patternDiag X q *ᵥ (X *ᵥ (uv.1 q - uv.2 q)) := by
  have hbucket (b : Bool) (q : Fin (patternCount X)) (r : ιN) :
      (∑ i ∈ B b q, relu ((X *ᵥ weightCol W i) r) * α i) =
        cond b (1 : ℝ) (-1) * (patternDiag X q *ᵥ (X *ᵥ cond b uv.1 uv.2 q)) r := by
    by_cases hq : cond b ts.1 ts.2 q = 0
    · simp [Finset.card_eq_zero.mp ((hcard b q).trans hq), hw0 b q hq]
    · have hqpos : (0 : ℝ) < cond b ts.1 ts.2 q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
      have hterm i (hi : i ∈ B b q) : relu ((X *ᵥ weightCol W i) r) * α i =
          (cond b (1 : ℝ) (-1) / cond b ts.1 ts.2 q) * relu ((X *ᵥ cond b uv.1 uv.2 q) r) := by
        rcases hcol b q hq i hi with ⟨hw, ha⟩
        rw [hw, ha, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          relu_pos_smul (div_pos hlam hqpos).le]
        cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> field_simp [hlam.ne', hqpos.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard b q, nsmul_eq_mul, ← mul_assoc,
        mul_div_cancel₀ _ hqpos.ne', patternDiag_mulVec_eq_relu X q
          ((em (cond b uv.1 uv.2 q = 0)).elim Or.inl (Or.inr ∘ hwpat b q))]
  ext r; rw [twoLayerReLU_eq_sum_col, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.biUnion fun pq : Bool × Fin (patternCount X) ↦ B pq.1 pq.2)) fun i _ hi ↦ by
    rw [hout i (fun b q h ↦ hi (Finset.mem_biUnion.2 ⟨(b, q), Finset.mem_univ _, h⟩)), mul_zero],
    Finset.sum_biUnion (fun _ _ _ _ h ↦ hdisj h), Fintype.sum_prod_type]
  dsimp only; simp_rw [hbucket]; rw [sum_bool_eq]
  simp [← sub_eq_add_neg, Finset.sum_apply, Matrix.mulVec_sub, Finset.sum_sub_distrib]

private noncomputable def bucketSol {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] {m : ℕ}
    (X : Matrix ιN ιD ℝ) (lam : ℝ)
    (ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ))
    (uv : (Fin (patternCount X) → ιD → ℝ) × (Fin (patternCount X) → ιD → ℝ))
    (B : Bool → Fin (patternCount X) → Finset (Fin m)) : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) :=
  (Matrix.of fun r i ↦ ∑ b : Bool, ∑ q,
      if i ∈ B b q then (lam / (cond b ts.1 ts.2 q : ℝ)) * cond b uv.1 uv.2 q r else 0,
   fun i ↦ ∑ b : Bool, ∑ q, if i ∈ B b q then cond b (1 / lam) (-(1 / lam)) else 0)

private lemma bucketSol_spec {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] {m : ℕ}
    (X : Matrix ιN ιD ℝ) (lam : ℝ)
    (ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ))
    (uv : (Fin (patternCount X) → ιD → ℝ) × (Fin (patternCount X) → ιD → ℝ))
    (B : Bool → Fin (patternCount X) → Finset (Fin m))
    (hdisj : Pairwise fun p₁ p₂ : Bool × Fin (patternCount X) ↦
      Disjoint (B p₁.1 p₁.2) (B p₂.1 p₂.2)) :
    (∀ {b : Bool} {q i}, i ∈ B b q →
      weightCol (bucketSol X lam ts uv B).1 i =
        (lam / (cond b ts.1 ts.2 q : ℝ)) • cond b uv.1 uv.2 q ∧
      (bucketSol X lam ts uv B).2 i = cond b (1 / lam) (-(1 / lam))) ∧
    (∀ {i}, (∀ b : Bool, ∀ q, i ∉ B b q) →
      weightCol (bucketSol X lam ts uv B).1 i = 0 ∧ (bucketSol X lam ts uv B).2 i = 0) := by
  have sum_disj (f : Bool → Fin (patternCount X) → ℝ) {b q i} (hi : i ∈ B b q) :
      (∑ b' : Bool, ∑ q', if i ∈ B b' q' then f b' q' else 0) = f b q := by
    rw [← Fintype.sum_prod_type', Finset.sum_eq_single (b, q) (fun p _ hne ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_right.mp (hdisj hne) hi))
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  refine ⟨fun {b q i} hi ↦ ⟨by
    ext r; dsimp only [bucketSol, weightCol_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_disj _ hi, by dsimp only [bucketSol]; exact sum_disj _ hi⟩,
    fun {i} hout ↦ ⟨by ext r; simp [bucketSol, weightCol_apply, hout], by simp [bucketSol, hout]⟩⟩

private lemma bucketSol_mem_equalizedTypedSolSet {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)}
    (hts : ts ∈ minimalConvexifiedParams X y lam)
    {uv : (Fin (patternCount X) → ιD → ℝ) × (Fin (patternCount X) → ιD → ℝ)}
    (huv : uv ∈ convexifiedSet X y lam ts)
    {B : Bool → Fin (patternCount X) → Finset (Fin m)}
    (hcard : ∀ b : Bool, ∀ q, (B b q).card = cond b ts.1 ts.2 q)
    (hdisj : Pairwise fun p₁ p₂ : Bool × Fin (patternCount X) ↦
      Disjoint (B p₁.1 p₁.2) (B p₂.1 p₂.2)) :
    bucketSol X lam ts uv B ∈ equalizedTypedSolSet X y m lam ts.1 ts.2 := by
  classical
  let S := bucketSol X lam ts uv B; obtain ⟨hsp, hout_sp⟩ := bucketSol_spec X lam ts uv B hdisj
  have hnone {i} (hout : ¬ ∃ b q, i ∈ B b q) : weightCol S.1 i = 0 ∧ S.2 i = 0 :=
    hout_sp (by simpa using hout)
  have huv' := (mem_convexifiedSet_iff).mp huv; have hlam0 := (one_div_pos.mpr hlam).le
  have hne {b : Bool} {q i} (hi : i ∈ B b q) : cond b ts.1 ts.2 q ≠ 0 ∧ cond b uv.1 uv.2 q ≠ 0 ∧
      weightCol S.1 i ≠ 0 ∧ actPattern X (weightCol S.1 i) = patternVec X q := by
    have ht : cond b ts.1 ts.2 q ≠ 0 := (hcard b q ▸ Finset.card_pos.mpr ⟨i, hi⟩).ne'
    have hw := minimalConvexifiedParams_ne_zero hts huv b ht
    have hsc := div_pos hlam (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht))
    rw [(hsp hi).1]; refine ⟨ht, hw, smul_ne_zero hsc.ne' hw, ?_⟩
    rw [actPattern_smul_of_pos X hsc]; cases b; exacts [huv'.2.2.2 q hw, huv'.2.2.1 q hw]
  have hfit : twoLayerReLU X S.1 S.2 = y := huv'.1 ▸ twoLayerReLU_eq_convexified_sum X hlam S.1
    S.2 B ts uv hcard hdisj (fun b q hq ↦ by
      ext d; refine abs_nonpos_iff.mp ((abs_apply_le_vecInfNorm _ d).trans ?_)
      cases b <;> dsimp only [cond] at hq ⊢
      exacts [by simpa [hq] using (huv'.2.1 q).2, by simpa [hq] using (huv'.2.1 q).1])
    (fun b q hw ↦ by cases b <;> [exact huv'.2.2.2 q hw; exact huv'.2.2.1 q hw])
    (fun _ _ _ _ hi ↦ hsp hi) fun i h ↦ (hout_sp h).2
  have ha (i : Fin m) : S.2 i = 0 ∨ S.2 i = 1 / lam ∨ S.2 i = -(1 / lam) :=
    (em (∃ b q, i ∈ B b q)).elim (fun ⟨b, q, hq⟩ ↦ by
      cases b; exacts [Or.inr (Or.inr (hsp hq).2), Or.inr (Or.inl (hsp hq).2)])
      fun h ↦ Or.inl (hnone h).2
  have hreg : maxRegNorm S ≤ 1 / lam := maxRegNorm_def S ▸ max_le
    ((matMaxNorm_le_iff hlam0).2 fun d i ↦ (em (∃ b q, i ∈ B b q)).elim (fun ⟨b, q, hq⟩ ↦ by
      have hc0 : (0 : ℝ) < cond b ts.1 ts.2 q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hne hq).1)
      have hw : vecInfNorm (cond b uv.1 uv.2 q) ≤ (cond b ts.1 ts.2 q : ℝ) / lam ^ 2 := by
        cases b; exacts [(huv'.2.1 q).2, (huv'.2.1 q).1]
      have hsc := div_pos hlam hc0; change |weightCol S.1 i d| ≤ 1 / lam; rw [(hsp hq).1]
      exact (abs_apply_le_vecInfNorm _ d).trans (by rw [vecInfNorm_smul, abs_of_pos hsc]; exact
        (mul_le_mul_of_nonneg_left hw hsc.le).trans_eq (by field_simp [hlam.ne', hc0.ne'])))
      fun h ↦ by change |weightCol S.1 i d| ≤ 1 / lam; rw [(hnone h).1]; simpa using hlam0)
    ((vecInfNorm_le_iff hlam0).2 fun i ↦ by
      rcases ha i with h | h | h <;> simp [h, abs_of_pos hlam, hlam.le])
  have hrem : HasInactiveRemoved S.1 S.2 := (hasInactiveRemoved_iff_iff).mpr fun i ↦ (em (∃ b q,
    i ∈ B b q)).elim (fun ⟨b, q, hq⟩ ↦ by rw [(hsp hq).2]; cases b <;> simp [(hne hq).2.2.1,
    hlam.ne']) fun h ↦ by simp [(hnone h).1, (hnone h).2]
  have hmem_of {b : Bool} {i : Fin m} (h : cond b (0 < S.2 i) (S.2 i < 0)) : ∃ q, i ∈ B b q := by
    by_contra hnot; rcases em (∃ b' q, i ∈ B b' q) with ⟨b', q, hq⟩ | hout
    · have hs := (hsp hq).2; cases b <;> cases b' <;> dsimp only [cond] at h hs
      exacts [hnot ⟨q, hq⟩, by linarith, by linarith, hnot ⟨q, hq⟩]
    · cases b <;> dsimp only [cond] at h <;> linarith [(hnone hout).2]
  have hfilter (b : Bool) q : (Finset.univ.filter fun i : Fin m ↦ actPattern X (weightCol S.1 i) =
      patternVec X q ∧ cond b (0 < S.2 i) (S.2 i < 0)) = B b q := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hp, hs⟩ ↦ ?_, fun hi ↦ ⟨(hne hi).2.2.2,
      by rw [(hsp hi).2]; cases b <;> simp [hlam]⟩⟩
    obtain ⟨q', hq'⟩ := hmem_of hs; rwa [patternVec_injective X (hp.symm.trans (hne hq').2.2.2)]
  rw [mem_equalizedTypedSolSet_iff, mem_equalizedSolSet_iff, mem_twoLayerRegSolSet_iff]
  refine ⟨⟨⟨hfit, hreg⟩, hrem, ha, fun i j _ hpat haeq ↦ ?_⟩, fun q ↦
    ⟨(hfilter true q) ▸ hcard true q, (hfilter false q) ▸ hcard false q⟩⟩
  by_cases hz : S.2 i = 0
  · rw [((hasInactiveRemoved_iff_iff).mp hrem i).mpr hz,
      ((hasInactiveRemoved_iff_iff).mp hrem j).mpr (haeq.symm.trans hz)]
  · suffices ∀ b : Bool, cond b (0 < S.2 i) (S.2 i < 0) → weightCol S.1 i = weightCol S.1 j from
      (lt_or_gt_of_ne hz).elim (this false) (this true); intro b hbi; obtain ⟨q, hq⟩ := hmem_of hbi
    rw [(hsp hq).1, (hsp (show j ∈ B b q from hfilter b q ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, hpat.symm.trans (hne hq).2.2.2, haeq ▸ hbi⟩)).1]

/-- If `ts ∈ minimalConvexifiedParams X y lam`, `0 < lam`, and `∑ q, (ts.1 q + ts.2 q) ≤ m`, then
`equalizedTypedSolSet X y m lam ts.1 ts.2` is nonempty. -/
theorem prop4_connectPandTh {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ} (lam : ℝ) (hlam : 0 < lam)
    {ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)}
    (hts : ts ∈ minimalConvexifiedParams X y lam)
    (hm : ∑ q : Fin (patternCount X), (ts.1 q + ts.2 q) ≤ m) :
    (equalizedTypedSolSet X y m lam ts.1 ts.2).Nonempty := by
  classical
  rcases ((mem_minimalConvexifiedParams_iff).mp hts).prop with ⟨uv, huv⟩
  let T := (p : Bool × Fin (patternCount X)) × Fin (cond p.1 ts.1 ts.2 p.2)
  have hT : Fintype.card T ≤ m := by
    simpa [T, Fintype.sum_prod_type, sum_bool_eq, Finset.sum_add_distrib] using hm
  let e : T ↪ Fin m :=
    (Fintype.equivFin T).toEmbedding.trans ⟨Fin.castLE hT, Fin.castLE_injective hT⟩
  let B b q := Finset.univ.image fun k : Fin (cond b ts.1 ts.2 q) ↦ e ⟨(b, q), k⟩
  refine ⟨bucketSol X lam ts uv B, bucketSol_mem_equalizedTypedSolSet hlam hts huv
    (fun b q ↦ by rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases e.injective h; rfl,
      Finset.card_fin]) fun p₁ p₂ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ ?_⟩
  rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨_, _, hk⟩
  exact hne (congrArg Sigma.fst (e.injective hk)).symm

end LiftingConvexified

/-! ### 3. $\ell_1$-Reduction and Critical Width -/

section L1Reduction

/-- Critical width `m* = 2 * max_{(t, s) ∈ Z_A} ∑ (t_q + s_q)` for Signum/AdamW connectivity. -/
noncomputable def signumCritWidth {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (lam : ℝ) : ℕ := by
  classical
  exact 2 * (prop5_dickson X y lam).1.toFinset.sup fun ts ↦ ∑ q, (ts.1 q + ts.2 q)

/-- Definitional expansion of `signumCritWidth`. -/
theorem signumCritWidth_def {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (lam : ℝ) : signumCritWidth X y lam =
      2 * (prop5_dickson X y lam).1.toFinset.sup fun ts ↦ ∑ q, (ts.1 q + ts.2 q) := rfl

theorem signumCritWidth_eq_two_mul_div {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (lam : ℝ) :
    signumCritWidth X y lam = 2 * (signumCritWidth X y lam / 2) := by
  rw [signumCritWidth_def]; omega

theorem sum_le_signumCritWidth_div_two {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {lam : ℝ}
    {ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)}
    (hts : ts ∈ minimalConvexifiedParams X y lam) :
    ∑ q : Fin (patternCount X), (ts.1 q + ts.2 q) ≤ signumCritWidth X y lam / 2 := by
  rw [signumCritWidth_def, Nat.mul_div_right _ (by decide)]
  exact Finset.le_sup (f := fun ts ↦ ∑ q, (ts.1 q + ts.2 q))
    ((prop5_dickson X y lam).1.mem_toFinset.mpr hts)

/-- Sparse target set `S = ⋃_{(t, s) ∈ Z_A} O_{‖·‖_max, (t, s)}^{eq}(λ)`. -/
noncomputable def signumSparseSet {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ) (lam : ℝ) :
    Set (Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :=
  ⋃ ts ∈ minimalConvexifiedParams X y lam, equalizedTypedSolSet X y m lam ts.1 ts.2

/-- Definitional expansion of `signumSparseSet`. -/
theorem signumSparseSet_def {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ) (lam : ℝ) : signumSparseSet X y m lam =
      ⋃ ts ∈ minimalConvexifiedParams X y lam, equalizedTypedSolSet X y m lam ts.1 ts.2 := rfl

@[simp, grind =] theorem mem_signumSparseSet_iff {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {m : ℕ} {lam : ℝ}
    {p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} : p ∈ signumSparseSet X y m lam ↔
      ∃ ts ∈ minimalConvexifiedParams X y lam, p ∈ equalizedTypedSolSet X y m lam ts.1 ts.2 := by
  simp only [signumSparseSet_def, Set.mem_iUnion₂, exists_prop]

theorem signumSparseSet_subset_twoLayerRegSolSet {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ) (lam : ℝ) :
    signumSparseSet X y m lam ⊆ twoLayerRegSolSet X y maxRegNorm lam := fun _ hp ↦ by
  obtain ⟨_, _, hpts⟩ := (mem_signumSparseSet_iff).mp hp
  exact ((mem_equalizedSolSet_iff).mp ((mem_equalizedTypedSolSet_iff).mp hpts).1).1

private lemma signBuckets_disj {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] {m : ℕ}
    (X : Matrix ιN ιD ℝ) (W : Matrix ιD (Fin m) ℝ) (α : Fin m → ℝ) :
    Pairwise fun p₁ p₂ : Bool × Fin (patternCount X) ↦ Disjoint (Finset.univ.filter fun i : Fin m ↦
      actPattern X (weightCol W i) = patternVec X p₁.2 ∧ cond p₁.1 (0 < α i) (α i < 0))
      (Finset.univ.filter fun i : Fin m ↦ actPattern X (weightCol W i) = patternVec X p₂.2 ∧
        cond p₂.1 (0 < α i) (α i < 0)) := by
  classical
  rintro ⟨b₁, q₁⟩ ⟨b₂, q₂⟩ hne; refine Finset.disjoint_left.2 fun i h1 h2 ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  cases b₁ <;> cases b₂ <;> dsimp only [cond] at h1 h2
  exacts [hne (Prod.ext rfl (patternVec_injective X (h1.1.symm.trans h2.1))), by linarith,
    by linarith, hne (Prod.ext rfl (patternVec_injective X (h1.1.symm.trans h2.1)))]

/-- Every `p ∈ signumSparseSet X y m lam` with `0 < lam` has at most
`(signumCritWidth X y lam : ℝ) / 2` active neurons and has inactive neurons removed. -/
theorem prop6_l1reduction_card {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ} (lam : ℝ) (hlam : 0 < lam)
    {p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} (hp : p ∈ signumSparseSet X y m lam) :
    activeNeuronCard p.1 ≤ signumCritWidth X y lam / 2 ∧
      (activeNeuronCard p.1 : ℝ) ≤ (signumCritWidth X y lam : ℝ) / 2 ∧
      HasInactiveRemoved p.1 p.2 := by
  classical
  rcases (mem_signumSparseSet_iff).mp hp with ⟨ts, hts, hpts⟩
  rcases (mem_equalizedTypedSolSet_iff).mp hpts with ⟨heq, hcount⟩
  rcases (mem_equalizedSolSet_iff).mp heq with ⟨_, hrem, ha, _⟩
  let B (b : Bool) q := Finset.univ.filter fun i : Fin m ↦
    actPattern X (weightCol p.1 i) = patternVec X q ∧ cond b (0 < p.2 i) (p.2 i < 0)
  have hact : (Finset.univ.filter fun i : Fin m ↦ weightCol p.1 i ≠ 0) =
      Finset.univ.biUnion fun pq : Bool × Fin (patternCount X) ↦ B pq.1 pq.2 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, B]
    refine ⟨fun hwi ↦ ?_, fun ⟨⟨b, q⟩, _, hsgn⟩ ↦ mt ((hasInactiveRemoved_iff_iff).mp hrem i).mp
      (by cases b <;> dsimp only [cond] at hsgn <;> linarith)⟩
    rcases exists_patternVec_eq X (weightCol p.1 i) with ⟨q, hq, _⟩; rcases ha i with h0 | h1 | h2
    exacts [absurd h0 (mt ((hasInactiveRemoved_iff_iff).mp hrem i).mpr hwi),
      ⟨(true, q), hq.symm, by simp [h1, hlam]⟩, ⟨(false, q), hq.symm, by simp [h2, hlam]⟩]
  have hnat : activeNeuronCard p.1 ≤ signumCritWidth X y lam / 2 := by
    rw [activeNeuronCard_def, show {i : Fin m | weightCol p.1 i ≠ 0} = ↑(Finset.univ.filter fun
        i : Fin m ↦ weightCol p.1 i ≠ 0) by ext i; simp, Set.ncard_coe_finset, hact,
      Finset.card_biUnion (fun _ _ _ _ h ↦ signBuckets_disj X p.1 p.2 h), Fintype.sum_prod_type,
      sum_bool_eq, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans_le (sum_le_signumCritWidth_div_two hts)
    simp only [cond, (hcount q).1, (hcount q).2]
  refine ⟨hnat, ?_, hrem⟩
  have hcast : (activeNeuronCard p.1 : ℝ) ≤ (signumCritWidth X y lam / 2 : ℕ) := by
    exact_mod_cast hnat
  have heven := congrArg (Nat.cast (R := ℝ)) (signumCritWidth_eq_two_mul_div X y lam)
  push_cast at heven; linarith

private lemma abs_convex_comb_le {t a b r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : |a| ≤ r) (hb : |b| ≤ r) : |(1 - t) * a + t * b| ≤ r := by
  have h1 := abs_add_le ((1 - t) * a) (t * b)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0] at h1; nlinarith

private lemma joinedIn_of_curve {E : Type*} [TopologicalSpace E] {F : Set E} {a b : E}
    (γ : ℝ → E) (hcont : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = a) (h1 : γ 1 = b)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ F) : JoinedIn F a b :=
  ⟨⟨⟨fun t ↦ γ t, continuousOn_iff_continuous_domRestrict.mp hcont⟩,
    by simpa using h0, by simpa using h1⟩, fun t ↦ hmem t t.2⟩

private lemma joinedIn_weight_linear_shrink {ιN ιD : Type*} [Fintype ιD] {m : ℕ}
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {W W' : Matrix ιD (Fin m) ℝ} {α α' : Fin m → ℝ}
    (hmem0 : (W, α) ∈ twoLayerRegSolSet X y maxRegNorm lam) (hW' : matMaxNorm W' ≤ 1 / lam)
    (hfit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r,
      ∑ i : Fin m, relu ((X *ᵥ ((1 - t) • weightCol W i + t • weightCol W' i)) r) * α i = y r)
    (hcompat : ∀ i : Fin m, α' i = α i ∨ (weightCol W' i = 0 ∧ |α' i| ≤ 1 / lam)) :
    JoinedIn (twoLayerRegSolSet X y maxRegNorm lam) (W, α) (W', α') := by
  rw [mem_twoLayerRegSolSet_iff] at hmem0
  have hW := (le_max_left _ _).trans (maxRegNorm_apply W α ▸ hmem0.2)
  have hα := (le_max_right _ _).trans (maxRegNorm_apply W α ▸ hmem0.2)
  have hlam0 := (one_div_pos.mpr hlam).le
  have h1 : JoinedIn (twoLayerRegSolSet X y maxRegNorm lam) (W, α) (W', α) :=
    joinedIn_of_curve (fun t ↦ (Matrix.of fun r i ↦ (1 - t) * W r i + t * W' r i, α))
      (Continuous.prodMk (continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
        simp only [Matrix.of_apply]; fun_prop) continuous_const).continuousOn
      (Prod.ext (Matrix.ext fun r i ↦ by simp) rfl) (Prod.ext (Matrix.ext fun r i ↦ by simp) rfl)
      fun t ht ↦ (mem_twoLayerRegSolSet_iff).mpr ⟨funext fun r ↦ by
        rw [twoLayerReLU_eq_sum_col, ← hfit t ht r]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [show weightCol (Matrix.of fun d j ↦
          (1 - t) * W d j + t * W' d j) i = (1 - t) • weightCol W i + t • weightCol W' i by
          ext d; simp [weightCol_apply]], by
          rw [maxRegNorm_def]; exact max_le ((matMaxNorm_le_iff hlam0).2 fun d i ↦
            abs_convex_comb_le ht.1 ht.2 ((abs_apply_le_matMaxNorm W d i).trans hW)
              ((abs_apply_le_matMaxNorm W' d i).trans hW')) hα⟩
  let γ₂ (t : ℝ) := (W', fun i ↦ (1 - t) * α i + t * α' i)
  refine h1.trans (joinedIn_of_curve γ₂ (Continuous.prodMk continuous_const (continuous_pi fun _ ↦
      by fun_prop)).continuousOn (Prod.ext rfl (funext fun i ↦ by simp [γ₂]))
    (Prod.ext rfl (funext fun i ↦ by simp [γ₂])) fun t ht ↦ ?_)
  rw [mem_twoLayerRegSolSet_iff]; refine ⟨?_, maxRegNorm_def (γ₂ t) ▸ max_le hW'
    ((vecInfNorm_le_iff hlam0).2 fun i ↦ abs_convex_comb_le ht.1 ht.2
      ((abs_apply_le_vecInfNorm α i).trans hα)
      ((hcompat i).elim (fun h ↦ h ▸ (abs_apply_le_vecInfNorm α i).trans hα) (·.2)))⟩
  rw [← (mem_twoLayerRegSolSet_iff.mp h1.target_mem).1]; ext r; simp only [twoLayerReLU_eq_sum_col]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases hcompat i with ha | ⟨hw0, _⟩
  exacts [by rw [show (γ₂ t).2 i = α i by simp only [γ₂, ha]; ring], by simp [γ₂, hw0]]

private lemma relu_convex_comb_same_pattern {ιN ιD : Type*} [Fintype ιD]
    (X : Matrix ιN ιD ℝ) {u v : ιD → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (huv : actPattern X u = actPattern X v ∨ v = 0) (r : ιN) : relu ((X *ᵥ ((1 - t) • u +
      t • v)) r) = (1 - t) * relu ((X *ᵥ u) r) + t * relu ((X *ᵥ v) r) := by
  have h1mt := sub_nonneg.mpr ht1; rcases huv with hpat | rfl
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]; cases hp : actPattern X u r
    · have hu := ((actPattern_eq_false_iff X u r).mp hp).le
      have hv := ((actPattern_eq_false_iff X v r).mp ((congrFun hpat.symm r).trans hp)).le
      simp [relu_of_nonpos hu, relu_of_nonpos hv, relu_of_nonpos (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos h1mt hu) (mul_nonpos_of_nonneg_of_nonpos ht0 hv))]
    · have hu := (actPattern_def X u r).mp hp
      have hv := (actPattern_def X v r).mp ((congrFun hpat.symm r).trans hp)
      rw [relu_of_nonneg (by positivity), relu_of_nonneg hu, relu_of_nonneg hv]
  · simp [Matrix.mulVec_smul, relu_pos_smul h1mt]

private lemma relu_sum_same_pattern {ιN ιD κ : Type*} [Fintype ιD]
    (X : Matrix ιN ιD ℝ) {s : Finset κ} {u : κ → ιD → ℝ} {p : ιN → Bool}
    (hpat : ∀ j ∈ s, actPattern X (u j) = p) (r : ιN) :
    relu ((X *ᵥ ∑ j ∈ s, u j) r) = ∑ j ∈ s, relu ((X *ᵥ u j) r) := by
  rw [Matrix.mulVec_sum, Finset.sum_apply]; cases hp : p r
  · have hle : ∀ j ∈ s, (X *ᵥ u j) r ≤ 0 := fun j hj ↦
      ((actPattern_eq_false_iff X (u j) r).mp ((congrFun (hpat j hj) r).trans hp)).le
    rw [relu_of_nonpos (Finset.sum_nonpos hle), Finset.sum_eq_zero fun j hj ↦ relu_of_nonpos
      (hle j hj)]
  · have hge : ∀ j ∈ s, 0 ≤ (X *ᵥ u j) r := fun j hj ↦
      (actPattern_def X (u j) r).mp ((congrFun (hpat j hj) r).trans hp)
    rw [relu_of_nonneg (Finset.sum_nonneg hge)]
    exact Finset.sum_congr rfl fun j hj ↦ (relu_of_nonneg (hge j hj)).symm

private lemma joinedIn_equalize_alpha {ιN ιD : Type*} [Fintype ιD] {m : ℕ}
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {A : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)}
    (hA : A ∈ twoLayerRegSolSet X y maxRegNorm lam) (hrem : HasInactiveRemoved A.1 A.2) :
    ∃ A₁ ∈ twoLayerRegSolSet X y maxRegNorm lam, HasInactiveRemoved A₁.1 A₁.2 ∧
      (∀ i : Fin m, A₁.2 i = 0 ∨ A₁.2 i = 1 / lam ∨ A₁.2 i = -(1 / lam)) ∧
      JoinedIn (twoLayerRegSolSet X y maxRegNorm lam) A A₁ := by
  classical
  let W := A.1; let α := A.2; have hA' := (mem_twoLayerRegSolSet_iff).mp hA
  have hW := (le_max_left _ _).trans (maxRegNorm_def A ▸ hA'.2)
  have hα := (le_max_right _ _).trans (maxRegNorm_def A ▸ hA'.2)
  have hrem' := (hasInactiveRemoved_iff_iff).mp hrem
  let target (i : Fin m) : ℝ := if 0 < α i then 1 / lam else if α i < 0 then -(1 / lam) else 0
  let αt (t : ℝ) (i : Fin m) := (1 - t) * α i + t * target i
  let scale (t : ℝ) (i : Fin m) := if α i = 0 then 0 else α i / αt t i
  let γ (t : ℝ) := (Matrix.of fun r i ↦ scale t i * W r i, αt t)
  have hlam_pos : 0 < 1 / lam := one_div_pos.mpr hlam
  have hsb (i : Fin m) (hi : α i ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < α i / αt t i ∧ α i / αt t i ≤ 1 ∧ αt t i ≠ 0 := by
    have h1mt := sub_nonneg.mpr ht.2; have hαi := abs_le.mp ((abs_apply_le_vecInfNorm α i).trans hα)
    rcases lt_or_gt_of_ne hi with hn | hp
    · have htgt : target i = -(1 / lam) := by simp [target, hn.not_gt, hn]
      have hαt : αt t i < 0 := by dsimp only [αt]; rw [htgt]; nlinarith [hlam_pos, ht.1]
      exact ⟨div_pos_of_neg_of_neg hn hαt, neg_div_neg_eq (α i) (αt t i) ▸ (div_le_one
        (neg_pos.mpr hαt)).mpr (by dsimp only [αt]; rw [htgt]; nlinarith [ht.1, hαi.1]), hαt.ne⟩
    · have htgt : target i = 1 / lam := by simp [target, hp]
      have hαt : 0 < αt t i := by dsimp only [αt]; rw [htgt]; nlinarith [hlam_pos, ht.1]
      exact ⟨div_pos hp hαt, (div_le_one hαt).mpr (by
        dsimp only [αt]; rw [htgt]; nlinarith [ht.1, hαi.2]), hαt.ne'⟩
  have hterm (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      scale t i * αt t i = α i ∧ 0 ≤ scale t i ∧ scale t i ≤ 1 := by
    by_cases hi : α i = 0; · simp [scale, hi]
    · have hb := hsb i hi ht; simp [scale, hi, div_mul_cancel₀ _ hb.2.2, hb.1.le, hb.2.1]
  have hcol (t : ℝ) (i : Fin m) : weightCol (γ t).1 i = scale t i • weightCol W i := by
    ext d; simp [γ, weightCol_apply]
  have hpath : JoinedIn (twoLayerRegSolSet X y maxRegNorm lam) A (γ 1) := joinedIn_of_curve γ
      (ContinuousOn.prodMk (continuousOn_pi.2 fun _ ↦ continuousOn_pi.2 fun i ↦ by
        simp only [Matrix.of_apply, scale]; split_ifs with hi
        exacts [continuousOn_const, (ContinuousOn.div continuousOn_const (by fun_prop)
          fun t ht h0 ↦ (hsb i hi ht).2.2 h0).mul continuousOn_const])
        (continuousOn_pi.2 fun i ↦ by dsimp only [αt]; fun_prop))
      (Prod.ext (Matrix.ext fun r i ↦ if hi : α i = 0
        then by simpa [γ, scale, hi] using (congrFun ((hrem' i).mpr hi) r).symm
        else by simp [γ, scale, αt, W, hi]) (funext fun i ↦ by simp [γ, αt, α])) rfl fun t ht ↦ by
    rw [mem_twoLayerRegSolSet_iff]; refine ⟨?_, maxRegNorm_def (γ t) ▸ max_le
      ((matMaxNorm_le_iff hlam_pos.le).2 fun r i ↦ ?_) ((vecInfNorm_le_iff hlam_pos.le).2 fun i ↦
        abs_convex_comb_le ht.1 ht.2 ((abs_apply_le_vecInfNorm α i).trans hα) (by
          dsimp only [target]; split_ifs <;> simp [abs_of_pos hlam, hlam.le]))⟩
    · rw [← hA'.1]; ext r; simp only [twoLayerReLU_eq_sum_col]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; obtain ⟨hmul, hs0, _⟩ := hterm i ht
      rw [hcol, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, relu_pos_smul hs0,
        mul_comm (scale t i), mul_assoc, hmul]
    · obtain ⟨_, hs0, hs1⟩ := hterm i ht; change |scale t i * W r i| ≤ 1 / lam
      rw [abs_mul, abs_of_nonneg hs0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans
        ((abs_apply_le_matMaxNorm W r i).trans hW)
  refine ⟨γ 1, hpath.target_mem, (hasInactiveRemoved_iff_iff).mpr fun i ↦ ?_, fun i ↦ ?_, hpath⟩
  · by_cases hi : α i = 0
    · rw [hcol]; simp [γ, αt, target, hi, scale]
    · have hb := hsb i hi ⟨zero_le_one, le_rfl⟩
      have hW1 : weightCol W i ≠ 0 := mt (hrem' i).mp hi
      rw [hcol]; simp [scale, hi, smul_eq_zero, hb.1.ne', hW1, show (γ 1).2 i ≠ 0 from hb.2.2]
  · simp only [γ, αt, sub_self, zero_mul, zero_add, one_mul, target]; split_ifs <;> simp

private lemma joinedIn_group_average {ιN ιD : Type*} [Fintype ιD] {m : ℕ}
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {A₁ : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)}
    (hA₁ : A₁ ∈ twoLayerRegSolSet X y maxRegNorm lam) (hrem₁ : HasInactiveRemoved A₁.1 A₁.2)
    (ha₁ : ∀ i : Fin m, A₁.2 i = 0 ∨ A₁.2 i = 1 / lam ∨ A₁.2 i = -(1 / lam)) :
    ∃ A_eq ∈ equalizedSolSet X y m lam,
      JoinedIn (twoLayerRegSolSet X y maxRegNorm lam) A₁ A_eq := by
  classical
  let W := A₁.1; let α := A₁.2; have hA₁' := (mem_twoLayerRegSolSet_iff).mp hA₁
  have hW := (le_max_left _ _).trans (maxRegNorm_def A₁ ▸ hA₁'.2)
  let G (i : Fin m) := Finset.univ.filter fun j : Fin m ↦
    actPattern X (weightCol W j) = actPattern X (weightCol W i) ∧ α j = α i
  have hi_mem (i : Fin m) : i ∈ G i := by simp [G]
  have hc (i : Fin m) : (0 : ℝ) < (G i).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi_mem i⟩)
  have hG_symm {i j : Fin m} : j ∈ G i ↔ i ∈ G j := by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hG_eq {i j : Fin m} (hj : j ∈ G i) : G j = G i := by
    ext k; simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨fun ⟨hp, ha⟩ ↦ ⟨hp.trans hj.1, ha.trans hj.2⟩,
      fun ⟨hp, ha⟩ ↦ ⟨hp.trans hj.1.symm, ha.trans hj.2.symm⟩⟩
  let W₂ : Matrix ιD (Fin m) ℝ := Matrix.of fun r i ↦ (∑ j ∈ G i, W r j) / ((G i).card : ℝ)
  have hW₂_col (i : Fin m) : weightCol W₂ i = ((G i).card : ℝ)⁻¹ • ∑ j ∈ G i, weightCol W j := by
    ext r; simp [W₂, weightCol_apply, Finset.sum_apply, div_eq_inv_mul]
  have hpat_W₂ (i : Fin m) : actPattern X (weightCol W₂ i) = actPattern X (weightCol W i) := by
    rw [hW₂_col i, actPattern_smul_of_pos X (inv_pos.mpr (hc i))]; ext r
    cases hp : actPattern X (weightCol W i) r
    · rw [actPattern_eq_false_iff, Matrix.mulVec_sum, Finset.sum_apply]
      simpa using Finset.sum_lt_sum_of_nonempty (g := fun _ ↦ (0 : ℝ)) ⟨i, hi_mem i⟩ fun j hj ↦
        (actPattern_eq_false_iff _ _ _).mp ((congrFun (Finset.mem_filter.mp hj).2.1 r).trans hp)
    · rw [actPattern_def, Matrix.mulVec_sum, Finset.sum_apply]; exact Finset.sum_nonneg fun j hj ↦
        (actPattern_def _ _ _).mp ((congrFun (Finset.mem_filter.mp hj).2.1 r).trans hp)
  have hW₂_norm : matMaxNorm W₂ ≤ 1 / lam := by
    rw [matMaxNorm_le_iff (one_div_pos.mpr hlam).le]; intro d i
    simp only [W₂, Matrix.of_apply, abs_div, abs_of_pos (hc i), div_le_iff₀ (hc i)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (abs_apply_le_matMaxNorm W d j).trans hW).trans_eq (by simp [mul_comm]))
  let α₂ (i : Fin m) : ℝ := if weightCol W₂ i = 0 then 0 else α i
  have hpath : JoinedIn (twoLayerRegSolSet X y maxRegNorm lam) (W, α) (W₂, α₂) := by
    refine joinedIn_weight_linear_shrink hlam (by exact hA₁) hW₂_norm (fun t ht r ↦ ?_) fun i ↦ ?_
    · rw [← hA₁'.1, twoLayerReLU_eq_sum_col]
      let h (k : Fin m) : ℝ := relu ((X *ᵥ weightCol W k) r) * α k
      have hterm (i : Fin m) : relu ((X *ᵥ ((1 - t) • weightCol W i + t • weightCol W₂ i)) r) *
          α i = (1 - t) * h i + t * (((G i).card : ℝ)⁻¹ * ∑ j ∈ G i, h j) := by
        have hsum_h : (∑ j ∈ G i, relu ((X *ᵥ weightCol W j) r)) * α i = ∑ j ∈ G i, h j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [h, (Finset.mem_filter.mp hj).2.2]
        rw [relu_convex_comb_same_pattern X ht.1 ht.2 (Or.inl (hpat_W₂ i).symm) r, hW₂_col i,
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, relu_pos_smul (inv_nonneg.mpr (hc i).le),
          relu_sum_same_pattern X (fun j hj ↦ (Finset.mem_filter.mp hj).2.1) r, add_mul, mul_assoc,
          mul_assoc, mul_assoc, hsum_h]
      have hms s (f : Fin m → ℝ) : (∑ x ∈ s, f x) = ∑ x, if x ∈ s then f x else 0 := by simp
      have hswap : (∑ i : Fin m, ((G i).card : ℝ)⁻¹ * ∑ j ∈ G i, h j) = ∑ j : Fin m, h j := by
        simp_rw [Finset.mul_sum, hms (G _)]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_congr rfl fun i _ ↦ (by by_cases hij : j ∈ G i <;>
          [simp [hij, hG_eq hij, hi_mem]; simp [hij, mt hG_symm.mpr hij]] :
            (if j ∈ G i then ((G i).card : ℝ)⁻¹ * h j else 0) =
              if i ∈ G j then ((G j).card : ℝ)⁻¹ * h j else 0), ← hms (G j),
          Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hc j).ne', one_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]; dsimp only [h]; ring
    · by_cases hw : weightCol W₂ i = 0
      exacts [Or.inr ⟨hw, by simp [α₂, hw, hlam.le]⟩, Or.inl (by simp [α₂, hw])]
  have hW₂_zero {i : Fin m} (hi : α i = 0) : weightCol W₂ i = 0 := by
    rw [hW₂_col i, Finset.sum_eq_zero fun j hj ↦ ((hasInactiveRemoved_iff_iff).mp hrem₁ j).mpr
      ((Finset.mem_filter.mp hj).2.2.trans hi), smul_zero]
  have hrem₂' : ∀ i, weightCol W₂ i = 0 ↔ α₂ i = 0 := fun i ↦ by
    by_cases hw : weightCol W₂ i = 0; exacts [by simp [α₂, hw], by simp [α₂, hw, mt hW₂_zero hw]]
  refine ⟨(W₂, α₂), (mem_equalizedSolSet_iff).mpr ⟨hpath.target_mem,
    (hasInactiveRemoved_iff_iff).mpr hrem₂', fun i ↦ ?_, fun i j _ hpat haeq ↦ ?_⟩, hpath⟩
  · by_cases hw : weightCol W₂ i = 0; exacts [by simp [α₂, hw], by simpa [α₂, hw] using ha₁ i]
  · change α₂ i = α₂ j at haeq; by_cases hw : weightCol W₂ i = 0
    · rw [hw, (hrem₂' j).mpr (haeq.symm.trans (by simp [α₂, hw]))]
    · have hwj : weightCol W₂ j ≠ 0 := fun h ↦ hw ((hrem₂' i).mpr (haeq.trans ((hrem₂' j).mp h)))
      rw [hW₂_col i, hW₂_col j, hG_eq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [← hpat_W₂ j, ← hpat, hpat_W₂ i],
        ((show α₂ i = α i by simp [α₂, hw]).symm.trans (haeq.trans (by simp [α₂, hwj])))⟩)]

private lemma joinedIn_equalizedSolSet_to_signumSparseSet {ιN ιD : Type*} [Fintype ιN]
    [Fintype ιD] [DecidableEq ιN] {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {m : ℕ} {lam : ℝ}
    (hlam : 0 < lam) {A_eq : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)}
    (hA : A_eq ∈ equalizedSolSet X y m lam) :
    ∃ B ∈ signumSparseSet X y m lam, JoinedIn (twoLayerRegSolSet X y maxRegNorm lam) A_eq B := by
  classical
  let W := A_eq.1; let α := A_eq.2
  rcases (mem_equalizedSolSet_iff).mp hA with ⟨hreg_mem, _, ha, hsame⟩
  rcases (mem_twoLayerRegSolSet_iff).mp hreg_mem with ⟨hfit, hreg⟩
  have hlam_pos : 0 < 1 / lam := one_div_pos.mpr hlam
  have hW := (le_max_left _ _).trans (maxRegNorm_def A_eq ▸ hreg)
  let B₁ (b : Bool) q := Finset.univ.filter fun i : Fin m ↦
    actPattern X (weightCol W i) = patternVec X q ∧ cond b (0 < α i) (α i < 0)
  have hB_disj := signBuckets_disj X W α
  have ha_of {b : Bool} {q i} (hi : i ∈ B₁ b q) : α i = cond b (1 / lam) (-(1 / lam)) := by
    have hsgn := (Finset.mem_filter.mp hi).2.2
    cases b <;> dsimp only [cond] at hsgn ⊢ <;> rcases ha i with h0 | h1 | h2 <;>
      linarith [hlam_pos]
  let rep (b : Bool) q := if h : (B₁ b q).Nonempty then weightCol W (Classical.choose h) else 0
  have hrep {b : Bool} {q i} (hi : i ∈ B₁ b q) : weightCol W i = rep b q := by
    have hne : (B₁ b q).Nonempty := ⟨i, hi⟩; simp only [rep, hne, ↓reduceDIte]
    by_cases heq : i = Classical.choose hne; · rw [heq]
    · exact hsame i _ heq ((Finset.mem_filter.mp hi).2.1.trans
        (Finset.mem_filter.mp (Classical.choose_spec hne)).2.1.symm)
        ((ha_of hi).trans (ha_of (Classical.choose_spec hne)).symm)
  let ts₁ := (fun q ↦ (B₁ true q).card, fun q ↦ (B₁ false q).card)
  let u (b : Bool) q := (((B₁ b q).card : ℝ) / lam) • rep b q; let uv := (u true, u false)
  have hu_eq (b : Bool) q : cond b uv.1 uv.2 q = u b q := by cases b <;> rfl
  have hu_pat (b : Bool) q (hne : cond b uv.1 uv.2 q ≠ 0) :
      actPattern X (cond b uv.1 uv.2 q) = patternVec X q := by
    rw [hu_eq] at hne ⊢
    have hqpos : 0 < (B₁ b q).card := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [u, h0])
    have hne' := Finset.card_pos.mp hqpos
    rw [actPattern_smul_of_pos X (div_pos (Nat.cast_pos.mpr hqpos) hlam)]
    simpa [rep, hne'] using (Finset.mem_filter.mp (Classical.choose_spec hne')).2.1
  have hu_norm (b : Bool) q :
      vecInfNorm (cond b uv.1 uv.2 q) ≤ (cond b ts₁.1 ts₁.2 q : ℝ) / lam ^ 2 := by
    have hsc0 : 0 ≤ ((B₁ b q).card : ℝ) / lam := div_nonneg (Nat.cast_nonneg _) hlam.le
    have hrep_le : vecInfNorm (rep b q) ≤ 1 / lam := (vecInfNorm_le_iff hlam_pos.le).2 fun d ↦ by
      dsimp only [rep]; split_ifs with hne
      exacts [(abs_apply_le_matMaxNorm W d (Classical.choose hne)).trans hW, by simp [hlam.le]]
    rw [hu_eq, vecInfNorm_smul, abs_of_nonneg hsc0]
    refine (mul_le_mul_of_nonneg_left hrep_le hsc0).trans_eq ?_
    cases b <;> dsimp only [ts₁, cond] <;> ring
  have huv_mem : uv ∈ convexifiedSet X y lam ts₁ := (mem_convexifiedSet_iff).mpr
    ⟨(twoLayerReLU_eq_convexified_sum X hlam W α B₁ ts₁ uv (fun b q ↦ by cases b <;> rfl)
        hB_disj (fun b q hq ↦ by rw [hu_eq]; dsimp only [u]; cases b <;> simp_all [ts₁])
        hu_pat (fun b q hq i hi ↦ ⟨by
          rw [hrep hi, hu_eq]; dsimp only [u]; rw [smul_smul]
          cases b <;> dsimp only [ts₁, cond] at hq ⊢ <;> convert (one_smul ℝ _).symm <;>
            field_simp [hlam.ne', Nat.cast_ne_zero.mpr hq], ha_of hi⟩) fun i h ↦
        (ha i).elim id fun h12 ↦ False.elim (by
          rcases exists_patternVec_eq X (weightCol W i) with ⟨q, hq, _⟩
          rcases h12 with h1a | h2a <;>
            [exact h true q (by simp [B₁, α, hq.symm, h1a, hlam]);
             exact h false q (by simp [B₁, α, hq.symm, h2a, hlam])])).symm.trans hfit,
      fun q ↦ ⟨hu_norm true q, hu_norm false q⟩, hu_pat true, hu_pat false⟩
  obtain ⟨ts_m, hts_m, hmle⟩ :=
    (prop5_dickson X y lam).2 ts₁ ((mem_convexifiedNonemptySet_iff).mpr ⟨uv, huv_mem⟩)
  obtain ⟨uv', huv'⟩ := ((mem_minimalConvexifiedParams_iff).mp hts_m).prop
  choose B_m hB_sub hB_card using fun (b : Bool) q ↦ Finset.exists_subset_card_eq
    (show cond b ts_m.1 ts_m.2 q ≤ (B₁ b q).card by cases b; exacts [hmle.2 q, hmle.1 q])
  have hBm_disj : Pairwise fun p₁ p₂ : Bool × Fin (patternCount X) ↦
      Disjoint (B_m p₁.1 p₁.2) (B_m p₂.1 p₂.2) :=
    fun _ _ hne ↦ (hB_disj hne).mono (hB_sub _ _) (hB_sub _ _)
  let A_min := bucketSol X lam ts_m uv' B_m
  have hA_min_typed := bucketSol_mem_equalizedTypedSolSet hlam hts_m huv' hB_card hBm_disj
  rcases (mem_twoLayerRegSolSet_iff).mp ((mem_equalizedSolSet_iff).mp
    ((mem_equalizedTypedSolSet_iff).mp hA_min_typed).1).1 with ⟨hA_min_fit, hA_min_reg⟩
  let W_min := A_min.1; let α_min := A_min.2
  obtain ⟨hmin_sp, hmin_out⟩ := bucketSol_spec X lam ts_m uv' B_m hBm_disj
  have hmin_compat (i : Fin m) :
      (actPattern X (weightCol W i) = actPattern X (weightCol W_min i) ∧ α i = α_min i) ∨
        weightCol W_min i = 0 := (em (∃ b q, i ∈ B_m b q)).elim (fun ⟨b, q, hq⟩ ↦ by
    have hq0 : cond b ts_m.1 ts_m.2 q ≠ 0 := (hB_card b q ▸ Finset.card_pos.mpr ⟨i, hq⟩).ne'
    have hw0 := minimalConvexifiedParams_ne_zero hts_m huv' b hq0
    have hpat_min : actPattern X (weightCol W_min i) = patternVec X q := by
      rw [(hmin_sp hq).1, actPattern_smul_of_pos X (div_pos hlam (Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero hq0)))]
      cases b; exacts [((mem_convexifiedSet_iff).mp huv').2.2.2 q hw0,
        ((mem_convexifiedSet_iff).mp huv').2.2.1 q hw0]
    exact Or.inl ⟨(Finset.mem_filter.mp (hB_sub b q hq)).2.1.trans hpat_min.symm,
      (ha_of (hB_sub b q hq)).trans (hmin_sp hq).2.symm⟩) fun hout ↦
    Or.inr (hmin_out fun b q h ↦ hout ⟨b, q, h⟩).1
  have hpath : JoinedIn (twoLayerRegSolSet X y maxRegNorm lam) (W, α) (W_min, α_min) := by
    refine joinedIn_weight_linear_shrink hlam (by exact hreg_mem)
      ((le_max_left _ _).trans (maxRegNorm_def A_min ▸ hA_min_reg)) (fun t ht r ↦ ?_) fun i ↦
        (hmin_compat i).elim (fun h ↦ Or.inl h.2.symm) fun hw0 ↦ Or.inr ⟨hw0,
          (abs_apply_le_vecInfNorm α_min i).trans
            ((le_max_right _ _).trans (maxRegNorm_def A_min ▸ hA_min_reg))⟩
    trans ∑ i : Fin m, ((1 - t) * (relu ((X *ᵥ weightCol W i) r) * α i) +
        t * (relu ((X *ᵥ weightCol W_min i) r) * α_min i))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases hmin_compat i with ⟨hpat, haeq⟩ | hw0
      · rw [relu_convex_comb_same_pattern X ht.1 ht.2 (Or.inl hpat) r, haeq]; ring
      · simp [hw0, Matrix.mulVec_smul, relu_pos_smul (sub_nonneg.mpr ht.2)]; ring
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← twoLayerReLU_eq_sum_col]
      dsimp only [W, α, W_min, α_min]; rw [hfit, hA_min_fit]; ring
  exact ⟨A_min, (mem_signumSparseSet_iff).mpr ⟨ts_m, hts_m, hA_min_typed⟩, hpath⟩

/-- Whenever `0 < lam`, every point in `twoLayerRegSolSet X y maxRegNorm lam` is joined by a
continuous path inside `twoLayerRegSolSet X y maxRegNorm lam` to `signumSparseSet X y m lam`. -/
theorem prop6_l1reduction_path {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ} (lam : ℝ) (hlam : 0 < lam)
    {A : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} (hA : A ∈ twoLayerRegSolSet X y maxRegNorm lam) :
    ∃ B ∈ signumSparseSet X y m lam, JoinedIn (twoLayerRegSolSet X y maxRegNorm lam) A B := by
  rcases joinedIn_zero_inactive (Or.inr (Or.inl rfl)) hA with ⟨A₀, hA₀, hrem₀, _, hAA₀⟩
  rcases joinedIn_equalize_alpha hlam hA₀ hrem₀ with ⟨A₁, hA₁, hrem₁, ha₁, hA₀A₁⟩
  rcases joinedIn_group_average hlam hA₁ hrem₁ ha₁ with ⟨A_eq, hA_eq, hA₁A_eq⟩
  rcases joinedIn_equalizedSolSet_to_signumSparseSet hlam hA_eq with ⟨B, hB, hA_eqB⟩
  exact ⟨B, hB, ((hAA₀.trans hA₀A₁).trans hA₁A_eq).trans hA_eqB⟩

end L1Reduction

/-! ### 4. Intra-Optimizer Connectivity for Signum and AdamW -/

section IntraSignumMain

/-- Any two solutions in `twoLayerRegSolSet X y maxRegNorm lam` are joined by a path when
`0 < lam` and `signumCritWidth X y lam ≤ m`. -/
theorem joinedIn_twoLayerRegSolSet_maxRegNorm_of_ge {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (hm : signumCritWidth X y lam ≤ m) {A B : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)}
    (hA : A ∈ twoLayerRegSolSet X y maxRegNorm lam)
    (hB : B ∈ twoLayerRegSolSet X y maxRegNorm lam) :
    JoinedIn (twoLayerRegSolSet X y maxRegNorm lam) A B := by
  rcases prop6_l1reduction_path X y lam hlam hA with ⟨A', hA', hAA'⟩
  rcases prop6_l1reduction_path X y lam hlam hB with ⟨B', hB', hBB'⟩
  exact hAA'.trans ((lemma1_smaller X y (Or.inr (Or.inl rfl)) lam hm
    (signumSparseSet_subset_twoLayerRegSolSet X y m lam)
    (fun p hp ↦ (prop6_l1reduction_card X y lam hlam hp).2.1) hA' hB').trans hBB'.symm)

/-- `twoLayerRegSolSet X y maxRegNorm lam` is preconnected whenever `0 < lam` and
`signumCritWidth X y lam ≤ m`. -/
theorem isPreconnected_twoLayerRegSolSet_maxRegNorm_of_ge {ιN ιD : Type*} [Fintype ιN]
    [Fintype ιD] [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ} (lam : ℝ)
    (hlam : 0 < lam) (hm : signumCritWidth X y lam ≤ m) :
    IsPreconnected (twoLayerRegSolSet X y (maxRegNorm (m := m)) lam) := by
  by_cases hne : (twoLayerRegSolSet X y (maxRegNorm (m := m)) lam).Nonempty
  · rcases hne with ⟨A, hA⟩; exact (IsPathConnected.isConnected ⟨A, hA, fun B hB ↦
      joinedIn_twoLayerRegSolSet_maxRegNorm_of_ge X y lam hlam hm hA hB⟩).isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty

/-- Under `TwoLayerRealizable X y m` and a faithful loss `L`, the regularized solution set
`regSolSet (fun p ↦ L (twoLayerReLU X p.1 p.2) y) maxRegNorm lam` is preconnected whenever
`0 < lam` and `signumCritWidth X y lam ≤ m`. -/
theorem isPreconnected_regSolSet_maxRegNorm_of_ge {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (hreal : TwoLayerRealizable X y m) (L : (ιN → ℝ) → (ιN → ℝ) → ℝ)
    (hL_nonneg : ∀ a b, 0 ≤ L a b) (hL_zero : ∀ a b, L a b = 0 ↔ a = b)
    (lam : ℝ) (hlam : 0 < lam) (hm : signumCritWidth X y lam ≤ m) :
    IsPreconnected
      (regSolSet (fun p ↦ L (twoLayerReLU X p.1 p.2) y) (maxRegNorm (m := m)) lam) := by
  rw [regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero maxRegNorm lam]
  exact isPreconnected_twoLayerRegSolSet_maxRegNorm_of_ge X y lam hlam hm

/-- Intra-optimizer connectivity holds for Signum and AdamW (`maxRegNorm`) whenever `0 < lam`,
`signumCritWidth X y lam ≤ m`, and `twoLayerRegSolSet X y maxRegNorm lam` is nonempty. -/
theorem thm2_intra_signum {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ} (hreal : TwoLayerRealizable X y m)
    (L : (ιN → ℝ) → (ιN → ℝ) → ℝ) (hL_nonneg : ∀ a b, 0 ≤ L a b)
    (hL_zero : ∀ a b, L a b = 0 ↔ a = b) (lam : ℝ) (hlam : 0 < lam)
    (hm : signumCritWidth X y lam ≤ m)
    (hne : (twoLayerRegSolSet X y (maxRegNorm (m := m)) lam).Nonempty) :
    IsIntraConnected (fun p ↦ L (twoLayerReLU X p.1 p.2) y) (maxRegNorm (m := m)) lam := by
  rw [isIntraConnected_iff, regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero maxRegNorm lam]
  exact ⟨hne, isPreconnected_twoLayerRegSolSet_maxRegNorm_of_ge X y lam hlam hm⟩

end IntraSignumMain

end Papers.arxiv_2605_09991
