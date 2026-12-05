module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02912.ArrangementInvariance

/-!
# Deletion–Restriction Formula and Subset Restriction Helpers

Formalizes Proposition 3.3 Deletion--Restriction (`\label{DRF}`, `Manuscript.tex`, lines
687--699) along with strict-monotone subset embedding helpers and row-extension rank witnesses
for Ying Cao and Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements*
(`arXiv:2601.02912v1`).

All proofs rely solely on standard Lean axioms inside `namespace Papers.arxiv_2601_02912`.

## Main declarations

* `delRowMatrix`, `delRowVec`: hyperplane deletion `[A', a']` obtained by deleting row `i₀`.
* `orderEmbOfFin_map_strictMono`, `truncMatrix_map_strictMono_eq`: row-reindexing invariance for
  hyperplane subsets mapped along strictly monotone embeddings (`succAbove` or `orderEmbOfFin`).
* `truncComplementModPartitionEquiv`, `truncComplementCard_deletion_restriction`,
  `lcmPeriod_delRow_dvd`, `lcmPeriod_res_dvd`, `thresholdQ0_delRow_le`, `thresholdQ0_res_le`,
  `charQuasiPoly_deletion_restriction`, `constituentPoly_deletion_restriction` (`\label{DRF}`,
  Proposition 3.3).
* `exists_snocRow_rank_succ`: existence of a row of `A` linearly independent from rows of `B`
  whenever `intRank B < intRank (stackRows B A)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02912

open Finset Matrix Polynomial

/-! ### 1. Hyperplane Deletion and Strict-Monotone Subset Reindexing -/

section DeletionAndEmbeddings

/-- Deleted hyperplane matrix `[A']` obtained by removing row `i₀` from `A`. -/
def delRowMatrix {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (i₀ : Fin (m + 1)) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun k ↦ A (i₀.succAbove k)

/-- Definitional equation for `delRowMatrix`. -/
theorem delRowMatrix_def {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (i₀ : Fin (m + 1)) :
    delRowMatrix A i₀ = Matrix.of fun k ↦ A (i₀.succAbove k) := by
  rfl

/-- Entrywise evaluation of `delRowMatrix`. -/
@[simp, grind =]
theorem delRowMatrix_apply {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (i₀ : Fin (m + 1))
    (k : Fin m) (j : Fin n) :
    delRowMatrix A i₀ k j = A (i₀.succAbove k) j := by
  rfl

/-- Deleted right-hand side vector `a'` obtained by removing entry `i₀` from `a`. -/
def delRowVec {m : ℕ} (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1)) : Fin m → ℤ :=
  a ∘ i₀.succAbove

/-- Definitional equation for `delRowVec`. -/
theorem delRowVec_def {m : ℕ} (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1)) :
    delRowVec a i₀ = a ∘ i₀.succAbove := by
  rfl

/-- Entrywise evaluation of `delRowVec`. -/
@[simp, grind =]
theorem delRowVec_apply {m : ℕ} (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1)) (k : Fin m) :
    delRowVec a i₀ k = a (i₀.succAbove k) := by
  rfl

/-- Mapping a finset along a strictly monotone embedding commutes with `orderEmbOfFin`. -/
theorem orderEmbOfFin_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    (emb : α ↪ β) (hf : StrictMono emb) (J : Finset α) (k : Fin J.card) :
    (J.map emb).orderEmbOfFin (Finset.card_map _) k = emb (J.orderEmbOfFin rfl k) :=
  (congrFun (Finset.orderEmbOfFin_unique (Finset.card_map (s := J) emb)
    (fun x ↦ Finset.mem_map_of_mem _ (J.orderEmbOfFin_mem rfl x))
    (hf.comp (J.orderEmbOfFin rfl).strictMono)) k).symm

private lemma orderEmbOfFin_cast {α : Type*} [LinearOrder α] {s : Finset α} {k₁ k₂ : ℕ}
    (h₁ : s.card = k₁) (h₂ : k₁ = k₂) (i : Fin k₁) :
    s.orderEmbOfFin (h₁.trans h₂) (Fin.cast h₂ i) = s.orderEmbOfFin h₁ i := by
  subst h₂; rfl

/-- Row-reindexing correspondence between `truncMatrix B A (J.map emb)` and
`truncMatrix B (Matrix.of fun k ↦ A (emb k)) J` for any strictly monotone embedding `emb`. -/
theorem truncMatrix_map_strictMono_eq {l m' m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (emb : Fin m' ↪ Fin m) (hf : StrictMono emb) (J : Finset (Fin m')) :
    ∃ (e : Fin (l + J.card) ≃ Fin (l + (J.map emb).card)),
      (∀ r c, truncMatrix B A (J.map emb) (e r) c =
        truncMatrix B (Matrix.of fun k ↦ A (emb k)) J r c) ∧
      (∀ r, truncRhs b a (J.map emb) (e r) = truncRhs b (a ∘ emb) J r) := by
  let hcard : J.card = (J.map emb).card := (Finset.card_map emb).symm
  let e : Fin (l + J.card) ≃ Fin (l + (J.map emb).card) :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (Equiv.refl (Fin l)) (Fin.castOrderIso hcard).toEquiv).trans
        finSumFinEquiv)
  refine ⟨e, fun r c ↦ ?_, fun r ↦ ?_⟩
  · cases hr : finSumFinEquiv.symm r with
    | inl i₁ =>
      have hr' : r = finSumFinEquiv (Sum.inl i₁) := by rw [← hr, Equiv.apply_symm_apply]
      have he : finSumFinEquiv.symm (e (finSumFinEquiv (Sum.inl i₁))) = Sum.inl i₁ := by
        simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Equiv.refl_apply]
      rw [hr', truncMatrix_apply, truncMatrix_apply, he, Equiv.symm_apply_apply]
    | inr i₂ =>
      have hr' : r = finSumFinEquiv (Sum.inr i₂) := by rw [← hr, Equiv.apply_symm_apply]
      have he : finSumFinEquiv.symm (e (finSumFinEquiv (Sum.inr i₂))) =
          Sum.inr (Fin.cast hcard i₂) := by
        simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
          Sum.map_inr, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
      rw [hr', truncMatrix_apply, truncMatrix_apply, he, Equiv.symm_apply_apply]
      dsimp only [Matrix.of_apply]
      congr 1
      rw [← orderEmbOfFin_map_strictMono emb hf J i₂]
      exact orderEmbOfFin_cast (Finset.card_map emb) hcard i₂
  · cases hr : finSumFinEquiv.symm r with
    | inl i₁ =>
      have hr' : r = finSumFinEquiv (Sum.inl i₁) := by rw [← hr, Equiv.apply_symm_apply]
      have he : finSumFinEquiv.symm (e (finSumFinEquiv (Sum.inl i₁))) = Sum.inl i₁ := by
        simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Equiv.refl_apply]
      rw [hr', truncRhs_apply, truncRhs_apply, he, Equiv.symm_apply_apply]
    | inr i₂ =>
      have hr' : r = finSumFinEquiv (Sum.inr i₂) := by rw [← hr, Equiv.apply_symm_apply]
      have he : finSumFinEquiv.symm (e (finSumFinEquiv (Sum.inr i₂))) =
          Sum.inr (Fin.cast hcard i₂) := by
        simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
          Sum.map_inr, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
      rw [hr', truncRhs_apply, truncRhs_apply, he, Equiv.symm_apply_apply]
      dsimp only [Function.comp_apply]
      congr 1
      rw [← orderEmbOfFin_map_strictMono emb hf J i₂]
      exact orderEmbOfFin_cast (Finset.card_map emb) hcard i₂

end DeletionAndEmbeddings

/-! ### 2. Deletion–Restriction Formula: Proposition 3.3 (`\label{DRF}`, lines 687--699) -/

section DeletionRestriction

/-- Disjoint union decomposition of `truncComplementMod q B b (delRowMatrix A i₀) (delRowVec a i₀)`
into `truncComplementMod q B b A a` and `truncComplementMod q (snocRow B (A i₀)) ...`. -/
def truncComplementModPartitionEquiv {l m n : ℕ} (q : ℕ)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1)) :
    truncComplementMod q B b (delRowMatrix A i₀) (delRowVec a i₀) ≃
      truncComplementMod q B b A a ⊕
        truncComplementMod q (snocRow B (A i₀)) (Fin.snoc b (a i₀))
          (delRowMatrix A i₀) (delRowVec a i₀) := by
  classical
  have hmem_del : ∀ x : Fin n → ZMod q,
      x ∈ truncComplementMod q B b (delRowMatrix A i₀) (delRowVec a i₀) ↔
        Matrix.modMulVec q B x = Matrix.intCastVecHom (Fin l) q b ∧
          ∀ i : Fin (m + 1), i ≠ i₀ → ∑ k : Fin n, (A i k : ZMod q) * x k ≠ (a i : ZMod q) := by
    intro x
    rw [mem_truncComplementMod_iff]
    refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h k ↦ ?_⟩
    · rcases Fin.exists_succAbove_eq hi with ⟨k, rfl⟩
      simpa using h k
    · exact h (i₀.succAbove k) (i₀.succAbove_ne k)
  have hmem_res : ∀ x : Fin n → ZMod q,
      x ∈ truncComplementMod q (snocRow B (A i₀)) (Fin.snoc b (a i₀))
          (delRowMatrix A i₀) (delRowVec a i₀) ↔
        (Matrix.modMulVec q B x = Matrix.intCastVecHom (Fin l) q b ∧
          ∑ k : Fin n, (A i₀ k : ZMod q) * x k = (a i₀ : ZMod q)) ∧
          ∀ k : Fin m, ∑ j : Fin n, (A (i₀.succAbove k) j : ZMod q) * x j ≠
            (a (i₀.succAbove k) : ZMod q) := by
    intro x
    rw [mem_truncComplementMod_iff]
    refine and_congr ?_ Iff.rfl
    rw [funext_iff]
    simp only [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, Matrix.intCastVecHom_apply]
    constructor
    · intro h
      refine ⟨funext fun i₁ ↦ ?_, ?_⟩
      · simpa [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct] using h (Fin.castSucc i₁)
      · simpa using h (Fin.last l)
    · rintro ⟨hB, hi₀⟩ r
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) r
      · simpa using hi₀
      · simpa [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct] using congrFun hB i₁
  exact
    { toFun := fun ⟨x, hx⟩ ↦
        if hi₀ : ∑ k : Fin n, (A i₀ k : ZMod q) * x k = (a i₀ : ZMod q) then
          Sum.inr ⟨x, (hmem_res x).mpr ⟨⟨((mem_truncComplementMod_iff _ _ _ _ _ x).mp hx).1, hi₀⟩,
            ((mem_truncComplementMod_iff _ _ _ _ _ x).mp hx).2⟩⟩
        else
          Sum.inl ⟨x, (mem_truncComplementMod_iff _ _ _ _ _ x).mpr
            ⟨((mem_truncComplementMod_iff _ _ _ _ _ x).mp hx).1, fun i ↦ by
              by_cases hei : i = i₀
              · subst hei; exact hi₀
              · exact ((hmem_del x).mp hx).2 i hei⟩⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨x, hx⟩ =>
          ⟨x, (hmem_del x).mpr ⟨((mem_truncComplementMod_iff _ _ _ _ _ x).mp hx).1, fun i _ ↦
            ((mem_truncComplementMod_iff _ _ _ _ _ x).mp hx).2 i⟩⟩
        | Sum.inr ⟨x, hx⟩ =>
          ⟨x, (mem_truncComplementMod_iff _ _ _ _ _ x).mpr
            ⟨((hmem_res x).mp hx).1.1, ((hmem_res x).mp hx).2⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ match s with
        | Sum.inl ⟨x, hx⟩ => by
          have hi₀ : ∑ k : Fin n, (A i₀ k : ZMod q) * x k ≠ (a i₀ : ZMod q) :=
            ((mem_truncComplementMod_iff _ _ _ _ _ x).mp hx).2 i₀
          simp [hi₀]
        | Sum.inr ⟨x, hx⟩ => by
          have hi₀ : ∑ k : Fin n, (A i₀ k : ZMod q) * x k = (a i₀ : ZMod q) :=
            ((hmem_res x).mp hx).1.2
          simp [hi₀] }

/-- Exact cardinality deletion–restriction identity for `truncComplementCard` when `0 < q`. -/
theorem truncComplementCard_deletion_restriction {l m n q : ℕ} (hq : 0 < q)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1)) :
    truncComplementCard q B b (delRowMatrix A i₀) (delRowVec a i₀) =
      truncComplementCard q B b A a +
        truncComplementCard q (snocRow B (A i₀)) (Fin.snoc b (a i₀))
          (delRowMatrix A i₀) (delRowVec a i₀) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [truncComplementCard_def, truncComplementCard_def, truncComplementCard_def,
    Nat.card_congr (truncComplementModPartitionEquiv q B b A a i₀), Nat.card_sum]

/-- Row-reindexing equivalence for the deletion sub-arrangement `(B, b, delRowMatrix A i₀,
delRowVec a i₀)`. -/
theorem truncMatrix_delRow_eq {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ)
    (i₀ : Fin (m + 1)) (J : Finset (Fin m)) :
    ∃ (e : Fin (l + J.card) ≃ Fin (l + (J.map i₀.succAboveEmb).card)),
      (∀ r c, truncMatrix B A (J.map i₀.succAboveEmb) (e r) c =
        truncMatrix B (delRowMatrix A i₀) J r c) ∧
      (∀ r, truncRhs b a (J.map i₀.succAboveEmb) (e r) =
        truncRhs b (delRowVec a i₀) J r) := by
  obtain ⟨e, hM, hc⟩ :=
    truncMatrix_map_strictMono_eq B b A a i₀.succAboveEmb (Fin.strictMono_succAbove i₀) J
  exact ⟨e, fun r c ↦ by simpa [delRowMatrix_def] using hM r c,
    fun r ↦ by simpa [delRowVec_def] using hc r⟩

/-- Row-reindexing equivalence for the restriction sub-arrangement `(snocRow B (A i₀),
Fin.snoc b (a i₀), delRowMatrix A i₀, delRowVec a i₀)`. -/
theorem truncMatrix_resRow_eq {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ)
    (i₀ : Fin (m + 1)) (J : Finset (Fin m)) :
    ∃ (e : Fin ((l + 1) + J.card) ≃ Fin (l + (insert i₀ (J.map i₀.succAboveEmb)).card)),
      (∀ r c, truncMatrix B A (insert i₀ (J.map i₀.succAboveEmb)) (e r) c =
        truncMatrix (snocRow B (A i₀)) (delRowMatrix A i₀) J r c) ∧
      (∀ r, truncRhs b a (insert i₀ (J.map i₀.succAboveEmb)) (e r) =
        truncRhs (Fin.snoc b (a i₀)) (delRowVec a i₀) J r) := by
  let K := insert i₀ (J.map i₀.succAboveEmb)
  have hi₀_not : i₀ ∉ J.map i₀.succAboveEmb := by
    simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
    intro k _ hk; exact i₀.succAbove_ne k hk
  have hK_card : K.card = J.card + 1 := by
    simp [K, Finset.card_insert_of_notMem hi₀_not, Finset.card_map]
  let idxMap : Fin (l + 1) ⊕ Fin J.card → Fin l ⊕ Fin K.card := fun s ↦
    match s with
    | Sum.inl i =>
      Fin.lastCases
        (Sum.inr ((K.orderIsoOfFin rfl).symm ⟨i₀, Finset.mem_insert_self i₀ _⟩))
        (fun i₁ ↦ Sum.inl i₁) i
    | Sum.inr k =>
      Sum.inr ((K.orderIsoOfFin rfl).symm ⟨i₀.succAbove (J.orderEmbOfFin rfl k),
        Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (J.orderEmbOfFin_mem rfl k))⟩)
  have hidx_inj : Function.Injective idxMap := by
    intro s₁ s₂ hs
    rcases s₁ with i | k₁ <;> rcases s₂ with j | k₂
    · revert hs
      refine Fin.lastCases (fun hs ↦ ?_) (fun i₁ hs ↦ ?_) i
      · revert hs
        refine Fin.lastCases (fun _ ↦ rfl) (fun _ hs ↦ by simp [idxMap] at hs) j
      · revert hs
        refine Fin.lastCases (fun hs ↦ by simp [idxMap] at hs) (fun j₁ hs ↦ by
          simp only [idxMap, Fin.lastCases_castSucc, Sum.inl.injEq] at hs
          rw [hs]) j
    · revert hs
      refine Fin.lastCases (fun hs ↦ by
        simp only [idxMap, Fin.lastCases_last, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq,
          Subtype.mk.injEq] at hs
        exact False.elim (i₀.succAbove_ne _ hs.symm)) (fun _ hs ↦ by simp [idxMap] at hs) i
    · revert hs
      refine Fin.lastCases (fun hs ↦ by
        simp only [idxMap, Fin.lastCases_last, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq,
          Subtype.mk.injEq] at hs
        exact False.elim (i₀.succAbove_ne _ hs)) (fun _ hs ↦ by simp [idxMap] at hs) j
    · simp only [idxMap, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at hs
      congr 1
      exact (J.orderEmbOfFin rfl).injective (i₀.succAbove_right_injective hs)
  have hfin_eq : Fintype.card (Fin (l + 1) ⊕ Fin J.card) = Fintype.card (Fin l ⊕ Fin K.card) := by
    simp [hK_card]; omega
  let eSum : Fin (l + 1) ⊕ Fin J.card ≃ Fin l ⊕ Fin K.card :=
    Equiv.ofBijective idxMap ((Fintype.bijective_iff_injective_and_card idxMap).mpr
      ⟨hidx_inj, hfin_eq⟩)
  let e : Fin ((l + 1) + J.card) ≃ Fin (l + K.card) :=
    finSumFinEquiv.symm.trans (eSum.trans finSumFinEquiv)
  have he_spec : ∀ r, finSumFinEquiv.symm (e r) = idxMap (finSumFinEquiv.symm r) := fun r ↦ by
    simp [e, eSum]
  refine ⟨e, fun r c ↦ ?_, fun r ↦ ?_⟩
  · simp only [truncMatrix_apply, he_spec]
    cases hr : finSumFinEquiv.symm r with
    | inl i =>
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) i
      · simp only [idxMap, Fin.lastCases_last, snocRow_apply_last]
        have hval : K.orderEmbOfFin rfl ((K.orderIsoOfFin rfl).symm
            ⟨i₀, Finset.mem_insert_self i₀ _⟩) = i₀ := by
          change ((K.orderIsoOfFin rfl) ((K.orderIsoOfFin rfl).symm
            ⟨i₀, Finset.mem_insert_self i₀ _⟩) : Fin (m + 1)) = i₀
          simp
        rw [hval]
      · simp [idxMap]
    | inr k =>
      simp only [idxMap, delRowMatrix_apply]
      have hk_mem : i₀.succAbove (J.orderEmbOfFin rfl k) ∈ K :=
        Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (J.orderEmbOfFin_mem rfl k))
      have hval : K.orderEmbOfFin rfl ((K.orderIsoOfFin rfl).symm
          ⟨i₀.succAbove (J.orderEmbOfFin rfl k), hk_mem⟩) =
          i₀.succAbove (J.orderEmbOfFin rfl k) := by
        change ((K.orderIsoOfFin rfl) ((K.orderIsoOfFin rfl).symm
          ⟨i₀.succAbove (J.orderEmbOfFin rfl k), hk_mem⟩) : Fin (m + 1)) = _
        simp
      rw [hval]
  · simp only [truncRhs_apply, he_spec]
    cases hr : finSumFinEquiv.symm r with
    | inl i =>
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) i
      · simp only [idxMap, Fin.lastCases_last, Fin.snoc_last]
        have hval : K.orderEmbOfFin rfl ((K.orderIsoOfFin rfl).symm
            ⟨i₀, Finset.mem_insert_self i₀ _⟩) = i₀ := by
          change ((K.orderIsoOfFin rfl) ((K.orderIsoOfFin rfl).symm
            ⟨i₀, Finset.mem_insert_self i₀ _⟩) : Fin (m + 1)) = i₀
          simp
        rw [hval]
      · simp [idxMap]
    | inr k =>
      simp only [idxMap, delRowVec_apply]
      have hk_mem : i₀.succAbove (J.orderEmbOfFin rfl k) ∈ K :=
        Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (J.orderEmbOfFin_mem rfl k))
      have hval : K.orderEmbOfFin rfl ((K.orderIsoOfFin rfl).symm
          ⟨i₀.succAbove (J.orderEmbOfFin rfl k), hk_mem⟩) =
          i₀.succAbove (J.orderEmbOfFin rfl k) := by
        change ((K.orderIsoOfFin rfl) ((K.orderIsoOfFin rfl).symm
          ⟨i₀.succAbove (J.orderEmbOfFin rfl k), hk_mem⟩) : Fin (m + 1)) = _
        simp
      rw [hval]

/-- The lcm period of the deleted arrangement `(B, b, delRowMatrix A i₀, delRowVec a i₀)`
divides `lcmPeriod B b A a`. -/
theorem lcmPeriod_delRow_dvd {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1)) :
    lcmPeriod B b (delRowMatrix A i₀) (delRowVec a i₀) ∣ lcmPeriod B b A a := by
  classical
  rw [lcmPeriod_def]
  refine Finset.lcm_dvd fun J hJ ↦ ?_
  have hJc := (Finset.mem_filter.mp hJ).2
  obtain ⟨e, hM, hc⟩ := truncMatrix_delRow_eq B b A a i₀ J
  have hKc : IsCentralSubset B b A a (J.map i₀.succAboveEmb) := by
    rw [isCentralSubset_iff_intRank_truncAugMatrix_eq] at hJc ⊢
    rw [truncAugMatrix_def] at hJc ⊢
    rw [intRank_snocCol_rowReindex hM hc, intRank_rowReindex hM]
    exact hJc
  have hdvd : (maxInvFactor (truncMatrix B A (J.map i₀.succAboveEmb))).natAbs ∣
      lcmPeriod B b A a := by
    rw [lcmPeriod_def]
    exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKc⟩)
  rwa [maxInvFactor_rowReindex hM] at hdvd

/-- The lcm period of the restricted arrangement `(snocRow B (A i₀), Fin.snoc b (a i₀),
delRowMatrix A i₀, delRowVec a i₀)` divides `lcmPeriod B b A a`. -/
theorem lcmPeriod_res_dvd {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1)) :
    lcmPeriod (snocRow B (A i₀)) (Fin.snoc b (a i₀)) (delRowMatrix A i₀) (delRowVec a i₀) ∣
      lcmPeriod B b A a := by
  classical
  rw [lcmPeriod_def]
  refine Finset.lcm_dvd fun J hJ ↦ ?_
  have hJc := (Finset.mem_filter.mp hJ).2
  obtain ⟨e, hM, hc⟩ := truncMatrix_resRow_eq B b A a i₀ J
  have hKc : IsCentralSubset B b A a (insert i₀ (J.map i₀.succAboveEmb)) := by
    rw [isCentralSubset_iff_intRank_truncAugMatrix_eq] at hJc ⊢
    rw [truncAugMatrix_def] at hJc ⊢
    rw [intRank_snocCol_rowReindex hM hc, intRank_rowReindex hM]
    exact hJc
  have hdvd : (maxInvFactor (truncMatrix B A (insert i₀ (J.map i₀.succAboveEmb)))).natAbs ∣
      lcmPeriod B b A a := by
    rw [lcmPeriod_def]
    exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKc⟩)
  rwa [maxInvFactor_rowReindex hM] at hdvd

/-- The threshold `thresholdQ0` of the deleted arrangement is at most `thresholdQ0 B b A a`. -/
theorem thresholdQ0_delRow_le {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1)) :
    thresholdQ0 B b (delRowMatrix A i₀) (delRowVec a i₀) ≤ thresholdQ0 B b A a := by
  classical
  rw [thresholdQ0_def]
  refine Finset.sup_le fun J hJ ↦ ?_
  have hJnc : ¬ IsCentralSubset B b (delRowMatrix A i₀) (delRowVec a i₀) J :=
    (Finset.mem_filter.mp hJ).2
  obtain ⟨e, hM, hc⟩ := truncMatrix_delRow_eq B b A a i₀ J
  have hKnc : ¬ IsCentralSubset B b A a (J.map i₀.succAboveEmb) := by
    intro hKc
    apply hJnc
    rw [isCentralSubset_iff_intRank_truncAugMatrix_eq] at hKc ⊢
    rw [truncAugMatrix_def] at hKc ⊢
    rw [← intRank_snocCol_rowReindex hM hc, ← intRank_rowReindex hM]
    exact hKc
  have hle := (le_thresholdQ0_of_not_central B b A a hKnc).1
  rw [truncAugMatrix_def, maxInvFactor_snocCol_rowReindex hM hc] at hle
  rw [truncAugMatrix_def]
  exact hle

/-- The threshold `thresholdQ0` of the restricted arrangement is at most `thresholdQ0 B b A a`. -/
theorem thresholdQ0_res_le {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1)) :
    thresholdQ0 (snocRow B (A i₀)) (Fin.snoc b (a i₀)) (delRowMatrix A i₀) (delRowVec a i₀) ≤
      thresholdQ0 B b A a := by
  classical
  rw [thresholdQ0_def]
  refine Finset.sup_le fun J hJ ↦ ?_
  have hJnc : ¬ IsCentralSubset (snocRow B (A i₀)) (Fin.snoc b (a i₀))
      (delRowMatrix A i₀) (delRowVec a i₀) J := (Finset.mem_filter.mp hJ).2
  obtain ⟨e, hM, hc⟩ := truncMatrix_resRow_eq B b A a i₀ J
  have hKnc : ¬ IsCentralSubset B b A a (insert i₀ (J.map i₀.succAboveEmb)) := by
    intro hKc
    apply hJnc
    rw [isCentralSubset_iff_intRank_truncAugMatrix_eq] at hKc ⊢
    rw [truncAugMatrix_def] at hKc ⊢
    rw [← intRank_snocCol_rowReindex hM hc, ← intRank_rowReindex hM]
    exact hKc
  have hle := (le_thresholdQ0_of_not_central B b A a hKnc).1
  rw [truncAugMatrix_def, maxInvFactor_snocCol_rowReindex hM hc] at hle
  rw [truncAugMatrix_def]
  exact hle

/-- **Proposition 3.3 (`\label{DRF}`, Deletion–Restriction Formula):** for all integers
`q > thresholdQ0 B b A a`, `charQuasiPoly B b A a q` satisfies deletion–restriction. -/
theorem charQuasiPoly_deletion_restriction {l m n q : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1))
    (hq : thresholdQ0 B b A a < q) :
    charQuasiPoly B b A a q =
      charQuasiPoly B b (delRowMatrix A i₀) (delRowVec a i₀) q -
        charQuasiPoly (snocRow B (A i₀)) (Fin.snoc b (a i₀))
          (delRowMatrix A i₀) (delRowVec a i₀) q := by
  have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hq_del : thresholdQ0 B b (delRowMatrix A i₀) (delRowVec a i₀) < q :=
    lt_of_le_of_lt (thresholdQ0_delRow_le B b A a i₀) hq
  have hq_res : thresholdQ0 (snocRow B (A i₀)) (Fin.snoc b (a i₀))
      (delRowMatrix A i₀) (delRowVec a i₀) < q :=
    lt_of_le_of_lt (thresholdQ0_res_le B b A a i₀) hq
  rw [← truncComplementCard_eq_charQuasiPoly_of_gt B b A a hq,
    ← truncComplementCard_eq_charQuasiPoly_of_gt B b _ _ hq_del,
    ← truncComplementCard_eq_charQuasiPoly_of_gt (snocRow B (A i₀)) _ _ _ hq_res,
    truncComplementCard_deletion_restriction hqpos B b A a i₀]
  push_cast
  ring

/-- Polynomial deletion–restriction recurrence for all constituent polynomials
`constituentPoly B b A a k` (`k : ℕ`). -/
theorem constituentPoly_deletion_restriction {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ) (i₀ : Fin (m + 1)) (k : ℕ) :
    constituentPoly B b A a k =
      constituentPoly B b (delRowMatrix A i₀) (delRowVec a i₀) k -
        constituentPoly (snocRow B (A i₀)) (Fin.snoc b (a i₀))
          (delRowMatrix A i₀) (delRowVec a i₀) k := by
  let P : Polynomial ℤ :=
    constituentPoly B b A a k -
      (constituentPoly B b (delRowMatrix A i₀) (delRowVec a i₀) k -
        constituentPoly (snocRow B (A i₀)) (Fin.snoc b (a i₀))
          (delRowMatrix A i₀) (delRowVec a i₀) k)
  suffices hP : P = 0 from sub_eq_zero.mp hP
  refine Polynomial.eq_zero_of_infinite_isRoot P ?_
  let ρ := lcmPeriod B b A a
  let q₀ := thresholdQ0 B b A a
  let f : ℕ → ℤ := fun t ↦ ((k + (q₀ + 1 + t) * ρ : ℕ) : ℤ)
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have hnat : k + (q₀ + 1 + t₁) * ρ = k + (q₀ + 1 + t₂) * ρ := Int.ofNat.inj h
    have hρ : 0 < ρ := lcmPeriod_pos B b A a
    nlinarith
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hf_inj)
  rintro _ ⟨t, rfl⟩
  let q := k + (q₀ + 1 + t) * ρ
  have hρ : 0 < ρ := lcmPeriod_pos B b A a
  have hq_gt : q₀ < q := by
    have h1 : q₀ + 1 ≤ (q₀ + 1 + t) * ρ :=
      le_trans (by omega) (Nat.le_mul_of_pos_right (q₀ + 1 + t) hρ)
    dsimp only [q]; omega
  have hmod : q ≡ k [MOD ρ] := by
    rw [Nat.ModEq, Nat.add_mul_mod_self_right]
  have hmod_del : q ≡ k [MOD lcmPeriod B b (delRowMatrix A i₀) (delRowVec a i₀)] :=
    hmod.of_dvd (lcmPeriod_delRow_dvd B b A a i₀)
  have hmod_res : q ≡ k [MOD lcmPeriod (snocRow B (A i₀)) (Fin.snoc b (a i₀))
      (delRowMatrix A i₀) (delRowVec a i₀)] :=
    hmod.of_dvd (lcmPeriod_res_dvd B b A a i₀)
  change P.IsRoot (q : ℤ)
  rw [Polynomial.IsRoot, eval_sub, eval_sub,
    ← charQuasiPoly_eq_constituentPoly_eval_of_modEq B b A a hmod,
    ← charQuasiPoly_eq_constituentPoly_eval_of_modEq B b (delRowMatrix A i₀)
      (delRowVec a i₀) hmod_del,
    ← charQuasiPoly_eq_constituentPoly_eval_of_modEq (snocRow B (A i₀))
      (Fin.snoc b (a i₀)) (delRowMatrix A i₀) (delRowVec a i₀) hmod_res,
    charQuasiPoly_deletion_restriction B b A a i₀ hq_gt, sub_self]

/-- If `intRank B < intRank (stackRows B A)`, there exists a row index `i₀` of `A` linearly
independent of the rows of `B`, so `intRank (snocRow B (A i₀)) = intRank B + 1`. -/
theorem exists_snocRow_rank_succ {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (hlt : intRank B < intRank (stackRows B A)) :
    ∃ i₀ : Fin m, intRank (snocRow B (A i₀)) = intRank B + 1 := by
  by_contra hnot
  push Not at hnot
  have hle : ∀ i : Fin m, intRank (snocRow B (A i)) ≤ intRank B := fun i ↦ by
    have h1 := intRank_le_snocRow B (A i)
    have h2 := intRank_snocRow_le_add_one B (A i)
    have hne := hnot i
    omega
  have hspan_le : rowSpanSub B A Finset.univ ≤ rowSpanSub B A ∅ := by
    rw [rowSpanSub_def, rowSpanSub_def, Submodule.span_le]
    rintro v (⟨j, rfl⟩ | ⟨i, _, rfl⟩)
    · exact Submodule.subset_span (Set.mem_union_left _ ⟨j, rfl⟩)
    · by_contra hmem
      have h1 := subRank_singleton_eq_intRank_snocRow B A i
      have h2 : subRank B A {i} = subRank B A ∅ + 1 := by
        have hlt_s : subRank B A ∅ < subRank B A {i} := by
          have hlt_i : rowSpanSub B A ∅ < rowSpanSub B A {i} := by
            rw [lt_iff_le_and_ne]
            refine ⟨rowSpanSub_mono B A (Finset.empty_subset _), fun heq ↦ hmem ?_⟩
            rw [← rowSpanSub_def, heq, rowSpanSub_def]
            exact Submodule.subset_span
              (Set.mem_union_right _ ⟨i, Finset.mem_singleton_self i, rfl⟩)
          rw [subRank_def, subRank_def]
          exact Submodule.finrank_lt_finrank_of_lt hlt_i
        have := hle i
        rw [← subRank_empty_eq_intRank B A, ← h1] at this
        omega
      rw [h1, subRank_empty_eq_intRank] at h2
      exact absurd h2 (hnot i)
  have hrank_le : subRank B A Finset.univ ≤ subRank B A ∅ := by
    rw [subRank_def, subRank_def]
    exact Submodule.finrank_mono hspan_le
  rw [← intRank_stackRows_eq_subRank_univ, subRank_empty_eq_intRank] at hrank_le
  omega

end DeletionRestriction

end Papers.arxiv_2601_02912
