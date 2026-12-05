module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chang, Hong Liu, Miao Liu, "A sharp
   $p$-biased product bound for $r$-cross-intersecting families", arXiv:2606.15618 (v1),
   https://arxiv.org/abs/2606.15618v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15618.ExtremalProduct
public import Papers.arxiv_2606_15618.AdditiveStability

/-!
# Product-Form Stability and Sharpness for $r$-Cross-Intersecting Set Families

This module formalizes the $p$-biased product stability theorem for $r$-cross-intersecting
families ($r \ge 3$) together with the $r = 2$ non-star majority counterexample and the
linear-$\varepsilon$ deletion sharpness family from `arXiv:2606.15618v1`:

1. **Product stability constants and coordinate slices**: explicit threshold
   `productStabilityEps r > 0` and linear constant `productStabilityConst r > 0`, together
   with coordinate slices `sliceZero j ℱ` and `sliceOne j ℱ` and their exact $p$-biased measure
   decomposition formulas (`pBiasedMeasure_eq_sliceZero_add_sliceOne`,
   `pBiasedMeasure_symmDiff_principalStar_eq_slice`).
2. **Product-form stability theorem (`prod_pBiasedMeasure_stability`)**: for $r \ge 3$,
   $0 < p \le (r - 1) / r$, and $0 < \varepsilon \le \varepsilon(r)$, every $r$-cross-intersecting
   tuple $\mathcal{F}$ with $\prod_{i=1}^r \mu_p(\mathcal{F}_i) \ge (1 - \varepsilon) p^r$
   satisfies $\mu_p(\mathcal{F}_i \Delta \mathcal{S}_j) \le C(r)\, p\, \varepsilon$ for a
   common $1$-star $\mathcal{S}_j$.
3. **Majority counterexample at $r = 2, p = 1 / 2$**: the majority family `majorityFamily n` is
   intersecting with $\mu_{1/2}(\mathcal{M}_n) = 1 / 2$ for $n \ge 1$, attains $(1 / 2)^2$, and
   stays bounded away from every $1$-star for $n \ge 3$ (`majorityFamily_symmDiff_principalStar_ge`,
   `majorityFamily_symmDiff_principalStar_ge_of_odd`, `majorityFamily_ne_principalStar`).
4. **Linear-$\varepsilon$ deletion sharpness**: `deletionStarFamily j` attains product
   $(1 - (1 - p)^{|X| - 1}) p^r$ while lying at symmetric-difference distance
   $p (1 - p)^{|X| - 1}$ from $\mathcal{S}_j$.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_15618.productStabilityEps`,
  `Papers.arxiv_2606_15618.productStabilityEps_pos`
- `Papers.arxiv_2606_15618.productStabilityConst`,
  `Papers.arxiv_2606_15618.productStabilityConst_pos`
- `Papers.arxiv_2606_15618.sliceZero`, `Papers.arxiv_2606_15618.sliceOne`,
  `Papers.arxiv_2606_15618.pBiasedMeasure_eq_sliceZero_add_sliceOne`,
  `Papers.arxiv_2606_15618.pBiasedMeasure_symmDiff_principalStar_eq_slice`
- `Papers.arxiv_2606_15618.prod_pBiasedMeasure_stability`
- `Papers.arxiv_2606_15618.majorityFamily`,
  `Papers.arxiv_2606_15618.isCrossIntersectingTuple_majorityFamily`,
  `Papers.arxiv_2606_15618.pBiasedMeasure_majorityFamily_half`,
  `Papers.arxiv_2606_15618.prod_pBiasedMeasure_majorityFamily_half`,
  `Papers.arxiv_2606_15618.majorityFamily_symmDiff_principalStar_ge`,
  `Papers.arxiv_2606_15618.majorityFamily_symmDiff_principalStar_ge_of_odd`,
  `Papers.arxiv_2606_15618.majorityFamily_ne_principalStar`
- `Papers.arxiv_2606_15618.deletionStarFamily`,
  `Papers.arxiv_2606_15618.isCrossIntersectingTuple_deletionStar`,
  `Papers.arxiv_2606_15618.pBiasedMeasure_deletionStar`,
  `Papers.arxiv_2606_15618.pBiasedMeasure_symmDiff_deletionStar_principalStar`,
  `Papers.arxiv_2606_15618.prod_pBiasedMeasure_deletionStar`

## Source correspondence

`cross-int-Jun12.tex` (`arXiv:2606.15618v1`):

- Theorem 1.2 (`\label{thm:r-cross-product-stability}`, lines 153–161 & proof lines 666–750):
  `productStabilityEps`, `productStabilityConst`, `sliceZero`, `sliceOne`,
  `pBiasedMeasure_eq_sliceZero_add_sliceOne`, `pBiasedMeasure_symmDiff_principalStar_eq_slice`,
  `prod_pBiasedMeasure_stability`.
- Majority counterexample at $r = 2, p = 1/2$, lines 163–172: `majorityFamily`,
  `isCrossIntersectingTuple_majorityFamily`, `pBiasedMeasure_majorityFamily_half`,
  `prod_pBiasedMeasure_majorityFamily_half`, `majorityFamily_symmDiff_principalStar_ge`,
  `majorityFamily_symmDiff_principalStar_ge_of_odd`, `majorityFamily_ne_principalStar`.
- Linear-$\varepsilon$ sharpness family $\mathcal{T}_n$, lines 174–184: `deletionStarFamily`,
  `isCrossIntersectingTuple_deletionStar`, `pBiasedMeasure_deletionStar`,
  `pBiasedMeasure_symmDiff_deletionStar_principalStar`, `prod_pBiasedMeasure_deletionStar`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_15618

open BooleanFunction GlobalHypercontractivity
open scoped symmDiff

/-! ### 1. Product Stability Constants -/

/-- Quantitative product-deficit threshold $\varepsilon(r) > 0$ for product stability at
$r \ge 3$. -/
def productStabilityEps (r : ℕ) : ℝ :=
  min (1 / (64 * (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2))
    (min (additiveStabilityEta r / (2 * ((r : ℝ) - 1)))
      (1 / ((r : ℝ) ^ 2 * additiveStabilityConst r)))

/-- Definitional unfolding of `productStabilityEps`. -/
theorem productStabilityEps_def (r : ℕ) :
    productStabilityEps r =
      min (1 / (64 * (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2))
        (min (additiveStabilityEta r / (2 * ((r : ℝ) - 1)))
          (1 / ((r : ℝ) ^ 2 * additiveStabilityConst r))) := by rfl

/-- For every $r \ge 3$, `productStabilityEps r` is strictly positive. -/
theorem productStabilityEps_pos {r : ℕ} (hr : 3 ≤ r) : 0 < productStabilityEps r := by
  rw [productStabilityEps_def]
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrSub1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hEta := additiveStabilityEta_pos hr
  have hC := additiveStabilityConst_pos hr
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Quantitative linear-error constant $C(r) > 0$ in the $p$-biased product stability theorem
for $r \ge 3$. -/
def productStabilityConst (r : ℕ) : ℝ :=
  2 + (r : ℝ) ^ 2 * (2 * (r : ℝ) + 1) * additiveStabilityConst r

/-- Definitional unfolding of `productStabilityConst`. -/
theorem productStabilityConst_def (r : ℕ) :
    productStabilityConst r =
      2 + (r : ℝ) ^ 2 * (2 * (r : ℝ) + 1) * additiveStabilityConst r := by rfl

/-- For every $r \ge 3$, `productStabilityConst r` is strictly positive. -/
theorem productStabilityConst_pos {r : ℕ} (hr : 3 ≤ r) : 0 < productStabilityConst r := by
  rw [productStabilityConst_def]
  have hC := additiveStabilityConst_pos hr
  positivity

/-! ### 2. Coordinate Slices and $p$-Biased Measure Decompositions -/

/-- The $0$-slice $\mathcal{F}^0 := \{A \subseteq X \setminus \{j\} \mid A \in \mathcal{F}\}$
along coordinate $j \in X$. -/
def sliceZero {X : Type*} (j : X) (ℱ : Set (Finset X)) :
    Set (Finset {x : X // x ≠ j}) :=
  {A : Finset {x : X // x ≠ j} | A.map (Function.Embedding.subtype (· ≠ j)) ∈ ℱ}

/-- Definitional unfolding of `sliceZero`. -/
theorem sliceZero_def {X : Type*} (j : X) (ℱ : Set (Finset X)) :
    sliceZero j ℱ =
      {A : Finset {x : X // x ≠ j} | A.map (Function.Embedding.subtype (· ≠ j)) ∈ ℱ} := by
  rfl

/-- Membership characterization for `sliceZero`. -/
@[simp, grind =]
theorem mem_sliceZero_iff {X : Type*} {j : X} {ℱ : Set (Finset X)}
    {A : Finset {x : X // x ≠ j}} :
    A ∈ sliceZero j ℱ ↔ A.map (Function.Embedding.subtype (· ≠ j)) ∈ ℱ := by rfl

/-- The $1$-slice
$\mathcal{F}^1 := \{A \subseteq X \setminus \{j\} \mid A \cup \{j\} \in \mathcal{F}\}$
along coordinate $j \in X$. -/
def sliceOne {X : Type*} (j : X) (ℱ : Set (Finset X)) :
    Set (Finset {x : X // x ≠ j}) :=
  {A : Finset {x : X // x ≠ j} |
    (A.map (Function.Embedding.subtype (· ≠ j))).cons j (by simp) ∈ ℱ}

/-- Definitional unfolding of `sliceOne`. -/
theorem sliceOne_def {X : Type*} (j : X) (ℱ : Set (Finset X)) :
    sliceOne j ℱ =
      {A : Finset {x : X // x ≠ j} |
        (A.map (Function.Embedding.subtype (· ≠ j))).cons j (by simp) ∈ ℱ} := by rfl

/-- Membership characterization for `sliceOne`. -/
@[simp, grind =]
theorem mem_sliceOne_iff {X : Type*} {j : X} {ℱ : Set (Finset X)}
    {A : Finset {x : X // x ≠ j}} :
    A ∈ sliceOne j ℱ ↔
      (A.map (Function.Embedding.subtype (· ≠ j))).cons j (by simp) ∈ ℱ := by rfl

/-- Decidable-equality membership characterization for `sliceOne` via `insert`. -/
theorem mem_sliceOne_iff_insert {X : Type*} [DecidableEq X] {j : X} {ℱ : Set (Finset X)}
    {A : Finset {x : X // x ≠ j}} :
    A ∈ sliceOne j ℱ ↔
      insert j (A.map (Function.Embedding.subtype (· ≠ j))) ∈ ℱ := by
  rw [mem_sliceOne_iff, Finset.cons_eq_insert]

/-- The $0$-slice of an upward-closed family is upward closed. -/
theorem isUpperSet_sliceZero {X : Type*} {j : X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    IsUpperSet (sliceZero j ℱ) := fun _A _B hAB hA ↦
  hℱ (Finset.map_subset_map.mpr hAB) hA

/-- The $1$-slice of an upward-closed family is upward closed. -/
theorem isUpperSet_sliceOne {X : Type*} {j : X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    IsUpperSet (sliceOne j ℱ) := by
  intro A B hAB hA
  rw [mem_sliceOne_iff] at hA ⊢
  refine hℱ ?_ hA
  intro x hx
  simp only [Finset.mem_cons, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right] at hx ⊢
  rcases hx with rfl | ⟨hxNe, hxA⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hxNe, hAB hxA⟩

/-- For an upward-closed family, `sliceZero j ℱ ⊆ sliceOne j ℱ`. -/
theorem sliceZero_subset_sliceOne {X : Type*} {j : X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) :
    sliceZero j ℱ ⊆ sliceOne j ℱ := fun _A hA ↦
  hℱ (Finset.subset_cons _) hA

/-- Exact $q$-biased slice decomposition
$\mu_q(\mathcal{F}) = (1 - q)\,\mu_q(\mathcal{F}^0) + q\,\mu_q(\mathcal{F}^1)$. -/
theorem pBiasedMeasure_eq_sliceZero_add_sliceOne {X : Type*} [Fintype X] [DecidableEq X]
    (q : ℝ) (j : X) (ℱ : Set (Finset X)) :
    pBiasedMeasure q ℱ =
      (1 - q) * pBiasedMeasure q (sliceZero j ℱ) +
        q * pBiasedMeasure q (sliceOne j ℱ) := by
  classical
  let emb : {x : X // x ≠ j} ↪ X := Function.Embedding.subtype (· ≠ j)
  have hCard : Fintype.card X = Fintype.card {x : X // x ≠ j} + 1 := by
    have hj1 : Fintype.card {x : X // x = j} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨j, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
    have h := (Fintype.card_subtype_compl (fun x : X ↦ x = j)).trans (by rw [hj1])
    have hPos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨j⟩
    have hY : Fintype.card {x : X // x ≠ j} = Fintype.card {x : X // ¬ x = j} := rfl
    omega
  have hNotMem : ∀ A : Finset {x : X // x ≠ j}, j ∉ A.map emb := fun A h ↦ by
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp h
    exact y.2 hy
  let E : (Bool × Finset {x : X // x ≠ j}) ≃ Finset X :=
    { toFun := fun p ↦ if p.1 then insert j (p.2.map emb) else p.2.map emb
      invFun := fun B ↦ (decide (j ∈ B), B.subtype (· ≠ j))
      left_inv := by
        rintro ⟨b, A⟩
        refine Prod.ext ?_ ?_
        · cases b <;> simp [hNotMem A]
        · cases b <;> ext y
          · change y ∈ (A.map emb).subtype (· ≠ j) ↔ y ∈ A
            rw [Finset.mem_subtype, Finset.mem_map]
            exact ⟨fun ⟨a, ha, hae⟩ ↦ Subtype.ext hae ▸ ha, fun hy ↦ ⟨y, hy, rfl⟩⟩
          · change y ∈ (insert j (A.map emb)).subtype (· ≠ j) ↔ y ∈ A
            rw [Finset.mem_subtype, Finset.mem_insert, Finset.mem_map]
            exact ⟨fun h ↦ h.elim (fun hy ↦ absurd hy y.2)
                fun ⟨a, ha, hae⟩ ↦ Subtype.ext hae ▸ ha,
              fun hy ↦ Or.inr ⟨y, hy, rfl⟩⟩
      right_inv := fun B ↦ by
        ext x
        dsimp only
        split_ifs with hDec
        · have hB : j ∈ B := of_decide_eq_true hDec
          by_cases hx : x = j
          · subst hx; simp [hB]
          · rw [Finset.mem_insert, Finset.mem_map]
            exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1 hx)
                fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (Finset.mem_subtype.mp hy),
              fun hxB ↦ Or.inr ⟨⟨x, hx⟩, Finset.mem_subtype.mpr hxB, rfl⟩⟩
        · have hB : j ∉ B := fun h ↦ hDec (decide_eq_true h)
          by_cases hx : x = j
          · subst hx; simp [hB, hNotMem]
          · rw [Finset.mem_map]
            exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (Finset.mem_subtype.mp hy),
              fun hxB ↦ ⟨⟨x, hx⟩, Finset.mem_subtype.mpr hxB, rfl⟩⟩ }
  rw [pBiasedMeasure_def, pBiasedMeasure_def, pBiasedMeasure_def,
    ← Fintype.sum_equiv E _ (fun B ↦ if B ∈ ℱ then pBiasedWeight q B else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hLe : A.card ≤ Fintype.card {x : X // x ≠ j} := by simpa using Finset.card_le_univ A
    have hW : pBiasedWeight q (A.map emb) = (1 - q) * pBiasedWeight q A := by
      rw [pBiasedWeight_def, pBiasedWeight_def, Finset.card_map,
        show Fintype.card X - A.card = (Fintype.card {x : X // x ≠ j} - A.card) + 1 by omega,
        pow_succ']
      ring
    dsimp [E]
    by_cases hMem : A.map emb ∈ ℱ
    · have hSlice : A ∈ sliceZero j ℱ := hMem
      simp [hMem, hSlice, hW]
    · have hSlice : A ∉ sliceZero j ℱ := hMem
      simp [hMem, hSlice]
  · refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hLe : A.card ≤ Fintype.card {x : X // x ≠ j} := by simpa using Finset.card_le_univ A
    have hW : pBiasedWeight q (insert j (A.map emb)) = q * pBiasedWeight q A := by
      rw [← Finset.cons_eq_insert j (A.map emb) (hNotMem A), pBiasedWeight_def, pBiasedWeight_def,
        Finset.card_cons, Finset.card_map,
        show Fintype.card X - (A.card + 1) = Fintype.card {x : X // x ≠ j} - A.card by omega,
        pow_succ']
      ring
    dsimp [E]
    by_cases hMem : insert j (A.map emb) ∈ ℱ
    · have hSlice : A ∈ sliceOne j ℱ := mem_sliceOne_iff_insert.mpr hMem
      simp [hMem, hSlice, hW]
    · have hSlice : A ∉ sliceOne j ℱ := fun h ↦ hMem (mem_sliceOne_iff_insert.mp h)
      simp [hMem, hSlice]

/-- Exact $q$-biased symmetric-difference decomposition against a principal star:
$\mu_q(\mathcal{F} \Delta \mathcal{S}_j) =
(1 - q)\,\mu_q(\mathcal{F}^0) + q\,(1 - \mu_q(\mathcal{F}^1))$. -/
theorem pBiasedMeasure_symmDiff_principalStar_eq_slice {X : Type*} [Fintype X] [DecidableEq X]
    (q : ℝ) (j : X) (ℱ : Set (Finset X)) :
    pBiasedMeasure q (ℱ ∆ principalStar j) =
      (1 - q) * pBiasedMeasure q (sliceZero j ℱ) +
        q * (1 - pBiasedMeasure q (sliceOne j ℱ)) := by
  have h0 : sliceZero j (ℱ ∆ principalStar j) = sliceZero j ℱ := by
    ext A
    simp [Set.mem_symmDiff, mem_principalStar_iff]
  have h1 : sliceOne j (ℱ ∆ principalStar j) = (sliceOne j ℱ)ᶜ := by
    ext A
    simp [Set.mem_symmDiff, mem_principalStar_iff]
  rw [pBiasedMeasure_eq_sliceZero_add_sliceOne q j (ℱ ∆ principalStar j), h0, h1,
    pBiasedMeasure_compl]

/-! ### 3. Product-Form Stability Theorem -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (α : ℝ) :
    (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, (f i) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_le_mean_pow {r : ℕ} (hr : 1 ≤ r) {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∏ i : Fin r, x i ≤ ((∑ i : Fin r, x i) / (r : ℝ)) ^ r := by
  set m : ℝ := (∑ i : Fin r, x i) / (r : ℝ)
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun i _ ↦ hx i) hrPos.le
  rcases hm0.eq_or_lt with hmEq | hmPos
  · have hsum0 : ∑ i : Fin r, x i = 0 := by
      dsimp [m] at hmEq
      exact (div_eq_zero_iff.mp hmEq.symm).resolve_right hrPos.ne'
    have hx0 : ∀ i ∈ (Finset.univ : Finset (Fin r)), x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hx i).mp hsum0
    rw [← hmEq, zero_pow (by omega),
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (hx0 _ (Finset.mem_univ _))]
  · have hdiv : (∏ i : Fin r, x i / m) ≤ 1 := by
      calc
        (∏ i : Fin r, x i / m) ≤ ∏ i : Fin r, Real.exp (x i / m - 1) :=
          Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (hx i) hmPos.le) fun i _ ↦ by
            linarith [Real.add_one_le_exp (x i / m - 1)]
        _ = Real.exp (∑ i : Fin r, (x i / m - 1)) := (Real.exp_sum Finset.univ _).symm
        _ = 1 := by
          have hSumPos : 0 < ∑ i : Fin r, x i := by
            dsimp [m] at hmPos
            exact (div_pos_iff_of_pos_right hrPos).mp hmPos
          have hsumDiv : ∑ i : Fin r, x i / m = (r : ℝ) := by
            have h1 : (∑ i : Fin r, x i / m) = (∑ i : Fin r, x i) / m := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
            rw [h1]
            dsimp [m]
            field_simp [hrPos.ne', hSumPos.ne']
          simp [Finset.sum_sub_distrib, hsumDiv, Real.exp_zero]
    rwa [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_le_one (pow_pos hmPos r)] at hdiv

private lemma one_sub_mul_mul_one_add_pow_le_one (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 - (k : ℝ) * x) * (1 + x) ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (1 - ((k + 1 : ℕ) : ℝ) * x) * (1 + x) ≤ 1 - (k : ℝ) * x := by
      push_cast
      nlinarith [sq_nonneg x]
    calc
      (1 - ((k + 1 : ℕ) : ℝ) * x) * (1 + x) ^ (k + 1)
          = ((1 - ((k + 1 : ℕ) : ℝ) * x) * (1 + x)) * (1 + x) ^ k := by
            rw [pow_succ', mul_assoc]
      _ ≤ (1 - (k : ℝ) * x) * (1 + x) ^ k :=
          mul_le_mul_of_nonneg_right hstep (pow_nonneg (by linarith) k)
      _ ≤ 1 := ih

private lemma pBiasedMeasure_diff_of_subset {X : Type*} [Fintype X] (p : ℝ)
    {𝒜 ℬ : Set (Finset X)} (hSub : 𝒜 ⊆ ℬ) :
    pBiasedMeasure p (ℬ \ 𝒜) = pBiasedMeasure p ℬ - pBiasedMeasure p 𝒜 := by
  have hUnion : 𝒜 ∪ (ℬ \ 𝒜) = ℬ := Set.union_sdiff_cancel hSub
  have hInter : 𝒜 ∩ (ℬ \ 𝒜) = ∅ := Set.inter_sdiff_self 𝒜 ℬ
  have h := pBiasedMeasure_union_add_inter p 𝒜 (ℬ \ 𝒜)
  rw [hUnion, hInter, pBiasedMeasure_empty, add_zero] at h
  linarith

private lemma pBiasedMeasure_symmDiff_le_add_diff_of_subset {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {𝒜 ℬ : Set (Finset X)} (hSub : 𝒜 ⊆ ℬ) (𝒮 : Set (Finset X)) :
    pBiasedMeasure p (𝒜 ∆ 𝒮) ≤ pBiasedMeasure p (ℬ ∆ 𝒮) + pBiasedMeasure p (ℬ \ 𝒜) := by
  have hInc : 𝒜 ∆ 𝒮 ⊆ (ℬ ∆ 𝒮) ∪ (ℬ \ 𝒜) := fun A hA ↦ by
    rcases hA with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩
    · exact Or.inl (Or.inl ⟨hSub hA1, hA2⟩)
    · by_cases hB : A ∈ ℬ
      · exact Or.inr ⟨hB, hA2⟩
      · exact Or.inl (Or.inr ⟨hA1, hB⟩)
  exact (pBiasedMeasure_mono hp hInc).trans (pBiasedMeasure_union_le hp (ℬ ∆ 𝒮) (ℬ \ 𝒜))

/-- **Product stability theorem for $r$-cross-intersecting families** ($r \ge 3$): for all
$0 < p \le (r - 1) / r$ and $0 < \varepsilon \le \varepsilon(r)$, if an $r$-cross-intersecting
tuple $\mathcal{F}$ satisfies $\prod_{i=1}^r \mu_p(\mathcal{F}_i) \ge (1 - \varepsilon) p^r$,
then there exists $j \in X$ such that $\mu_p(\mathcal{F}_i \Delta \mathcal{S}_j) \le
C(r)\, p\, \varepsilon$ for all $i \in \mathrm{Fin}\, r$. -/
theorem prod_pBiasedMeasure_stability {X : Type*} [Fintype X] {r : ℕ} (hr : 3 ≤ r)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ criticalBias r)
    (hε0 : 0 < ε) (hε1 : ε ≤ productStabilityEps r)
    {ℱ : Fin r → Set (Finset X)} (hℱ : Set.IsCrossIntersectingTuple ℱ)
    (hProd : (1 - ε) * p ^ r ≤ ∏ i : Fin r, pBiasedMeasure p (ℱ i)) :
    ∃ j : X, ∀ i : Fin r,
      pBiasedMeasure p (ℱ i ∆ principalStar j) ≤ productStabilityConst r * p * ε := by
  classical
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hrSub1Pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hC1Pos : 0 < additiveStabilityConst r := additiveStabilityConst_pos hr
  have hEpsBound1 : ε ≤ 1 / (64 * (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2) :=
    hε1.trans (min_le_left _ _)
  have hEpsBound2 : ε ≤ additiveStabilityEta r / (2 * ((r : ℝ) - 1)) :=
    hε1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hEpsBound3 : ε ≤ 1 / ((r : ℝ) ^ 2 * additiveStabilityConst r) :=
    hε1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hEpsLtOne : ε < 1 := by
    have hDenGe : (1 : ℝ) < 64 * (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 := by nlinarith
    exact hEpsBound1.trans_lt (div_lt_one (by linarith) |>.mpr hDenGe)
  have hOneSubEpsPos : 0 < 1 - ε := sub_pos.mpr hEpsLtOne
  have hOneSubEpsLeOne : 1 - ε ≤ 1 := by linarith
  set q : ℝ := criticalBias r
  have hq0 : 0 < q := criticalBias_pos (by omega)
  have hq1 : q < 1 := criticalBias_lt_one (by omega)
  have hqIcc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0.le, hq1.le⟩
  have hp1Lt : p < 1 := hp1.trans_lt hq1
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1Lt.le⟩
  set α : ℝ := Real.log p / Real.log q
  have hLogqNeg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hαGe1 : 1 ≤ α := by
    dsimp [α]
    rw [le_div_iff_of_neg hLogqNeg, one_mul]
    exact Real.log_le_log hp0 hp1
  have hαPos : 0 < α := zero_lt_one.trans_le hαGe1
  have hqα : q ^ α = p := by
    rw [Real.rpow_def_of_pos hq0, mul_div_cancel₀ _ hLogqNeg.ne, Real.exp_log hp0]
  let 𝒢 : Fin r → Set (Finset X) := fun i ↦ (_root_.upperClosure (ℱ i) : Set (Finset X))
  have hSub𝒢 : ∀ i : Fin r, ℱ i ⊆ 𝒢 i := fun i ↦ subset_upperClosure
  have h𝒢Up : ∀ i : Fin r, IsUpperSet (𝒢 i) := fun i ↦ (_root_.upperClosure (ℱ i)).upper
  have h𝒢Cross : Set.IsCrossIntersectingTuple 𝒢 := hℱ.upperClosure
  have hμq0 : ∀ i : Fin r, 0 ≤ pBiasedMeasure q (𝒢 i) :=
    fun i ↦ pBiasedMeasure_nonneg hqIcc (𝒢 i)
  have hProdP𝒢 : (1 - ε) * p ^ r ≤ ∏ i : Fin r, pBiasedMeasure p (𝒢 i) :=
    hProd.trans (Finset.prod_le_prod₀ (fun i _ ↦ pBiasedMeasure_nonneg hpIcc (ℱ i)) fun i _ ↦
      pBiasedMeasure_mono hpIcc (hSub𝒢 i))
  have hProdPow : (1 - ε) * p ^ r ≤ (∏ i : Fin r, pBiasedMeasure q (𝒢 i)) ^ α := by
    calc
      (1 - ε) * p ^ r ≤ ∏ i : Fin r, pBiasedMeasure p (𝒢 i) := hProdP𝒢
      _ ≤ ∏ i : Fin r, (pBiasedMeasure q (𝒢 i)) ^ α :=
          Finset.prod_le_prod₀ (fun i _ ↦ pBiasedMeasure_nonneg hpIcc (𝒢 i)) fun i _ ↦
            comparison_lemma hp0 hp1 hq1 (h𝒢Up i)
      _ = (∏ i : Fin r, pBiasedMeasure q (𝒢 i)) ^ α :=
          (finset_prod_rpow Finset.univ _ (fun i _ ↦ hμq0 i) α).symm
  have hProdCrit : (1 - ε) * q ^ r ≤ ∏ i : Fin r, pBiasedMeasure q (𝒢 i) := by
    have hInvPos : 0 ≤ 1 / α := by positivity
    have hInvLe1 : 1 / α ≤ 1 := (div_le_one hαPos).mpr hαGe1
    have hRpow := Real.rpow_le_rpow (mul_nonneg hOneSubEpsPos.le (pow_nonneg hp0.le r))
      hProdPow hInvPos
    have hLhs : ((1 - ε) * p ^ r) ^ (1 / α) = (1 - ε) ^ (1 / α) * q ^ r := by
      rw [Real.mul_rpow hOneSubEpsPos.le (pow_nonneg hp0.le r)]
      congr 1
      calc
        (p ^ r) ^ (1 / α) = ((p ^ (r : ℝ)) ^ (1 / α)) := by rw [Real.rpow_natCast]
        _ = ((q ^ α) ^ (r : ℝ)) ^ (1 / α) := by rw [hqα]
        _ = (q ^ (α * (r : ℝ))) ^ (1 / α) := by rw [← Real.rpow_mul hq0.le]
        _ = q ^ (α * (r : ℝ) * (1 / α)) := by rw [← Real.rpow_mul hq0.le]
        _ = q ^ (r : ℝ) := by congr 1; field_simp [hαPos.ne']
        _ = q ^ r := Real.rpow_natCast q r
    have hRhs : ((∏ i : Fin r, pBiasedMeasure q (𝒢 i)) ^ α) ^ (1 / α) =
        ∏ i : Fin r, pBiasedMeasure q (𝒢 i) := by
      have hProdNonneg : 0 ≤ ∏ i : Fin r, pBiasedMeasure q (𝒢 i) :=
        Finset.prod_nonneg fun i _ ↦ hμq0 i
      rw [← Real.rpow_mul hProdNonneg, mul_one_div_cancel hαPos.ne', Real.rpow_one]
    have hOneSubPow : 1 - ε ≤ (1 - ε) ^ (1 / α) := by
      calc
        1 - ε = (1 - ε) ^ (1 : ℝ) := (Real.rpow_one (1 - ε)).symm
        _ ≤ (1 - ε) ^ (1 / α) :=
            Real.rpow_le_rpow_of_exponent_ge hOneSubEpsPos hOneSubEpsLeOne hInvLe1
    rw [hLhs, hRhs] at hRpow
    exact (mul_le_mul_of_nonneg_right hOneSubPow (pow_nonneg hq0.le r)).trans hRpow
  have hCritSumLe : ∑ i : Fin r, pBiasedMeasure q (𝒢 i) ≤ (r : ℝ) - 1 :=
    critical_sum_le (by omega) h𝒢Cross
  have hAGM := agm_stability_sub_sum (by omega) hμq0 hCritSumLe
  have hSqSumLe : ∑ i : Fin r, (pBiasedMeasure q (𝒢 i) - q) ^ 2 ≤
      4 * ((r : ℝ) - 1) ^ 2 * ε := by
    have hDiffLe : q ^ r - ∏ i : Fin r, pBiasedMeasure q (𝒢 i) ≤ ε * q ^ r := by linarith
    have hProdLe := hAGM.trans hDiffLe
    have hCoeffPos : 0 < q ^ (r - 1) / (4 * (r : ℝ) * ((r : ℝ) - 1)) := by positivity
    have hDiv := (le_div_iff₀' hCoeffPos).mpr hProdLe
    refine hDiv.trans (le_of_eq ?_)
    have hqr : q ^ r = q ^ (r - 1) * q := by
      have hrEq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hrEq, pow_succ]
    have hqPowNe : q ^ (r - 1) ≠ 0 := (pow_pos hq0 _).ne'
    rw [hqr]
    dsimp [q]
    rw [criticalBias_apply]
    field_simp [hqPowNe, hrPos.ne', hrSub1Pos.ne']
  have hBal : ∀ i : Fin r,
      |pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒢 i) - ((r : ℝ) - 1) / (r : ℝ)| ≤
        1 / (4 * (r : ℝ)) := fun i ↦ by
    have hSingle : (pBiasedMeasure q (𝒢 i) - q) ^ 2 ≤
        ∑ k : Fin r, (pBiasedMeasure q (𝒢 k) - q) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin r ↦ (pBiasedMeasure q (𝒢 k) - q) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hSqLe : (pBiasedMeasure q (𝒢 i) - q) ^ 2 ≤ (1 / (4 * (r : ℝ))) ^ 2 := by
      calc
        (pBiasedMeasure q (𝒢 i) - q) ^ 2 ≤ 4 * ((r : ℝ) - 1) ^ 2 * ε :=
            hSingle.trans hSqSumLe
        _ ≤ 4 * ((r : ℝ) - 1) ^ 2 * (1 / (64 * (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hEpsBound1 (by positivity)
        _ = (1 / (4 * (r : ℝ))) ^ 2 := by
            field_simp [hrPos.ne', hrSub1Pos.ne']
            ring
    rw [← criticalBias_apply r]
    change |pBiasedMeasure q (𝒢 i) - q| ≤ 1 / (4 * (r : ℝ))
    exact abs_le.mpr (abs_le_of_sq_le_sq' hSqLe (by positivity))
  have hSumGe : (r : ℝ) - 1 - ((r : ℝ) - 1) * ε ≤
      ∑ i : Fin r, pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒢 i) := by
    have hAMGM := prod_le_mean_pow (by omega) hμq0
    have h1EpsPow : (1 - ε) ^ r ≤ 1 - ε := by
      calc
        (1 - ε) ^ r ≤ (1 - ε) ^ 1 :=
            pow_le_pow_of_le_one hOneSubEpsPos.le hOneSubEpsLeOne (by omega)
        _ = 1 - ε := pow_one _
    have hPowLeMean :
        (q * (1 - ε)) ^ r ≤ ((∑ i : Fin r, pBiasedMeasure q (𝒢 i)) / (r : ℝ)) ^ r := by
      calc
        (q * (1 - ε)) ^ r = q ^ r * (1 - ε) ^ r := mul_pow _ _ _
        _ ≤ q ^ r * (1 - ε) := mul_le_mul_of_nonneg_left h1EpsPow (pow_nonneg hq0.le r)
        _ = (1 - ε) * q ^ r := mul_comm _ _
        _ ≤ ∏ i : Fin r, pBiasedMeasure q (𝒢 i) := hProdCrit
        _ ≤ ((∑ i : Fin r, pBiasedMeasure q (𝒢 i)) / (r : ℝ)) ^ r := hAMGM
    have hMeanGe : q * (1 - ε) ≤ (∑ i : Fin r, pBiasedMeasure q (𝒢 i)) / (r : ℝ) :=
      (pow_le_pow_iff_left₀ (mul_nonneg hq0.le hOneSubEpsPos.le)
        (div_nonneg (Finset.sum_nonneg fun i _ ↦ hμq0 i) hrPos.le) (by omega)).mp hPowLeMean
    have hMul := mul_le_mul_of_nonneg_left hMeanGe hrPos.le
    rw [mul_div_cancel₀ _ hrPos.ne', ← mul_assoc, mul_criticalBias (by omega)] at hMul
    rw [← criticalBias_apply r]
    linarith
  set η : ℝ := ((r : ℝ) - 1) * ε
  have hη0 : 0 < η := mul_pos hrSub1Pos hε0
  have hη1 : η < additiveStabilityEta r := by
    have hLeHalf : η ≤ additiveStabilityEta r / 2 := by
      dsimp [η]
      calc
        ((r : ℝ) - 1) * ε ≤ ((r : ℝ) - 1) * (additiveStabilityEta r / (2 * ((r : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hEpsBound2 hrSub1Pos.le
        _ = additiveStabilityEta r / 2 := by
            field_simp [hrSub1Pos.ne']
    linarith [additiveStabilityEta_pos hr]
  obtain ⟨j, hjCrit⟩ :=
    balanced_critical_additive_stability hr hη0 hη1 h𝒢Up h𝒢Cross hSumGe hBal
  refine ⟨j, fun i ↦ ?_⟩
  set C₁ : ℝ := additiveStabilityConst r
  have hjCrit' : ∀ k : Fin r,
      pBiasedMeasure q (𝒢 k ∆ principalStar j) ≤ C₁ * ((r : ℝ) - 1) * ε := fun k ↦ by
    simpa [q, criticalBias_apply, C₁, η, mul_assoc] using hjCrit k
  have hSlice0Crit : ∀ k : Fin r,
      pBiasedMeasure q (sliceZero j (𝒢 k)) ≤ C₁ * (r : ℝ) * ((r : ℝ) - 1) * ε := fun k ↦ by
    have hDecomp := pBiasedMeasure_symmDiff_principalStar_eq_slice q j (𝒢 k)
    have hNonneg1 : 0 ≤ q * (1 - pBiasedMeasure q (sliceOne j (𝒢 k))) :=
      mul_nonneg hq0.le (sub_nonneg.mpr (pBiasedMeasure_le_one hqIcc _))
    have h1SubQ : 1 - q = 1 / (r : ℝ) := one_sub_criticalBias (by omega)
    have hLe : (1 / (r : ℝ)) * pBiasedMeasure q (sliceZero j (𝒢 k)) ≤
        C₁ * ((r : ℝ) - 1) * ε := by
      rw [← h1SubQ]
      linarith [hjCrit' k]
    have hMulR := mul_le_mul_of_nonneg_left hLe hrPos.le
    rw [← mul_assoc, mul_one_div_cancel hrPos.ne', one_mul] at hMulR
    linarith
  have hSlice0CritLeQ : ∀ k : Fin r, pBiasedMeasure q (sliceZero j (𝒢 k)) ≤ q := fun k ↦ by
    calc
      pBiasedMeasure q (sliceZero j (𝒢 k)) ≤ C₁ * (r : ℝ) * ((r : ℝ) - 1) * ε :=
          hSlice0Crit k
      _ ≤ C₁ * (r : ℝ) * ((r : ℝ) - 1) * (1 / ((r : ℝ) ^ 2 * C₁)) :=
          mul_le_mul_of_nonneg_left hEpsBound3 (by positivity)
      _ = q := by
          dsimp [q]
          rw [criticalBias_apply]
          field_simp [hrPos.ne', hC1Pos.ne']
  have hSlice0P : ∀ k : Fin r,
      pBiasedMeasure p (sliceZero j (𝒢 k)) ≤ p * ((r : ℝ) ^ 2 * C₁ * ε) := fun k ↦ by
    set t : ℝ := pBiasedMeasure q (sliceZero j (𝒢 k))
    have ht0 : 0 ≤ t := pBiasedMeasure_nonneg hqIcc _
    have htQ : t ≤ q := hSlice0CritLeQ k
    have htDiv0 : 0 ≤ t / q := div_nonneg ht0 hq0.le
    have htDiv1 : t / q ≤ 1 := (div_le_one hq0).mpr htQ
    have hComp := comparison_lemma hp0 hp1 hq1 (isUpperSet_sliceZero (j := j) (h𝒢Up k))
    have hRpow : t ^ α = p * (t / q) ^ α := by
      have hMul : t = q * (t / q) := (mul_div_cancel₀ t hq0.ne').symm
      conv_lhs => rw [hMul, Real.mul_rpow hq0.le htDiv0, hqα]
    have hLeSelf : (t / q) ^ α ≤ t / q := by
      calc
        (t / q) ^ α ≤ (t / q) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' htDiv0 htDiv1
            zero_le_one hαGe1
        _ = t / q := Real.rpow_one _
    have hMulP : p * (t / q) ≤ p * ((r : ℝ) ^ 2 * C₁ * ε) := by
      refine mul_le_mul_of_nonneg_left ?_ hp0.le
      calc
        t / q ≤ (C₁ * (r : ℝ) * ((r : ℝ) - 1) * ε) / q :=
            div_le_div_of_nonneg_right (hSlice0Crit k) hq0.le
        _ = (r : ℝ) ^ 2 * C₁ * ε := by
            dsimp [q]
            rw [criticalBias_apply]
            field_simp [hrPos.ne', hrSub1Pos.ne']
    calc
      pBiasedMeasure p (sliceZero j (𝒢 k)) ≤ t ^ α := hComp
      _ = p * (t / q) ^ α := hRpow
      _ ≤ p * (t / q) := mul_le_mul_of_nonneg_left hLeSelf hp0.le
      _ ≤ p * ((r : ℝ) ^ 2 * C₁ * ε) := hMulP
  have h𝒢Upper : ∀ k : Fin r,
      pBiasedMeasure p (𝒢 k) ≤ p * (1 + (r : ℝ) ^ 2 * C₁ * ε) := fun k ↦ by
    have hDecomp := pBiasedMeasure_eq_sliceZero_add_sliceOne p j (𝒢 k)
    have h0Nonneg : 0 ≤ pBiasedMeasure p (sliceZero j (𝒢 k)) := pBiasedMeasure_nonneg hpIcc _
    have h1SubLe1 : 1 - p ≤ 1 := by linarith
    have hSlice0Term : (1 - p) * pBiasedMeasure p (sliceZero j (𝒢 k)) ≤
        p * ((r : ℝ) ^ 2 * C₁ * ε) := by
      calc
        (1 - p) * pBiasedMeasure p (sliceZero j (𝒢 k))
            ≤ 1 * pBiasedMeasure p (sliceZero j (𝒢 k)) :=
              mul_le_mul_of_nonneg_right h1SubLe1 h0Nonneg
        _ = pBiasedMeasure p (sliceZero j (𝒢 k)) := one_mul _
        _ ≤ p * ((r : ℝ) ^ 2 * C₁ * ε) := hSlice0P k
    have hSlice1Term : p * pBiasedMeasure p (sliceOne j (𝒢 k)) ≤ p := by
      calc
        p * pBiasedMeasure p (sliceOne j (𝒢 k)) ≤ p * 1 :=
            mul_le_mul_of_nonneg_left (pBiasedMeasure_le_one hpIcc _) hp0.le
        _ = p := mul_one _
    linarith
  set δ : ℝ := (r : ℝ) ^ 2 * C₁ * ε
  have hδ0 : 0 ≤ δ := by positivity
  have hLowerF : p * (1 - (1 + (r : ℝ) ^ 2 * ((r : ℝ) - 1) * C₁) * ε) ≤
      pBiasedMeasure p (ℱ i) := by
    have hEraseProd : ∏ k ∈ Finset.univ.erase i, pBiasedMeasure p (ℱ k) ≤
        (p * (1 + δ)) ^ (r - 1) := by
      calc
        ∏ k ∈ Finset.univ.erase i, pBiasedMeasure p (ℱ k)
            ≤ ∏ _k ∈ Finset.univ.erase i, (p * (1 + δ)) := by
              refine Finset.prod_le_prod₀ (fun k _ ↦ pBiasedMeasure_nonneg hpIcc (ℱ k)) fun k _ ↦ ?_
              exact (pBiasedMeasure_mono hpIcc (hSub𝒢 k)).trans (h𝒢Upper k)
        _ = (p * (1 + δ)) ^ (r - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
    have hSplitProd : (∏ k : Fin r, pBiasedMeasure p (ℱ k)) =
        pBiasedMeasure p (ℱ i) * ∏ k ∈ Finset.univ.erase i, pBiasedMeasure p (ℱ k) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ pBiasedMeasure p (ℱ k))
        (Finset.mem_univ i)).symm
    have hDenPos : 0 < (p * (1 + δ)) ^ (r - 1) := pow_pos (by positivity) _
    have hProdLe : (1 - ε) * p ^ r ≤ pBiasedMeasure p (ℱ i) * (p * (1 + δ)) ^ (r - 1) := by
      calc
        (1 - ε) * p ^ r ≤ ∏ k : Fin r, pBiasedMeasure p (ℱ k) := hProd
        _ = pBiasedMeasure p (ℱ i) * ∏ k ∈ Finset.univ.erase i, pBiasedMeasure p (ℱ k) :=
            hSplitProd
        _ ≤ pBiasedMeasure p (ℱ i) * (p * (1 + δ)) ^ (r - 1) :=
            mul_le_mul_of_nonneg_left hEraseProd (pBiasedMeasure_nonneg hpIcc (ℱ i))
    have hDivLe : ((1 - ε) * p ^ r) / (p * (1 + δ)) ^ (r - 1) ≤ pBiasedMeasure p (ℱ i) :=
      (div_le_iff₀ hDenPos).mpr hProdLe
    have hBern : 1 - ((r - 1 : ℕ) : ℝ) * δ ≤ 1 / (1 + δ) ^ (r - 1) := by
      rw [le_div_iff₀ (pow_pos (by linarith) _)]
      exact one_sub_mul_mul_one_add_pow_le_one (r - 1) hδ0
    have hBernCast : 1 - ((r : ℝ) - 1) * δ ≤ 1 / (1 + δ) ^ (r - 1) := by
      rwa [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hBern
    have hProdLin : 1 - (1 + (r : ℝ) ^ 2 * ((r : ℝ) - 1) * C₁) * ε ≤
        (1 - ε) * (1 - ((r : ℝ) - 1) * δ) := by
      have hProdNonneg : 0 ≤ ε * ((r : ℝ) - 1) * δ := by positivity
      dsimp [δ]
      linarith
    have hSimp : ((1 - ε) * p ^ r) / (p * (1 + δ)) ^ (r - 1) =
        p * ((1 - ε) / (1 + δ) ^ (r - 1)) := by
      have hpPow : p ^ r = p ^ (r - 1) * p := by
        have hrEq : r = (r - 1) + 1 := by omega
        calc
          p ^ r = p ^ ((r - 1) + 1) := by congr 1
          _ = p ^ (r - 1) * p := pow_succ p (r - 1)
      rw [hpPow, mul_pow]
      have hpPowNe : p ^ (r - 1) ≠ 0 := (pow_pos hp0 _).ne'
      have h1δNe : (1 + δ) ^ (r - 1) ≠ 0 := (pow_pos (by linarith) _).ne'
      field_simp [hpPowNe, h1δNe]
    calc
      p * (1 - (1 + (r : ℝ) ^ 2 * ((r : ℝ) - 1) * C₁) * ε)
          ≤ p * ((1 - ε) * (1 - ((r : ℝ) - 1) * δ)) :=
            mul_le_mul_of_nonneg_left hProdLin hp0.le
      _ ≤ p * ((1 - ε) * (1 / (1 + δ) ^ (r - 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hBernCast hOneSubEpsPos.le) hp0.le
      _ = ((1 - ε) * p ^ r) / (p * (1 + δ)) ^ (r - 1) := by
            rw [hSimp, mul_one_div]
      _ ≤ pBiasedMeasure p (ℱ i) := hDivLe
  have hLower𝒢 : p * (1 - (1 + (r : ℝ) ^ 2 * ((r : ℝ) - 1) * C₁) * ε) ≤
      pBiasedMeasure p (𝒢 i) :=
    hLowerF.trans (pBiasedMeasure_mono hpIcc (hSub𝒢 i))
  have hSlice0Term : (1 - p) * pBiasedMeasure p (sliceZero j (𝒢 i)) ≤
      p * ((r : ℝ) ^ 2 * C₁ * ε) := by
    have h0Nonneg : 0 ≤ pBiasedMeasure p (sliceZero j (𝒢 i)) := pBiasedMeasure_nonneg hpIcc _
    calc
      (1 - p) * pBiasedMeasure p (sliceZero j (𝒢 i))
          ≤ 1 * pBiasedMeasure p (sliceZero j (𝒢 i)) :=
            mul_le_mul_of_nonneg_right (by linarith) h0Nonneg
      _ = pBiasedMeasure p (sliceZero j (𝒢 i)) := one_mul _
      _ ≤ p * ((r : ℝ) ^ 2 * C₁ * ε) := hSlice0P i
  have hSlice1Term : p * (1 - pBiasedMeasure p (sliceOne j (𝒢 i))) ≤
      p * (1 + (r : ℝ) ^ 3 * C₁) * ε := by
    have hDecomp := pBiasedMeasure_eq_sliceZero_add_sliceOne p j (𝒢 i)
    have hEq : p * (1 - pBiasedMeasure p (sliceOne j (𝒢 i))) =
        p + (1 - p) * pBiasedMeasure p (sliceZero j (𝒢 i)) - pBiasedMeasure p (𝒢 i) := by
      linarith
    rw [hEq]
    linarith
  have h𝒢Symm : pBiasedMeasure p (𝒢 i ∆ principalStar j) ≤
      p * (1 + (r : ℝ) ^ 2 * ((r : ℝ) + 1) * C₁) * ε := by
    rw [pBiasedMeasure_symmDiff_principalStar_eq_slice]
    linarith
  have h𝒢Diff : pBiasedMeasure p (𝒢 i \ ℱ i) ≤ p * (1 + (r : ℝ) ^ 3 * C₁) * ε := by
    rw [pBiasedMeasure_diff_of_subset p (hSub𝒢 i)]
    have hU := h𝒢Upper i
    linarith
  calc
    pBiasedMeasure p (ℱ i ∆ principalStar j)
        ≤ pBiasedMeasure p (𝒢 i ∆ principalStar j) + pBiasedMeasure p (𝒢 i \ ℱ i) :=
          pBiasedMeasure_symmDiff_le_add_diff_of_subset hpIcc (hSub𝒢 i) (principalStar j)
    _ ≤ p * (1 + (r : ℝ) ^ 2 * ((r : ℝ) + 1) * C₁) * ε +
          p * (1 + (r : ℝ) ^ 3 * C₁) * ε := add_le_add h𝒢Symm h𝒢Diff
    _ = productStabilityConst r * p * ε := by
          rw [productStabilityConst_def]
          dsimp [C₁]
          ring

/-! ### 4. Majority Counterexample at $r = 2, p = 1 / 2$ -/

/-- The majority family $\mathcal{M}_n$ on `Fin n`: subsets of size $> n / 2$, together with
size-$(n / 2)$ subsets containing coordinate $0$ when $n$ is even. -/
def majorityFamily (n : ℕ) : Set (Finset (Fin n)) :=
  {A : Finset (Fin n) |
    n / 2 < A.card ∨ (n % 2 = 0 ∧ A.card = n / 2 ∧ ∃ h : 0 < n, ⟨0, h⟩ ∈ A)}

/-- Definitional unfolding of `majorityFamily`. -/
theorem majorityFamily_def (n : ℕ) :
    majorityFamily n =
      {A : Finset (Fin n) |
        n / 2 < A.card ∨ (n % 2 = 0 ∧ A.card = n / 2 ∧ ∃ h : 0 < n, ⟨0, h⟩ ∈ A)} := by
  rfl

/-- Membership characterization for `majorityFamily`. -/
@[simp, grind =]
theorem mem_majorityFamily_iff {n : ℕ} {A : Finset (Fin n)} :
    A ∈ majorityFamily n ↔
      n / 2 < A.card ∨ (n % 2 = 0 ∧ A.card = n / 2 ∧ ∃ h : 0 < n, ⟨0, h⟩ ∈ A) := by
  rfl

/-- For every $n \in \mathbb{N}$, `majorityFamily n` is upward closed. -/
theorem isUpperSet_majorityFamily (n : ℕ) : IsUpperSet (majorityFamily n) := by
  intro A B hAB hA
  rw [mem_majorityFamily_iff] at hA ⊢
  have hCard : A.card ≤ B.card := Finset.card_le_card hAB
  rcases hA with hGt | ⟨hEven, hEq, h0, hx⟩
  · exact Or.inl (lt_of_lt_of_le hGt hCard)
  · rcases hCard.eq_or_lt with hEqB | hLtB
    · exact Or.inr ⟨hEven, hEqB.symm.trans hEq, h0, hAB hx⟩
    · exact Or.inl (by omega)

/-- For $n \ge 1$, the complement $A^c$ lies in `majorityFamily n` if and only if
$A \notin \mathrm{majorityFamily}\, n$. -/
theorem compl_mem_majorityFamily_iff {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n)) :
    Aᶜ ∈ majorityFamily n ↔ A ∉ majorityFamily n := by
  have hLe : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hCompl : (Aᶜ).card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  simp only [mem_majorityFamily_iff, hCompl, Finset.mem_compl, not_or, not_and, not_exists]
  by_cases hEven : n % 2 = 0
  · constructor
    · rintro (hGt | ⟨_, hEq, h0, hNotMem⟩)
      · exact ⟨by omega, fun _ hEq' _ _ ↦ by omega⟩
      · exact ⟨by omega, fun _ _ h0' hMem ↦ hNotMem hMem⟩
    · rintro ⟨hLeHalf, hImp⟩
      by_cases hEq : A.card = n / 2
      · right
        refine ⟨hEven, by omega, hn, fun hMem ↦ hImp hEven hEq hn hMem⟩
      · left
        omega
  · constructor
    · rintro (hGt | ⟨hE, _⟩)
      · exact ⟨by omega, fun hE _ _ _ ↦ absurd hE hEven⟩
      · exact absurd hE hEven
    · rintro ⟨hLeHalf, _⟩
      exact Or.inl (by omega)

/-- For $n \ge 1$, `majorityFamily n` is self-dual: `dualFamily (majorityFamily n) =
majorityFamily n`. -/
theorem dualFamily_majorityFamily {n : ℕ} (hn : 1 ≤ n) :
    dualFamily (majorityFamily n) = majorityFamily n := by
  ext B
  rw [mem_dualFamily_iff, compl_mem_majorityFamily_iff hn B, not_not]

/-- For $n \ge 1$, the pair `(majorityFamily n, majorityFamily n)` is $2$-cross-intersecting. -/
theorem isCrossIntersectingTuple_majorityFamily {n : ℕ} (hn : 1 ≤ n) :
    Set.IsCrossIntersectingTuple (fun _ : Fin 2 ↦ majorityFamily n) := by
  rw [Set.isCrossIntersectingTuple_iff]
  intro A hA
  have h0 : A 0 ∈ majorityFamily n := hA 0
  have h1 : A 1 ∈ majorityFamily n := hA 1
  by_contra hDisj
  push Not at hDisj
  have hSub : A 0 ⊆ (A 1)ᶜ := fun x hx0 ↦ by
    rw [Finset.mem_compl]
    intro hx1
    obtain ⟨i, hi⟩ := hDisj x
    fin_cases i <;> contradiction
  have hCompl : (A 1)ᶜ ∈ majorityFamily n := isUpperSet_majorityFamily n hSub h0
  exact (compl_mem_majorityFamily_iff hn (A 1)).mp hCompl h1

/-- For $n \ge 1$, $\mu_{1/2}(\mathrm{majorityFamily}\, n) = 1 / 2$. -/
theorem pBiasedMeasure_majorityFamily_half {n : ℕ} (hn : 1 ≤ n) :
    pBiasedMeasure (1 / 2 : ℝ) (majorityFamily n) = 1 / 2 := by
  have h := pBiasedMeasure_dualFamily (1 / 2 : ℝ) (majorityFamily n)
  rw [dualFamily_majorityFamily hn, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-- For $n \ge 1$, the pair `(majorityFamily n, majorityFamily n)` attains the critical
product $(1 / 2)^2$. -/
theorem prod_pBiasedMeasure_majorityFamily_half {n : ℕ} (hn : 1 ≤ n) :
    (∏ _i : Fin 2, pBiasedMeasure (1 / 2 : ℝ) (majorityFamily n)) = (1 / 2 : ℝ) ^ 2 := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pBiasedMeasure_majorityFamily_half hn]

private lemma eight_mul_choose_two_mul_le (k : ℕ) (hk : 2 ≤ k) :
    8 * Nat.choose (2 * k) k ≤ 3 * 2 ^ (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hId : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
          (2 * k + 2) * Nat.choose (2 * k + 1) k := by
        have hRaw := Nat.add_one_mul_choose_eq (2 * k + 1) k
        rw [show (2 * k + 1) + 1 = 2 * k + 2 by ring] at hRaw
        linarith
      have h2 : (k + 1) * Nat.choose (2 * k + 1) k =
          (2 * k + 1) * Nat.choose (2 * k) k := by
        have hSym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
          rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
          congr 1
          omega
        have hMul := Nat.add_one_mul_choose_eq (2 * k) k
        rw [← hSym] at hMul
        linarith
      calc
        (k + 1) * Nat.choose (2 * (k + 1)) (k + 1)
            = (k + 1) * Nat.choose (2 * k + 2) (k + 1) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega]
        _ = (2 * k + 2) * Nat.choose (2 * k + 1) k := h1
        _ = 2 * ((k + 1) * Nat.choose (2 * k + 1) k) := by ring
        _ = 2 * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [h2]
        _ = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by ring
    have hStep : (k + 1) * (8 * Nat.choose (2 * (k + 1)) (k + 1)) ≤
        (k + 1) * (3 * 2 ^ (2 * (k + 1))) := by
      calc
        (k + 1) * (8 * Nat.choose (2 * (k + 1)) (k + 1))
            = 8 * ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) := by ring
        _ = 2 * (2 * k + 1) * (8 * Nat.choose (2 * k) k) := by rw [hId]; ring
        _ ≤ 4 * (k + 1) * (3 * 2 ^ (2 * k)) :=
            Nat.mul_le_mul (by omega) ih
        _ = (k + 1) * (3 * 2 ^ (2 * (k + 1))) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
            ring
    exact Nat.le_of_mul_le_mul_left hStep (by omega)

private lemma two_mul_card_small_symmDiff_majorityFamily {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    2 * (Finset.univ.filter (fun A : Finset (Fin n) ↦
        j ∈ A ∧ A.card ≤ (n - 1) / 2)).card +
      Nat.choose (2 * (n / 2)) (n / 2) = 2 ^ (n - 1) := by
  let U : Finset (Fin n) := Finset.univ.erase j
  have hUCard : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  let F0 := Finset.univ.filter (fun A : Finset (Fin n) ↦ j ∈ A ∧ A.card ≤ (n - 1) / 2)
  let Plo := U.powerset.filter (fun B ↦ B.card < (n - 1) / 2)
  let Pmid := U.powerset.filter (fun B ↦ (n - 1) / 2 ≤ B.card ∧ B.card ≤ n / 2)
  let Phi := U.powerset.filter (fun B ↦ n / 2 < B.card)
  have hF0Plo : F0.card = Plo.card := by
    refine Finset.card_bij (fun A _ ↦ A.erase j) (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_)
      (fun B hB ↦ ?_)
    · simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      simp only [Plo, U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
      rw [Finset.card_erase_of_mem hA.1]
      have hPos : 1 ≤ A.card := Finset.card_pos.mpr ⟨j, hA.1⟩
      omega
    · simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
      rw [← Finset.insert_erase hA₁.1, ← Finset.insert_erase hA₂.1, hEq]
    · simp only [Plo, U, Finset.mem_filter, Finset.mem_powerset] at hB
      refine ⟨insert j B, ?_, ?_⟩
      · simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or]
        have hjNot : j ∉ B := fun hj ↦ (Finset.mem_erase.mp (hB.1 hj)).1 rfl
        rw [Finset.card_insert_of_notMem hjNot]
        omega
      · have hjNot : j ∉ B := fun hj ↦ (Finset.mem_erase.mp (hB.1 hj)).1 rfl
        exact Finset.erase_insert hjNot
  have hPloPhi : Plo.card = Phi.card := by
    refine Finset.card_bij (fun B _ ↦ U \ B) (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_)
      (fun C hC ↦ ?_)
    · simp only [Plo, Phi, Finset.mem_filter, Finset.mem_powerset] at hB ⊢
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB.1, hUCard]
      omega
    · simp only [Plo, Finset.mem_filter, Finset.mem_powerset] at hB₁ hB₂
      have h1 : U \ (U \ B₁) = B₁ := Finset.sdiff_sdiff_eq_self hB₁.1
      have h2 : U \ (U \ B₂) = B₂ := Finset.sdiff_sdiff_eq_self hB₂.1
      rw [← h1, ← h2, hEq]
    · simp only [Phi, Plo, Finset.mem_filter, Finset.mem_powerset] at hC ⊢
      refine ⟨U \ C, ⟨Finset.sdiff_subset, ?_⟩, Finset.sdiff_sdiff_eq_self hC.1⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC.1, hUCard]
      omega
  have hPmidCard : Pmid.card = Nat.choose (2 * (n / 2)) (n / 2) := by
    by_cases hEven : n % 2 = 0
    · have hk : 2 * (n / 2) = n := by omega
      have hSubEq : Pmid = U.powersetCard (n / 2 - 1) ∪ U.powersetCard (n / 2) := by
        ext B
        simp only [Pmid, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨hB, hLo, hHi⟩
          have hSplit : B.card = n / 2 - 1 ∨ B.card = n / 2 := by omega
          rcases hSplit with h1 | h2
          · exact Or.inl ⟨hB, h1⟩
          · exact Or.inr ⟨hB, h2⟩
        · rintro (⟨hB, h1⟩ | ⟨hB, h2⟩) <;> refine ⟨hB, by omega, by omega⟩
      have hDisj : Disjoint (U.powersetCard (n / 2 - 1)) (U.powersetCard (n / 2)) :=
        Finset.disjoint_left.mpr fun B h1 h2 ↦ by
          have := (Finset.mem_powersetCard.mp h1).2
          have := (Finset.mem_powersetCard.mp h2).2
          omega
      rw [hSubEq, Finset.card_union_of_disjoint hDisj, Finset.card_powersetCard,
        Finset.card_powersetCard, hUCard, hk]
      have hChoose := Nat.choose_succ_succ (n - 1) (n / 2 - 1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
        show n - 1 + 1 = n by omega, show n / 2 - 1 + 1 = n / 2 by omega] at hChoose
      rw [← hChoose]
    · have hSubEq : Pmid = U.powersetCard (n / 2) := by
        ext B
        simp only [Pmid, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hB, hLo, hHi⟩
          exact ⟨hB, by omega⟩
        · rintro ⟨hB, hEq⟩
          exact ⟨hB, by omega, by omega⟩
      rw [hSubEq, Finset.card_powersetCard, hUCard]
      congr 1
      omega
  have hPart : Plo.card + Pmid.card + Phi.card = U.powerset.card := by
    have hD1 : Disjoint Plo Pmid := Finset.disjoint_left.mpr fun B h1 h2 ↦ by
      simp only [Plo, Pmid, Finset.mem_filter] at h1 h2
      omega
    have hD2 : Disjoint (Plo ∪ Pmid) Phi := Finset.disjoint_left.mpr fun B h1 h2 ↦ by
      simp only [Plo, Pmid, Phi, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    have hUnion : (Plo ∪ Pmid) ∪ Phi = U.powerset := by
      ext B
      simp only [Plo, Pmid, Phi, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ((⟨hB, _⟩ | ⟨hB, _⟩) | ⟨hB, _⟩) <;> exact hB
      · intro hB
        by_cases h1 : B.card < (n - 1) / 2
        · exact Or.inl (Or.inl ⟨hB, h1⟩)
        · by_cases h2 : B.card ≤ n / 2
          · exact Or.inl (Or.inr ⟨hB, by omega, h2⟩)
          · exact Or.inr ⟨hB, by omega⟩
    rw [← hUnion, Finset.card_union_of_disjoint hD2, Finset.card_union_of_disjoint hD1]
  rw [Finset.card_powerset, hUCard] at hPart
  rw [← hPloPhi, ← hF0Plo, hPmidCard] at hPart
  dsimp only [F0] at hPart
  omega

private lemma symmDiff_majorityFamily_card_lower {n : ℕ} (hn : 3 ≤ n) (j : Fin n)
    [DecidablePred (fun A : Finset (Fin n) ↦ A ∈ majorityFamily n ∆ principalStar j)] :
    2 * (Finset.univ.filter (fun A : Finset (Fin n) ↦
        j ∈ A ∧ A.card ≤ (n - 1) / 2)).card ≤
      (Finset.univ.filter (fun A : Finset (Fin n) ↦
        A ∈ majorityFamily n ∆ principalStar j)).card := by
  let F0 := Finset.univ.filter (fun A : Finset (Fin n) ↦ j ∈ A ∧ A.card ≤ (n - 1) / 2)
  let F1 := Finset.univ.filter (fun A : Finset (Fin n) ↦ j ∉ A ∧ n / 2 < A.card)
  let Fd := Finset.univ.filter (fun A : Finset (Fin n) ↦ A ∈ majorityFamily n ∆ principalStar j)
  have hF0F1 : F0.card = F1.card := by
    refine Finset.card_bij (fun A _ ↦ Aᶜ) (fun A hA ↦ ?_) (fun A₁ _ A₂ _ hEq ↦ compl_injective hEq)
      (fun B hB ↦ ?_)
    · simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      have hLe : A.card ≤ n := by simpa using Finset.card_le_univ A
      rw [Finset.card_compl, Fintype.card_fin]
      exact ⟨Finset.notMem_compl.mpr hA.1, by omega⟩
    · simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine ⟨Bᶜ, ?_, compl_compl B⟩
      simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and]
      have hLe : B.card ≤ n := by simpa using Finset.card_le_univ B
      rw [Finset.card_compl, Fintype.card_fin]
      exact ⟨Finset.mem_compl.mpr hB.1, by omega⟩
  have hDisj : Disjoint F0 F1 := Finset.disjoint_left.mpr fun A h0 h1 ↦ by
    simp only [F0, F1, Finset.mem_filter] at h0 h1
    exact h1.2.1 h0.2.1
  have hSub : F0 ∪ F1 ⊆ Fd := by
    intro A hA
    simp only [F0, F1, Fd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_symmDiff, mem_majorityFamily_iff, mem_principalStar_iff] at hA ⊢
    rcases hA with ⟨hj, hLe⟩ | ⟨hjNot, hGt⟩
    · refine Or.inr ⟨hj, ?_⟩
      rintro (hGt | ⟨hEven, hEq, _⟩) <;> omega
    · exact Or.inl ⟨Or.inl hGt, hjNot⟩
  have hCardLe := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisj, ← hF0F1] at hCardLe
  dsimp only [F0, Fd] at hCardLe
  omega

/-- For $n \ge 3$ and every coordinate $j \in \mathrm{Fin}\, n$, `majorityFamily n` has
$\mu_{1/2}$-symmetric difference at least $1 / 8$ from `principalStar j`. -/
theorem majorityFamily_symmDiff_principalStar_ge {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    (1 / 8 : ℝ) ≤ pBiasedMeasure (1 / 2 : ℝ) (majorityFamily n ∆ principalStar j) := by
  classical
  rw [pBiasedMeasure_half, Fintype.card_fin]
  have hCount := two_mul_card_small_symmDiff_majorityFamily hn j
  have hCardLe := symmDiff_majorityFamily_card_lower hn j
  have hNatGe : 2 ^ n ≤
      8 * (Finset.univ.filter (fun A : Finset (Fin n) ↦
        A ∈ majorityFamily n ∆ principalStar j)).card := by
    rcases Nat.lt_or_ge n 4 with hLt4 | hGe4
    · have hn3 : n = 3 := by omega
      subst hn3
      have hC3 : Nat.choose (2 * (3 / 2)) (3 / 2) = 2 := by decide
      have hPow22 : 2 ^ (3 - 1) = 4 := by decide
      have hPow23 : 2 ^ 3 = 8 := by decide
      rw [hC3, hPow22] at hCount
      rw [hPow23]
      omega
    · have hk2 : 2 ≤ n / 2 := by omega
      have hChoose := eight_mul_choose_two_mul_le (n / 2) hk2
      have hPowLe : 2 ^ (2 * (n / 2)) ≤ 2 ^ n :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hPowSplit : 2 ^ n = 2 * 2 ^ (n - 1) := by
        calc
          2 ^ n = 2 ^ ((n - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (n - 1) := pow_succ' 2 (n - 1)
      omega
  have hRealGe : (2 : ℝ) ^ n ≤
      8 * ((Finset.univ.filter (fun A : Finset (Fin n) ↦
        A ∈ majorityFamily n ∆ principalStar j)).card : ℝ) := by
    exact_mod_cast hNatGe
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ (by norm_num) hPowPos]
  linarith

/-- For odd $n \ge 3$ and every coordinate $j \in \mathrm{Fin}\, n$, `majorityFamily n` has
$\mu_{1/2}$-symmetric difference at least $1 / 4$ from `principalStar j`. -/
theorem majorityFamily_symmDiff_principalStar_ge_of_odd {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n)
    (j : Fin n) :
    (1 / 4 : ℝ) ≤ pBiasedMeasure (1 / 2 : ℝ) (majorityFamily n ∆ principalStar j) := by
  classical
  rw [pBiasedMeasure_half, Fintype.card_fin]
  have hCount := two_mul_card_small_symmDiff_majorityFamily hn j
  have hCardLe := symmDiff_majorityFamily_card_lower hn j
  have hNatGe : 2 ^ n ≤
      4 * (Finset.univ.filter (fun A : Finset (Fin n) ↦
        A ∈ majorityFamily n ∆ principalStar j)).card := by
    rcases Nat.lt_or_ge n 4 with hLt4 | hGe4
    · have hn3 : n = 3 := by omega
      subst hn3
      have hC3 : Nat.choose (2 * (3 / 2)) (3 / 2) = 2 := by decide
      have hPow22 : 2 ^ (3 - 1) = 4 := by decide
      have hPow23 : 2 ^ 3 = 8 := by decide
      rw [hC3, hPow22] at hCount
      rw [hPow23]
      omega
    · obtain ⟨k, hkEq⟩ := hOdd
      have hk2 : 2 ≤ k := by omega
      have hnDiv : n / 2 = k := by omega
      have hChoose := eight_mul_choose_two_mul_le k hk2
      have hChoose4 : 4 * Nat.choose (2 * k) k ≤ 2 ^ n := by
        rw [hkEq, pow_add, pow_one]
        omega
      have hPow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        calc
          2 ^ n = 2 ^ ((n - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (n - 1) := pow_succ' 2 (n - 1)
      rw [hnDiv] at hCount
      omega
  have hRealGe : (2 : ℝ) ^ n ≤
      4 * ((Finset.univ.filter (fun A : Finset (Fin n) ↦
        A ∈ majorityFamily n ∆ principalStar j)).card : ℝ) := by
    exact_mod_cast hNatGe
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ (by norm_num) hPowPos]
  linarith

/-- For every $n \ge 3$ and every $j \in \mathrm{Fin}\, n$, `majorityFamily n` is not a
principal star. -/
theorem majorityFamily_ne_principalStar {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    majorityFamily n ≠ principalStar j := by
  intro hEq
  have hGe := majorityFamily_symmDiff_principalStar_ge hn j
  rw [hEq, symmDiff_self, Set.bot_eq_empty, pBiasedMeasure_empty] at hGe
  norm_num at hGe

/-! ### 5. Deletion Linear-$\varepsilon$ Sharpness Family -/

/-- The deletion star family $\mathcal{T}_j := \mathcal{S}_j \setminus \{\{j\}\}$ showing
that the linear dependence on $\varepsilon$ in `prod_pBiasedMeasure_stability` is best
possible. -/
def deletionStarFamily {X : Type*} (j : X) : Set (Finset X) :=
  principalStar j \ {{j}}

/-- Definitional unfolding of `deletionStarFamily`. -/
theorem deletionStarFamily_def {X : Type*} (j : X) :
    deletionStarFamily j = principalStar j \ {{j}} := by rfl

/-- Membership characterization for `deletionStarFamily`. -/
@[simp, grind =]
theorem mem_deletionStarFamily_iff {X : Type*} {j : X} {A : Finset X} :
    A ∈ deletionStarFamily j ↔ j ∈ A ∧ A ≠ {j} := by
  rw [deletionStarFamily_def, Set.mem_sdiff, mem_principalStar_iff, Set.mem_singleton_iff]

/-- Every deletion star family is contained in the corresponding principal star. -/
theorem deletionStarFamily_subset_principalStar {X : Type*} (j : X) :
    deletionStarFamily j ⊆ principalStar j := Set.sdiff_subset

/-- Every deletion star family is upward closed. -/
theorem isUpperSet_deletionStarFamily {X : Type*} (j : X) :
    IsUpperSet (deletionStarFamily j) := by
  intro A B hAB hA
  rw [mem_deletionStarFamily_iff] at hA ⊢
  refine ⟨hAB hA.1, fun hB ↦ hA.2 ?_⟩
  subst hB
  exact (Finset.subset_singleton_iff.mp hAB).resolve_left
    (Finset.ne_empty_of_mem hA.1)

/-- Replacing one coordinate of the constant $1$-star tuple by `deletionStarFamily j` yields
an $r$-cross-intersecting tuple. -/
theorem isCrossIntersectingTuple_deletionStar {X : Type*} {r : ℕ} (j : X) :
    Set.IsCrossIntersectingTuple
      (fun i : Fin r ↦ if i.val = 0 then deletionStarFamily j else principalStar j) := by
  refine (isCrossIntersectingTuple_const_principalStar j).mono fun i ↦ ?_
  split_ifs
  · exact deletionStarFamily_subset_principalStar j
  · exact Set.Subset.rfl

/-- Exact symmetric-difference distance
$\mu_p(\mathcal{T}_j \Delta \mathcal{S}_j) = p (1 - p)^{|X| - 1}$. -/
theorem pBiasedMeasure_symmDiff_deletionStar_principalStar {X : Type*} [Fintype X]
    (p : ℝ) (j : X) :
    pBiasedMeasure p (deletionStarFamily j ∆ principalStar j) =
      p * (1 - p) ^ (Fintype.card X - 1) := by
  have hEq : deletionStarFamily j ∆ principalStar j = ({{j}} : Set (Finset X)) := by
    ext A
    simp only [Set.mem_symmDiff, mem_deletionStarFamily_iff, mem_principalStar_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨_, hNe⟩ | ⟨hj, hNot⟩)
      · exact False.elim (hNe (by tauto))
      · by_contra hNe
        exact hNot ⟨hj, hNe⟩
    · intro hEqA
      subst hEqA
      exact Or.inr ⟨Finset.mem_singleton_self j, fun ⟨_, hNe⟩ ↦ hNe rfl⟩
  rw [hEq, pBiasedMeasure_singleton, pBiasedWeight_def, Finset.card_singleton, pow_one]

/-- Exact $p$-biased measure
$\mu_p(\mathcal{T}_j) = p (1 - (1 - p)^{|X| - 1})$. -/
theorem pBiasedMeasure_deletionStar {X : Type*} [Fintype X] (p : ℝ) (j : X) :
    pBiasedMeasure p (deletionStarFamily j) =
      p * (1 - (1 - p) ^ (Fintype.card X - 1)) := by
  have hSub : ({({j} : Finset X)} : Set (Finset X)) ⊆ principalStar j := by
    intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    simp [mem_principalStar_iff]
  rw [deletionStarFamily_def, pBiasedMeasure_diff_of_subset p hSub,
    pBiasedMeasure_principalStar, pBiasedMeasure_singleton, pBiasedWeight_def,
    Finset.card_singleton, pow_one]
  ring

/-- Exact $p$-biased product
$\prod_{i=1}^r \mu_p(\mathcal{F}_i) = (1 - (1 - p)^{|X| - 1})\, p^r$
for $\mathcal{F}_0 = \mathcal{T}_j$ and $\mathcal{F}_i = \mathcal{S}_j$ ($i \ne 0$). -/
theorem prod_pBiasedMeasure_deletionStar {X : Type*} [Fintype X] {r : ℕ} (hr : 1 ≤ r)
    (p : ℝ) (j : X) :
    (∏ i : Fin r,
        pBiasedMeasure p (if i.val = 0 then deletionStarFamily j else principalStar j)) =
      (1 - (1 - p) ^ (Fintype.card X - 1)) * p ^ r := by
  let i0 : Fin r := ⟨0, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have hi0 : pBiasedMeasure p
      (if i0.val = 0 then deletionStarFamily j else principalStar j) =
      p * (1 - (1 - p) ^ (Fintype.card X - 1)) := by
    simp [i0, pBiasedMeasure_deletionStar]
  have hRest : (∏ i ∈ Finset.univ.erase i0,
      pBiasedMeasure p (if i.val = 0 then deletionStarFamily j else principalStar j)) =
      p ^ (r - 1) := by
    have hCon : ∀ i ∈ Finset.univ.erase i0,
        pBiasedMeasure p (if i.val = 0 then deletionStarFamily j else principalStar j) = p := by
      intro i hi
      have hNe : i.val ≠ 0 := fun hVal ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext hVal)
      simp [hNe, pBiasedMeasure_principalStar]
    rw [Finset.prod_congr rfl hCon, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  rw [hi0, hRest]
  have hrEq : r = (r - 1) + 1 := by omega
  conv_rhs => rw [hrEq, pow_succ']
  ring

end Papers.arxiv_2606_15618
