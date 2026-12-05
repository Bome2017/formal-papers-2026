module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13864.DivisorFunctions
public import Papers.arxiv_2610_13864.SumSystems

/-!
# Iterated Block Factorizations of Minkowski Sum Systems

This module establishes the bijection between $m$-part Minkowski sum systems and pairs consisting
of a non-trivial ordered factorization of $n$ and an adjacent-distinct index map, decomposing
`unconstrainedSumSystems` and `sumSystems` into non-trivial divisor counts, under standard Lean
axioms (`arXiv:2610.13864v1`, Section 1).

## Main declarations

* `adjacentMaps`, `adjacentSurjections`: finite sets of adjacent-distinct maps and surjective
  adjacent-distinct maps $\mathrm{Fin}\,L \to \mathrm{Fin}\,m$.
* `card_unconstrainedSumSystems_eq_sum`, `card_sumSystems_eq_sum_adjacentSurjections`: exact
  decompositions of unconstrained and non-trivial $m$-part sum-system counts over non-trivial
  divisor functions $c_L(n)$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 1:
  `adjacentMaps`, `adjacentSurjections`, `card_unconstrainedSumSystems_eq_sum`,
  `card_sumSystems_eq_sum_adjacentSurjections`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Nat
open scoped Pointwise

private lemma image_add_product (U V : Finset ℕ) :
    (U ×ˢ V).image (fun p ↦ p.1 + p.2) = U + V := by
  ext x
  rw [Finset.mem_image, Finset.mem_add]
  simp only [Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩

private lemma injOn_add_range_mul_image {g : ℕ} (S : Finset ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2) ↑(Finset.range g ×ˢ S.image (g * ·)) := by
  rintro ⟨r₁, w₁⟩ hp₁ ⟨r₂, w₂⟩ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
  simp only [Finset.mem_range, Finset.mem_image] at hp₁ hp₂
  obtain ⟨hr₁, q₁, -, rfl⟩ := hp₁
  obtain ⟨hr₂, q₂, -, rfl⟩ := hp₂
  dsimp only at heq
  have hmod : (r₁ + g * q₁) % g = (r₂ + g * q₂) % g := congrArg (· % g) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
  subst hmod
  exact Prod.ext rfl (add_left_cancel heq)

private lemma zero_mem_right_of_sum_eq_range {n : ℕ} (hn : 1 ≤ n) {U V : Finset ℕ}
    (hsum : U + V = Finset.range n) : 0 ∈ V := by
  have h0 : 0 ∈ U + V := by rw [hsum, Finset.mem_range]; omega
  obtain ⟨u, _, v, hv, huv⟩ := Finset.mem_add.mp h0
  exact (show v = 0 by omega) ▸ hv

/-! ### Adjacent maps, adjacent surjections, and iterated sum-system construction -/

section IteratedFactorization

/-- The finite set of adjacent-distinct maps $u : \mathrm{Fin}\,L \to \mathrm{Fin}\,m$, satisfying
$u(r) \neq u(r + 1)$ for all $r + 1 < L$. -/
def adjacentMaps (L m : ℕ) : Finset (Fin L → Fin m) :=
  Finset.univ.filter fun u ↦ ∀ r : Fin (L - 1),
    u ⟨r.1, by omega⟩ ≠ u ⟨r.1 + 1, by omega⟩

/-- Definitional unfolding of `adjacentMaps`. -/
theorem adjacentMaps_def (L m : ℕ) :
    adjacentMaps L m =
      Finset.univ.filter fun u ↦ ∀ r : Fin (L - 1),
        u ⟨r.1, by omega⟩ ≠ u ⟨r.1 + 1, by omega⟩ := by rfl

@[simp, grind =]
theorem mem_adjacentMaps_iff {L m : ℕ} {u : Fin L → Fin m} :
    u ∈ adjacentMaps L m ↔
      ∀ (r : ℕ) (hr : r + 1 < L), u ⟨r, by omega⟩ ≠ u ⟨r + 1, hr⟩ := by
  rw [adjacentMaps_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact ⟨fun h r hr ↦ h ⟨r, by omega⟩, fun h ⟨r, hr⟩ ↦ h r (by omega)⟩

/-- The finite set of surjective adjacent-distinct maps
$u : \mathrm{Fin}\,L \to \mathrm{Fin}\,m$. -/
def adjacentSurjections (L m : ℕ) : Finset (Fin L → Fin m) :=
  (adjacentMaps L m).filter Function.Surjective

/-- Definitional unfolding of `adjacentSurjections`. -/
theorem adjacentSurjections_def (L m : ℕ) :
    adjacentSurjections L m = (adjacentMaps L m).filter Function.Surjective := by rfl

@[simp, grind =]
theorem mem_adjacentSurjections_iff {L m : ℕ} {u : Fin L → Fin m} :
    u ∈ adjacentSurjections L m ↔
      (∀ (r : ℕ) (hr : r + 1 < L), u ⟨r, by omega⟩ ≠ u ⟨r + 1, hr⟩) ∧ Function.Surjective u := by
  rw [adjacentSurjections_def, Finset.mem_filter, mem_adjacentMaps_iff]

private def expandStep {m : ℕ} (g : ℕ) (idx : Fin m) (B : Fin m → Finset ℕ) : Fin m → Finset ℕ :=
  fun j ↦ if j = idx then Finset.range g + (B j).image (g * ·) else (B j).image (g * ·)

private def buildSumSystem {m : ℕ} : ∀ L : ℕ, (Fin L → ℕ) → (Fin L → Fin m) → (Fin m → Finset ℕ)
  | 0, _, _ => fun _ ↦ {0}
  | L + 1, f, u => expandStep (f 0) (u 0) (buildSumSystem L (Fin.tail f) (Fin.tail u))

private lemma image_mul_sum_finset {m : ℕ} (g : ℕ) (B : Fin m → Finset ℕ) :
    (∑ j, (B j).image (g * ·)) = (∑ j, B j).image (g * ·) := by
  ext x
  rw [mem_sum_finset_iff, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hex : ∀ j, ∃ b ∈ B j, g * b = a j := fun j ↦ Finset.mem_image.mp (ha j)
    refine ⟨∑ j, (hex j).choose, (mem_sum_finset_iff B _).mpr
      ⟨fun j ↦ (hex j).choose, fun j ↦ (hex j).choose_spec.1, rfl⟩, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (hex j).choose_spec.2
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (mem_sum_finset_iff B y).mp hy
    exact ⟨fun j ↦ g * b j, fun j ↦ Finset.mem_image_of_mem _ (hb j), (Finset.mul_sum _ _ _).symm⟩

private lemma range_add_image_mul_range {g n' : ℕ} (hg : 1 ≤ g) :
    Finset.range g + (Finset.range n').image (g * ·) = Finset.range (g * n') := by
  ext x
  rw [Finset.mem_add, Finset.mem_range]
  simp only [Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, _, ⟨q, hq, rfl⟩, rfl⟩
    have : g * q + g ≤ g * n' := by
      calc g * q + g = g * (q + 1) := by ring
        _ ≤ g * n' := Nat.mul_le_mul_left g (by omega)
    omega
  · intro hx
    refine ⟨x % g, Nat.mod_lt x (by omega), g * (x / g), ⟨x / g, ?_, rfl⟩, ?_⟩
    · exact (Nat.mul_lt_mul_left (by omega)).mp (lt_of_le_of_lt (Nat.mul_div_le x g) hx)
    · linarith [Nat.div_add_mod x g]

private lemma card_expandStep {m g : ℕ} (hg : 1 ≤ g) (idx : Fin m)
    (B : Fin m → Finset ℕ) (j : Fin m) :
    #(expandStep g idx B j) = if j = idx then g * #(B j) else #(B j) := by
  have hinj_mul : Function.Injective (g * ·) := mul_right_injective₀ (by omega)
  dsimp only [expandStep]
  split_ifs with hj
  · rw [← image_add_product, Finset.card_image_of_injOn (injOn_add_range_mul_image (B j)),
      Finset.card_product, Finset.card_range, Finset.card_image_of_injective _ hinj_mul]
  · exact Finset.card_image_of_injective _ hinj_mul

private lemma isUnconstrainedSumSystem_expandStep {m g n' : ℕ} (hg : 1 ≤ g) (idx : Fin m)
    {B : Fin m → Finset ℕ} (hB : IsUnconstrainedSumSystem m n' B) :
    IsUnconstrainedSumSystem m (g * n') (expandStep g idx B) := by
  rw [isUnconstrainedSumSystem_iff] at hB ⊢
  refine ⟨?_, ?_⟩
  · have hsplit : (∑ j, expandStep g idx B j) =
        Finset.range g + ∑ j, (B j).image (g * ·) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
        ← Finset.add_sum_erase _ (fun j ↦ (B j).image (g * ·)) (Finset.mem_univ idx)]
      have heq_erase : ∑ j ∈ Finset.univ.erase idx, expandStep g idx B j =
          ∑ j ∈ Finset.univ.erase idx, (B j).image (g * ·) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [expandStep, Finset.ne_of_mem_erase hj]
      rw [heq_erase]
      simp only [expandStep, ↓reduceIte, add_assoc]
    rw [hsplit, image_mul_sum_finset, hB.1, range_add_image_mul_range hg]
  · simp_rw [card_expandStep hg idx B]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
    have heq_prod : (∏ j ∈ Finset.univ.erase idx,
        if j = idx then g * #(B j) else #(B j)) = ∏ j ∈ Finset.univ.erase idx, #(B j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [ite_eq_left rfl, heq_prod, mul_assoc,
      Finset.mul_prod_erase _ (fun j ↦ #(B j)) (Finset.mem_univ idx), hB.2]

private lemma buildSumSystem_spec {m L : ℕ} (f : Fin L → ℕ) (hf : ∀ r, 2 ≤ f r)
    (u : Fin L → Fin m) :
    IsUnconstrainedSumSystem m (∏ r, f r) (buildSumSystem L f u) ∧
      (∀ j, 2 ≤ #(buildSumSystem L f u j) ↔ j ∈ Set.range u) ∧
      (∀ hL : 0 < L, ∀ j, 1 ∈ buildSumSystem L f u j ↔ j = u ⟨0, hL⟩) := by
  induction L with
  | zero =>
    refine ⟨?_, fun j ↦ ?_, fun hL ↦ absurd hL (Nat.not_lt_zero 0)⟩
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, buildSumSystem]
      exact isUnconstrainedSumSystem_one_iff.mpr rfl
    · simp [buildSumSystem]
  | succ L ih =>
    have hf0 : 2 ≤ f 0 := hf 0
    obtain ⟨hB, hcardB, -⟩ := ih (Fin.tail f) (fun r ↦ hf r.succ) (Fin.tail u)
    have hn_tail : 1 ≤ ∏ r : Fin L, Fin.tail f r :=
      Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
        change f r.succ ≠ 0; have := hf r.succ; omega
    have hprod : ∏ r, f r = f 0 * ∏ r, Fin.tail f r := Fin.prod_univ_succ f
    refine ⟨hprod ▸ isUnconstrainedSumSystem_expandStep (by omega) (u 0) hB, fun j ↦ ?_,
      fun _ j ↦ ?_⟩
    · simp only [buildSumSystem]
      rw [card_expandStep (by omega) (u 0) _ j]
      have hposB : 1 ≤ #(buildSumSystem L (Fin.tail f) (Fin.tail u) j) :=
        Finset.card_pos.mpr ⟨0, zero_mem_of_isUnconstrainedSumSystem hn_tail hB j⟩
      split_ifs with hj
      · subst hj
        exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ by nlinarith⟩
      · rw [hcardB j]
        refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.succ, hr⟩, fun ⟨r, hr⟩ ↦ ?_⟩
        cases r using Fin.cases with
        | zero => exact absurd hr.symm hj
        | succ r' => exact ⟨r', hr⟩
    · simp only [buildSumSystem, expandStep]
      split_ifs with hj
      · subst hj
        refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
        have h0B : 0 ∈ buildSumSystem L (Fin.tail f) (Fin.tail u) (u 0) :=
          zero_mem_of_isUnconstrainedSumSystem hn_tail hB (u 0)
        have h0img : 0 ∈ (buildSumSystem L (Fin.tail f) (Fin.tail u) (u 0)).image (f 0 * ·) :=
          Finset.mem_image.mpr ⟨0, h0B, mul_zero _⟩
        simpa using Finset.add_mem_add (Finset.mem_range.mpr (by omega : 1 < f 0)) h0img
      · refine ⟨fun hmem ↦ ?_, fun hEq ↦ absurd hEq hj⟩
        rw [Finset.mem_image] at hmem
        obtain ⟨x, -, hmul⟩ := hmem
        have : f 0 ≤ 1 := Nat.le_of_dvd (by omega) ⟨x, hmul.symm⟩
        omega

private lemma unique_one_mem_of_isUnconstrainedSumSystem {m n : ℕ} (hn : 2 ≤ n)
    {A : Fin m → Finset ℕ} (hA : IsUnconstrainedSumSystem m n A) :
    ∃! j : Fin m, 1 ∈ A j := by
  obtain ⟨_, huniq⟩ := isUnconstrainedSumSystem_iff_unique_repr.mp hA
  obtain ⟨a, ⟨ha_mem, ha_sum⟩, ha_uniq⟩ := huniq 1 (by omega)
  have hex : ∃ j, a j ≠ 0 := by
    by_contra! hall
    simp [hall] at ha_sum
  obtain ⟨j₀, hj₀⟩ := hex
  have ha_eq : ∀ j, a j = if j = j₀ then 1 else 0 := fun j ↦ by
    rcases eq_or_ne j j₀ with rfl | hne
    · rw [ite_eq_left rfl]
      have hle : a j ≤ 1 := by
        have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i)) (Finset.mem_univ j)
        omega
      omega
    · rw [ite_eq_right hne]
      by_contra hj_ne
      have hpair : a j₀ + a j ≤ ∑ i, a i := by
        rw [← Finset.sum_pair hne.symm]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
  refine ⟨j₀, ?_, fun j₁ hj₁ ↦ ?_⟩
  · have := ha_mem j₀
    simpa [ha_eq j₀] using this
  · have h0 : ∀ i, 0 ∈ A i := zero_mem_of_isUnconstrainedSumSystem (by omega) hA
    let b : Fin m → ℕ := fun i ↦ if i = j₁ then 1 else 0
    have hb_mem : ∀ i, b i ∈ A i := fun i ↦ by
      rcases eq_or_ne i j₁ with rfl | hne <;> simp [b, *]
    have hb_sum : ∑ i, b i = 1 := by simp [b]
    have hba : b = a := ha_uniq b ⟨hb_mem, hb_sum⟩
    have hb_j₁ : 1 = a j₁ := by simpa [b] using congrFun hba j₁
    rw [ha_eq j₁] at hb_j₁
    split_ifs at hb_j₁ with h
    exact h

private lemma card_sum_finset_le_prod {ι : Type*} (s : Finset ι)
    (A : ι → Finset ℕ) : #(∑ j ∈ s, A j) ≤ ∏ j ∈ s, #(A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← image_add_product]
    exact Finset.card_image_le.trans
      (by rw [Finset.card_product]; exact Nat.mul_le_mul_left _ ih)

private lemma mem_finsetSum_iff {ι : Type*} (s : Finset ι)
    (A : ι → Finset ℕ) (x : ℕ) :
    x ∈ ∑ j ∈ s, A j ↔ ∃ a : ι → ℕ, (∀ j ∈ s, a j ∈ A j) ∧ ∑ j ∈ s, a j = x := by
  classical
  rw [← Finset.mem_coe, Finset.coe_sum, Set.mem_finsetSum]
  simp only [Finset.mem_coe, exists_prop]

private lemma peel_step_of_isUnconstrainedSumSystem {m n : ℕ} (hn : 2 ≤ n)
    {A : Fin m → Finset ℕ} (hA : IsUnconstrainedSumSystem m n A) :
    ∃ (idx : Fin m) (g : ℕ) (B : Fin m → Finset ℕ),
      1 ∈ A idx ∧ 2 ≤ g ∧ g ∣ n ∧
      IsUnconstrainedSumSystem m (n / g) B ∧
      1 ∉ B idx ∧ A = expandStep g idx B := by
  obtain ⟨idx, h1_idx, _⟩ := unique_one_mem_of_isUnconstrainedSumSystem hn hA
  have h0A : ∀ j, 0 ∈ A j := zero_mem_of_isUnconstrainedSumSystem (by omega) hA
  rw [isUnconstrainedSumSystem_iff] at hA
  set U : Finset ℕ := A idx
  set V : Finset ℕ := ∑ j ∈ Finset.univ.erase idx, A j
  have hUV_sum : U + V = Finset.range n := by
    rw [← hA.1]; exact Finset.add_sum_erase Finset.univ A (Finset.mem_univ idx)
  have hU_pos : 0 < #U := Finset.card_pos.mpr ⟨0, h0A idx⟩
  have hUV_le : #U * #V ≤ n := by
    calc #U * #V ≤ #U * ∏ j ∈ Finset.univ.erase idx, #(A j) :=
          Nat.mul_le_mul_left #U (card_sum_finset_le_prod _ A)
      _ = ∏ j, #(A j) := Finset.mul_prod_erase _ (fun j ↦ #(A j)) (Finset.mem_univ idx)
      _ = n := hA.2
  have hUV_ge : n ≤ #U * #V := by
    rw [← Finset.card_range n, ← hUV_sum, ← image_add_product, ← Finset.card_product]
    exact Finset.card_image_le
  have hUV_card : #U * #V = n := le_antisymm hUV_le hUV_ge
  have hprod_erase_eq : ∏ j ∈ Finset.univ.erase idx, #(A j) = #V := by
    refine Nat.eq_of_mul_eq_mul_left hU_pos ?_
    rw [Finset.mul_prod_erase _ (fun j ↦ #(A j)) (Finset.mem_univ idx), hA.2, hUV_card]
  rcases le_or_gt 2 #V with hV2 | hV_lt2
  · obtain ⟨g, hg2, -, hdvd_n, hdvd_V, -, hU_eq, hcard_U, hcard_V', h1_notMem_U',
      hsum', hcard_prod'⟩ := exists_block_division_of_sum_eq_range hUV_sum hUV_card h1_idx hV2
    have hg_pos : 0 < g := by omega
    have hdvd_A : ∀ j ≠ idx, ∀ x ∈ A j, g ∣ x := fun j hj x hx ↦ by
      refine hdvd_V x ((mem_finsetSum_iff _ A x).mpr ⟨fun i ↦ if i = j then x else 0,
        fun i _ ↦ ?_, by simp [Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩]⟩)
      rcases eq_or_ne i j with rfl | hne
      · simpa using hx
      · simpa [hne] using h0A i
    set U' : Finset ℕ := (U.filter (g ∣ ·)).image (· / g)
    set V' : Finset ℕ := V.image (· / g)
    let B : Fin m → Finset ℕ := fun j ↦ if j = idx then U' else (A j).image (· / g)
    have hAj_eq : ∀ j ≠ idx, A j = (B j).image (g * ·) := fun j hj ↦ by
      ext x; simp only [B, hj, ↓reduceIte, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨x / g, ⟨x, hx, rfl⟩, Nat.mul_div_cancel' (hdvd_A j hj x hx)⟩,
        by rintro ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩; rwa [Nat.mul_div_cancel' (hdvd_A j hj x₀ hx₀)]⟩
    have hBj_card : ∀ j ≠ idx, #(B j) = #(A j) := fun j hj ↦ by
      rw [hAj_eq j hj]
      exact (Finset.card_image_of_injective _ (mul_right_injective₀ (by omega))).symm
    have hV'_eq : ∑ j ∈ Finset.univ.erase idx, B j = V' := by
      ext y; rw [mem_finsetSum_iff]; simp only [V', Finset.mem_image]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hex : ∀ j ∈ Finset.univ.erase idx, ∃ x ∈ A j, x / g = b j := fun j hj ↦ by
          simpa only [B, Finset.ne_of_mem_erase hj, ↓reduceIte, Finset.mem_image] using hb j hj
        let a : Fin m → ℕ := fun j ↦ if hj : j ∈ Finset.univ.erase idx then (hex j hj).choose else 0
        have ha_eq : ∀ j (hj : j ∈ Finset.univ.erase idx), a j = (hex j hj).choose :=
          fun _ hj ↦ dite_eq_left hj
        have ha_mem : ∀ j ∈ Finset.univ.erase idx, a j ∈ A j := fun j hj ↦
          (ha_eq j hj).symm ▸ (hex j hj).choose_spec.1
        have ha_dvd : ∀ j ∈ Finset.univ.erase idx, g ∣ a j := fun j hj ↦
          hdvd_A j (Finset.ne_of_mem_erase hj) (a j) (ha_mem j hj)
        refine ⟨∑ j ∈ Finset.univ.erase idx, a j,
          (mem_finsetSum_iff _ A _).mpr ⟨a, ha_mem, rfl⟩, Nat.eq_of_mul_eq_mul_left hg_pos ?_⟩
        rw [Nat.mul_div_cancel' (Finset.dvd_sum ha_dvd), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hdiv_eq : a j / g = b j := (ha_eq j hj).symm ▸ (hex j hj).choose_spec.2
        rw [← hdiv_eq, Nat.mul_div_cancel' (ha_dvd j hj)]
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨a, ha, rfl⟩ := (mem_finsetSum_iff _ A v).mp hv
        refine ⟨fun j ↦ a j / g, fun j hj ↦ ?_, Nat.eq_of_mul_eq_mul_left hg_pos ?_⟩
        · simp only [B, Finset.ne_of_mem_erase hj, ↓reduceIte, Finset.mem_image]
          exact ⟨a j, ha j hj, rfl⟩
        · have ha_dvd : ∀ j ∈ Finset.univ.erase idx, g ∣ a j := fun j hj ↦
            hdvd_A j (Finset.ne_of_mem_erase hj) (a j) (ha j hj)
          rw [Finset.mul_sum, Nat.mul_div_cancel' (Finset.dvd_sum ha_dvd)]
          exact Finset.sum_congr rfl fun j hj ↦ Nat.mul_div_cancel' (ha_dvd j hj)
    have hB_sys : IsUnconstrainedSumSystem m (n / g) B := by
      rw [isUnconstrainedSumSystem_iff]
      refine ⟨?_, ?_⟩
      · rw [← Finset.add_sum_erase _ B (Finset.mem_univ idx)]
        simp only [B, ↓reduceIte, hV'_eq, hsum']
      · rw [← Finset.mul_prod_erase _ (fun j ↦ #(B j)) (Finset.mem_univ idx)]
        have hprod_B : ∏ j ∈ Finset.univ.erase idx, #(B j) = #V' := by
          rw [Finset.prod_congr rfl fun j hj ↦ hBj_card j (Finset.ne_of_mem_erase hj),
            hprod_erase_eq, hcard_V']
        simpa [B, hprod_B] using hcard_prod'
    refine ⟨idx, g, B, h1_idx, hg2, hdvd_n, hB_sys, by simpa [B] using h1_notMem_U', ?_⟩
    funext j; dsimp only [expandStep]
    split_ifs with hj
    · subst hj; simpa [B] using hU_eq
    · exact hAj_eq j hj
  · have h0V : 0 ∈ V := zero_mem_right_of_sum_eq_range (by omega) hUV_sum
    have hV_pos : 0 < #V := Finset.card_pos.mpr ⟨0, h0V⟩
    have hV_eq_zero : V = {0} := by
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show #V = 1 by omega)
      exact (Finset.mem_singleton.mp (hy ▸ h0V)) ▸ hy
    have hU_eq_range : U = Finset.range n := by
      ext x
      have hx : x ∈ U + V ↔ x ∈ U := by rw [hV_eq_zero, Finset.mem_add]; simp
      rw [← hx, hUV_sum]
    have hAj_zero : ∀ j ≠ idx, A j = {0} := fun j hj ↦ by
      ext x; simp only [Finset.mem_singleton]
      refine ⟨fun hx ↦ Finset.mem_singleton.mp (hV_eq_zero ▸ ?_), fun hx ↦ hx ▸ h0A j⟩
      rw [mem_finsetSum_iff]
      refine ⟨fun i ↦ if i = j then x else 0, fun i _ ↦ ?_,
        by simp [Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩]⟩
      rcases eq_or_ne i j with rfl | hne
      · simpa using hx
      · simpa [hne] using h0A i
    refine ⟨idx, n, fun _ ↦ {0}, h1_idx, hn, dvd_rfl, ?_, by simp, ?_⟩
    · rw [Nat.div_self (by omega)]; exact isUnconstrainedSumSystem_one_iff.mpr rfl
    · funext j; dsimp only [expandStep]
      split_ifs with hj
      · subst hj
        have hrhs : Finset.range n + ({0} : Finset ℕ).image (n * ·) = Finset.range n := by
          ext y; rw [Finset.mem_add]; simp
        exact hU_eq_range.trans hrhs.symm
      · exact (hAj_zero j hj).trans (by simp : ({0} : Finset ℕ).image (n * ·) = {0}).symm

private lemma expandStep_inj {m : ℕ} {g₁ g₂ : ℕ} (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂)
    {idx₁ idx₂ : Fin m} {B₁ B₂ : Fin m → Finset ℕ}
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hB₁ : IsUnconstrainedSumSystem m n₁ B₁) (hB₂ : IsUnconstrainedSumSystem m n₂ B₂)
    (h1B₁ : 1 ∉ B₁ idx₁) (h1B₂ : 1 ∉ B₂ idx₂)
    (heq : expandStep g₁ idx₁ B₁ = expandStep g₂ idx₂ B₂) :
    idx₁ = idx₂ ∧ g₁ = g₂ ∧ B₁ = B₂ := by
  have h1_left : 1 ∈ expandStep g₁ idx₁ B₁ idx₁ := by
    simp only [expandStep, ↓reduceIte]
    have h0 : 0 ∈ (B₁ idx₁).image (g₁ * ·) :=
      Finset.mem_image.mpr ⟨0, zero_mem_of_isUnconstrainedSumSystem hn₁ hB₁ idx₁, mul_zero _⟩
    simpa using Finset.add_mem_add (Finset.mem_range.mpr (by omega : 1 < g₁)) h0
  have hidx : idx₁ = idx₂ := by
    rw [heq] at h1_left; by_contra hne
    simp only [expandStep, hne, ↓reduceIte, Finset.mem_image] at h1_left
    obtain ⟨x, -, hmul⟩ := h1_left
    have := Nat.le_of_dvd (by omega) ⟨x, hmul.symm⟩; omega
  subst hidx
  have hg_notMem : ∀ (g : ℕ) (B : Fin m → Finset ℕ), 1 ∉ B idx₁ →
      g ∉ expandStep g idx₁ B idx₁ := by
    intro g B h1B hmem
    simp only [expandStep, ↓reduceIte, Finset.mem_add, Finset.mem_range, Finset.mem_image] at hmem
    obtain ⟨r, hr, _, ⟨q, hq, rfl⟩, heq_g⟩ := hmem
    rcases eq_or_ne q 0 with rfl | hq0
    · omega
    · rcases eq_or_ne q 1 with rfl | hq1
      · exact h1B hq
      · have : 2 * g ≤ g * q := by rw [mul_comm 2 g]; exact Nat.mul_le_mul_left g (by omega)
        omega
  have hg_eq : g₁ = g₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hg₁_in : g₁ ∈ expandStep g₂ idx₁ B₂ idx₁ := by
        simp only [expandStep, ↓reduceIte]
        have h0 : 0 ∈ (B₂ idx₁).image (g₂ * ·) :=
          Finset.mem_image.mpr ⟨0, zero_mem_of_isUnconstrainedSumSystem hn₂ hB₂ idx₁, mul_zero _⟩
        simpa using Finset.add_mem_add (Finset.mem_range.mpr hlt) h0
      exact hg_notMem g₁ B₁ h1B₁ (heq ▸ hg₁_in)
    · have hg₂_in : g₂ ∈ expandStep g₁ idx₁ B₁ idx₁ := by
        simp only [expandStep, ↓reduceIte]
        have h0 : 0 ∈ (B₁ idx₁).image (g₁ * ·) :=
          Finset.mem_image.mpr ⟨0, zero_mem_of_isUnconstrainedSumSystem hn₁ hB₁ idx₁, mul_zero _⟩
        simpa using Finset.add_mem_add (Finset.mem_range.mpr hgt) h0
      exact hg_notMem g₂ B₂ h1B₂ (heq.symm ▸ hg₂_in)
  subst hg_eq
  refine ⟨rfl, rfl, ?_⟩
  ext j q
  have hmem_iff : ∀ B : Fin m → Finset ℕ, q ∈ B j ↔ g₁ * q ∈ expandStep g₁ idx₁ B j := fun B ↦ by
    dsimp only [expandStep]
    split_ifs with hj
    · rw [Finset.mem_add]; simp only [Finset.mem_range, Finset.mem_image]
      refine ⟨fun hq ↦ ⟨0, by omega, g₁ * q, ⟨q, hq, rfl⟩, zero_add _⟩, ?_⟩
      rintro ⟨r, hr, _, ⟨q', hq', rfl⟩, heq_q⟩
      have hmod : (r + g₁ * q') % g₁ = (g₁ * q) % g₁ := congrArg (· % g₁) heq_q
      rw [Nat.add_mul_mod_self_left, Nat.mul_mod_right, Nat.mod_eq_of_lt hr] at hmod
      subst hmod; rw [zero_add] at heq_q
      exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g₁) heq_q) ▸ hq'
    · simp only [Finset.mem_image]
      exact ⟨fun hq ↦ ⟨q, hq, rfl⟩,
        fun ⟨q', hq', hmul⟩ ↦ (mul_right_injective₀ (by omega) hmul) ▸ hq'⟩
  rw [hmem_iff B₁, hmem_iff B₂, heq]

private lemma buildSumSystem_notMem_one_of_adjacentMaps {m L : ℕ} {f : Fin (L + 1) → ℕ}
    (hf : ∀ r, 2 ≤ f r) {u : Fin (L + 1) → Fin m} (hu : u ∈ adjacentMaps (L + 1) m) :
    1 ∉ buildSumSystem L (Fin.tail f) (Fin.tail u) (u 0) := by
  cases L with
  | zero => simp [buildSumSystem]
  | succ L' =>
    rw [(buildSumSystem_spec (Fin.tail f) (fun r ↦ hf r.succ) (Fin.tail u)).2.2
      (Nat.succ_pos L') (u 0)]
    exact (mem_adjacentMaps_iff.mp hu) 0 (by omega)

private lemma buildSumSystem_inj {m L₁ L₂ : ℕ} {f₁ : Fin L₁ → ℕ} {f₂ : Fin L₂ → ℕ}
    (hf₁ : ∀ r, 2 ≤ f₁ r) (hf₂ : ∀ r, 2 ≤ f₂ r)
    {u₁ : Fin L₁ → Fin m} {u₂ : Fin L₂ → Fin m}
    (hu₁ : u₁ ∈ adjacentMaps L₁ m) (hu₂ : u₂ ∈ adjacentMaps L₂ m)
    (heq : buildSumSystem L₁ f₁ u₁ = buildSumSystem L₂ f₂ u₂) :
    ∃ hL : L₁ = L₂, hL ▸ f₁ = f₂ ∧ hL ▸ u₁ = u₂ := by
  induction L₁ generalizing L₂ with
  | zero =>
    cases L₂ with
    | zero => exact ⟨rfl, funext fun r ↦ r.elim0, funext fun r ↦ r.elim0⟩
    | succ L₂ =>
      have h1 := ((buildSumSystem_spec f₂ hf₂ u₂).2.2 (Nat.succ_pos L₂) (u₂ 0)).mpr rfl
      rw [← heq] at h1; simp [buildSumSystem] at h1
  | succ L₁ ih =>
    cases L₂ with
    | zero =>
      have h1 := ((buildSumSystem_spec f₁ hf₁ u₁).2.2 (Nat.succ_pos L₁) (u₁ 0)).mpr rfl
      rw [heq] at h1; simp [buildSumSystem] at h1
    | succ L₂ =>
      have hB₁ := (buildSumSystem_spec (Fin.tail f₁) (fun r ↦ hf₁ r.succ) (Fin.tail u₁)).1
      have hB₂ := (buildSumSystem_spec (Fin.tail f₂) (fun r ↦ hf₂ r.succ) (Fin.tail u₂)).1
      have hn₁ : 1 ≤ ∏ r : Fin L₁, Fin.tail f₁ r :=
        Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
          change f₁ r.succ ≠ 0; have := hf₁ r.succ; omega
      have hn₂ : 1 ≤ ∏ r : Fin L₂, Fin.tail f₂ r :=
        Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
          change f₂ r.succ ≠ 0; have := hf₂ r.succ; omega
      obtain ⟨hu0, hf0, hBeq⟩ := expandStep_inj (hf₁ 0) (hf₂ 0) hn₁ hn₂ hB₁ hB₂
        (buildSumSystem_notMem_one_of_adjacentMaps hf₁ hu₁)
        (buildSumSystem_notMem_one_of_adjacentMaps hf₂ hu₂) heq
      have htail_u₁ : Fin.tail u₁ ∈ adjacentMaps L₁ m :=
        mem_adjacentMaps_iff.mpr fun r hr ↦ (mem_adjacentMaps_iff.mp hu₁) (r + 1) (by omega)
      have htail_u₂ : Fin.tail u₂ ∈ adjacentMaps L₂ m :=
        mem_adjacentMaps_iff.mpr fun r hr ↦ (mem_adjacentMaps_iff.mp hu₂) (r + 1) (by omega)
      obtain ⟨rfl, hftail, hutail⟩ :=
        ih (fun r ↦ hf₁ r.succ) (fun r ↦ hf₂ r.succ) htail_u₁ htail_u₂ hBeq
      refine ⟨rfl, funext fun r ↦ ?_, funext fun r ↦ ?_⟩
      · cases r using Fin.cases with
        | zero => exact hf0
        | succ r' => exact congrFun hftail r'
      · cases r using Fin.cases with
        | zero => exact hu0
        | succ r' => exact congrFun hutail r'

private lemma exists_buildSumSystem_of_isUnconstrainedSumSystem {m n : ℕ} (hn : 2 ≤ n)
    {A : Fin m → Finset ℕ} (hA : IsUnconstrainedSumSystem m n A) :
    ∃ (L : ℕ) (f : Fin L → ℕ) (u : Fin L → Fin m),
      1 ≤ L ∧ f ∈ nonTrivialOrderedFactorizations L n ∧
      u ∈ adjacentMaps L m ∧ A = buildSumSystem L f u := by
  refine Nat.strong_induction_on n (fun n ih hn A hA ↦ ?_) hn A hA
  obtain ⟨idx, g, B, -, hg2, hdvd_n, hB_sys, h1_notMem_B, hA_eq⟩ :=
    peel_step_of_isUnconstrainedSumSystem hn hA
  set n' := n / g
  have hn_mul : g * n' = n := Nat.mul_div_cancel' hdvd_n
  have hn'_pos : 1 ≤ n' := by
    rcases eq_or_ne n' 0 with hn'0 | hn'0
    · rw [hn'0, mul_zero] at hn_mul; omega
    · exact Nat.one_le_iff_ne_zero.mpr hn'0
  rcases eq_or_lt_of_le hn'_pos with hn'1 | hn'2
  · have hB_one : B = fun _ ↦ {0} := isUnconstrainedSumSystem_one_iff.mp (hn'1 ▸ hB_sys)
    have hg_eq_n : g = n := by rw [← hn'1, mul_one] at hn_mul; exact hn_mul
    refine ⟨1, fun _ ↦ n, fun _ ↦ idx, le_rfl, ?_, ?_, ?_⟩
    · exact mem_nonTrivialOrderedFactorizations_iff.mpr ⟨by simp, fun _ ↦ hn⟩
    · exact mem_adjacentMaps_iff.mpr fun r hr ↦ by omega
    · simp only [buildSumSystem]; rw [hA_eq, hg_eq_n, hB_one]
  · obtain ⟨L', f', u', hL'1, hf', hu', hB_eq⟩ :=
      ih n' (Nat.div_lt_self (by omega) (by omega)) (by omega) B hB_sys
    rw [mem_nonTrivialOrderedFactorizations_iff] at hf'
    let f : Fin (L' + 1) → ℕ := Fin.cons g f'
    let u : Fin (L' + 1) → Fin m := Fin.cons idx u'
    refine ⟨L' + 1, f, u, by omega, ?_, ?_, ?_⟩
    · rw [mem_nonTrivialOrderedFactorizations_iff]
      refine ⟨by rw [Fin.prod_univ_succ]; simp [f, hf'.1, hn_mul], fun r ↦ ?_⟩
      cases r using Fin.cases with
      | zero => exact hg2
      | succ r' => exact hf'.2 r'
    · rw [mem_adjacentMaps_iff] at hu' ⊢
      intro r hr
      rcases eq_or_ne r 0 with rfl | hr0
      · have h0_cons : u ⟨0, by omega⟩ = idx := by rfl
        have h1_cons : u ⟨1, hr⟩ = u' ⟨0, by omega⟩ := by rfl
        change u ⟨0, _⟩ ≠ u ⟨1, hr⟩
        rw [h0_cons, h1_cons]
        exact fun heq_idx ↦ h1_notMem_B
          (hB_eq ▸ ((buildSumSystem_spec f' hf'.2 u').2.2 (by omega) idx).mpr heq_idx)
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        exact hu' r' (by omega)
    · simp only [buildSumSystem]
      have htf : Fin.tail f = f' := funext fun _ ↦ rfl
      have htu : Fin.tail u = u' := funext fun _ ↦ rfl
      rw [htf, htu]; simpa [f, u, ← hB_eq] using hA_eq

private lemma le_cardFactors_of_mem_nonTrivialOrderedFactorizations {L n : ℕ} {f : Fin L → ℕ}
    (hf : f ∈ nonTrivialOrderedFactorizations L n) :
    L ≤ ArithmeticFunction.cardFactors n := by
  by_contra! hlt
  have hzero := nonTrivialDivisor_eq_zero_of_cardFactors_lt hlt
  rw [nonTrivialDivisor_apply_eq_card, Finset.card_eq_zero] at hzero
  exact Finset.notMem_empty f (hzero ▸ hf)

/-- For $n \ge 2$, unconstrained $m$-part sum systems for $n$ are in explicit finite bijection with
triples $(L, f, u)$ consisting of a length $1 \le L \le \Omega(n)$, a non-trivial ordered
$L$-factorization $f$ of $n$, and an adjacent-distinct map
$u : \mathrm{Fin}\,L \to \mathrm{Fin}\,m$; thus $\#\mathrm{unconstrainedSumSystems}(m, n) =
\sum_{L=1}^{\Omega(n)} \#\mathrm{adjacentMaps}(L, m)\,c_L(n)$. -/
theorem card_unconstrainedSumSystems_eq_sum {m n : ℕ} (hn : 2 ≤ n) :
    #(unconstrainedSumSystems m n) =
      ∑ L ∈ Finset.Icc 1 (ArithmeticFunction.cardFactors n),
        #(adjacentMaps L m) * nonTrivialDivisor L n := by
  let S := (Finset.Icc 1 (ArithmeticFunction.cardFactors n)).sigma
    (fun L ↦ nonTrivialOrderedFactorizations L n ×ˢ adjacentMaps L m)
  have hS_card : #S = ∑ L ∈ Finset.Icc 1 (ArithmeticFunction.cardFactors n),
      #(adjacentMaps L m) * nonTrivialDivisor L n := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.card_product, nonTrivialDivisor_apply_eq_card, mul_comm]
  rw [← hS_card]
  symm
  refine Finset.card_bij (fun x _ ↦ buildSumSystem x.1 x.2.1 x.2.2) ?_ ?_ ?_
  · rintro ⟨L, f, u⟩ hx
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      mem_nonTrivialOrderedFactorizations_iff] at hx
    rw [mem_unconstrainedSumSystems_iff (by omega), ← hx.2.1.1]
    exact (buildSumSystem_spec f hx.2.1.2 u).1
  · rintro ⟨L₁, f₁, u₁⟩ hx₁ ⟨L₂, f₂, u₂⟩ hx₂ heq
    simp only [S, Finset.mem_sigma, Finset.mem_product,
      mem_nonTrivialOrderedFactorizations_iff] at hx₁ hx₂
    obtain ⟨rfl, rfl, rfl⟩ := buildSumSystem_inj hx₁.2.1.2 hx₂.2.1.2 hx₁.2.2 hx₂.2.2 heq
    rfl
  · intro A hA
    rw [mem_unconstrainedSumSystems_iff (by omega)] at hA
    obtain ⟨L, f, u, hL1, hf, hu, rfl⟩ := exists_buildSumSystem_of_isUnconstrainedSumSystem hn hA
    refine ⟨⟨L, f, u⟩, ?_, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product]
    exact ⟨⟨hL1, le_cardFactors_of_mem_nonTrivialOrderedFactorizations hf⟩, hf, hu⟩

/-- **Vaidya–Long–de Bruijn–Lettington–Schmidt structure count**: for $n \ge 2$, non-trivial
$m$-part sum systems for $n$ are in bijection with triples $(L, f, u)$ where
$1 \le L \le \Omega(n)$, $f \in \mathrm{nonTrivialOrderedFactorizations}(L, n)$, and
$u \in \mathrm{adjacentSurjections}(L, m)$; consequently $\#\mathrm{sumSystems}(m, n) =
\sum_{L=1}^{\Omega(n)} \#\mathrm{adjacentSurjections}(L, m)\,c_L(n)$. -/
theorem card_sumSystems_eq_sum_adjacentSurjections (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    #(sumSystems m n) =
      ∑ L ∈ Finset.Icc 1 (ArithmeticFunction.cardFactors n),
        #(adjacentSurjections L m) * nonTrivialDivisor L n := by
  let S := (Finset.Icc 1 (ArithmeticFunction.cardFactors n)).sigma
    (fun L ↦ nonTrivialOrderedFactorizations L n ×ˢ adjacentSurjections L m)
  have hS_card : #S = ∑ L ∈ Finset.Icc 1 (ArithmeticFunction.cardFactors n),
      #(adjacentSurjections L m) * nonTrivialDivisor L n := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.card_product, nonTrivialDivisor_apply_eq_card, mul_comm]
  rw [← hS_card]
  symm
  refine Finset.card_bij (fun x _ ↦ buildSumSystem x.1 x.2.1 x.2.2) ?_ ?_ ?_
  · rintro ⟨L, f, u⟩ hx
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      mem_nonTrivialOrderedFactorizations_iff, adjacentSurjections_def, Finset.mem_filter] at hx
    obtain ⟨_, ⟨hprod, hf2⟩, _, hsurj⟩ := hx
    obtain ⟨hsys, hcard2, -⟩ := buildSumSystem_spec f hf2 u
    rw [mem_sumSystems_iff, isSumSystem_iff, ← isUnconstrainedSumSystem_iff, ← hprod]
    exact ⟨fun j ↦ (hcard2 j).mpr (hsurj j), hsys⟩
  · rintro ⟨L₁, f₁, u₁⟩ hx₁ ⟨L₂, f₂, u₂⟩ hx₂ heq
    simp only [S, Finset.mem_sigma, Finset.mem_product, mem_nonTrivialOrderedFactorizations_iff,
      adjacentSurjections_def, Finset.mem_filter] at hx₁ hx₂
    obtain ⟨rfl, rfl, rfl⟩ := buildSumSystem_inj hx₁.2.1.2 hx₂.2.1.2 hx₁.2.2.1 hx₂.2.2.1 heq; rfl
  · intro A hA
    rw [mem_sumSystems_iff, isSumSystem_iff, ← isUnconstrainedSumSystem_iff] at hA
    obtain ⟨L, f, u, hL1, hf, hu, rfl⟩ := exists_buildSumSystem_of_isUnconstrainedSumSystem hn hA.2
    have hf2 := (mem_nonTrivialOrderedFactorizations_iff.mp hf).2
    refine ⟨⟨L, f, u⟩, ?_, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      adjacentSurjections_def, Finset.mem_filter]
    exact ⟨⟨hL1, le_cardFactors_of_mem_nonTrivialOrderedFactorizations hf⟩, hf, hu,
      fun j ↦ ((buildSumSystem_spec f hf2 u).2.1 j).mp (hA.1 j)⟩

end IteratedFactorization


end Papers.arxiv_2610_13864
