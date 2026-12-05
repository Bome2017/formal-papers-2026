module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Csajbók, Zoltán Lóránt Nagy,
   "Small complete 3-term progression free sets in cyclic groups and vector spaces",
   arXiv:2606.30186, https://arxiv.org/abs/2606.30186. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2606_30186.Defs
public import Papers.arxiv_2606_30186.QuadraticGraph
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete 3-AP-Free Sets in All-Dimension Odd-Prime Vector Spaces

This module formalizes the odd-order counting lower bound for complete `3`-AP-free sets, the
dimension-splitting product inequality from endpoint-midpoint complete blocks, and the general
asymptotic upper bound and `p^{n/2 + o(n)}` exponent limit for `a(3-AP, 𝔽_p^n)` across all
dimensions `n ≥ 1` over a fixed odd prime `p`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_30186.natCard_le_two_mul_sq_of_completeThreeAPFree` and
  `Papers.arxiv_2606_30186.pow_le_two_mul_sq_minCompleteThreeAPFreeCard_fin_vec`: counting lower
  bound `|G| ≤ 2 * |A| ^ 2` for complete `3`-AP-free subsets of finite odd-order abelian groups
  and `p ^ n ≤ 2 * a(3-AP, 𝔽_p^n) ^ 2`.
* `Papers.arxiv_2606_30186.finAddProdAddEquiv` and
  `Papers.arxiv_2606_30186.minCompleteThreeAPFreeCard_add_le_of_endpointMidpointComplete`:
  coordinate splitting `(Fin n₀ → M) × (Fin r → M) ≃+ (Fin (n₀ + r) → M)` and submultiplicative
  dimension reduction using an endpoint-midpoint complete block.
* `Papers.arxiv_2606_30186.exists_const_minCompleteThreeAPFreeCard_fin_vec_le`: for every odd
  prime `p` and `ε > 0`, `∃ C > 0, ∀ n ≥ 1, a(3-AP, 𝔽_p^n) ≤ C * n ^ (1 + ε) * p ^ (n / 2)`.
* `Papers.arxiv_2606_30186.exists_isLittleO_minCompleteThreeAPFreeCard_fin_vec`,
  `Papers.arxiv_2606_30186.tendsto_log_minCompleteThreeAPFreeCard_div`, and
  `Papers.arxiv_2606_30186.tendsto_logb_minCompleteThreeAPFreeCard_div`: exact two-sided
  asymptotic `a(3-AP, 𝔽_p^n) = p ^ (n / 2 + o(n))` and `log_p a(3-AP, 𝔽_p^n) / n → 1 / 2`.

## Source correspondence

`june_29.tex` (`arXiv:2606.30186`):
* `\label{thm:vector-main}` (`june_29.tex:126-142`) and Section 4.4
  (`\label{subsec:all-dimensions}`, `june_29.tex:959-1111`):
  `exists_const_minCompleteThreeAPFreeCard_fin_vec_le`,
  `exists_const_minCompleteThreeAPFreeCard_fin_vec_le_of_ne_two`,
  `exists_isLittleO_minCompleteThreeAPFreeCard_fin_vec`,
  `tendsto_log_minCompleteThreeAPFreeCard_div`, and
  `tendsto_logb_minCompleteThreeAPFreeCard_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_30186

open scoped Topology

/-! ### Odd-order counting lower bound -/

/-- Every finite complete `3`-AP-free subset `A` of a finite abelian group `G` of odd order
satisfies `Nat.card G ≤ 2 * A.card ^ 2`, since outside elements are covered either as endpoints
`2 • a - b` or as unique midpoints `2 • x = a + b` with `a, b ∈ A`, `a ≠ b`. -/
theorem natCard_le_two_mul_sq_of_completeThreeAPFree {G : Type*} [AddCommGroup G] [Finite G]
    (hodd : Odd (Nat.card G)) {A : Finset G} (hA : CompleteThreeAPFree (A : Set G)) :
    Nat.card G ≤ 2 * A.card ^ 2 := by
  classical
  cases nonempty_fintype G
  rw [Nat.card_eq_fintype_card]
  let mul2 : G ≃ G :=
    Equiv.ofBijective (fun x : G ↦ 2 • x)
      ⟨two_nsmul_injective_of_odd_card hodd, two_nsmul_surjective_of_odd_card hodd⟩
  let cov : Finset G :=
    A ∪ A.offDiag.image (fun q ↦ 2 • q.1 - q.2) ∪
      A.offDiag.image (fun q ↦ mul2.symm (q.1 + q.2))
  have hcov_data := (completeThreeAPFree_iff_coverage.mp hA).2
  have huniv : cov = Finset.univ := by
    ext x
    simp only [cov, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag,
      Finset.mem_univ, iff_true, Prod.exists]
    by_cases hx : x ∈ A
    · exact Or.inl (Or.inl hx)
    · have hx' : x ∉ (A : Set G) := by simpa using hx
      rcases hcov_data x hx' with
        ⟨a, ha, b, hb, hab, rfl⟩ | ⟨a, ha, b, hb, hab, hmid⟩
      · exact Or.inl (Or.inr ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩)
      · refine Or.inr ⟨a, b, ⟨ha, hb, hab⟩, ?_⟩
        apply mul2.injective
        exact (mul2.apply_symm_apply (a + b)).trans hmid.symm
  have hbound : A.card + 2 * A.offDiag.card ≤ 2 * A.card ^ 2 := by
    rw [Finset.offDiag_card]
    have hle : A.card ≤ A.card * A.card := Nat.le_mul_self A.card
    rw [sq]
    omega
  calc
    Fintype.card G = cov.card := by rw [huniv, Finset.card_univ]
    _ ≤ (A ∪ A.offDiag.image fun q ↦ 2 • q.1 - q.2).card +
          (A.offDiag.image fun q ↦ mul2.symm (q.1 + q.2)).card := Finset.card_union_le _ _
    _ ≤ (A.card + (A.offDiag.image fun q ↦ 2 • q.1 - q.2).card) +
          (A.offDiag.image fun q ↦ mul2.symm (q.1 + q.2)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ A.card + A.offDiag.card + A.offDiag.card := by
        gcongr <;> exact Finset.card_image_le
    _ = A.card + 2 * A.offDiag.card := by ring
    _ ≤ 2 * A.card ^ 2 := hbound

/-- Counting lower bound for `minCompleteThreeAPFreeCard` in a finite abelian group of odd
order. -/
theorem natCard_le_two_mul_sq_minCompleteThreeAPFreeCard {G : Type*} [AddCommGroup G] [Finite G]
    (hodd : Odd (Nat.card G)) :
    Nat.card G ≤ 2 * minCompleteThreeAPFreeCard G ^ 2 := by
  obtain ⟨A, hA, hcard⟩ := minCompleteThreeAPFreeCard_spec G
  exact hcard ▸ natCard_le_two_mul_sq_of_completeThreeAPFree hodd hA

private theorem natCard_fin_vec {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.card (Fin n → ZMod p) = p ^ n := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ZMod.card]

/-- Counting lower bound in `𝔽_p^n` for an odd prime `p`:
`p ^ n ≤ 2 * a(3-AP, 𝔽_p^n) ^ 2`. -/
theorem pow_le_two_mul_sq_minCompleteThreeAPFreeCard_fin_vec {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (n : ℕ) :
    p ^ n ≤ 2 * minCompleteThreeAPFreeCard (Fin n → ZMod p) ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : Odd (Nat.card (Fin n → ZMod p)) := by
    rw [natCard_fin_vec hp n]
    exact hp_odd.pow
  simpa [natCard_fin_vec hp n] using
    natCard_le_two_mul_sq_minCompleteThreeAPFreeCard (G := Fin n → ZMod p) hodd

/-- Real square-root form of the lower bound in `𝔽_p^n`:
`p ^ (n / 2) ≤ √2 * a(3-AP, 𝔽_p^n)`. -/
theorem rpow_half_le_sqrt_two_mul_minCompleteThreeAPFreeCard {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (n : ℕ) :
    (p : ℝ) ^ ((n : ℝ) / 2) ≤
      Real.sqrt 2 * (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) := by
  have hnat := pow_le_two_mul_sq_minCompleteThreeAPFreeCard_fin_vec hp hp_odd n
  have hreal : ((p : ℝ) ^ ((n : ℝ) / 2)) ^ 2 ≤
      (Real.sqrt 2 * (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ)) ^ 2 := by
    have hpow : ((p : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (p : ℝ) ^ n := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ ((n : ℝ) / 2)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg p)]
      have hmul : ((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = (n : ℝ) := by norm_num
      rw [hmul, Real.rpow_natCast]
    calc
      ((p : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = ((p ^ n : ℕ) : ℝ) := by rw [hpow]; push_cast; rfl
      _ ≤ ((2 * minCompleteThreeAPFreeCard (Fin n → ZMod p) ^ 2 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
      _ = 2 * (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) ^ 2 := by push_cast; ring
      _ = (Real.sqrt 2 * (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hreal

/-! ### Dimension-splitting product inequality -/

/-- Additive isomorphism splitting `Fin (n₀ + r) → M` into `(Fin n₀ → M) × (Fin r → M)`. -/
def finAddProdAddEquiv (n₀ r : ℕ) (M : Type*) [AddCommGroup M] :
    (Fin n₀ → M) × (Fin r → M) ≃+ (Fin (n₀ + r) → M) where
  toFun fg i := match finSumFinEquiv.symm i with
    | Sum.inl j => fg.1 j
    | Sum.inr k => fg.2 k
  invFun h := (fun j ↦ h (Fin.castAdd r j), fun k ↦ h (Fin.natAdd n₀ k))
  left_inv fg := by
    rcases fg with ⟨f, g⟩
    ext i <;> simp
  right_inv h := by
    ext i
    cases hs : finSumFinEquiv.symm i with
    | inl j =>
      have hi : i = Fin.castAdd r j := by
        calc
          i = finSumFinEquiv (finSumFinEquiv.symm i) := (finSumFinEquiv.apply_symm_apply i).symm
          _ = finSumFinEquiv (Sum.inl j) := by rw [hs]
          _ = Fin.castAdd r j := finSumFinEquiv_apply_left j
      simp [hi]
    | inr k =>
      have hi : i = Fin.natAdd n₀ k := by
        calc
          i = finSumFinEquiv (finSumFinEquiv.symm i) := (finSumFinEquiv.apply_symm_apply i).symm
          _ = finSumFinEquiv (Sum.inr k) := by rw [hs]
          _ = Fin.natAdd n₀ k := finSumFinEquiv_apply_right k
      simp [hi]
  map_add' fg₁ fg₂ := by
    ext i
    dsimp
    cases finSumFinEquiv.symm i <;> rfl

@[simp]
theorem finAddProdAddEquiv_apply_castAdd {n₀ r : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin n₀ → M) (g : Fin r → M) (j : Fin n₀) :
    finAddProdAddEquiv n₀ r M (f, g) (Fin.castAdd r j) = f j := by
  change (match finSumFinEquiv.symm (Fin.castAdd r j) with
    | Sum.inl i => f i
    | Sum.inr k => g k) = f j
  simp

@[simp]
theorem finAddProdAddEquiv_apply_natAdd {n₀ r : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin n₀ → M) (g : Fin r → M) (k : Fin r) :
    finAddProdAddEquiv n₀ r M (f, g) (Fin.natAdd n₀ k) = g k := by
  change (match finSumFinEquiv.symm (Fin.natAdd n₀ k) with
    | Sum.inl i => f i
    | Sum.inr l => g l) = g k
  simp

@[simp]
theorem finAddProdAddEquiv_symm_apply {n₀ r : ℕ} {M : Type*} [AddCommGroup M]
    (h : Fin (n₀ + r) → M) :
    (finAddProdAddEquiv n₀ r M).symm h =
      (fun j ↦ h (Fin.castAdd r j), fun k ↦ h (Fin.natAdd n₀ k)) := by
  rfl

/-- An endpoint-midpoint complete subset `A` of `Fin n₀ → M` bounds
`minCompleteThreeAPFreeCard (Fin n₀ → M)`. -/
theorem minCompleteThreeAPFreeCard_le_of_endpointMidpointComplete {M : Type*} [AddCommGroup M]
    {n₀ : ℕ} {A : Finset (Fin n₀ → M)} (hA : EndpointMidpointComplete (A : Set (Fin n₀ → M))) :
    minCompleteThreeAPFreeCard (Fin n₀ → M) ≤ A.card :=
  minCompleteThreeAPFreeCard_le_of_completeThreeAPFree hA.completeThreeAPFree

/-- Dimension-splitting product inequality: if `A` is endpoint-midpoint complete in `Fin n₀ → M`,
then `a(3-AP, M^{n₀ + r}) ≤ |A| * a(3-AP, M^r)`. -/
theorem minCompleteThreeAPFreeCard_add_le_of_endpointMidpointComplete {M : Type*}
    [AddCommGroup M] [Finite M] {n₀ r : ℕ} {A : Finset (Fin n₀ → M)}
    (hA : EndpointMidpointComplete (A : Set (Fin n₀ → M))) :
    minCompleteThreeAPFreeCard (Fin (n₀ + r) → M) ≤
      A.card * minCompleteThreeAPFreeCard (Fin r → M) := by
  obtain ⟨B, hB, hBcard⟩ := minCompleteThreeAPFreeCard_spec (Fin r → M)
  have hprod :
      CompleteThreeAPFree (((A ×ˢ B : Finset _) : Set ((Fin n₀ → M) × (Fin r → M)))) := by
    rw [Finset.coe_product]
    exact hA.prod_completeThreeAPFree hB
  rw [← minCompleteThreeAPFreeCard_congr (finAddProdAddEquiv n₀ r M)]
  calc
    minCompleteThreeAPFreeCard ((Fin n₀ → M) × (Fin r → M)) ≤ (A ×ˢ B).card :=
      minCompleteThreeAPFreeCard_le_of_completeThreeAPFree hprod
    _ = A.card * minCompleteThreeAPFreeCard (Fin r → M) := by
      rw [Finset.card_product, hBcard]

/-! ### Dimension decomposition parameters and estimates `(5.1)`–`(5.2)` -/

private lemma exists_approxBlockExp (p n : ℕ) (hp : 1 ≤ p) :
    ∃ k : ℕ, 2 ≤ k ∧ n ^ 2 < k ^ 2 * p ^ k := by
  refine ⟨n + 2, by omega, ?_⟩
  have hpow : 1 ≤ p ^ (n + 2) := Nat.one_le_pow (n + 2) p hp
  have hsq : n ^ 2 < (n + 2) ^ 2 := by rw [sq, sq]; nlinarith
  exact lt_of_lt_of_le hsq (Nat.le_mul_of_pos_right _ hpow)

private noncomputable def approxBlockExp {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : ℕ :=
  Nat.find (exists_approxBlockExp p n hp)

private lemma two_le_approxBlockExp {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    2 ≤ approxBlockExp hp n :=
  (Nat.find_spec (exists_approxBlockExp p n hp)).1

private lemma sq_lt_sq_mul_pow_approxBlockExp {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    n ^ 2 < approxBlockExp hp n ^ 2 * p ^ approxBlockExp hp n :=
  (Nat.find_spec (exists_approxBlockExp p n hp)).2

private lemma approxBlockExp_min {p : ℕ} (hp : 1 ≤ p) {n m : ℕ}
    (hm2 : 2 ≤ m) (hmk : m < approxBlockExp hp n) :
    m ^ 2 * p ^ m ≤ n ^ 2 := by
  by_contra hlt
  exact Nat.find_min (exists_approxBlockExp p n hp) hmk ⟨hm2, not_le.mp hlt⟩

private lemma three_le_approxBlockExp {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 2 * p ≤ n) :
    3 ≤ approxBlockExp hp n := by
  by_contra hk
  have hk2 : approxBlockExp hp n = 2 := by
    have := two_le_approxBlockExp hp n
    omega
  have hlt := sq_lt_sq_mul_pow_approxBlockExp hp n
  rw [hk2] at hlt
  have hle : 2 ^ 2 * p ^ 2 ≤ n ^ 2 := by
    calc
      2 ^ 2 * p ^ 2 = (2 * p) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  omega

private lemma approxBlockExp_pred_sq_mul_pow_le {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 2 * p ≤ n) :
    (approxBlockExp hp n - 1) ^ 2 * p ^ (approxBlockExp hp n - 1) ≤ n ^ 2 := by
  have hk3 := three_le_approxBlockExp hp hn
  exact approxBlockExp_min hp (by omega) (by omega)

private lemma rpow_half_approxBlockExp_le {p : ℕ} (hp : 3 ≤ p) {n : ℕ} (hn : 2 * p ≤ n) :
    (p : ℝ) ^ ((approxBlockExp (by omega : 1 ≤ p) n : ℝ) / 2) ≤
      Real.sqrt p * (n : ℝ) / ((approxBlockExp (by omega : 1 ≤ p) n : ℝ) - 1) := by
  have hp1 : 1 ≤ p := by omega
  set k := approxBlockExp hp1 n
  have hk3 : 3 ≤ k := three_le_approxBlockExp hp1 hn
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hnat := approxBlockExp_pred_sq_mul_pow_le hp1 hn
  have hreal : ((k : ℝ) - 1) ^ 2 * (p : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ 2 := by
    have hcast : (((k - 1) ^ 2 * p ^ (k - 1) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_sub (by omega : 1 ≤ k)] using hcast
  have hp_half_sq : ((p : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (p : ℝ) ^ k := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((k : ℝ) / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg p)]
    have hmul : ((k : ℝ) / 2) * ((2 : ℕ) : ℝ) = (k : ℝ) := by norm_num
    rw [hmul, Real.rpow_natCast]
  have hsq_le : (((k : ℝ) - 1) * (p : ℝ) ^ ((k : ℝ) / 2)) ^ 2 ≤
      (Real.sqrt p * (n : ℝ)) ^ 2 := by
    calc
      (((k : ℝ) - 1) * (p : ℝ) ^ ((k : ℝ) / 2)) ^ 2
        = ((k : ℝ) - 1) ^ 2 * ((p : ℝ) ^ ((k : ℝ) / 2)) ^ 2 := by ring
      _ = ((k : ℝ) - 1) ^ 2 * (p : ℝ) ^ k := by rw [hp_half_sq]
      _ = (p : ℝ) * (((k : ℝ) - 1) ^ 2 * (p : ℝ) ^ (k - 1)) := by
          have hk1 : k = (k - 1) + 1 := by omega
          have hpk_eq : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
            conv_lhs => rw [hk1, pow_succ']
          rw [hpk_eq]
          ring
      _ ≤ (p : ℝ) * (n : ℝ) ^ 2 := by gcongr
      _ = (Real.sqrt p * (n : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hmul_le : ((k : ℝ) - 1) * (p : ℝ) ^ ((k : ℝ) / 2) ≤ Real.sqrt p * (n : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_le
  exact (le_div_iff₀ hk1_pos).mpr (by linarith)

private lemma approxBlockExp_le_log {p : ℕ} (hp : 3 ≤ p) {n : ℕ} (hn : 2 * p ≤ n) :
    (approxBlockExp (by omega : 1 ≤ p) n : ℝ) ≤ (3 / Real.log p) * Real.log n := by
  have hp1 : 1 ≤ p := by omega
  set k := approxBlockExp hp1 n
  have hk3 : 3 ≤ k := three_le_approxBlockExp hp1 hn
  have hnat := approxBlockExp_pred_sq_mul_pow_le hp1 hn
  have hsq_ge : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow 2 (k - 1) (by omega)
  have hpow_le : p ^ (k - 1) ≤ n ^ 2 :=
    (Nat.le_mul_of_pos_left _ hsq_ge).trans hnat
  have hreal : (p : ℝ) ^ (k - 1 : ℕ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hpow_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlog_le : ((k - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hreal
    simpa [Real.log_pow] using h
  have hpred_le : ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) / Real.log (p : ℝ) :=
    (le_div_iff₀ hlogp_pos).mpr hlog_le
  have hk_mul : (k : ℝ) ≤ (3 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    have h23 : (2 * k : ℕ) ≤ 3 * (k - 1) := by omega
    have h23r : (2 : ℝ) * (k : ℝ) ≤ 3 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h23
    linarith
  calc
    (k : ℝ) ≤ (3 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) := hk_mul
    _ ≤ (3 / 2 : ℝ) * (2 * Real.log (n : ℝ) / Real.log (p : ℝ)) := by gcongr
    _ = (3 / Real.log (p : ℝ)) * Real.log (n : ℝ) := by ring

private def approxOddDegree (k n : ℕ) : ℕ :=
  let m := (n / k - 1) / 2
  if Odd m then m else m - 1

private lemma one_le_approxOddDegree {k n : ℕ} (hk : 1 ≤ k) (hkn : 3 * k ≤ n) :
    1 ≤ approxOddDegree k n := by
  have hq : 3 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  dsimp [approxOddDegree]
  set m := (n / k - 1) / 2
  have hm : 1 ≤ m := by omega
  split_ifs with hodd
  · exact hm
  · have hm_mod : m % 2 = 0 := by
      by_contra hne
      exact hodd (Nat.odd_iff.mpr (by omega))
    omega

private lemma odd_approxOddDegree {k n : ℕ} (hk : 1 ≤ k) (hkn : 3 * k ≤ n) :
    Odd (approxOddDegree k n) := by
  have hq : 3 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  dsimp [approxOddDegree]
  set m := (n / k - 1) / 2
  have hm : 1 ≤ m := by omega
  split_ifs with hodd
  · exact hodd
  · have hm_mod : m % 2 = 0 := by
      by_contra hne
      exact hodd (Nat.odd_iff.mpr (by omega))
    exact Nat.odd_iff.mpr (by omega)

private lemma mul_two_mul_approxOddDegree_add_one_le {k n : ℕ} (hk : 1 ≤ k) (hkn : 3 * k ≤ n) :
    k * (2 * approxOddDegree k n + 1) ≤ n := by
  have hq : 3 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  dsimp [approxOddDegree]
  set m := (n / k - 1) / 2
  have hm_mul : 2 * m ≤ n / k - 1 := Nat.mul_div_le (n / k - 1) 2
  have hle_m : (if Odd m then m else m - 1) ≤ m := by split_ifs <;> omega
  have hq_le : 2 * (if Odd m then m else m - 1) + 1 ≤ n / k := by omega
  exact (Nat.mul_le_mul_left k hq_le).trans (Nat.mul_div_le n k)

private lemma sub_mul_two_mul_approxOddDegree_add_one_lt {k n : ℕ} (hk : 1 ≤ k)
    (hkn : 3 * k ≤ n) :
    n - k * (2 * approxOddDegree k n + 1) < 4 * k := by
  have hq : 3 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  dsimp [approxOddDegree]
  set m := (n / k - 1) / 2
  set L := if Odd m then m else m - 1
  have hm_le : m ≤ L + 1 := by
    dsimp [L]
    split_ifs <;> omega
  have hq_le : n / k + 1 ≤ 2 * L + 5 := by omega
  have hn_lt : n < k * (n / k + 1) := Nat.lt_mul_div_succ n hk
  have hk_lt : n < k * (2 * L + 5) := lt_of_lt_of_le hn_lt (Nat.mul_le_mul_left k hq_le)
  have hsplit : k * (2 * L + 5) = k * (2 * L + 1) + 4 * k := by ring
  omega

private lemma sq_two_mul_approxOddDegree_sub_one_lt_pow {p n : ℕ} (hp : 1 ≤ p)
    (hkn : 3 * approxBlockExp hp n ≤ n) :
    (2 * approxOddDegree (approxBlockExp hp n) n - 1) ^ 2 < p ^ approxBlockExp hp n := by
  set k := approxBlockExp hp n
  set L := approxOddDegree k n
  have hk2 : 2 ≤ k := two_le_approxBlockExp hp n
  have hL1 : 1 ≤ L := one_le_approxOddDegree (by omega) hkn
  have hn₀ : k * (2 * L + 1) ≤ n := mul_two_mul_approxOddDegree_add_one_le (by omega) hkn
  have hlt1 : 2 * L - 1 < 2 * L + 1 := by omega
  have hlt2 : k * (2 * L - 1) < n :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt1 (by omega)) hn₀
  have hsq : (k * (2 * L - 1)) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hlt2 (by decide)
  have hlt3 : k ^ 2 * (2 * L - 1) ^ 2 < k ^ 2 * p ^ k := by
    calc
      k ^ 2 * (2 * L - 1) ^ 2 = (k * (2 * L - 1)) ^ 2 := by ring
      _ < n ^ 2 := hsq
      _ < k ^ 2 * p ^ k := sq_lt_sq_mul_pow_approxBlockExp hp n
  exact Nat.lt_of_mul_lt_mul_left hlt3

private lemma exists_endpointMidpointComplete_approx {p n : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hkn : 3 * approxBlockExp hp.one_le n ≤ n) :
    let k := approxBlockExp hp.one_le n
    let L := approxOddDegree k n
    let n₀ := k * (2 * L + 1)
    ∃ A : Finset (Fin n₀ → ZMod p),
      EndpointMidpointComplete (A : Set (Fin n₀ → ZMod p)) ∧
        (A.card : ℝ) = (p : ℝ) ^ ((n₀ : ℝ) / 2) * (p : ℝ) ^ ((k : ℝ) / 2) := by
  have hp1 : 1 ≤ p := hp.one_le
  set k := approxBlockExp hp1 n
  set L := approxOddDegree k n
  set n₀ := k * (2 * L + 1)
  have hk2 : 2 ≤ k := two_le_approxBlockExp hp1 n
  have hL1 : 1 ≤ L := one_le_approxOddDegree (by omega) hkn
  have hLodd : Odd L := odd_approxOddDegree (by omega) hkn
  have hpk : (2 * L - 1) ^ 2 < p ^ k := sq_two_mul_approxOddDegree_sub_one_lt_pow hp1 hkn
  have hp_ne2 : p ≠ 2 := fun h ↦ by subst h; exact absurd hp_odd (by decide)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hA, hAcard⟩ :=
    exists_endpointMidpointComplete_fin_vec p hp_ne2 L k hL1 hLodd (by omega) hpk
  refine ⟨A, hA, ?_⟩
  have hpow : (p : ℝ) ^ (k * (L + 1) : ℕ) =
      (p : ℝ) ^ ((n₀ : ℝ) / 2) * (p : ℝ) ^ ((k : ℝ) / 2) := by
    have hexp : (((k * (L + 1) : ℕ) : ℝ)) = (n₀ : ℝ) / 2 + (k : ℝ) / 2 := by
      have hnat : 2 * (k * (L + 1)) = n₀ + k := by dsimp [n₀]; ring
      have hreal : (2 : ℝ) * ((k * (L + 1) : ℕ) : ℝ) = (n₀ : ℝ) + (k : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [← Real.rpow_natCast (p : ℝ) (k * (L + 1)), hexp,
      Real.rpow_add (Nat.cast_pos.mpr hp.pos)]
  rw [hAcard, Nat.cast_pow, hpow]

/-! ### Asymptotic threshold and strong induction for `thm:vector-main` -/

private lemma eventually_log_le_mul_nat {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ c * (n : ℝ) := by
  have hlog_o : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
    (isLittleO_log_rpow_atTop one_pos).comp_tendsto tendsto_natCast_atTop_atTop
  have h := Asymptotics.isLittleO_iff.mp hlog_o hc
  filter_upwards [h, Filter.eventually_ge_atTop 1] with n hn hn1
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  simpa [Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg hlog_nonneg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hn

private lemma eventually_approx_threshold {p : ℕ} (hp : 3 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      2 * p ≤ n ∧
        3 * approxBlockExp (by omega : 1 ≤ p) n ≤ n ∧
          Real.sqrt p ≤ (n : ℝ) ^ ε ∧
            (4 * (approxBlockExp (by omega : 1 ≤ p) n : ℝ)) ^ (1 + ε) *
                (Real.sqrt p * (n : ℝ) /
                  ((approxBlockExp (by omega : 1 ≤ p) n : ℝ) - 1)) ≤
              (n : ℝ) ^ (1 + ε) := by
  have hp1 : 1 ≤ p := by omega
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlog_o_real : Real.log =o[Filter.atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_atTop one_pos
  have hcond2 := eventually_log_le_mul_nat (by positivity : 0 < Real.log (p : ℝ) / 10)
  have hcond3 : ∀ᶠ n : ℕ in Filter.atTop, Real.sqrt p ≤ (n : ℝ) ^ ε :=
    Filter.tendsto_atTop.mp ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)
      (Real.sqrt p)
  let M : ℝ := 6 * Real.sqrt p * (12 / Real.log (p : ℝ)) ^ ε
  have hlog_eps_real :
      (fun x : ℝ ↦ (Real.log x) ^ ε) =o[Filter.atTop] fun x : ℝ ↦ (x ^ (1 : ℝ)) ^ ε := by
    refine hlog_o_real.rpow hε ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact Real.rpow_nonneg hx 1
  have hlog_eps_nat :
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ ε) =o[Filter.atTop]
        fun n : ℕ ↦ ((n : ℝ) ^ (1 : ℝ)) ^ ε :=
    hlog_eps_real.comp_tendsto tendsto_natCast_atTop_atTop
  have hcond4 : ∀ᶠ n : ℕ in Filter.atTop,
      M * (Real.log (n : ℝ)) ^ ε ≤ (n : ℝ) ^ ε := by
    have h := Asymptotics.isLittleO_iff.mp hlog_eps_nat (by positivity : 0 < (M + 1)⁻¹)
    filter_upwards [h, Filter.eventually_ge_atTop 1] with n hn hn1
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 : (Real.log (n : ℝ)) ^ ε ≤ (M + 1)⁻¹ * (n : ℝ) ^ ε := by
      simpa [Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg (Real.rpow_nonneg hlog_nonneg ε),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) ε)] using hn
    have hM_nonneg : 0 ≤ M := by positivity
    calc
      M * (Real.log (n : ℝ)) ^ ε ≤ M * ((M + 1)⁻¹ * (n : ℝ) ^ ε) := by gcongr
      _ = (M / (M + 1)) * (n : ℝ) ^ ε := by ring
      _ ≤ 1 * (n : ℝ) ^ ε := by
          gcongr
          rw [div_le_one (by linarith)]
          linarith
      _ = (n : ℝ) ^ ε := one_mul _
  have hall : ∀ᶠ n : ℕ in Filter.atTop,
      2 * p ≤ n ∧
        3 * approxBlockExp hp1 n ≤ n ∧
          Real.sqrt p ≤ (n : ℝ) ^ ε ∧
            (4 * (approxBlockExp hp1 n : ℝ)) ^ (1 + ε) *
                (Real.sqrt p * (n : ℝ) / ((approxBlockExp hp1 n : ℝ) - 1)) ≤
              (n : ℝ) ^ (1 + ε) := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * p)), hcond2, hcond3, hcond4] with
      n hn_ge h2 h3 h4
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 (2 * p)) hn_ge
    have hn2p : 2 * p ≤ n := le_trans (le_max_right 1 (2 * p)) hn_ge
    have hk_log := approxBlockExp_le_log hp hn2p
    have hk3 : 3 ≤ approxBlockExp hp1 n := three_le_approxBlockExp hp1 hn2p
    set k := approxBlockExp hp1 n
    have h3k_le : 3 * k ≤ n := by
      have hreal : (3 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
        calc
          (3 : ℝ) * (k : ℝ) ≤ 3 * ((3 / Real.log (p : ℝ)) * Real.log (n : ℝ)) := by gcongr
          _ = (9 / Real.log (p : ℝ)) * Real.log (n : ℝ) := by ring
          _ ≤ (9 / Real.log (p : ℝ)) * ((Real.log (p : ℝ) / 10) * (n : ℝ)) := by gcongr
          _ = (9 / 10 : ℝ) * (n : ℝ) := by field_simp [hlogp_pos.ne']
          _ ≤ (n : ℝ) := by nlinarith
      exact_mod_cast hreal
    have h4k_bound :
        (4 * (k : ℝ)) ^ (1 + ε) * (Real.sqrt p * (n : ℝ) / ((k : ℝ) - 1)) ≤
          (n : ℝ) ^ (1 + ε) := by
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
        linarith
      have hratio : 4 * (k : ℝ) / ((k : ℝ) - 1) ≤ 6 := by
        rw [div_le_iff₀ hk1_pos]
        have h46 : (4 * k : ℕ) ≤ 6 * (k - 1) := by omega
        have h46r : (4 : ℝ) * (k : ℝ) ≤ 6 * ((k : ℝ) - 1) := by
          have := (Nat.cast_le (α := ℝ)).mpr h46
          simpa [Nat.cast_sub (by omega : 1 ≤ k)] using this
        linarith
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hn1)
      have h4k_pos : 0 < 4 * (k : ℝ) := by positivity
      have h4k_eps :
          (4 * (k : ℝ)) ^ ε ≤ (12 / Real.log (p : ℝ)) ^ ε * (Real.log (n : ℝ)) ^ ε := by
        calc
          (4 * (k : ℝ)) ^ ε ≤ ((12 / Real.log (p : ℝ)) * Real.log (n : ℝ)) ^ ε := by
              apply Real.rpow_le_rpow (by positivity) _ hε.le
              calc
                4 * (k : ℝ) ≤ 4 * ((3 / Real.log (p : ℝ)) * Real.log (n : ℝ)) := by gcongr
                _ = (12 / Real.log (p : ℝ)) * Real.log (n : ℝ) := by ring
          _ = (12 / Real.log (p : ℝ)) ^ ε * (Real.log (n : ℝ)) ^ ε :=
              Real.mul_rpow (by positivity) hlog_nonneg
      have h4k_split : (4 * (k : ℝ)) ^ (1 + ε) = 4 * (k : ℝ) * (4 * (k : ℝ)) ^ ε := by
        rw [Real.rpow_add h4k_pos, Real.rpow_one]
      have hn_split : (n : ℝ) ^ (1 + ε) = (n : ℝ) ^ ε * (n : ℝ) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
        ring
      calc
        (4 * (k : ℝ)) ^ (1 + ε) * (Real.sqrt p * (n : ℝ) / ((k : ℝ) - 1))
          = (4 * (k : ℝ) / ((k : ℝ) - 1)) * Real.sqrt p * (4 * (k : ℝ)) ^ ε * (n : ℝ) := by
              rw [h4k_split]; ring
        _ ≤ 6 * Real.sqrt p * ((12 / Real.log (p : ℝ)) ^ ε * (Real.log (n : ℝ)) ^ ε) *
              (n : ℝ) := by gcongr
        _ = M * (Real.log (n : ℝ)) ^ ε * (n : ℝ) := by dsimp [M]; ring
        _ ≤ (n : ℝ) ^ ε * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ (1 + ε) := hn_split.symm
    exact ⟨hn2p, h3k_le, h3, h4k_bound⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  exact ⟨max N₀ 1, le_max_right N₀ 1, fun n hn ↦ hN₀ n (le_trans (le_max_left N₀ 1) hn)⟩

/-- **Polynomial-over-square-root upper bound in all dimensions**: for every odd prime `p` and
`ε > 0`, there exists a constant `C_{p, ε} > 0` such that for every dimension `n ≥ 1`,
`a(3-AP, 𝔽_p^n) ≤ C_{p, ε} * n ^ (1 + ε) * p ^ (n / 2)`. -/
theorem exists_const_minCompleteThreeAPFreeCard_fin_vec_le {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) ≤
        C * (n : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((n : ℝ) / 2) := by
  have hp_ne2 : p ≠ 2 := fun h ↦ by subst h; exact absurd hp_odd (by decide)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp1 : 1 ≤ p := hp.one_le
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N₀, _, hN₀⟩ := eventually_approx_threshold hp3 hε
  let C : ℝ :=
    max 1 (∑ m ∈ Finset.Ico 1 N₀, (minCompleteThreeAPFreeCard (Fin m → ZMod p) : ℝ))
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hC_pos, fun n hn1 ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn_lt : n < N₀
    · have hmem : n ∈ Finset.Ico 1 N₀ := Finset.mem_Ico.mpr ⟨hn1, hn_lt⟩
      have hle_sum :
          (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) ≤
            ∑ m ∈ Finset.Ico 1 N₀, (minCompleteThreeAPFreeCard (Fin m → ZMod p) : ℝ) :=
        Finset.single_le_sum (f := fun m ↦ (minCompleteThreeAPFreeCard (Fin m → ZMod p) : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) hmem
      have hle_C : (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) ≤ C :=
        hle_sum.trans (le_max_right 1 _)
      have h1_n : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) :=
        Real.one_le_rpow (by exact_mod_cast hn1) (by linarith)
      have h1_p : (1 : ℝ) ≤ (p : ℝ) ^ ((n : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast hp1) (by positivity)
      calc
        (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) ≤ C * 1 * 1 := by linarith
        _ ≤ C * (n : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((n : ℝ) / 2) := by gcongr
    · have hnN : N₀ ≤ n := not_lt.mp hn_lt
      obtain ⟨hn2p, h3k, hsqrt_p, h4k_bound⟩ := hN₀ n hnN
      set k := approxBlockExp hp1 n
      set L := approxOddDegree k n
      set n₀ := k * (2 * L + 1)
      set r := n - n₀
      have hk2 : 2 ≤ k := two_le_approxBlockExp hp1 n
      have hL1 : 1 ≤ L := one_le_approxOddDegree (by omega) h3k
      have hn₀_le : n₀ ≤ n := mul_two_mul_approxOddDegree_add_one_le (by omega) h3k
      have hr_lt : r < 4 * k := sub_mul_two_mul_approxOddDegree_add_one_lt (by omega) h3k
      have hn_eq : n₀ + r = n := Nat.add_sub_of_le hn₀_le
      obtain ⟨A, hA, hAcard⟩ := exists_endpointMidpointComplete_approx hp hp_odd h3k
      have h51 : (p : ℝ) ^ ((k : ℝ) / 2) ≤ Real.sqrt p * (n : ℝ) / ((k : ℝ) - 1) :=
        rpow_half_approxBlockExp_le hp3 hn2p
      by_cases hr0 : r = 0
      · have hn_eq₀ : n₀ = n := by omega
        have hcard_le : minCompleteThreeAPFreeCard (Fin n → ZMod p) ≤ A.card := by
          conv_lhs => rw [← hn_eq₀]
          exact minCompleteThreeAPFreeCard_le_of_endpointMidpointComplete hA
        have hk1_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        have hp_half_le : (p : ℝ) ^ ((k : ℝ) / 2) ≤ (n : ℝ) ^ (1 + ε) := by
          calc
            (p : ℝ) ^ ((k : ℝ) / 2) ≤ Real.sqrt p * (n : ℝ) / ((k : ℝ) - 1) := h51
            _ ≤ Real.sqrt p * (n : ℝ) / 1 := by gcongr
            _ = Real.sqrt p * (n : ℝ) := div_one _
            _ ≤ (n : ℝ) ^ ε * (n : ℝ) := by gcongr
            _ = (n : ℝ) ^ (1 + ε) := by
                rw [Real.rpow_add (by positivity), Real.rpow_one]
                ring
        calc
          (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) ≤ (A.card : ℝ) :=
              Nat.cast_le.mpr hcard_le
          _ = (p : ℝ) ^ ((n₀ : ℝ) / 2) * (p : ℝ) ^ ((k : ℝ) / 2) := hAcard
          _ = (p : ℝ) ^ ((k : ℝ) / 2) * (p : ℝ) ^ ((n : ℝ) / 2) := by rw [hn_eq₀, mul_comm]
          _ ≤ (n : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((n : ℝ) / 2) := by gcongr
          _ = 1 * (n : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((n : ℝ) / 2) := by ring
          _ ≤ C * (n : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((n : ℝ) / 2) := by gcongr
      · have hr1 : 1 ≤ r := by omega
        have hn₀_pos : 1 ≤ n₀ := by
          calc
            1 ≤ 2 * (2 * 1 + 1) := by decide
            _ ≤ k * (2 * L + 1) := by gcongr
        have hr_lt_n : r < n := by omega
        have hih := ih r hr_lt_n hr1
        have hprod_le :
            minCompleteThreeAPFreeCard (Fin n → ZMod p) ≤
              A.card * minCompleteThreeAPFreeCard (Fin r → ZMod p) := by
          conv_lhs => rw [← hn_eq]
          exact minCompleteThreeAPFreeCard_add_le_of_endpointMidpointComplete hA
        have hprod_real :
            (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) ≤
              (A.card : ℝ) * (minCompleteThreeAPFreeCard (Fin r → ZMod p) : ℝ) := by
          exact_mod_cast hprod_le
        have hr_rpow : (r : ℝ) ^ (1 + ε) ≤ (4 * (k : ℝ)) ^ (1 + ε) := by
          apply Real.rpow_le_rpow (Nat.cast_nonneg r) _ (by linarith)
          exact_mod_cast hr_lt.le
        have hp_n : (p : ℝ) ^ ((n₀ : ℝ) / 2) * (p : ℝ) ^ ((r : ℝ) / 2) =
            (p : ℝ) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr hp.pos)]
          have hadd : (n₀ : ℝ) / 2 + (r : ℝ) / 2 = (n : ℝ) / 2 := by
            have : (n₀ : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
            linarith
          rw [hadd]
        calc
          (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ)
            ≤ (A.card : ℝ) * (minCompleteThreeAPFreeCard (Fin r → ZMod p) : ℝ) := hprod_real
          _ ≤ ((p : ℝ) ^ ((n₀ : ℝ) / 2) * (p : ℝ) ^ ((k : ℝ) / 2)) *
                (C * (r : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((r : ℝ) / 2)) := by
              rw [hAcard]
              gcongr
          _ = C * ((r : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((k : ℝ) / 2)) *
                ((p : ℝ) ^ ((n₀ : ℝ) / 2) * (p : ℝ) ^ ((r : ℝ) / 2)) := by ring
          _ = C * ((r : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((k : ℝ) / 2)) *
                (p : ℝ) ^ ((n : ℝ) / 2) := by rw [hp_n]
          _ ≤ C * ((4 * (k : ℝ)) ^ (1 + ε) * (Real.sqrt p * (n : ℝ) / ((k : ℝ) - 1))) *
                (p : ℝ) ^ ((n : ℝ) / 2) := by gcongr
          _ ≤ C * (n : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((n : ℝ) / 2) := by gcongr

/-- Convenience `[Fact p.Prime]` corollary of
`exists_const_minCompleteThreeAPFreeCard_fin_vec_le`. -/
theorem exists_const_minCompleteThreeAPFreeCard_fin_vec_le_of_ne_two (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) ≤
        C * (n : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((n : ℝ) / 2) :=
  exists_const_minCompleteThreeAPFreeCard_fin_vec_le Fact.out
    (Nat.Prime.odd_of_ne_two Fact.out hp) hε

/-! ### Exact `p^{n/2 + o(n)}` asymptotic and log-ratio limit -/

/-- Two-sided asymptotic bound in prime-order vector spaces: for every fixed odd prime `p`, there
exists a function `g = o(n)` such that `a(3-AP, 𝔽_p^n) = p ^ (n / 2 + g n)` for all `n ≥ 1`. -/
theorem exists_isLittleO_minCompleteThreeAPFreeCard_fin_vec {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) =
          (p : ℝ) ^ ((n : ℝ) / 2 + g n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  let a : ℕ → ℕ := fun n ↦ minCompleteThreeAPFreeCard (Fin n → ZMod p)
  have ha_pos : ∀ n : ℕ, (0 : ℝ) < (a n : ℝ) := fun n ↦ by
    exact_mod_cast one_le_minCompleteThreeAPFreeCard (Fin n → ZMod p)
  let g : ℕ → ℝ := fun n ↦ Real.log (a n : ℝ) / Real.log (p : ℝ) - (n : ℝ) / 2
  refine ⟨g, ?_, fun n _ ↦ ?_⟩
  · obtain ⟨C, hC_pos, hC⟩ :=
      exists_const_minCompleteThreeAPFreeCard_fin_vec_le hp hp_odd (ε := 1) zero_lt_one
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h1 := eventually_log_le_mul_nat (by positivity : 0 < c * Real.log (p : ℝ) / 4)
    have h2 : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log C ≤ (c * Real.log (p : ℝ) / 2) * (n : ℝ) := by
      have htend := tendsto_natCast_atTop_atTop (R := ℝ)
      have hC_tend := Filter.tendsto_atTop.mp htend (Real.log C / (c * Real.log (p : ℝ) / 2))
      filter_upwards [hC_tend] with n hn
      calc
        Real.log C = (c * Real.log (p : ℝ) / 2) * (Real.log C / (c * Real.log (p : ℝ) / 2)) := by
            field_simp [hc.ne', hlogp_pos.ne']
        _ ≤ (c * Real.log (p : ℝ) / 2) * (n : ℝ) := by gcongr
    have h3 : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log 2 / (2 * Real.log (p : ℝ)) ≤ c * (n : ℝ) := by
      have htend := tendsto_natCast_atTop_atTop (R := ℝ)
      have h2_tend := Filter.tendsto_atTop.mp htend (Real.log 2 / (2 * Real.log (p : ℝ)) / c)
      filter_upwards [h2_tend] with n hn
      calc
        Real.log 2 / (2 * Real.log (p : ℝ))
          = c * (Real.log 2 / (2 * Real.log (p : ℝ)) / c) := by field_simp [hc.ne']
        _ ≤ c * (n : ℝ) := by gcongr
    filter_upwards [Filter.eventually_ge_atTop 1, h1, h2, h3] with n hn1 hlog_n hlog_C hlow
    have hlower : -(c * (n : ℝ)) ≤ g n := by
      have hnat := pow_le_two_mul_sq_minCompleteThreeAPFreeCard_fin_vec hp hp_odd n
      have hreal : (p : ℝ) ^ n ≤ 2 * (a n : ℝ) ^ 2 := by exact_mod_cast hnat
      have hlog : (n : ℝ) * Real.log (p : ℝ) ≤ Real.log 2 + 2 * Real.log (a n : ℝ) := by
        have h := Real.log_le_log (by positivity) hreal
        rw [Real.log_pow, Real.log_mul (by norm_num) (pow_ne_zero 2 (ha_pos n).ne'),
          Real.log_pow] at h
        simpa using h
      have hg_low : -(Real.log 2 / (2 * Real.log (p : ℝ))) ≤ g n := by
        dsimp [g]
        rw [neg_le_sub_iff_le_add]
        have hdiv : ((n : ℝ) * Real.log (p : ℝ) - Real.log 2) / (2 * Real.log (p : ℝ)) ≤
            Real.log (a n : ℝ) / Real.log (p : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hlogp_pos]
          nlinarith
        linarith [show ((n : ℝ) * Real.log (p : ℝ) - Real.log 2) / (2 * Real.log (p : ℝ)) =
          (n : ℝ) / 2 - Real.log 2 / (2 * Real.log (p : ℝ)) by field_simp [hlogp_pos.ne']]
      linarith
    have hupper : g n ≤ c * (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hCn := hC n hn1
      have hpow2 : (n : ℝ) ^ ((1 : ℝ) + 1) = (n : ℝ) ^ (2 : ℕ) := by
        rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hpn : (p : ℝ) ^ ((n : ℝ) / 2) = Real.exp (Real.log (p : ℝ) * ((n : ℝ) / 2)) :=
        Real.rpow_def_of_pos hp_pos _
      rw [hpow2, hpn] at hCn
      have hlog :
          Real.log (a n : ℝ) ≤
            Real.log C + 2 * Real.log (n : ℝ) + Real.log (p : ℝ) * ((n : ℝ) / 2) := by
        have h := Real.log_le_log (ha_pos n) hCn
        rw [Real.log_mul (mul_pos hC_pos (pow_pos hn_pos 2)).ne' (Real.exp_pos _).ne',
          Real.log_mul hC_pos.ne' (pow_pos hn_pos 2).ne', Real.log_pow, Real.log_exp] at h
        simpa using h
      have hg_up : g n ≤ (Real.log C + 2 * Real.log (n : ℝ)) / Real.log (p : ℝ) := by
        dsimp [g]
        rw [sub_le_iff_le_add, div_le_iff₀ hlogp_pos]
        have hmul :
            ((Real.log C + 2 * Real.log (n : ℝ)) / Real.log (p : ℝ) + (n : ℝ) / 2) *
              Real.log (p : ℝ) =
              Real.log C + 2 * Real.log (n : ℝ) + Real.log (p : ℝ) * ((n : ℝ) / 2) := by
          field_simp [hlogp_pos.ne']
        linarith
      calc
        g n ≤ (Real.log C + 2 * Real.log (n : ℝ)) / Real.log (p : ℝ) := hg_up
        _ ≤ ((c * Real.log (p : ℝ) / 2) * (n : ℝ) +
              2 * ((c * Real.log (p : ℝ) / 4) * (n : ℝ))) / Real.log (p : ℝ) := by gcongr
        _ = c * (n : ℝ) := by field_simp [hlogp_pos.ne']; ring
    simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
      abs_le.mpr ⟨hlower, hupper⟩
  · have hexp : (n : ℝ) / 2 + g n = Real.log (a n : ℝ) / Real.log (p : ℝ) := by
      dsimp [g]; ring
    rw [hexp, Real.rpow_def_of_pos hp_pos]
    have hmul : Real.log (p : ℝ) * (Real.log (a n : ℝ) / Real.log (p : ℝ)) =
        Real.log (a n : ℝ) := by
      field_simp [hlogp_pos.ne']
    rw [hmul, Real.exp_log (ha_pos n)]

/-- Natural-logarithm ratio limit: `log a(3-AP, 𝔽_p^n) / (n * log p) → 1 / 2` as `n → ∞`. -/
theorem tendsto_log_minCompleteThreeAPFreeCard_div {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) /
          ((n : ℝ) * Real.log p))
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  obtain ⟨g, hg, heq⟩ := exists_isLittleO_minCompleteThreeAPFreeCard_fin_vec hp hp_odd
  have hdiv :
      Filter.Tendsto (fun n : ℕ ↦ 1 / 2 + g n / (n : ℝ)) Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using tendsto_const_nhds.add hg.tendsto_div_nhds_zero
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [heq n hn1, Real.rpow_def_of_pos hp_pos, Real.log_exp]
  field_simp [hn_pos.ne', hlogp_pos.ne']

/-- Base-`p` logarithm ratio limit: `log_p a(3-AP, 𝔽_p^n) / n → 1 / 2` as `n → ∞`. -/
theorem tendsto_logb_minCompleteThreeAPFreeCard_div {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.logb p (minCompleteThreeAPFreeCard (Fin n → ZMod p) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := tendsto_log_minCompleteThreeAPFreeCard_div hp hp_odd
  refine h.congr fun n ↦ ?_
  simp only [Real.logb]
  ring

/-- Concrete non-vacuity check for the all-dimension vector-space upper bound at `p = 3` and
`ε = 1 / 2`. -/
theorem vector_main_nonvacuous_three :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (minCompleteThreeAPFreeCard (Fin n → ZMod 3) : ℝ) ≤
        C * (n : ℝ) ^ ((1 : ℝ) + 1 / 2) * (3 : ℝ) ^ ((n : ℝ) / 2) :=
  exists_const_minCompleteThreeAPFreeCard_fin_vec_le Nat.prime_three (by decide) (by norm_num)

end Papers.arxiv_2606_30186
