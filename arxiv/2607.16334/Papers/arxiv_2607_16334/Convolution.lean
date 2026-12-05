module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, "A Hypergraph Tutte Polynomial", arXiv:2607.16334,
   https://arxiv.org/abs/2607.16334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16334.KPolymatroidTutte
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-!
# Convolution Formula for the `k`-Polymatroid Tutte Polynomial

This module formalizes Subsection 3.4 of Berrekkal, Ellis-Monaghan, and Moody (`arXiv:2607.16334v1`)
under standard Lean axioms: the convolution product on polymatroids, its unit and associativity,
the polymatroid zeta function `ζ(x, y)` and its convolution inverse and parity-product lemmas, the
intermediate signed-weight convolutions with `T_k(0, y + 1)` and `T_k(x + 1, 0)` for even `k`, and
the `k`-polymatroid Tutte convolution theorem (`thm: conv`) for odd and even `k`.

## Main declarations
- `restrict_contract_eq_contract_restrict`: minor commutation `(P|_A) / B = (P / B)|_{A \ B}`.
- `polyConv`, `polyDeltaUnit`, `polyConv_right_id`, `polyConv_left_id`, `polyConv_assoc`:
  polymatroid convolution product, identity `δ`, and associativity.
- `polyZeta`, `polyZeta_eq_pow_r_mul_pow_kDual_r`, `zeta_conv_zeta_eq_kPolyTutte`,
  `zeta_conv_zeta_eq_kPolyTutte_right_zero`, `zeta_conv_zeta_eq_kPolyTutte_left_zero`:
  polymatroid zeta function `ζ_k(x, y)(P) = x^{r(P)} y^{r^*(P)}` and factorization of `T_k`.
- `zeta_conv_inv_right`, `zeta_conv_inv_left`, `polySignedTwoPow`, `zeta_conv_prod_even`,
  `zeta_conv_prod_odd`: inverse and parity-product lemmas for `ζ_k` when `η ^ k = -1`.
- `kPolyTutte_left_zero_conv_signedTwoPow_even`, `signedTwoPow_conv_kPolyTutte_right_zero_even`:
  intermediate signed-weight convolutions for even `k`.
- `eval₂_kPolyTutte_conv_odd`, `kPolyTutte_conv_odd`, `eval₂_kPolyTutte_conv_even_kDual`,
  `kPolyTutte_conv_even_kDual`, `eval₂_kPolyTutte_conv_even_contract`,
  `kPolyTutte_conv_even_contract`: main convolution formulas in `R` and `MvPolynomial (Fin 2) ℤ`.

## Source correspondence
- Proposition L856 (`paper_axv.tex`, Section 3.4): `polyConv`, `polyDeltaUnit`,
  `polyConv_right_id`, `polyConv_left_id`, `polyConv_assoc`,
  `restrict_contract_eq_contract_restrict`.
- Zeta factorization L918–929 (`paper_axv.tex`, Section 3.4): `polyZeta`,
  `polyZeta_eq_pow_r_mul_pow_kDual_r`, `zeta_conv_zeta_eq_kPolyTutte`,
  `zeta_conv_zeta_eq_kPolyTutte_right_zero`, `zeta_conv_zeta_eq_kPolyTutte_left_zero`.
- `lem: zetainverse` (`paper_axv.tex`, line 932): `zeta_conv_inv_right`, `zeta_conv_inv_left`.
- `lem: zetaproduct` (`paper_axv.tex`, line 967): `zeta_conv_prod_even`, `zeta_conv_prod_odd`.
- `thm: conv` (`paper_axv.tex`, line 900) and lines 1124, 1222:
  `kPolyTutte_left_zero_conv_signedTwoPow_even`, `signedTwoPow_conv_kPolyTutte_right_zero_even`,
  `eval₂_kPolyTutte_conv_odd`, `kPolyTutte_conv_odd`, `eval₂_kPolyTutte_conv_even_kDual`,
  `kPolyTutte_conv_even_kDual`, `eval₂_kPolyTutte_conv_even_contract`,
  `kPolyTutte_conv_even_contract`.

## Formalization Notes
None (in `thm: conv` (ii), the compiled proof introduces `η ∈ ℂ` with `η ^ k = -1`, which exists
only for `k ≥ 1`; we establish `thm: conv` (ii) unconditionally for all even `k : ℕ`, including
`k = 0`, and over every commutative ring `R`).
-/

public section

namespace Papers.arxiv_2607_16334

open scoped BigOperators Finset

section Convolution

variable {α : Type*}

/-! ### 1. Polymatroid Minor Commutation and Combinatorial Helpers -/

/-- Restricting a polymatroid `P` to `A` and then contracting `B ⊆ A` agrees with contracting `B`
first and then restricting to `A \ B` (in particular when `B ⊆ A` and `A ⊆ P.E`). -/
theorem restrict_contract_eq_contract_restrict {P : Polymatroid α} {A B : Set α} (hBA : B ⊆ A) :
    (P.restrict A).contract B = (P.contract B).restrict (A \ B) := by
  refine Polymatroid.ext (by ext x; simp only [Polymatroid.contract_ground,
      Polymatroid.restrict_ground, Set.mem_sdiff, Set.mem_inter_iff]; tauto) fun X hX ↦ ?_
  rw [Polymatroid.contract_ground, Polymatroid.restrict_ground] at hX
  have hXA : X ⊆ A := fun x hx ↦ (hX hx).1.2
  have hXsub : X ⊆ (P.E \ B) ∩ (A \ B) := fun x hx ↦
    ⟨⟨(hX hx).1.1, (hX hx).2⟩, ⟨(hX hx).1.2, (hX hx).2⟩⟩
  rw [Polymatroid.contract_rk, Polymatroid.restrict_rk_of_subset (P.contract B) hXsub,
    Polymatroid.contract_rk, Polymatroid.restrict_rk, Polymatroid.restrict_rk]
  have h1 : (X ∪ B) ∩ (P.E ∩ A) = (X ∪ B) ∩ P.E := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union]
    exact ⟨fun ⟨h, hE, _⟩ ↦ ⟨h, hE⟩, fun ⟨h, hE⟩ ↦ ⟨h, hE, h.elim (fun hx ↦ hXA hx) (hBA ·)⟩⟩
  have h2 : B ∩ (P.E ∩ A) = B ∩ P.E := by
    ext x; simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨hb, hE, _⟩ ↦ ⟨hb, hE⟩, fun ⟨hb, hE⟩ ↦ ⟨hb, hE, hBA hb⟩⟩
  rw [h1, h2, P.rk_inter_ground, P.rk_inter_ground]

private lemma restrict_of_subset {P : Polymatroid α} {A B : Set α} (hBA : B ⊆ A) :
    (P.restrict A).restrict B = P.restrict B := by
  rw [Polymatroid.restrict_restrict, Set.inter_eq_right.mpr hBA]

private lemma coe_groundFinset (P : Polymatroid α) : (groundFinset P : Set α) = P.E := by
  ext x; simp

private lemma groundFinset_eq_empty_iff (P : Polymatroid α) :
    groundFinset P = ∅ ↔ P.E = ∅ := by
  rw [← Finset.coe_eq_empty, coe_groundFinset]

private lemma card_groundFinset_eq_zero_of_empty {P : Polymatroid α} (hE : P.E = ∅) :
    (groundFinset P).card = 0 :=
  Finset.card_eq_zero.mpr ((groundFinset_eq_empty_iff P).mpr hE)

private lemma r_eq_zero_of_empty {P : Polymatroid α} (hE : P.E = ∅) : P.r = 0 := by
  rw [Polymatroid.r_def, hE, P.rk_empty]

private lemma groundFinset_restrict {P : Polymatroid α} {A : Finset α}
    (hA : A ⊆ groundFinset P) : groundFinset (P.restrict (A : Set α)) = A := by
  ext x; simp only [mem_groundFinset, Polymatroid.restrict_ground, Set.mem_inter_iff,
    Finset.mem_coe]
  exact ⟨And.right, fun hx ↦ ⟨mem_groundFinset.mp (hA hx), hx⟩⟩

private lemma groundFinset_contract [DecidableEq α] (P : Polymatroid α) (A : Finset α) :
    groundFinset (P.contract (A : Set α)) = groundFinset P \ A := by ext x; simp

private lemma r_restrict (P : Polymatroid α) (A : Set α) : (P.restrict A).r = P.rk A := by
  rw [Polymatroid.r_def, Polymatroid.restrict_ground, Polymatroid.restrict_rk, Set.inter_self,
    Set.inter_comm, P.rk_inter_ground]

private lemma r_contract (P : Polymatroid α) (A : Set α) :
    (P.contract A).r = P.r - P.rk A := by
  have hu : ((P.E \ A) ∪ A) ∩ P.E = P.E := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
    exact ⟨And.right, fun hx ↦ ⟨by by_cases hxA : x ∈ A <;> tauto, hx⟩⟩
  conv_lhs => rw [Polymatroid.r_def]
  rw [Polymatroid.contract_ground, Polymatroid.contract_rk,
    ← P.rk_inter_ground ((P.E \ A) ∪ A), hu, P.rk_ground]

private lemma r_sub_rk_le_mul_card_sdiff {k : ℕ} {P : Polymatroid α} (hP : P.IsKPolymatroid k)
    {A : Finset α} (hA : A ⊆ groundFinset P) :
    P.r - P.rk (A : Set α) ≤ k * ((groundFinset P).card - A.card) := by
  classical
  have h := (hP.contract (A : Set α)).r_le_mul_ncard
  rwa [r_contract, ← card_groundFinset, groundFinset_contract,
    Finset.card_sdiff_of_subset hA] at h

private lemma sum_powerset_sigma_sdiff [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (E : Finset α) (F : Finset α → Finset α → M) :
    (∑ p ∈ E.powerset.sigma (fun A ↦ A.powerset), F p.1 p.2) =
      ∑ q ∈ E.powerset.sigma (fun B ↦ (E \ B).powerset), F (q.1 ∪ q.2) q.1 := by
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩)
    (fun p hp ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨hA, hB⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans (Finset.mem_powerset.mp hA)),
          Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hA) Finset.Subset.rfl)⟩)
    (fun ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ hEq ↦ by
      have hBA₁ := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).2
      have hBA₂ := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).2
      have hB : B₁ = B₂ := (Sigma.mk.inj_iff.mp hEq).1; subst hB
      have hS : A₁ \ B₁ = A₂ \ B₁ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      ext x
      · rw [← Finset.union_sdiff_of_subset hBA₁, ← Finset.union_sdiff_of_subset hBA₂, hS]
      · rfl)
    (fun ⟨B, C⟩ hq ↦ by
      rcases Finset.mem_sigma.mp hq with ⟨hB, hC⟩
      have hBE := Finset.mem_powerset.mp hB
      have hCEB := Finset.mem_powerset.mp hC
      exact ⟨⟨B ∪ C, B⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hBE (hCEB.trans Finset.sdiff_subset)),
        Finset.mem_powerset.mpr Finset.subset_union_left⟩,
        by simp [Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right hCEB)]⟩)
    fun ⟨A, B⟩ hp ↦ by
      rw [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2)]

private lemma sum_powerset_pow_mul_pow {R : Type*} [CommRing R] (S : Finset α) (a b : R) :
    ∑ A ∈ S.powerset, a ^ A.card * b ^ (S.card - A.card) = (a + b) ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert e S he ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem he]
    · have h1 : ∑ A ∈ S.powerset, a ^ A.card * b ^ (S.card + 1 - A.card) =
          b * ∑ A ∈ S.powerset, a ^ A.card * b ^ (S.card - A.card) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hle : A.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        rw [show S.card + 1 - A.card = (S.card - A.card) + 1 by omega, pow_succ]; ring
      have h2 : ∑ A ∈ S.powerset.image (insert e), a ^ A.card * b ^ (S.card + 1 - A.card) =
          a * ∑ B ∈ S.powerset, a ^ B.card * b ^ (S.card - B.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun B hB ↦ ?_
          have heB : e ∉ B := fun h ↦ he (Finset.mem_powerset.mp hB h)
          rw [Finset.card_insert_of_notMem heB, Nat.add_sub_add_right, pow_succ]; ring
        · intro B₁ hB₁ B₂ hB₂ hEq
          have h1' : e ∉ B₁ := fun h ↦ he (Finset.mem_powerset.mp hB₁ h)
          have h2' : e ∉ B₂ := fun h ↦ he (Finset.mem_powerset.mp hB₂ h)
          ext x; by_cases hx : x = e
          · subst hx; simp [h1', h2']
          · simpa [hx] using congrArg (x ∈ ·) hEq
      rw [h1, h2, ih, pow_succ]; ring
    · rw [Finset.disjoint_left]; intro A hA hAim
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hAim
      exact he (Finset.mem_powerset.mp hA (Finset.mem_insert_self e B))

private lemma neg_one_pow_eq_of_even_add {R : Type*} [CommRing R] {u v : ℕ}
    (h : Even (u + v)) : (-1 : R) ^ u = (-1 : R) ^ v := by
  calc (-1 : R) ^ u
      = (-1 : R) ^ u * ((-1 : R) ^ v * (-1 : R) ^ v) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : R) ^ (u + v) * (-1 : R) ^ v := by rw [← mul_assoc, ← pow_add]
    _ = (-1 : R) ^ v := by rw [h.neg_one_pow, one_mul]

/-! ### 2. Convolution Product, Identity `δ`, and Associativity -/

/-- Convolution product `(f ∘ g)(P) = ∑ A ⊆ E(P), f(P|_A) * g(P / A)` of polymatroid invariants
valued in a semiring `R`. -/
noncomputable def polyConv {R : Type*} [Semiring R] (f g : Polymatroid α → R)
    (P : Polymatroid α) : R :=
  ∑ A ∈ (groundFinset P).powerset, f (P.restrict (A : Set α)) * g (P.contract (A : Set α))

lemma polyConv_def {R : Type*} [Semiring R] (f g : Polymatroid α → R) (P : Polymatroid α) :
    polyConv f g P =
      ∑ A ∈ (groundFinset P).powerset, f (P.restrict (A : Set α)) * g (P.contract (A : Set α)) :=
  by rfl

/-- Convolution identity element `δ(P)`, equal to `1` if `P.E = ∅` and `0` otherwise. -/
noncomputable def polyDeltaUnit {R : Type*} [Zero R] [One R] (P : Polymatroid α) : R := by
  classical exact if P.E = ∅ then 1 else 0

@[simp] lemma polyDeltaUnit_of_empty {R : Type*} [Zero R] [One R] {P : Polymatroid α}
    (h : P.E = ∅) : (polyDeltaUnit P : R) = 1 := by classical simp [polyDeltaUnit, h]

@[simp] lemma polyDeltaUnit_of_nonempty {R : Type*} [Zero R] [One R] {P : Polymatroid α}
    (h : P.E ≠ ∅) : (polyDeltaUnit P : R) = 0 := by classical simp [polyDeltaUnit, h]

private lemma mul_polyDeltaUnit_eq {R : Type*} [Semiring R] {P : Polymatroid α} {c : R}
    (hc : P.E = ∅ → c = 1) : c * polyDeltaUnit P = polyDeltaUnit P := by
  by_cases hE : P.E = ∅
  · rw [polyDeltaUnit_of_empty hE, hc hE, mul_one]
  · rw [polyDeltaUnit_of_nonempty hE, mul_zero]

private lemma zero_pow_card_eq_delta {R : Type*} [CommRing R] (P : Polymatroid α) :
    (0 : R) ^ (groundFinset P).card = polyDeltaUnit P := by
  by_cases hE : P.E = ∅
  · rw [card_groundFinset_eq_zero_of_empty hE, pow_zero, polyDeltaUnit_of_empty hE]
  · have hc : (groundFinset P).card ≠ 0 :=
      Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr
        (mt (groundFinset_eq_empty_iff P).mp hE))
    rw [zero_pow hc, polyDeltaUnit_of_nonempty hE]

private lemma sum_neg_one_pow_sdiff_eq_delta {R : Type*} [CommRing R] (P : Polymatroid α) :
    (∑ A ∈ (groundFinset P).powerset, (-1 : R) ^ ((groundFinset P).card - A.card)) =
      polyDeltaUnit P := by
  have hsum := sum_powerset_pow_mul_pow (groundFinset P) (1 : R) (-1 : R)
  simp only [one_pow, one_mul, add_neg_cancel] at hsum
  rw [hsum, zero_pow_card_eq_delta]

private lemma sum_neg_one_pow_card_eq_delta {R : Type*} [CommRing R] (P : Polymatroid α) :
    (∑ A ∈ (groundFinset P).powerset, (-1 : R) ^ A.card) = polyDeltaUnit P := by
  have hsum := sum_powerset_pow_mul_pow (groundFinset P) (-1 : R) (1 : R)
  simp only [one_pow, mul_one, neg_add_cancel] at hsum
  rw [hsum, zero_pow_card_eq_delta]

/-- Right identity law `(f ∘ δ)(P) = f(P)` for polymatroid convolution. -/
@[simp] theorem polyConv_right_id {R : Type*} [Semiring R] (f : Polymatroid α → R)
    (P : Polymatroid α) : polyConv f polyDeltaUnit P = f P := by
  classical
  rw [polyConv_def, Finset.sum_eq_single (groundFinset P)]
  · rw [coe_groundFinset, Polymatroid.restrict_ground_eq,
      polyDeltaUnit_of_empty (by simp), mul_one]
  · intro A hA hne
    have hsub := Finset.mem_powerset.mp hA
    have hneE : (P.contract (A : Set α)).E ≠ ∅ := fun hEmpty ↦
      hne <| Finset.Subset.antisymm hsub fun x hx ↦ by
        by_contra hxA
        have hx' : x ∈ (P.contract (A : Set α)).E := ⟨mem_groundFinset.mp hx, hxA⟩
        rw [hEmpty] at hx'; exact hx'
    rw [polyDeltaUnit_of_nonempty hneE, mul_zero]
  · exact fun hmem ↦ (hmem (Finset.mem_powerset.mpr Finset.Subset.rfl)).elim

/-- Left identity law `(δ ∘ f)(P) = f(P)` for polymatroid convolution. -/
@[simp] theorem polyConv_left_id {R : Type*} [Semiring R] (f : Polymatroid α → R)
    (P : Polymatroid α) : polyConv polyDeltaUnit f P = f P := by
  classical
  rw [polyConv_def, Finset.sum_eq_single ∅]
  · rw [Finset.coe_empty, polyDeltaUnit_of_empty (by simp), Polymatroid.contract_empty, one_mul]
  · intro A hA hne
    obtain ⟨x, hxA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hneE : (P.restrict (A : Set α)).E ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨x, mem_groundFinset.mp (Finset.mem_powerset.mp hA hxA), hxA⟩
    rw [polyDeltaUnit_of_nonempty hneE, zero_mul]
  · exact fun hmem ↦ (hmem (Finset.mem_powerset.mpr (Finset.empty_subset _))).elim

/-- Associativity `((f ∘ g) ∘ h)(P) = (f ∘ (g ∘ h))(P)` of polymatroid convolution. -/
theorem polyConv_assoc {R : Type*} [Semiring R] (f g h : Polymatroid α → R)
    (P : Polymatroid α) : polyConv (polyConv f g) h P = polyConv f (polyConv g h) P := by
  classical
  simp only [polyConv_def]
  have hLHS : (∑ A ∈ (groundFinset P).powerset,
        (∑ B ∈ (groundFinset (P.restrict (A : Set α))).powerset,
          f ((P.restrict (A : Set α)).restrict (B : Set α)) *
            g ((P.restrict (A : Set α)).contract (B : Set α))) *
          h (P.contract (A : Set α))) =
      ∑ p ∈ (groundFinset P).powerset.sigma (fun A ↦ A.powerset),
        (f ((P.restrict (p.1 : Set α)).restrict (p.2 : Set α)) *
          g ((P.restrict (p.1 : Set α)).contract (p.2 : Set α)) *
          h (P.contract (p.1 : Set α))) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [groundFinset_restrict (Finset.mem_powerset.mp hA), Finset.sum_mul]
  rw [hLHS, sum_powerset_sigma_sdiff (groundFinset P)
    (fun A B ↦ f ((P.restrict (A : Set α)).restrict (B : Set α)) *
      g ((P.restrict (A : Set α)).contract (B : Set α)) *
      h (P.contract (A : Set α))), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [groundFinset_contract P B, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  dsimp only
  have hdisj : Disjoint B C := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hC)
  have hsub : (B : Set α) ⊆ ((B ∪ C : Finset α) : Set α) :=
    Finset.coe_subset.mpr Finset.subset_union_left
  have hsdiff : ((B ∪ C : Finset α) : Set α) \ (B : Set α) = (C : Set α) := by
    rw [← Finset.coe_sdiff, Finset.union_sdiff_cancel_left hdisj]
  rw [restrict_of_subset hsub, restrict_contract_eq_contract_restrict hsub, hsdiff,
    Finset.coe_union, ← Polymatroid.contract_contract, mul_assoc]

private lemma polyConv_assoc_fn {R : Type*} [Semiring R] (f g h : Polymatroid α → R) :
    polyConv (polyConv f g) h = polyConv f (polyConv g h) :=
  funext (polyConv_assoc f g h)

private lemma polyConv_congr_isKPolymatroid {R : Type*} [Semiring R] {k : ℕ}
    {f₁ f₂ g₁ g₂ : Polymatroid α → R} {P : Polymatroid α} (hP : P.IsKPolymatroid k)
    (hf : ∀ ⦃Q : Polymatroid α⦄, Q.IsKPolymatroid k → f₁ Q = f₂ Q)
    (hg : ∀ ⦃Q : Polymatroid α⦄, Q.IsKPolymatroid k → g₁ Q = g₂ Q) :
    polyConv f₁ g₁ P = polyConv f₂ g₂ P := by
  rw [polyConv_def, polyConv_def]
  exact Finset.sum_congr rfl fun A _ ↦ by
    rw [hf (hP.restrict (A : Set α)), hg (hP.contract (A : Set α))]

/-! ### 3. Polymatroid Zeta Function and `T_k` Factorization -/

/-- Polymatroid zeta function `ζ_k(x, y)(P) = x^{r(P)} * y^{k |E(P)| - r(P)}`. On any
`k`-polymatroid `P`, the exponent of `y` equals the `k`-dual rank `r^*(P)`. -/
noncomputable def polyZeta {R : Type*} [Semiring R] (k : ℕ) (x y : R)
    (P : Polymatroid α) : R :=
  x ^ P.r * y ^ (k * (groundFinset P).card - P.r)

lemma polyZeta_def {R : Type*} [Semiring R] (k : ℕ) (x y : R) (P : Polymatroid α) :
    polyZeta k x y P = x ^ P.r * y ^ (k * (groundFinset P).card - P.r) := by rfl

/-- On any `k`-polymatroid `P`, `ζ_k(x, y)(P) = x^{r(P)} * y^{r^*(P)}` where `r^*(P)` is the
total rank of `P.kDual hP`. -/
lemma polyZeta_eq_pow_r_mul_pow_kDual_r {R : Type*} [Semiring R] {k : ℕ} {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) (x y : R) :
    polyZeta k x y P = x ^ P.r * y ^ (P.kDual hP).r := by
  rw [polyZeta_def, Polymatroid.kDual_r P hP, card_groundFinset]

private lemma polyZeta_of_empty {R : Type*} [Semiring R] {k : ℕ} {P : Polymatroid α}
    (hE : P.E = ∅) (x y : R) : polyZeta k x y P = 1 := by
  rw [polyZeta_def, card_groundFinset_eq_zero_of_empty hE, r_eq_zero_of_empty hE,
    mul_zero, Nat.sub_self, pow_zero, pow_zero, mul_one]

private lemma polyZeta_mul_same {R : Type*} [CommRing R] {k : ℕ} {Q : Polymatroid α}
    (hQ : Q.IsKPolymatroid k) (a x y : R) :
    polyZeta k (a * x) (a * y) Q = a ^ (k * (groundFinset Q).card) * polyZeta k x y Q := by
  have hr : Q.r ≤ k * (groundFinset Q).card := by
    simpa only [card_groundFinset] using hQ.r_le_mul_ncard
  rw [polyZeta_def, polyZeta_def, mul_pow, mul_pow]
  calc (a ^ Q.r * x ^ Q.r) *
        (a ^ (k * (groundFinset Q).card - Q.r) * y ^ (k * (groundFinset Q).card - Q.r))
      = (a ^ Q.r * a ^ (k * (groundFinset Q).card - Q.r)) *
          (x ^ Q.r * y ^ (k * (groundFinset Q).card - Q.r)) := by ring
    _ = a ^ (k * (groundFinset Q).card) *
          (x ^ Q.r * y ^ (k * (groundFinset Q).card - Q.r)) := by
          rw [← pow_add, Nat.add_sub_of_le hr]

private lemma polyZeta_restrict_mul_contract_same {R : Type*} [CommRing R] {k : ℕ}
    {P : Polymatroid α} (hP : P.IsKPolymatroid k) {A : Finset α}
    (hA : A ∈ (groundFinset P).powerset) (x y : R) :
    polyZeta k x y (P.restrict (A : Set α)) * polyZeta k x y (P.contract (A : Set α)) =
      polyZeta k x y P := by
  classical
  have hsub := Finset.mem_powerset.mp hA
  have hc_le : A.card ≤ (groundFinset P).card := Finset.card_le_card hsub
  have hr_le : P.rk (A : Set α) ≤ P.r := P.rk_le_r _
  have hk_A : P.rk (A : Set α) ≤ k * A.card := rk_le_mul_card hP A
  have hk_C : P.r - P.rk (A : Set α) ≤ k * ((groundFinset P).card - A.card) :=
    r_sub_rk_le_mul_card_sdiff hP hsub
  have hmul : k * A.card + k * ((groundFinset P).card - A.card) = k * (groundFinset P).card := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hc_le]
  rw [polyZeta_def, polyZeta_def, polyZeta_def, groundFinset_restrict hsub,
    groundFinset_contract, Finset.card_sdiff_of_subset hsub, r_restrict, r_contract]
  have hx : x ^ P.rk (A : Set α) * x ^ (P.r - P.rk (A : Set α)) = x ^ P.r := by
    rw [← pow_add, Nat.add_sub_of_le hr_le]
  have hy : y ^ (k * A.card - P.rk (A : Set α)) *
      y ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))) =
      y ^ (k * (groundFinset P).card - P.r) := by rw [← pow_add]; congr 1; omega
  calc (x ^ P.rk (A : Set α) * y ^ (k * A.card - P.rk (A : Set α))) *
        (x ^ (P.r - P.rk (A : Set α)) *
          y ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))))
      = (x ^ P.rk (A : Set α) * x ^ (P.r - P.rk (A : Set α))) *
          (y ^ (k * A.card - P.rk (A : Set α)) *
            y ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α)))) := by ring
    _ = x ^ P.r * y ^ (k * (groundFinset P).card - P.r) := by rw [hx, hy]

/-- Convolution factorization `(ζ_k(1, y) ∘ ζ_k(x, 1))(P) = T_k(P; x + 1, y + 1)`. -/
theorem zeta_conv_zeta_eq_kPolyTutte {R : Type*} [CommRing R] (k : ℕ) (P : Polymatroid α)
    (x y : R) :
    polyConv (polyZeta k 1 y) (polyZeta k x 1) P =
      MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, y + 1] (kPolyTutte k P) := by
  rw [polyConv_def, eval₂_kPolyTutte]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [polyZeta_def, polyZeta_def, groundFinset_restrict (Finset.mem_powerset.mp hA),
    r_restrict, r_contract]
  simp only [one_pow, one_mul, mul_one, add_sub_cancel_right]
  exact mul_comm _ _

/-- Specialization `(ζ_k(1, -1) ∘ ζ_k(x, 1))(P) = T_k(P; x + 1, 0)`. -/
theorem zeta_conv_zeta_eq_kPolyTutte_right_zero {R : Type*} [CommRing R] (k : ℕ)
    (P : Polymatroid α) (x : R) :
    polyConv (polyZeta k 1 (-1)) (polyZeta k x 1) P =
      MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, 0] (kPolyTutte k P) := by
  simpa using zeta_conv_zeta_eq_kPolyTutte k P x (-1)

/-- Specialization `(ζ_k(1, y) ∘ ζ_k(-1, 1))(P) = T_k(P; 0, y + 1)`. -/
theorem zeta_conv_zeta_eq_kPolyTutte_left_zero {R : Type*} [CommRing R] (k : ℕ)
    (P : Polymatroid α) (y : R) :
    polyConv (polyZeta k 1 y) (polyZeta k (-1) 1) P =
      MvPolynomial.eval₂ (Int.castRingHom R) ![0, y + 1] (kPolyTutte k P) := by
  simpa using zeta_conv_zeta_eq_kPolyTutte k P (-1) y

/-! ### 4. Zeta Convolution Inverse and Parity Product Lemmas -/

/-- Right convolution inverse for `ζ_k`: if `P` is a `k`-polymatroid and `η ^ k = -1`, then
`(ζ_k(x, y) ∘ ζ_k(η x, η y))(P) = δ(P)`. -/
theorem zeta_conv_inv_right {R : Type*} [CommRing R] {k : ℕ} {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) {η : R} (hroot : η ^ k = -1) (x y : R) :
    polyConv (polyZeta k x y) (polyZeta k (η * x) (η * y)) P = polyDeltaUnit P := by
  classical
  rw [polyConv_def]
  have hsum : (∑ A ∈ (groundFinset P).powerset,
        polyZeta k x y (P.restrict (A : Set α)) *
          polyZeta k (η * x) (η * y) (P.contract (A : Set α))) =
      polyZeta k x y P *
        ∑ A ∈ (groundFinset P).powerset, (-1 : R) ^ ((groundFinset P).card - A.card) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [polyZeta_mul_same (hP.contract (A : Set α)), groundFinset_contract,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA), pow_mul, hroot,
      ← polyZeta_restrict_mul_contract_same hP hA x y]; ring
  rw [hsum, sum_neg_one_pow_sdiff_eq_delta,
    mul_polyDeltaUnit_eq (fun hE ↦ polyZeta_of_empty hE x y)]

/-- Left convolution inverse for `ζ_k`: if `P` is a `k`-polymatroid and `η ^ k = -1`, then
`(ζ_k(η x, η y) ∘ ζ_k(x, y))(P) = δ(P)`. -/
theorem zeta_conv_inv_left {R : Type*} [CommRing R] {k : ℕ} {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) {η : R} (hroot : η ^ k = -1) (x y : R) :
    polyConv (polyZeta k (η * x) (η * y)) (polyZeta k x y) P = polyDeltaUnit P := by
  rw [polyConv_def]
  have hsum : (∑ A ∈ (groundFinset P).powerset,
        polyZeta k (η * x) (η * y) (P.restrict (A : Set α)) *
          polyZeta k x y (P.contract (A : Set α))) =
      polyZeta k x y P * ∑ A ∈ (groundFinset P).powerset, (-1 : R) ^ A.card := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [polyZeta_mul_same (hP.restrict (A : Set α)),
      groundFinset_restrict (Finset.mem_powerset.mp hA), pow_mul, hroot,
      ← polyZeta_restrict_mul_contract_same hP hA x y]; ring
  rw [hsum, sum_neg_one_pow_card_eq_delta,
    mul_polyDeltaUnit_eq (fun hE ↦ polyZeta_of_empty hE x y)]

/-- Signed power-of-two weight `g(P) = 2^{|E(P)|} * (-1)^{|E(P)| + r(P)}` arising in the even-`k`
convolution factorization. -/
noncomputable def polySignedTwoPow {R : Type*} [CommRing R] (P : Polymatroid α) : R :=
  2 ^ (groundFinset P).card * (-1 : R) ^ ((groundFinset P).card + P.r)

lemma polySignedTwoPow_def {R : Type*} [CommRing R] (P : Polymatroid α) :
    polySignedTwoPow P =
      2 ^ (groundFinset P).card * (-1 : R) ^ ((groundFinset P).card + P.r) := by rfl

private lemma zeta_prod_summand_eq {R : Type*} [CommRing R] {k : ℕ} {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) {η : R} (hroot : η ^ k = -1) {A : Finset α}
    (hA : A ∈ (groundFinset P).powerset) :
    polyZeta k (-η) η (P.restrict (A : Set α)) * polyZeta k η (-η) (P.contract (A : Set α)) =
      (-1 : R) ^ ((groundFinset P).card + P.r) *
        ((-1 : R) ^ k) ^ ((groundFinset P).card - A.card) := by
  classical
  have hsub := Finset.mem_powerset.mp hA
  have hc_le : A.card ≤ (groundFinset P).card := Finset.card_le_card hsub
  have hr_le : P.rk (A : Set α) ≤ P.r := P.rk_le_r _
  have hk_C : P.r - P.rk (A : Set α) ≤ k * ((groundFinset P).card - A.card) :=
    r_sub_rk_le_mul_card_sdiff hP hsub
  have hL : polyZeta k (-η) η (P.restrict (A : Set α)) =
      (-1 : R) ^ A.card * (-1 : R) ^ P.rk (A : Set α) := by
    have h := polyZeta_mul_same (hP.restrict (A : Set α)) η (-1 : R) 1
    rw [mul_neg_one, mul_one] at h
    rw [h, groundFinset_restrict hsub, pow_mul, hroot, polyZeta_def, r_restrict, one_pow, mul_one]
  have hR : polyZeta k η (-η) (P.contract (A : Set α)) =
      (-1 : R) ^ ((groundFinset P).card - A.card) *
        (-1 : R) ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))) := by
    have h := polyZeta_mul_same (hP.contract (A : Set α)) η 1 (-1 : R)
    rw [mul_one, mul_neg_one] at h
    rw [h, groundFinset_contract, Finset.card_sdiff_of_subset hsub, pow_mul, hroot,
      polyZeta_def, groundFinset_contract, Finset.card_sdiff_of_subset hsub, r_contract,
      one_pow, one_mul]
  have hc : (-1 : R) ^ A.card * (-1 : R) ^ ((groundFinset P).card - A.card) =
      (-1 : R) ^ (groundFinset P).card := by rw [← pow_add, Nat.add_sub_of_le hc_le]
  have hs : (-1 : R) ^ P.rk (A : Set α) *
        (-1 : R) ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))) =
      (-1 : R) ^ P.r * ((-1 : R) ^ k) ^ ((groundFinset P).card - A.card) := by
    set N := k * ((groundFinset P).card - A.card)
    rw [← pow_add, ← pow_mul, ← pow_add]
    exact neg_one_pow_eq_of_even_add ⟨P.rk (A : Set α) + N, by omega⟩
  rw [hL, hR]
  calc ((-1 : R) ^ A.card * (-1 : R) ^ P.rk (A : Set α)) *
        ((-1 : R) ^ ((groundFinset P).card - A.card) *
          (-1 : R) ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))))
      = ((-1 : R) ^ A.card * (-1 : R) ^ ((groundFinset P).card - A.card)) *
          ((-1 : R) ^ P.rk (A : Set α) *
            (-1 : R) ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α)))) := by
          ring
    _ = (-1 : R) ^ ((groundFinset P).card + P.r) *
          ((-1 : R) ^ k) ^ ((groundFinset P).card - A.card) := by rw [hc, hs, pow_add]; ring

/-- Even-`k` evaluation of `ζ_k(-η, η) ∘ ζ_k(η, -η)` when `η ^ k = -1`:
`(ζ_k(-η, η) ∘ ζ_k(η, -η))(P) = 2^{|E(P)|} * (-1)^{|E(P)| + r(P)}`. -/
theorem zeta_conv_prod_even {R : Type*} [CommRing R] {k : ℕ} (hk : Even k) {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) {η : R} (hroot : η ^ k = -1) :
    polyConv (polyZeta k (-η) η) (polyZeta k η (-η)) P =
      2 ^ (groundFinset P).card * (-1 : R) ^ ((groundFinset P).card + P.r) := by
  rw [polyConv_def]
  have hcongr : (∑ A ∈ (groundFinset P).powerset,
        polyZeta k (-η) η (P.restrict (A : Set α)) *
          polyZeta k η (-η) (P.contract (A : Set α))) =
      ∑ _A ∈ (groundFinset P).powerset, (-1 : R) ^ ((groundFinset P).card + P.r) :=
    Finset.sum_congr rfl fun A hA ↦ by
      rw [zeta_prod_summand_eq hP hroot hA, hk.neg_one_pow, one_pow, mul_one]
  rw [hcongr, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Odd-`k` evaluation of `ζ_k(-η, η) ∘ ζ_k(η, -η)` when `η ^ k = -1`:
`(ζ_k(-η, η) ∘ ζ_k(η, -η))(P) = δ(P)`. -/
theorem zeta_conv_prod_odd {R : Type*} [CommRing R] {k : ℕ} (hk : Odd k) {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) {η : R} (hroot : η ^ k = -1) :
    polyConv (polyZeta k (-η) η) (polyZeta k η (-η)) P = polyDeltaUnit P := by
  rw [polyConv_def]
  have hcongr : (∑ A ∈ (groundFinset P).powerset,
        polyZeta k (-η) η (P.restrict (A : Set α)) *
          polyZeta k η (-η) (P.contract (A : Set α))) =
      (-1 : R) ^ ((groundFinset P).card + P.r) *
        ∑ A ∈ (groundFinset P).powerset, (-1 : R) ^ ((groundFinset P).card - A.card) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [zeta_prod_summand_eq hP hroot hA, hk.neg_one_pow]
  rw [hcongr, sum_neg_one_pow_sdiff_eq_delta,
    mul_polyDeltaUnit_eq (fun hE ↦ by
      rw [card_groundFinset_eq_zero_of_empty hE, r_eq_zero_of_empty hE, add_zero, pow_zero])]

/-! ### 5. Unified Zeta Factorization and Intermediate `g`-Convolutions -/

private lemma kPolyTutte_eq_conv_zeta_prod_conv {R : Type*} [CommRing R] {k : ℕ}
    {P : Polymatroid α} (hP : P.IsKPolymatroid k) {η : R} (hroot : η ^ k = -1) (x y : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, y + 1] (kPolyTutte k P) =
      polyConv
        (polyConv
          (fun Q ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![0, y + 1] (kPolyTutte k Q))
          (polyConv (polyZeta k (-η) η) (polyZeta k η (-η))))
        (fun Q ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, 0] (kPolyTutte k Q)) P := by
  let Z₁ : Polymatroid α → R := polyZeta k 1 y
  let Z₂ : Polymatroid α → R := polyZeta k (-1) 1
  let W₁ : Polymatroid α → R := polyZeta k (-η) η
  let W₂ : Polymatroid α → R := polyZeta k η (-η)
  let Z₃ : Polymatroid α → R := polyZeta k 1 (-1)
  let Z₄ : Polymatroid α → R := polyZeta k x 1
  have hL : ∀ ⦃Q : Polymatroid α⦄, Q.IsKPolymatroid k →
      polyConv (polyConv Z₂ W₁) W₂ Q = W₂ Q := fun Q hQ ↦ by
    rw [polyConv_congr_isKPolymatroid hQ
      (fun R' hR' ↦ by simpa [Z₂, W₁] using zeta_conv_inv_right hR' hroot (-1 : R) 1)
      (fun _ _ ↦ rfl), polyConv_left_id]
  have hR : ∀ ⦃Q : Polymatroid α⦄, Q.IsKPolymatroid k →
      polyConv (polyConv W₂ Z₃) Z₄ Q = Z₄ Q := fun Q hQ ↦ by
    rw [polyConv_congr_isKPolymatroid hQ
      (fun R' hR' ↦ by simpa [W₂, Z₃] using zeta_conv_inv_left hR' hroot (1 : R) (-1))
      (fun _ _ ↦ rfl), polyConv_left_id]
  have hMid : ∀ ⦃Q : Polymatroid α⦄, Q.IsKPolymatroid k →
      polyConv (polyConv Z₁ Z₂) (polyConv W₁ W₂) Q = polyConv Z₁ W₂ Q := fun Q hQ ↦ by
    rw [polyConv_assoc, ← polyConv_assoc_fn Z₂ W₁ W₂,
      polyConv_congr_isKPolymatroid hQ (fun _ _ ↦ rfl) hL]
  symm
  calc polyConv
        (polyConv
          (fun Q ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![0, y + 1] (kPolyTutte k Q))
          (polyConv W₁ W₂))
        (fun Q ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, 0] (kPolyTutte k Q)) P
      = polyConv (polyConv (polyConv Z₁ Z₂) (polyConv W₁ W₂)) (polyConv Z₃ Z₄) P := by
          refine polyConv_congr_isKPolymatroid hP (fun Q hQ ↦ ?_) (fun Q _ ↦ ?_)
          · exact polyConv_congr_isKPolymatroid hQ
              (fun R' _ ↦ (zeta_conv_zeta_eq_kPolyTutte_left_zero k R' y).symm) (fun _ _ ↦ rfl)
          · exact (zeta_conv_zeta_eq_kPolyTutte_right_zero k Q x).symm
    _ = polyConv (polyConv Z₁ W₂) (polyConv Z₃ Z₄) P :=
          polyConv_congr_isKPolymatroid hP hMid (fun _ _ ↦ rfl)
    _ = polyConv Z₁ (polyConv (polyConv W₂ Z₃) Z₄) P := by
          rw [polyConv_assoc, ← polyConv_assoc_fn W₂ Z₃ Z₄]
    _ = polyConv Z₁ Z₄ P := polyConv_congr_isKPolymatroid hP (fun _ _ ↦ rfl) hR
    _ = MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, y + 1] (kPolyTutte k P) :=
          zeta_conv_zeta_eq_kPolyTutte k P x y

private lemma map_eval₂_kPolyTutte {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) (P : Polymatroid α) (u v : R) :
    φ (MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] (kPolyTutte k P)) =
      MvPolynomial.eval₂ (Int.castRingHom S) ![φ u, φ v] (kPolyTutte k P) := by
  rw [eval₂_kPolyTutte, eval₂_kPolyTutte, map_sum]
  exact Finset.sum_congr rfl fun A _ ↦ by simp [map_mul, map_pow, map_sub]

private lemma map_polySignedTwoPow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Polymatroid α) : φ (polySignedTwoPow P) = polySignedTwoPow P := by
  rw [polySignedTwoPow_def, polySignedTwoPow_def]; simp [map_mul, map_pow, map_ofNat]

/-- Intermediate convolution identity for even `k`:
`(T_k(0, y + 1) ∘ g)(P) = (-1)^{r(P)} * χ(P^*; -y)` where `g = polySignedTwoPow`. -/
theorem kPolyTutte_left_zero_conv_signedTwoPow_even {R : Type*} [CommRing R] {k : ℕ}
    (hk : Even k) {P : Polymatroid α} (hP : P.IsKPolymatroid k) (y : R) :
    polyConv (fun Q ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![0, y + 1] (kPolyTutte k Q))
        polySignedTwoPow P =
      (-1 : R) ^ P.r *
        Polynomial.eval₂ (Int.castRingHom R) (-y) (polyCharPoly (P.kDual hP)) := by
  classical
  have hLHS : polyConv
        (fun Q ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![0, y + 1] (kPolyTutte k Q))
        polySignedTwoPow P =
      ∑ p ∈ (groundFinset P).powerset.sigma (fun A ↦ A.powerset),
        ((-2 : R) ^ ((groundFinset P).card - p.1.card) *
          ((-1 : R) ^ (P.r + P.rk (p.2 : Set α)) * y ^ (k * p.2.card - P.rk (p.2 : Set α)))) := by
    rw [polyConv_def, Finset.sum_sigma]; refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAE := Finset.mem_powerset.mp hA
    rw [eval₂_kPolyTutte, polySignedTwoPow_def, groundFinset_restrict hAE,
      groundFinset_contract, Finset.card_sdiff_of_subset hAE, r_restrict, r_contract,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hBA := Finset.mem_powerset.mp hB
    have hBA_set : (B : Set α) ⊆ P.E ∩ (A : Set α) := fun x hx ↦
      ⟨mem_groundFinset.mp (hAE (hBA hx)), hBA hx⟩
    rw [Polymatroid.restrict_rk_of_subset _ hBA_set]
    simp only [zero_sub, add_sub_cancel_right]
    have hle1 : P.rk (B : Set α) ≤ P.rk (A : Set α) := P.rk_mono (Finset.coe_subset.mpr hBA)
    have hle2 : P.rk (A : Set α) ≤ P.r := P.rk_le_r _
    have hsign : (-1 : R) ^ (P.rk (A : Set α) - P.rk (B : Set α)) *
          (-1 : R) ^ (((groundFinset P).card - A.card) + (P.r - P.rk (A : Set α))) =
        (-1 : R) ^ ((groundFinset P).card - A.card) * (-1 : R) ^ (P.r + P.rk (B : Set α)) := by
      rw [← pow_add, ← pow_add]
      exact neg_one_pow_eq_of_even_add ⟨((groundFinset P).card - A.card) + P.r, by omega⟩
    have htwo : (2 : R) ^ ((groundFinset P).card - A.card) *
        (-1 : R) ^ ((groundFinset P).card - A.card) = (-2 : R) ^ ((groundFinset P).card - A.card) :=
      by rw [← mul_pow]; congr 1; ring
    calc ((-1 : R) ^ (P.rk (A : Set α) - P.rk (B : Set α)) * y ^ (k * B.card - P.rk (B : Set α))) *
          ((2 : R) ^ ((groundFinset P).card - A.card) *
            (-1 : R) ^ (((groundFinset P).card - A.card) + (P.r - P.rk (A : Set α))))
        = ((2 : R) ^ ((groundFinset P).card - A.card) *
            ((-1 : R) ^ (P.rk (A : Set α) - P.rk (B : Set α)) *
              (-1 : R) ^ (((groundFinset P).card - A.card) + (P.r - P.rk (A : Set α))))) *
            y ^ (k * B.card - P.rk (B : Set α)) := by ring
      _ = (-2 : R) ^ ((groundFinset P).card - A.card) *
            ((-1 : R) ^ (P.r + P.rk (B : Set α)) * y ^ (k * B.card - P.rk (B : Set α))) := by
            rw [hsign, ← mul_assoc, htwo]; ring
  have hSwap : (∑ p ∈ (groundFinset P).powerset.sigma (fun A ↦ A.powerset),
        ((-2 : R) ^ ((groundFinset P).card - p.1.card) *
          ((-1 : R) ^ (P.r + P.rk (p.2 : Set α)) * y ^ (k * p.2.card - P.rk (p.2 : Set α))))) =
      ∑ B ∈ (groundFinset P).powerset,
        (-1 : R) ^ (groundFinset P \ B).card *
          ((-1 : R) ^ (P.r + P.rk (B : Set α)) * y ^ (k * B.card - P.rk (B : Set α))) := by
    rw [sum_powerset_sigma_sdiff (groundFinset P)
      (fun A B ↦ (-2 : R) ^ ((groundFinset P).card - A.card) *
        ((-1 : R) ^ (P.r + P.rk (B : Set α)) * y ^ (k * B.card - P.rk (B : Set α)))),
      Finset.sum_sigma]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hBE := Finset.mem_powerset.mp hB
    have hB_le : B.card ≤ (groundFinset P).card := Finset.card_le_card hBE
    have hinner : (∑ C ∈ (groundFinset P \ B).powerset,
          (-2 : R) ^ ((groundFinset P).card - (B ∪ C).card) *
            ((-1 : R) ^ (P.r + P.rk (B : Set α)) * y ^ (k * B.card - P.rk (B : Set α)))) =
        (∑ C ∈ (groundFinset P \ B).powerset,
          (1 : R) ^ C.card * (-2 : R) ^ ((groundFinset P \ B).card - C.card)) *
          ((-1 : R) ^ (P.r + P.rk (B : Set α)) * y ^ (k * B.card - P.rk (B : Set α))) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hCEB := Finset.mem_powerset.mp hC
      have hcC : C.card ≤ (groundFinset P \ B).card := Finset.card_le_card hCEB
      rw [Finset.card_sdiff_of_subset hBE] at hcC ⊢
      rw [one_pow, one_mul, Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hCEB)]
      congr 2; omega
    dsimp only; rw [hinner, sum_powerset_pow_mul_pow]; congr 2; ring
  rw [hLHS, hSwap, eval_polyCharPoly, Finset.mul_sum]
  obtain ⟨m, rfl⟩ := hk
  have hgDual : groundFinset (P.kDual hP) = groundFinset P := by ext x; simp
  rw [hgDual]
  refine Finset.sum_bij (fun B _ ↦ groundFinset P \ B)
    (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun B₁ hB₁ B₂ hB₂ hEq ↦ by
      rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB₁), hEq,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB₂)])
    (fun D hD ↦ ⟨groundFinset P \ D, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hD)⟩)
    fun B hB ↦ ?_
  have hBE := Finset.mem_powerset.mp hB
  have hcBE : B.card ≤ (groundFinset P).card := Finset.card_le_card hBE
  have hsdiff_coe : ((groundFinset P \ B : Finset α) : Set α) = P.E \ (B : Set α) := by ext x; simp
  have hsdiff_B : P.E \ (P.E \ (B : Set α)) = (B : Set α) := by
    ext x; simp only [Set.mem_sdiff]
    exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun hx ↦ ⟨mem_groundFinset.mp (hBE hx), fun h ↦ h.2 hx⟩⟩
  have hr_dual := P.kDual_r_add_r hP
  have hrk_dual := P.kDual_rk_add_r hP (P.E \ (B : Set α))
  rw [Set.inter_eq_self_of_subset_left Set.sdiff_subset, hsdiff_B, ← hsdiff_coe,
    Set.ncard_coe_finset] at hrk_dual
  rw [← card_groundFinset P] at hr_dual
  have hmul : (m + m) * (groundFinset P \ B).card + (m + m) * B.card =
      (m + m) * (groundFinset P).card := by
    rw [← Nat.mul_add, Finset.card_sdiff_of_subset hBE, Nat.sub_add_cancel hcBE]
  have hkB : P.rk (B : Set α) ≤ (m + m) * B.card := rk_le_mul_card hP B
  have hrk_le_r : (P.kDual hP).rk ((groundFinset P \ B : Finset α) : Set α) ≤ (P.kDual hP).r :=
    (P.kDual hP).rk_le_r _
  have hxp : (P.kDual hP).r - (P.kDual hP).rk ((groundFinset P \ B : Finset α) : Set α) =
      (m + m) * B.card - P.rk (B : Set α) := by omega
  rw [hxp]
  have hnegy : (-y) ^ ((m + m) * B.card - P.rk (B : Set α)) =
      (-1 : R) ^ ((m + m) * B.card - P.rk (B : Set α)) *
        y ^ ((m + m) * B.card - P.rk (B : Set α)) :=
    by rw [← neg_one_mul, mul_pow]
  have hsign : (-1 : R) ^ (P.r + P.rk (B : Set α)) =
      (-1 : R) ^ P.r * (-1 : R) ^ ((m + m) * B.card - P.rk (B : Set α)) := by
    rw [← pow_add]; rw [Nat.add_mul] at hkB ⊢
    exact neg_one_pow_eq_of_even_add ⟨P.r + m * B.card, by omega⟩
  rw [hnegy, hsign]; ring

/-- Intermediate convolution identity for even `k`:
`(g ∘ T_k(x + 1, 0))(P) = (-1)^{r(P)} * χ(P; -x)` where `g = polySignedTwoPow`. -/
theorem signedTwoPow_conv_kPolyTutte_right_zero_even {R : Type*} [CommRing R] {k : ℕ}
    (hk : Even k) {P : Polymatroid α} (hP : P.IsKPolymatroid k) (x : R) :
    polyConv polySignedTwoPow
        (fun Q ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, 0] (kPolyTutte k Q)) P =
      (-1 : R) ^ P.r * Polynomial.eval₂ (Int.castRingHom R) (-x) (polyCharPoly P) := by
  classical
  have hLHS : polyConv polySignedTwoPow
        (fun Q ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, 0] (kPolyTutte k Q)) P =
      ∑ q ∈ (groundFinset P).powerset.sigma (fun A ↦ (groundFinset P \ A).powerset),
        ((-2 : R) ^ q.1.card * ((-1 : R) ^ P.rk ((q.1 ∪ q.2 : Finset α) : Set α) *
          x ^ (P.r - P.rk ((q.1 ∪ q.2 : Finset α) : Set α)))) := by
    obtain ⟨m, rfl⟩ := hk
    rw [polyConv_def, Finset.sum_sigma]; refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [polySignedTwoPow_def, eval₂_kPolyTutte, groundFinset_restrict (Finset.mem_powerset.mp hA),
      groundFinset_contract, r_restrict, r_contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [add_sub_cancel_right, zero_sub]
    have hrk_con : (P.contract (A : Set α)).rk (B : Set α) =
        P.rk ((A ∪ B : Finset α) : Set α) - P.rk (A : Set α) := by
      rw [Polymatroid.contract_rk, Finset.coe_union, Set.union_comm]
    have hle1 : P.rk (A : Set α) ≤ P.rk ((A ∪ B : Finset α) : Set α) :=
      P.rk_mono (Finset.coe_subset.mpr Finset.subset_union_left)
    have hle2 : P.rk ((A ∪ B : Finset α) : Set α) ≤ P.r := P.rk_le_r _
    have hkB : (P.contract (A : Set α)).rk (B : Set α) ≤ (m + m) * B.card :=
      rk_le_mul_card (hP.contract (A : Set α)) B
    rw [hrk_con] at hkB ⊢
    rw [show P.r - P.rk (A : Set α) - (P.rk ((A ∪ B : Finset α) : Set α) - P.rk (A : Set α)) =
      P.r - P.rk ((A ∪ B : Finset α) : Set α) by omega]
    have hsign : (-1 : R) ^ (A.card + P.rk (A : Set α)) *
          (-1 : R) ^ ((m + m) * B.card - (P.rk ((A ∪ B : Finset α) : Set α) - P.rk (A : Set α))) =
        (-1 : R) ^ A.card * (-1 : R) ^ P.rk ((A ∪ B : Finset α) : Set α) := by
      rw [← pow_add, ← pow_add]; rw [Nat.add_mul] at hkB ⊢
      exact neg_one_pow_eq_of_even_add ⟨A.card + P.rk (A : Set α) + m * B.card, by omega⟩
    have htwo : (2 : R) ^ A.card * (-1 : R) ^ A.card = (-2 : R) ^ A.card := by
      rw [← mul_pow]; congr 1; ring
    calc ((2 : R) ^ A.card * (-1 : R) ^ (A.card + P.rk (A : Set α))) *
          (x ^ (P.r - P.rk ((A ∪ B : Finset α) : Set α)) *
            (-1 : R) ^ ((m + m) * B.card -
              (P.rk ((A ∪ B : Finset α) : Set α) - P.rk (A : Set α))))
        = ((2 : R) ^ A.card * ((-1 : R) ^ (A.card + P.rk (A : Set α)) *
            (-1 : R) ^ ((m + m) * B.card -
              (P.rk ((A ∪ B : Finset α) : Set α) - P.rk (A : Set α))))) *
            x ^ (P.r - P.rk ((A ∪ B : Finset α) : Set α)) := by ring
      _ = (-2 : R) ^ A.card * ((-1 : R) ^ P.rk ((A ∪ B : Finset α) : Set α) *
            x ^ (P.r - P.rk ((A ∪ B : Finset α) : Set α))) := by rw [hsign, ← mul_assoc, htwo]; ring
  have hSwap : (∑ q ∈ (groundFinset P).powerset.sigma (fun A ↦ (groundFinset P \ A).powerset),
        ((-2 : R) ^ q.1.card * ((-1 : R) ^ P.rk ((q.1 ∪ q.2 : Finset α) : Set α) *
          x ^ (P.r - P.rk ((q.1 ∪ q.2 : Finset α) : Set α))))) =
      ∑ C ∈ (groundFinset P).powerset,
        (-1 : R) ^ C.card * ((-1 : R) ^ P.rk (C : Set α) * x ^ (P.r - P.rk (C : Set α))) := by
    rw [← sum_powerset_sigma_sdiff (groundFinset P)
      (fun C A ↦ (-2 : R) ^ A.card * ((-1 : R) ^ P.rk (C : Set α) * x ^ (P.r - P.rk (C : Set α)))),
      Finset.sum_sigma]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hinner : (∑ A ∈ C.powerset,
          (-2 : R) ^ A.card * ((-1 : R) ^ P.rk (C : Set α) * x ^ (P.r - P.rk (C : Set α)))) =
        (∑ A ∈ C.powerset, (-2 : R) ^ A.card * (1 : R) ^ (C.card - A.card)) *
          ((-1 : R) ^ P.rk (C : Set α) * x ^ (P.r - P.rk (C : Set α))) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun A _ ↦ by simp
    dsimp only; rw [hinner, sum_powerset_pow_mul_pow]; congr 2; ring
  rw [hLHS, hSwap, eval_polyCharPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hrC : P.rk (C : Set α) ≤ P.r := P.rk_le_r _
  have hnegx : (-x) ^ (P.r - P.rk (C : Set α)) =
      (-1 : R) ^ (P.r - P.rk (C : Set α)) * x ^ (P.r - P.rk (C : Set α)) := by
    rw [← neg_one_mul, mul_pow]
  have hsign : (-1 : R) ^ P.rk (C : Set α) =
      (-1 : R) ^ P.r * (-1 : R) ^ (P.r - P.rk (C : Set α)) := by
    rw [← pow_add]; exact neg_one_pow_eq_of_even_add ⟨P.r, by omega⟩
  rw [hnegx, hsign]; ring

private lemma kPolyTutte_eq_conv_signedTwoPow_conv_even {R : Type*} [CommRing R] {k : ℕ}
    (hk : Even k) {P : Polymatroid α} (hP : P.IsKPolymatroid k) (x y : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, y + 1] (kPolyTutte k P) =
      polyConv
        (polyConv
          (fun Q ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![0, y + 1] (kPolyTutte k Q))
          polySignedTwoPow)
        (fun Q ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, 0] (kPolyTutte k Q)) P := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  rcases eq_or_ne k 0 with rfl | hkne
  · have hrk0 : ∀ ⦃Q : Polymatroid α⦄, Q.IsKPolymatroid 0 → ∀ X, Q.rk X = 0 :=
      fun Q hQ X ↦ Nat.eq_zero_of_le_zero (by simpa using hQ.rk_le_mul_ncard X)
    have hT0 : ∀ ⦃Q : Polymatroid α⦄, Q.IsKPolymatroid 0 → ∀ u v : R,
        MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] (kPolyTutte 0 Q) =
          2 ^ (groundFinset Q).card := fun Q hQ u v ↦ by
      rw [eval₂_kPolyTutte]
      have h1 : (∑ A ∈ (groundFinset Q).powerset,
            (u - 1) ^ (Q.r - Q.rk (A : Set α)) * (v - 1) ^ (0 * A.card - Q.rk (A : Set α))) =
          ∑ _A ∈ (groundFinset Q).powerset, (1 : R) :=
        Finset.sum_congr rfl fun A _ ↦ by rw [Polymatroid.r_def, hrk0 hQ, hrk0 hQ]; simp
      rw [h1, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow,
        Nat.cast_ofNat]
    have hconv0 : ∀ ⦃Q : Polymatroid α⦄, Q.IsKPolymatroid 0 →
        polyConv polySignedTwoPow
          (fun Q' ↦ MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, 0] (kPolyTutte 0 Q')) Q =
          polyDeltaUnit Q := fun Q hQ ↦ by
      rw [signedTwoPow_conv_kPolyTutte_right_zero_even Even.zero hQ x, eval_polyCharPoly,
        Polymatroid.r_def, hrk0 hQ Q.E, pow_zero, one_mul, ← sum_neg_one_pow_card_eq_delta Q]
      exact Finset.sum_congr rfl fun A _ ↦ by rw [hrk0 hQ, pow_zero, mul_one]
    rw [polyConv_assoc, polyConv_congr_isKPolymatroid hP (fun _ _ ↦ rfl) hconv0,
      polyConv_right_id, hT0 hP (x + 1) (y + 1), hT0 hP 0 (y + 1)]
  · let p : Polynomial R := Polynomial.X ^ k + Polynomial.C 1
    have hp_monic : p.Monic := Polynomial.monic_X_pow_add_C 1 hkne
    have hp_deg : 0 < p.degree := by
      rw [Polynomial.degree_X_pow_add_C (Nat.pos_of_ne_zero hkne) 1]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkne)
    let φ : R →+* AdjoinRoot p := AdjoinRoot.of p
    have hφ_inj : Function.Injective φ :=
      AdjoinRoot.of.injective_of_monic_of_degree_pos hp_monic hp_deg
    let η : AdjoinRoot p := AdjoinRoot.root p
    have hroot : η ^ k = -1 :=
      eq_neg_iff_add_eq_zero.mpr (by simpa [p, η] using AdjoinRoot.eval₂_root p)
    apply hφ_inj
    have hS := kPolyTutte_eq_conv_zeta_prod_conv hP hroot (φ x) (φ y)
    have hEvenS : ∀ ⦃Q : Polymatroid α⦄, Q.IsKPolymatroid k →
        polyConv (polyZeta k (-η) η) (polyZeta k η (-η)) Q = polySignedTwoPow Q :=
      fun Q hQ ↦ zeta_conv_prod_even hk hQ hroot
    rw [polyConv_congr_isKPolymatroid hP
      (fun Q hQ ↦ polyConv_congr_isKPolymatroid hQ (fun _ _ ↦ rfl) hEvenS) (fun _ _ ↦ rfl)] at hS
    rw [map_eval₂_kPolyTutte φ, map_add, map_add, map_one, hS]
    simp only [polyConv_def, map_sum, map_mul, map_eval₂_kPolyTutte φ, map_polySignedTwoPow φ,
      map_zero, map_add, map_one]

/-! ### 6. Main Convolution Theorem for `T_k` -/

private lemma mvPolyC_eq_intCastRingHom :
    (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 2) ℤ) = Int.castRingHom (MvPolynomial (Fin 2) ℤ) :=
  by ext n; simp

/-- Odd-`k` convolution formula for the `k`-polymatroid Tutte polynomial in any commutative ring
`R`: `T_k(P; x + 1, y + 1) = ∑ A ⊆ E(P), T_k(P|_A; 0, y + 1) * T_k(P / A; x + 1, 0)`. -/
theorem eval₂_kPolyTutte_conv_odd {k : ℕ} (hk : Odd k) {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, y + 1] (kPolyTutte k P) =
      ∑ A ∈ (groundFinset P).powerset,
        MvPolynomial.eval₂ (Int.castRingHom R) ![0, y + 1]
          (kPolyTutte k (P.restrict (A : Set α))) *
        MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, 0]
          (kPolyTutte k (P.contract (A : Set α))) := by
  have hroot : (-1 : R) ^ k = -1 := hk.neg_one_pow
  rw [kPolyTutte_eq_conv_zeta_prod_conv hP hroot x y]
  have hOdd : ∀ ⦃Q : Polymatroid α⦄, Q.IsKPolymatroid k →
      polyConv (polyZeta k (-(-1 : R)) (-1 : R)) (polyZeta k (-1 : R) (-(-1 : R))) Q =
        polyDeltaUnit Q := fun Q hQ ↦ zeta_conv_prod_odd hk hQ hroot
  rw [polyConv_congr_isKPolymatroid hP
    (fun Q hQ ↦ by rw [polyConv_congr_isKPolymatroid hQ (fun _ _ ↦ rfl) hOdd, polyConv_right_id])
    (fun _ _ ↦ rfl), polyConv_def]

/-- Odd-`k` convolution formula for `kPolyTutte` as a polynomial identity in
`MvPolynomial (Fin 2) ℤ`. -/
theorem kPolyTutte_conv_odd {k : ℕ} (hk : Odd k) {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) :
    MvPolynomial.eval₂ MvPolynomial.C ![X₂ + 1, Y₂ + 1] (kPolyTutte k P) =
      ∑ A ∈ (groundFinset P).powerset,
        MvPolynomial.eval₂ MvPolynomial.C ![0, Y₂ + 1] (kPolyTutte k (P.restrict (A : Set α))) *
        MvPolynomial.eval₂ MvPolynomial.C ![X₂ + 1, 0] (kPolyTutte k (P.contract (A : Set α))) := by
  simpa only [mvPolyC_eq_intCastRingHom] using eval₂_kPolyTutte_conv_odd hk hP X₂ Y₂

/-- First even-`k` convolution formula for the `k`-polymatroid Tutte polynomial in any commutative
ring `R`:
`T_k(P; x + 1, y + 1) = ∑ A ⊆ E(P), (-1)^{r(P|_A)} * χ((P|_A)^*; -y) * T_k(P / A; x + 1, 0)`. -/
theorem eval₂_kPolyTutte_conv_even_kDual {k : ℕ} (hk : Even k) {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, y + 1] (kPolyTutte k P) =
      ∑ A ∈ (groundFinset P).powerset,
        (-1 : R) ^ (P.restrict (A : Set α)).r *
          Polynomial.eval₂ (Int.castRingHom R) (-y)
            (polyCharPoly ((P.restrict (A : Set α)).kDual (hP.restrict (A : Set α)))) *
          MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, 0]
            (kPolyTutte k (P.contract (A : Set α))) := by
  rw [kPolyTutte_eq_conv_signedTwoPow_conv_even hk hP x y, polyConv_def]
  exact Finset.sum_congr rfl fun A _ ↦ by
    rw [kPolyTutte_left_zero_conv_signedTwoPow_even hk (hP.restrict (A : Set α)) y]

/-- First even-`k` convolution formula for `kPolyTutte` as a polynomial identity in
`MvPolynomial (Fin 2) ℤ`. -/
theorem kPolyTutte_conv_even_kDual {k : ℕ} (hk : Even k) {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) :
    MvPolynomial.eval₂ MvPolynomial.C ![X₂ + 1, Y₂ + 1] (kPolyTutte k P) =
      ∑ A ∈ (groundFinset P).powerset,
        (-1 : MvPolynomial (Fin 2) ℤ) ^ (P.restrict (A : Set α)).r *
          Polynomial.eval₂ MvPolynomial.C (-Y₂)
            (polyCharPoly ((P.restrict (A : Set α)).kDual (hP.restrict (A : Set α)))) *
          MvPolynomial.eval₂ MvPolynomial.C ![X₂ + 1, 0]
            (kPolyTutte k (P.contract (A : Set α))) := by
  simpa only [mvPolyC_eq_intCastRingHom] using eval₂_kPolyTutte_conv_even_kDual hk hP X₂ Y₂

/-- Second even-`k` convolution formula for the `k`-polymatroid Tutte polynomial in any
commutative ring `R`:
`T_k(P; x + 1, y + 1) = ∑ A ⊆ E(P), (-1)^{r(P / A)} * T_k(P|_A; 0, y + 1) * χ(P / A; -x)`. -/
theorem eval₂_kPolyTutte_conv_even_contract {k : ℕ} (hk : Even k) {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, y + 1] (kPolyTutte k P) =
      ∑ A ∈ (groundFinset P).powerset,
        (-1 : R) ^ (P.contract (A : Set α)).r *
          MvPolynomial.eval₂ (Int.castRingHom R) ![0, y + 1]
            (kPolyTutte k (P.restrict (A : Set α))) *
          Polynomial.eval₂ (Int.castRingHom R) (-x)
            (polyCharPoly (P.contract (A : Set α))) := by
  rw [kPolyTutte_eq_conv_signedTwoPow_conv_even hk hP x y, polyConv_assoc, polyConv_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [signedTwoPow_conv_kPolyTutte_right_zero_even hk (hP.contract (A : Set α)) x]; ring

/-- Second even-`k` convolution formula for `kPolyTutte` as a polynomial identity in
`MvPolynomial (Fin 2) ℤ`. -/
theorem kPolyTutte_conv_even_contract {k : ℕ} (hk : Even k) {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) :
    MvPolynomial.eval₂ MvPolynomial.C ![X₂ + 1, Y₂ + 1] (kPolyTutte k P) =
      ∑ A ∈ (groundFinset P).powerset,
        (-1 : MvPolynomial (Fin 2) ℤ) ^ (P.contract (A : Set α)).r *
          MvPolynomial.eval₂ MvPolynomial.C ![0, Y₂ + 1] (kPolyTutte k (P.restrict (A : Set α))) *
          Polynomial.eval₂ MvPolynomial.C (-X₂) (polyCharPoly (P.contract (A : Set α))) := by
  simpa only [mvPolyC_eq_intCastRingHom] using eval₂_kPolyTutte_conv_even_contract hk hP X₂ Y₂

end Convolution

end Papers.arxiv_2607_16334
