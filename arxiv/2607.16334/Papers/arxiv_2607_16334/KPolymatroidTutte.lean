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

public import PaperLib.Combinatorics.Polymatroid.Basic
public import PaperLib.Combinatorics.Polymatroid.Duality
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# The `k`-Polymatroid Tutte Polynomial `T_k`, Characteristic Polynomial, and Universality

This module formalizes Subsections 3.2 and 3.3 of Berrekkal, Ellis-Monaghan, and Moody
(`arXiv:2607.16334v1`) under standard Lean axioms, working over `Polymatroid α`
(`PaperLib.Combinatorics.Polymatroid.Basic`) and `Polymatroid.kDual`
(`PaperLib.Combinatorics.Polymatroid.Duality`).

## Main declarations
- `kPolyTutte`, `eval₂_kPolyTutte`: the `k`-polymatroid Tutte polynomial `T_k(P; x, y)` in
  `MvPolynomial (Fin 2) ℤ` and its ring evaluation (`def: k-polyTutte`).
- `kPolyTutte_delete_contract`, `kPolyTutte_disjointSum`, `kPolyTutte_sum`, `kPolyTutte_kDual`:
  deletion-contraction, direct-sum multiplicativity, and `k`-duality for `T_k`.
- `polyCharPoly`, `charPoly_eq_kPolyTutte_odd`, `charPoly_eq_kPolyTutte_even`: polymatroid
  characteristic polynomial `χ(P; x)` and parity specializations of `T_k` (`prop: char-tutte`).
- `kPolyUniversalPoly`, `eval₂_kPolyUniversalPoly_eq_kPolyTutte`, `kPolyUniversalPoly_rec`,
  `kPolyUniversal_unique`, `kPolyUniversalPoly_disjointSum`: universal deletion-contraction
  invariant `U(P; x, y, a, b)`, specialization to `T_k`, uniqueness, and multiplicativity.
- `IsKLoop`, `IsKColoop`, `delete_eq_contract_of_isKLoop_or_isKColoop`,
  `kPolyUniversalPoly_of_isKColoop`, `kPolyUniversalPoly_of_isKLoop`: `k`-loop and `k`-coloop
  identities.

## Source correspondence
- `def: k-polyTutte`, `prop: dc-Tpoly`, `prop: multip-tutte-kpoly`, `prop:duality k-poly-tutte`,
  `prop: char-tutte` (`paper_axv.tex`, Section 3.2): `kPolyTutte`, `kPolyTutte_delete_contract`,
  `kPolyTutte_disjointSum`, `kPolyTutte_sum`, `kPolyTutte_kDual`, `polyCharPoly`,
  `charPoly_eq_kPolyTutte_odd`, `charPoly_eq_kPolyTutte_even`.
- `thm: poly-universality`, `cor: prod-universal`, Lemma L778, Corollary L820 (`paper_axv.tex`,
  Section 3.3): `kPolyUniversalPoly`, `eval₂_kPolyUniversalPoly_eq_kPolyTutte`,
  `kPolyUniversalPoly_rec`, `kPolyUniversal_unique`, `kPolyUniversalPoly_disjointSum`, `IsKLoop`,
  `IsKColoop`, `delete_eq_contract_of_isKLoop_or_isKColoop`, `kPolyUniversalPoly_of_isKColoop`,
  `kPolyUniversalPoly_of_isKLoop`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16334

open scoped BigOperators Finset

/-! ### 1. Definition and Basic Properties of `T_k` -/

section KPolyTutte

variable {α β : Type*}

/-- The polynomial variables `x = X 0`, `y = X 1` in `ℤ[x, y]`. -/
noncomputable abbrev X₂ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
/-- The second polynomial variable `y = X 1` in `ℤ[x, y]`. -/
noncomputable abbrev Y₂ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1

/-- Ground finset `P.finite_ground.toFinset` of a finite polymatroid `P`. -/
noncomputable def groundFinset (P : Polymatroid α) : Finset α := P.finite_ground.toFinset

@[simp] lemma mem_groundFinset {P : Polymatroid α} {e : α} : e ∈ groundFinset P ↔ e ∈ P.E := by
  simp [groundFinset]

@[simp] lemma card_groundFinset (P : Polymatroid α) : (groundFinset P).card = P.E.ncard := by
  simp [groundFinset, Set.ncard_eq_toFinset_card P.E P.finite_ground]

/-- Nonnegativity of `k * #A - P.rk A` for a `k`-polymatroid `P`. -/
lemma rk_le_mul_card {P : Polymatroid α} {k : ℕ} (hP : P.IsKPolymatroid k) (A : Finset α) :
    P.rk (A : Set α) ≤ k * A.card := by
  have h1 := hP.rk_le_mul_ncard (A : Set α)
  calc
    P.rk (A : Set α) ≤ k * ((A : Set α) ∩ P.E).ncard := h1
    _ ≤ k * (A : Set α).ncard := Nat.mul_le_mul_left k (Set.ncard_le_ncard Set.inter_subset_left
      A.finite_toSet)
    _ = k * A.card := by rw [Set.ncard_coe_finset]

/-- Rank bound `P.rk (A : Set α) ≤ P.r`. -/
lemma rk_finset_le_r (P : Polymatroid α) (A : Finset α) : P.rk (A : Set α) ≤ P.r :=
  P.rk_le_r (A : Set α)

/-- The `k`-polymatroid Tutte polynomial (`def: k-polyTutte`):
`T_k(P; x, y) = ∑ A ⊆ E(P), (x - 1)^(r(P) - r(A)) * (y - 1)^(k|A| - r(A))`. -/
noncomputable def kPolyTutte (k : ℕ) (P : Polymatroid α) : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ (groundFinset P).powerset,
    (X₂ - 1) ^ (P.r - P.rk (A : Set α)) * (Y₂ - 1) ^ (k * A.card - P.rk (A : Set α))

lemma kPolyTutte_def (k : ℕ) (P : Polymatroid α) :
    kPolyTutte k P = ∑ A ∈ (groundFinset P).powerset,
      (X₂ - 1) ^ (P.r - P.rk (A : Set α)) * (Y₂ - 1) ^ (k * A.card - P.rk (A : Set α)) := rfl

@[simp] lemma kPolyTutte_emptyOn (k : ℕ) : kPolyTutte k (Polymatroid.emptyOn α) = 1 := by
  have hg : groundFinset (Polymatroid.emptyOn α) = ∅ := by
    ext e; simp
  simp [kPolyTutte_def, hg]

lemma kPolyTutte_of_ground_eq_empty {k : ℕ} {P : Polymatroid α} (hE : P.E = ∅) :
    kPolyTutte k P = 1 := by
  have hg : groundFinset P = ∅ := by ext e; simp [hE]
  have hr : P.r = 0 := by rw [Polymatroid.r_def, hE, P.rk_empty]
  simp [kPolyTutte_def, hg, hr]

/-- Evaluation of `T_k(P; x, y)` in any commutative ring `R` at `(x, y)`. -/
lemma eval₂_kPolyTutte {R : Type*} [CommRing R] (k : ℕ) (P : Polymatroid α) (x y : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x, y] (kPolyTutte k P) =
      ∑ A ∈ (groundFinset P).powerset,
        (x - 1) ^ (P.r - P.rk (A : Set α)) * (y - 1) ^ (k * A.card - P.rk (A : Set α)) := by
  rw [kPolyTutte_def]
  change (MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y])
    (∑ A ∈ (groundFinset P).powerset, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp [X₂, Y₂]

/-- Type invariant `Δ_P(e) = r(P) - r(P \ e)` for `e ∈ P.E`. -/
def polyDelta (P : Polymatroid α) (e : α) : ℕ := P.r - (P.delete {e}).r

lemma polyDelta_def (P : Polymatroid α) (e : α) : polyDelta P e = P.r - (P.delete {e}).r := rfl

/-- Multiplicity excess `m_P(e) = k - r({e})` for a `k`-polymatroid `P`. -/
def polyMult (k : ℕ) (P : Polymatroid α) (e : α) : ℕ := k - P.rk {e}

lemma polyMult_def (k : ℕ) (P : Polymatroid α) (e : α) : polyMult k P e = k - P.rk {e} := rfl

lemma polyDelta_eq (P : Polymatroid α) (e : α) :
    polyDelta P e = P.r - P.rk (P.E \ {e}) := by
  rw [polyDelta, Polymatroid.r_def, Polymatroid.r_def, Polymatroid.delete_ground]
  congr 1
  exact Polymatroid.delete_rk_of_subset P Set.Subset.rfl

/-- **Proposition (`prop: dc-Tpoly`)**: deletion-contraction recurrence for `T_k` on any
`k`-polymatroid `P` and `e ∈ E(P)`. -/
theorem kPolyTutte_delete_contract {k : ℕ} {P : Polymatroid α} (hP : P.IsKPolymatroid k)
    {e : α} (he : e ∈ P.E) :
    kPolyTutte k P =
      (X₂ - 1) ^ (P.r - P.rk (P.E \ {e})) * kPolyTutte k (P.delete {e}) +
      (Y₂ - 1) ^ (k - P.rk {e}) * kPolyTutte k (P.contract {e}) := by
  classical
  have hg_del : groundFinset (P.delete {e}) = (groundFinset P).erase e := by
    ext x; simp [Finset.mem_erase, and_comm]
  have hg_con : groundFinset (P.contract {e}) = (groundFinset P).erase e := by
    ext x; simp [Finset.mem_erase, and_comm]
  have hpow : (groundFinset P).powerset =
      ((groundFinset P).erase e).powerset ∪
        (((groundFinset P).erase e).powerset.image (insert e)) := by
    ext A
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hA
      by_cases heA : e ∈ A
      · right
        refine ⟨A.erase e, fun x hx ↦ ?_, Finset.insert_erase heA⟩
        have hxe := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨hxe.1, hA hxe.2⟩
      · left
        exact fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ heA (h ▸ hx), hA hx⟩
    · rintro (hA | ⟨B, hB, rfl⟩)
      · exact hA.trans (Finset.erase_subset e _)
      · exact Finset.insert_subset (mem_groundFinset.mpr he) (hB.trans (Finset.erase_subset e _))
  have hdisj : Disjoint ((groundFinset P).erase e).powerset
      (((groundFinset P).erase e).powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro A hA hAim
    simp only [Finset.mem_powerset, Finset.mem_image] at hA hAim
    obtain ⟨B, _, rfl⟩ := hAim
    exact (Finset.notMem_erase e (groundFinset P)) (hA (Finset.mem_insert_self e B))
  have hinj : ∀ B₁ ∈ ((groundFinset P).erase e).powerset,
      ∀ B₂ ∈ ((groundFinset P).erase e).powerset, insert e B₁ = insert e B₂ → B₁ = B₂ := by
    intro B₁ hB₁ B₂ hB₂ hEq
    have h1 : e ∉ B₁ := fun h ↦ Finset.notMem_erase e _ (Finset.mem_powerset.mp hB₁ h)
    have h2 : e ∉ B₂ := fun h ↦ Finset.notMem_erase e _ (Finset.mem_powerset.mp hB₂ h)
    ext x
    by_cases hx : x = e
    · subst hx; simp [h1, h2]
    · have := congrArg (x ∈ ·) hEq
      simpa [hx] using this
  rw [kPolyTutte_def, hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
  have hr_del : (P.delete {e}).r = P.rk (P.E \ {e}) := by
    rw [Polymatroid.r_def, Polymatroid.delete_ground]
    exact Polymatroid.delete_rk_of_subset P Set.Subset.rfl
  have hr_con : (P.contract {e}).r + P.rk {e} = P.r := by
    rw [Polymatroid.r_def, Polymatroid.contract_ground, Polymatroid.contract_rk_add_rk]
    congr 1; ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨by rintro (⟨hx, _⟩ | rfl) <;> [exact hx; exact he],
      fun hx ↦ by by_cases hxe : x = e <;> [exact Or.inr hxe; exact Or.inl ⟨hx, hxe⟩]⟩
  congr 1
  · rw [kPolyTutte_def, hg_del, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have heA : e ∉ A := fun h ↦ Finset.notMem_erase e _ (Finset.mem_powerset.mp hA h)
    have hA_sub : (A : Set α) ⊆ P.E \ {e} := by
      intro x hx
      have := Finset.mem_erase.mp (Finset.mem_powerset.mp hA hx)
      exact ⟨mem_groundFinset.mp this.2, this.1⟩
    rw [Polymatroid.delete_rk_of_subset _ hA_sub, hr_del]
    have hle1 : P.rk (P.E \ {e}) ≤ P.r := P.rk_le_r _
    have hle2 : P.rk (A : Set α) ≤ P.rk (P.E \ {e}) := P.rk_mono hA_sub
    rw [← mul_assoc, ← pow_add,
      show (P.r - P.rk (P.E \ {e})) + (P.rk (P.E \ {e}) - P.rk (A : Set α)) =
        P.r - P.rk (A : Set α) by omega]
  · rw [kPolyTutte_def, hg_con, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have heB : e ∉ B := fun h ↦ Finset.notMem_erase e _ (Finset.mem_powerset.mp hB h)
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm {e}, Finset.card_insert_of_notMem heB]
    have hrk_ins : (P.contract {e}).rk (B : Set α) + P.rk {e} = P.rk ((B : Set α) ∪ {e}) :=
      P.contract_rk_add_rk {e} (B : Set α)
    have hrk_con_diff : (P.contract {e}).r - (P.contract {e}).rk (B : Set α) =
        P.r - P.rk ((B : Set α) ∪ {e}) := by
      have h1 : (P.contract {e}).rk (B : Set α) ≤ (P.contract {e}).r := rk_finset_le_r _ B
      omega
    have he_le : P.rk {e} ≤ k := hP e he
    have hleB : P.rk ((B : Set α) ∪ {e}) ≤ P.rk {e} + k * B.card := by
      have hsub := P.rk_union_le_add (B : Set α) {e}
      have hBk := rk_le_mul_card hP B
      omega
    have hk_exp : (k - P.rk {e}) + (k * B.card - (P.contract {e}).rk (B : Set α)) =
        k * (B.card + 1) - P.rk ((B : Set α) ∪ {e}) := by
      rw [Nat.mul_add, mul_one]
      have hle_rk : P.rk {e} ≤ P.rk ((B : Set α) ∪ {e}) := P.rk_mono Set.subset_union_right
      omega
    rw [hrk_con_diff]
    calc
      (X₂ - 1) ^ (P.r - P.rk ((B : Set α) ∪ {e})) *
          (Y₂ - 1) ^ (k * (B.card + 1) - P.rk ((B : Set α) ∪ {e}))
        = (X₂ - 1) ^ (P.r - P.rk ((B : Set α) ∪ {e})) *
            ((Y₂ - 1) ^ (k - P.rk {e}) *
              (Y₂ - 1) ^ (k * B.card - (P.contract {e}).rk (B : Set α))) := by
              rw [← pow_add, hk_exp]
      _ = (Y₂ - 1) ^ (k - P.rk {e}) *
            ((X₂ - 1) ^ (P.r - P.rk ((B : Set α) ∪ {e})) *
              (Y₂ - 1) ^ (k * B.card - (P.contract {e}).rk (B : Set α))) := by
              rw [mul_left_comm]

/-- **Proposition (`prop: multip-tutte-kpoly`)** for internal disjoint sum `P₁.disjointSum P₂ h`. -/
theorem kPolyTutte_disjointSum {k : ℕ} {P₁ P₂ : Polymatroid α}
    (h₁ : P₁.IsKPolymatroid k) (h₂ : P₂.IsKPolymatroid k) (h : Disjoint P₁.E P₂.E) :
    kPolyTutte k (P₁.disjointSum P₂ h) = kPolyTutte k P₁ * kPolyTutte k P₂ := by
  classical
  have hg : groundFinset (P₁.disjointSum P₂ h) = groundFinset P₁ ∪ groundFinset P₂ := by
    ext x; simp
  have hdisj : Disjoint (groundFinset P₁) (groundFinset P₂) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp h (mem_groundFinset.mp hx₁) (mem_groundFinset.mp hx₂)
  rw [kPolyTutte_def, kPolyTutte_def, kPolyTutte_def, hg, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun A _ ↦ ((A ∩ groundFinset P₁, A ∩ groundFinset P₂) : Finset α × Finset α))
    (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
    (fun A₁ hA₁ A₂ hA₂ hEq ↦ by
      have hA₁_sub : A₁ ⊆ groundFinset P₁ ∪ groundFinset P₂ := Finset.mem_powerset.mp hA₁
      have hA₂_sub : A₂ ⊆ groundFinset P₁ ∪ groundFinset P₂ := Finset.mem_powerset.mp hA₂
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only at h1 h2
      calc A₁ = A₁ ∩ (groundFinset P₁ ∪ groundFinset P₂) := (Finset.inter_eq_left.mpr hA₁_sub).symm
        _ = (A₁ ∩ groundFinset P₁) ∪ (A₁ ∩ groundFinset P₂) := Finset.inter_union_distrib_left _ _ _
        _ = (A₂ ∩ groundFinset P₁) ∪ (A₂ ∩ groundFinset P₂) := by rw [h1, h2]
        _ = A₂ ∩ (groundFinset P₁ ∪ groundFinset P₂) := (Finset.inter_union_distrib_left _ _ _).symm
        _ = A₂ := Finset.inter_eq_left.mpr hA₂_sub)
    (fun p hp ↦ by
      obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hp
      have hA₁' := Finset.mem_powerset.mp hA₁
      have hA₂' := Finset.mem_powerset.mp hA₂
      refine ⟨p.1 ∪ p.2, Finset.mem_powerset.mpr (Finset.union_subset
        (hA₁'.trans Finset.subset_union_left) (hA₂'.trans Finset.subset_union_right)), ?_⟩
      ext x
      · simp only [Finset.mem_inter, Finset.mem_union, mem_groundFinset]
        exact ⟨fun ⟨hx, hxE⟩ ↦ hx.elim id fun hx₂ ↦
          (Set.disjoint_left.mp h hxE (mem_groundFinset.mp (hA₂' hx₂))).elim,
          fun hx ↦ ⟨Or.inl hx, mem_groundFinset.mp (hA₁' hx)⟩⟩
      · simp only [Finset.mem_inter, Finset.mem_union, mem_groundFinset]
        exact ⟨fun ⟨hx, hxE⟩ ↦ hx.elim (fun hx₁ ↦
          (Set.disjoint_left.mp h (mem_groundFinset.mp (hA₁' hx₁)) hxE).elim) id,
          fun hx ↦ ⟨Or.inr hx, mem_groundFinset.mp (hA₂' hx)⟩⟩)
    fun A hA ↦ ?_
  have hA_sub := Finset.mem_powerset.mp hA
  have hpart : A = (A ∩ groundFinset P₁) ∪ (A ∩ groundFinset P₂) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA_sub]
  have hdisjA : Disjoint (A ∩ groundFinset P₁) (A ∩ groundFinset P₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hcard : A.card = (A ∩ groundFinset P₁).card + (A ∩ groundFinset P₂).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisjA
  have hrk1 : P₁.rk (A : Set α) = P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α) := by
    rw [← P₁.rk_inter_ground (A : Set α),
      ← P₁.rk_inter_ground ((A ∩ groundFinset P₁ : Finset α) : Set α)]
    congr 1; ext x; simp
  have hrk2 : P₂.rk (A : Set α) = P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α) := by
    rw [← P₂.rk_inter_ground (A : Set α),
      ← P₂.rk_inter_ground ((A ∩ groundFinset P₂ : Finset α) : Set α)]
    congr 1; ext x; simp
  have hr : (P₁.disjointSum P₂ h).r = P₁.r + P₂.r := Polymatroid.disjointSum_r P₁ P₂ h
  have hrk : (P₁.disjointSum P₂ h).rk (A : Set α) =
      P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α) +
      P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α) := by
    rw [Polymatroid.disjointSum_rk, hrk1, hrk2]
  have hle1 : P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α) ≤ P₁.r := P₁.rk_le_r _
  have hle2 : P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α) ≤ P₂.r := P₂.rk_le_r _
  have hk1 : P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α) ≤
      k * (A ∩ groundFinset P₁).card := rk_le_mul_card h₁ _
  have hk2 : P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α) ≤
      k * (A ∩ groundFinset P₂).card := rk_le_mul_card h₂ _
  have hx_exp : (P₁.disjointSum P₂ h).r - (P₁.disjointSum P₂ h).rk (A : Set α) =
      (P₁.r - P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α)) +
      (P₂.r - P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α)) := by omega
  have hy_exp : k * A.card - (P₁.disjointSum P₂ h).rk (A : Set α) =
      (k * (A ∩ groundFinset P₁).card - P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α)) +
      (k * (A ∩ groundFinset P₂).card - P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α)) := by
    rw [hcard, Nat.mul_add, hrk]; omega
  rw [hx_exp, hy_exp, pow_add, pow_add]
  dsimp only
  rw [mul_mul_mul_comm]

/-- **Proposition (`prop: multip-tutte-kpoly`)** for external direct sum `P₁.sum P₂`. -/
theorem kPolyTutte_sum {k : ℕ} {P₁ : Polymatroid α} {P₂ : Polymatroid β}
    (h₁ : P₁.IsKPolymatroid k) (h₂ : P₂.IsKPolymatroid k) :
    kPolyTutte k (P₁.sum P₂) = kPolyTutte k P₁ * kPolyTutte k P₂ := by
  classical
  have hg : groundFinset (P₁.sum P₂) = (groundFinset P₁).disjSum (groundFinset P₂) := by
    ext x
    cases x <;> simp [Polymatroid.sum_ground]
  rw [kPolyTutte_def, kPolyTutte_def, kPolyTutte_def, hg, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun A _ ↦ ((A.preimage Sum.inl Sum.inl_injective.injOn,
      A.preimage Sum.inr Sum.inr_injective.injOn) : Finset α × Finset β))
    (fun A hA ↦ by
      have hA_sub := Finset.mem_powerset.mp hA
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩
      · intro x hx
        simp only [Finset.mem_preimage] at hx
        have h1 := hA_sub hx
        simpa using h1
      · intro y hy
        simp only [Finset.mem_preimage] at hy
        have h2 := hA_sub hy
        simpa using h2)
    (fun A₁ _ A₂ _ hEq ↦ by
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only at h1 h2
      ext x
      cases x with
      | inl a => simpa using congrArg (a ∈ ·) h1
      | inr b => simpa using congrArg (b ∈ ·) h2)
    (fun p hp ↦ by
      obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hp
      refine ⟨p.1.disjSum p.2, Finset.mem_powerset.mpr
        (Finset.disjSum_mono (Finset.mem_powerset.mp hA₁) (Finset.mem_powerset.mp hA₂)), ?_⟩
      ext x <;> simp)
    fun A hA ↦ ?_
  have hcard : A.card = (A.preimage Sum.inl Sum.inl_injective.injOn).card +
        (A.preimage Sum.inr Sum.inr_injective.injOn).card := by
    have hds : (A.preimage Sum.inl Sum.inl_injective.injOn).disjSum
        (A.preimage Sum.inr Sum.inr_injective.injOn) = A := by
      ext x; cases x <;> simp
    conv_lhs => rw [← hds, Finset.card_disjSum]
  have hr : (P₁.sum P₂).r = P₁.r + P₂.r := Polymatroid.sum_r P₁ P₂
  have hrk : (P₁.sum P₂).rk (A : Set (α ⊕ β)) =
      P₁.rk ((A.preimage Sum.inl Sum.inl_injective.injOn : Finset α) : Set α) +
      P₂.rk ((A.preimage Sum.inr Sum.inr_injective.injOn : Finset β) : Set β) := by
    rw [Polymatroid.sum_rk]
    congr 1 <;> congr 1 <;> ext x <;> simp
  have hle1 : P₁.rk ((A.preimage Sum.inl Sum.inl_injective.injOn : Finset α) : Set α) ≤ P₁.r :=
    P₁.rk_le_r _
  have hle2 : P₂.rk ((A.preimage Sum.inr Sum.inr_injective.injOn : Finset β) : Set β) ≤ P₂.r :=
    P₂.rk_le_r _
  have hk1 := rk_le_mul_card h₁ (A.preimage Sum.inl Sum.inl_injective.injOn)
  have hk2 := rk_le_mul_card h₂ (A.preimage Sum.inr Sum.inr_injective.injOn)
  have hx_exp : (P₁.sum P₂).r - (P₁.sum P₂).rk (A : Set (α ⊕ β)) =
      (P₁.r - P₁.rk ((A.preimage Sum.inl Sum.inl_injective.injOn : Finset α) : Set α)) +
      (P₂.r - P₂.rk ((A.preimage Sum.inr Sum.inr_injective.injOn : Finset β) : Set β)) := by
    omega
  have hy_exp : k * A.card - (P₁.sum P₂).rk (A : Set (α ⊕ β)) =
      (k * (A.preimage Sum.inl Sum.inl_injective.injOn).card -
        P₁.rk ((A.preimage Sum.inl Sum.inl_injective.injOn : Finset α) : Set α)) +
      (k * (A.preimage Sum.inr Sum.inr_injective.injOn).card -
        P₂.rk ((A.preimage Sum.inr Sum.inr_injective.injOn : Finset β) : Set β)) := by
    rw [hcard, Nat.mul_add, hrk]; omega
  rw [hx_exp, hy_exp, pow_add, pow_add]
  dsimp only
  rw [mul_mul_mul_comm]

private lemma iso_powerset_sum_eq {P : Polymatroid α} {Q : Polymatroid β}
    (iso : P.Iso Q) {M : Type*} [AddCommMonoid M]
    (f : Finset α → M) (g : Finset β → M)
    (hmap : ∀ (A : Finset α) (B : Finset β), A ⊆ groundFinset P → B ⊆ groundFinset Q →
      (B : Set β) = iso.image (A : Set α) → f A = g B) :
    ∑ A ∈ (groundFinset P).powerset, f A = ∑ B ∈ (groundFinset Q).powerset, g B := by
  classical
  let mapF : Finset α → Finset β := fun A ↦
    (groundFinset Q).filter fun b ↦ ∃ hb : b ∈ Q.E, (iso.toEquiv.symm ⟨b, hb⟩).1 ∈ A
  have himg_coe : ∀ A : Finset α, A ⊆ groundFinset P →
      (mapF A : Set β) = iso.image (A : Set α) := by
    intro A _
    ext b
    simp only [mapF, Finset.coe_filter, Set.mem_ofPred_eq, mem_groundFinset]
    rw [Polymatroid.Iso.image_def]
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨hb, _, hsym⟩
      exact ⟨⟨b, hb⟩, ⟨iso.toEquiv.symm ⟨b, hb⟩, hsym,
        iso.toEquiv.apply_symm_apply ⟨b, hb⟩⟩, rfl⟩
    · rintro ⟨_, ⟨a, haA, rfl⟩, rfl⟩
      refine ⟨(iso.toEquiv a).2, (iso.toEquiv a).2, ?_⟩
      simpa using haA
  refine Finset.sum_bij (fun A _ ↦ mapF A) ?_ ?_ ?_ ?_
  · intro A _; exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro A₁ hA₁ A₂ hA₂ hEq
    have hs1 := himg_coe A₁ (Finset.mem_powerset.mp hA₁)
    have hs2 := himg_coe A₂ (Finset.mem_powerset.mp hA₂)
    have hcoe : (A₁ : Set α) = (A₂ : Set α) := by
      ext a
      constructor <;> intro ha
      · have haE : a ∈ P.E := mem_groundFinset.mp (Finset.mem_powerset.mp hA₁ ha)
        have hmem : (iso.toEquiv ⟨a, haE⟩).1 ∈ iso.image (A₁ : Set α) := by
          rw [Polymatroid.Iso.image_def]
          exact ⟨iso.toEquiv ⟨a, haE⟩, ⟨⟨a, haE⟩, ha, rfl⟩, rfl⟩
        rw [← hs1, hEq, hs2, Polymatroid.Iso.image_def] at hmem
        obtain ⟨_, ⟨⟨a', ha'E⟩, ha', heq'⟩, hval⟩ := hmem
        have hsub : (⟨a', ha'E⟩ : P.E) = ⟨a, haE⟩ :=
          iso.toEquiv.injective (heq'.trans (Subtype.ext hval))
        have ha_eq : a' = a := congrArg Subtype.val hsub
        exact ha_eq ▸ ha'
      · have haE : a ∈ P.E := mem_groundFinset.mp (Finset.mem_powerset.mp hA₂ ha)
        have hmem : (iso.toEquiv ⟨a, haE⟩).1 ∈ iso.image (A₂ : Set α) := by
          rw [Polymatroid.Iso.image_def]
          exact ⟨iso.toEquiv ⟨a, haE⟩, ⟨⟨a, haE⟩, ha, rfl⟩, rfl⟩
        rw [← hs2, ← hEq, hs1, Polymatroid.Iso.image_def] at hmem
        obtain ⟨_, ⟨⟨a', ha'E⟩, ha', heq'⟩, hval⟩ := hmem
        have hsub : (⟨a', ha'E⟩ : P.E) = ⟨a, haE⟩ :=
          iso.toEquiv.injective (heq'.trans (Subtype.ext hval))
        have ha_eq : a' = a := congrArg Subtype.val hsub
        exact ha_eq ▸ ha'
    exact Finset.coe_injective hcoe
  · intro B hB
    let A : Finset α := (groundFinset P).filter fun a ↦
      ∃ ha : a ∈ P.E, (iso.toEquiv ⟨a, ha⟩).1 ∈ B
    have hA_sub : A ⊆ groundFinset P := Finset.filter_subset _ _
    refine ⟨A, Finset.mem_powerset.mpr hA_sub, ?_⟩
    ext b
    simp only [mapF, A, Finset.mem_filter, mem_groundFinset]
    constructor
    · rintro ⟨_, hb, _, _, hsym⟩
      simpa using hsym
    · intro hbB
      have hb : b ∈ Q.E := mem_groundFinset.mp (Finset.mem_powerset.mp hB hbB)
      refine ⟨hb, hb, (iso.toEquiv.symm ⟨b, hb⟩).2, (iso.toEquiv.symm ⟨b, hb⟩).2, ?_⟩
      simpa using hbB
  · intro A hA
    exact hmap A (mapF A) (Finset.mem_powerset.mp hA) (Finset.filter_subset _ _)
      (himg_coe A (Finset.mem_powerset.mp hA))

private lemma card_eq_of_coe_eq_iso_image {P : Polymatroid α} {Q : Polymatroid β}
    (iso : P.Iso Q) {A : Finset α} {B : Finset β}
    (hA : A ⊆ groundFinset P) (hcoe : (B : Set β) = iso.image (A : Set α)) :
    A.card = B.card := by
  classical
  have hbij : Set.BijOn (fun x : α ↦ if hx : x ∈ P.E then some (iso.toEquiv ⟨x, hx⟩).1
      else none) (A : Set α) (some '' (B : Set β)) := by
    refine ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ h ↦ ?_, fun y hy ↦ ?_⟩
    · have haE : a ∈ P.E := mem_groundFinset.mp (hA ha)
      have hb : (iso.toEquiv ⟨a, haE⟩).1 ∈ iso.image (A : Set α) := by
        rw [Polymatroid.Iso.image_def]
        exact ⟨iso.toEquiv ⟨a, haE⟩, ⟨⟨a, haE⟩, ha, rfl⟩, rfl⟩
      rw [← hcoe] at hb
      simp only [haE, ↓reduceDIte, Set.mem_image, Finset.mem_coe, Option.some.injEq]
      exact ⟨_, hb, rfl⟩
    · have h1 : a₁ ∈ P.E := mem_groundFinset.mp (hA ha₁)
      have h2 : a₂ ∈ P.E := mem_groundFinset.mp (hA ha₂)
      simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at h
      exact congrArg Subtype.val (iso.toEquiv.injective (Subtype.ext h))
    · obtain ⟨b, hb, rfl⟩ := hy
      have hb' : b ∈ iso.image (A : Set α) := hcoe ▸ hb
      rw [Polymatroid.Iso.image_def] at hb'
      obtain ⟨_, ⟨⟨a, haE⟩, haA, rfl⟩, rfl⟩ := hb'
      refine ⟨a, haA, ?_⟩
      simp [haE]
  have hnc := hbij.ncard_eq
  rw [Set.ncard_coe_finset A, (Option.some_injective β).injOn.ncard_image,
    Set.ncard_coe_finset B] at hnc
  exact hnc

private lemma rk_eq_of_coe_eq_iso_image {P : Polymatroid α} {Q : Polymatroid β}
    (iso : P.Iso Q) {A : Finset α} {B : Finset β}
    (hA : A ⊆ groundFinset P) (hcoe : (B : Set β) = iso.image (A : Set α)) :
    P.rk (A : Set α) = Q.rk (B : Set β) := by
  have hsub : (A : Set α) ⊆ P.E := fun x hx ↦ mem_groundFinset.mp (hA hx)
  rw [hcoe, iso.rk_image (A : Set α), ← P.rk_inter_ground (A : Set α),
    Set.inter_eq_left.mpr hsub]

/-- Polymatroid isomorphism preserves `T_k(P; x, y)`. -/
theorem kPolyTutte_eq_of_iso {P : Polymatroid α} {Q : Polymatroid β}
    (iso : P.Iso Q) (k : ℕ) : kPolyTutte k P = kPolyTutte k Q := by
  rw [kPolyTutte_def, kPolyTutte_def]
  refine iso_powerset_sum_eq iso _ _ fun A B hA _ hcoe ↦ ?_
  rw [iso.r_eq, rk_eq_of_coe_eq_iso_image iso hA hcoe,
    card_eq_of_coe_eq_iso_image iso hA hcoe]

/-- **Proposition (`prop:duality k-poly-tutte`)**: `T_k(P^*; x, y) = T_k(P; y, x)`. -/
theorem kPolyTutte_kDual {k : ℕ} {P : Polymatroid α} (hP : P.IsKPolymatroid k) :
    kPolyTutte k (P.kDual hP) = MvPolynomial.rename (Equiv.swap 0 1) (kPolyTutte k P) := by
  classical
  have hg : groundFinset (P.kDual hP) = groundFinset P := by ext x; simp
  rw [kPolyTutte_def, kPolyTutte_def, map_sum, hg]
  refine Finset.sum_bij (fun A _ ↦ groundFinset P \ A)
    (fun A _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun A₁ hA₁ A₂ hA₂ hEq ↦ by
      have h1 := Finset.mem_powerset.mp hA₁
      have h2 := Finset.mem_powerset.mp hA₂
      calc A₁ = groundFinset P \ (groundFinset P \ A₁) := (Finset.sdiff_sdiff_eq_self h1).symm
        _ = groundFinset P \ (groundFinset P \ A₂) := by rw [hEq]
        _ = A₂ := Finset.sdiff_sdiff_eq_self h2)
    (fun B hB ↦ ⟨groundFinset P \ B, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)⟩)
    fun A hA ↦ ?_
  have hA_sub := Finset.mem_powerset.mp hA
  have hAE : (A : Set α) ⊆ P.E := fun x hx ↦ mem_groundFinset.mp (hA_sub hx)
  have hr_dual := P.kDual_r_add_r hP
  have hrk_dual := P.kDual_rk_add_r hP (A : Set α)
  rw [Set.inter_eq_self_of_subset_left hAE, Set.ncard_coe_finset] at hrk_dual
  rw [← card_groundFinset P] at hr_dual
  have hcard_sdiff : (groundFinset P \ A).card + A.card = (groundFinset P).card := by
    rw [Finset.card_sdiff_of_subset hA_sub, Nat.sub_add_cancel (Finset.card_le_card hA_sub)]
  have hsdiff_coe : ((groundFinset P \ A : Finset α) : Set α) = P.E \ (A : Set α) := by
    ext x; simp
  have hle_r : P.rk (P.E \ (A : Set α)) ≤ P.r := P.rk_le_r _
  have hle_k : P.rk (P.E \ (A : Set α)) ≤ k * (groundFinset P \ A).card := by
    rw [← hsdiff_coe]; exact rk_le_mul_card hP _
  have hxp1 : (P.kDual hP).r - (P.kDual hP).rk (A : Set α) =
      k * (groundFinset P \ A).card - P.rk (P.E \ (A : Set α)) := by
    rw [show k * (groundFinset P).card = k * (groundFinset P \ A).card + k * A.card by
      rw [← hcard_sdiff, Nat.mul_add]] at hr_dual
    omega
  have hxp2 : k * A.card - (P.kDual hP).rk (A : Set α) = P.r - P.rk (P.E \ (A : Set α)) := by
    omega
  rw [hxp1, hxp2, hsdiff_coe]
  simp [X₂, Y₂, map_mul, map_sub, map_pow, mul_comm]

/-! ### 2. Characteristic Polynomial (`prop: char-tutte`) -/

/-- The characteristic polynomial `χ(P; x) = ∑ A ⊆ E(P), (-1)^|A| x^(r(P) - r(A))` of a
polymatroid `P` (`§3.2`, L609). -/
noncomputable def polyCharPoly (P : Polymatroid α) : Polynomial ℤ :=
  ∑ A ∈ (groundFinset P).powerset, (-1 : ℤ) ^ A.card • Polynomial.X ^ (P.r - P.rk (A : Set α))

lemma polyCharPoly_def (P : Polymatroid α) :
    polyCharPoly P = ∑ A ∈ (groundFinset P).powerset,
      (-1 : ℤ) ^ A.card • Polynomial.X ^ (P.r - P.rk (A : Set α)) := rfl

lemma polyCharPoly_eq_of_iso {P : Polymatroid α} {Q : Polymatroid β}
    (iso : P.Iso Q) : polyCharPoly P = polyCharPoly Q := by
  rw [polyCharPoly, polyCharPoly]
  refine iso_powerset_sum_eq iso _ _ fun A B hA _ hcoe ↦ ?_
  rw [iso.r_eq, rk_eq_of_coe_eq_iso_image iso hA hcoe,
    card_eq_of_coe_eq_iso_image iso hA hcoe]

lemma eval_polyCharPoly {R : Type*} [CommRing R] (P : Polymatroid α) (x : R) :
    Polynomial.eval₂ (Int.castRingHom R) x (polyCharPoly P) =
      ∑ A ∈ (groundFinset P).powerset, (-1 : R) ^ A.card * x ^ (P.r - P.rk (A : Set α)) := by
  rw [polyCharPoly]
  change (Polynomial.eval₂RingHom (Int.castRingHom R) x) (∑ A ∈ (groundFinset P).powerset, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  change Polynomial.eval₂ (Int.castRingHom R) x ((-1 : ℤ) ^ A.card • Polynomial.X ^ _) = _
  rw [zsmul_eq_mul, ← map_intCast (Polynomial.C : ℤ →+* Polynomial ℤ) ((-1 : ℤ) ^ A.card)]
  change (Polynomial.eval₂RingHom (Int.castRingHom R) x)
    (Polynomial.C ((-1 : ℤ) ^ A.card) * Polynomial.X ^ (P.r - P.rk (A : Set α))) = _
  rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  simp

/-- **Proposition (`prop: char-tutte`) (i)**: for odd `k`,
`(-1)^r(P) * T_k(P; x + 1, 0) = χ(P; -x)`. -/
theorem charPoly_eq_kPolyTutte_odd {k : ℕ} (hk : Odd k) {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) {R : Type*} [CommRing R] (x : R) :
    (-1 : R) ^ P.r * MvPolynomial.eval₂ (Int.castRingHom R) ![x + 1, 0] (kPolyTutte k P) =
      Polynomial.eval₂ (Int.castRingHom R) (-x) (polyCharPoly P) := by
  rw [eval₂_kPolyTutte, eval_polyCharPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hr : P.rk (A : Set α) ≤ P.r := P.rk_le_r _
  have hka : P.rk (A : Set α) ≤ k * A.card := rk_le_mul_card hP A
  have hpow1 : (-1 : R) ^ (P.r - P.rk (A : Set α)) =
      (-1 : R) ^ P.r * (-1 : R) ^ P.rk (A : Set α) := by
    calc (-1 : R) ^ (P.r - P.rk (A : Set α))
        = (-1 : R) ^ (P.r - P.rk (A : Set α)) *
            ((-1 : R) ^ P.rk (A : Set α) * (-1 : R) ^ P.rk (A : Set α)) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = ((-1 : R) ^ (P.r - P.rk (A : Set α)) * (-1 : R) ^ P.rk (A : Set α)) *
            (-1 : R) ^ P.rk (A : Set α) := by
            rw [mul_assoc]
      _ = (-1 : R) ^ P.r * (-1 : R) ^ P.rk (A : Set α) := by rw [← pow_add, Nat.sub_add_cancel hr]
  have hpowk : (-1 : R) ^ (k * A.card - P.rk (A : Set α)) =
      (-1 : R) ^ (k * A.card) * (-1 : R) ^ P.rk (A : Set α) := by
    calc (-1 : R) ^ (k * A.card - P.rk (A : Set α))
        = (-1 : R) ^ (k * A.card - P.rk (A : Set α)) *
            ((-1 : R) ^ P.rk (A : Set α) * (-1 : R) ^ P.rk (A : Set α)) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = ((-1 : R) ^ (k * A.card - P.rk (A : Set α)) * (-1 : R) ^ P.rk (A : Set α)) *
            (-1 : R) ^ P.rk (A : Set α) := by
            rw [mul_assoc]
      _ = (-1 : R) ^ (k * A.card) * (-1 : R) ^ P.rk (A : Set α) := by
            rw [← pow_add, Nat.sub_add_cancel hka]
  have hodd : (-1 : R) ^ (k * A.card) = (-1 : R) ^ A.card := by
    rw [pow_mul, hk.neg_one_pow]
  have hnegx : (-x) ^ (P.r - P.rk (A : Set α)) =
      (-1 : R) ^ (P.r - P.rk (A : Set α)) * x ^ (P.r - P.rk (A : Set α)) := by
    rw [← mul_pow, neg_one_mul]
  simp only [add_sub_cancel_right, zero_sub]
  rw [hpowk, hodd, hnegx, hpow1]
  have hsq : (-1 : R) ^ P.rk (A : Set α) * (-1 : R) ^ P.rk (A : Set α) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ P.r *
        (x ^ (P.r - P.rk (A : Set α)) * ((-1 : R) ^ A.card * (-1 : R) ^ P.rk (A : Set α)))
      = (-1 : R) ^ A.card * (-1 : R) ^ P.r * (-1 : R) ^ P.rk (A : Set α) *
          x ^ (P.r - P.rk (A : Set α)) := by ring
    _ = (-1 : R) ^ A.card * ((-1 : R) ^ P.r * (-1 : R) ^ P.rk (A : Set α) *
          x ^ (P.r - P.rk (A : Set α))) := by ring

/-- **Proposition (`prop: char-tutte`) (ii)**: for even `k` and any `η` (in `ℂ` or any commutative
ring) with `η ^ k = -1` and `IsUnit η`, `(-η)^r(P) * T_k(P; 1 + x * η⁻¹, 1 - η) = χ(P; -x)`. -/
theorem charPoly_eq_kPolyTutte_even {k : ℕ} {P : Polymatroid α} (hP : P.IsKPolymatroid k)
    {R : Type*} [CommRing R] {η ηInv : R} (hinv : η * ηInv = 1) (hroot : η ^ k = -1)
    (heven : Even k) (x : R) :
    (-η) ^ P.r * MvPolynomial.eval₂ (Int.castRingHom R) ![1 + x * ηInv, 1 - η] (kPolyTutte k P) =
      Polynomial.eval₂ (Int.castRingHom R) (-x) (polyCharPoly P) := by
  rw [eval₂_kPolyTutte, eval_polyCharPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hr : P.rk (A : Set α) ≤ P.r := P.rk_le_r _
  have hka : P.rk (A : Set α) ≤ k * A.card := rk_le_mul_card hP A
  have h1 : 1 + x * ηInv - 1 = x * ηInv := add_sub_cancel_left 1 (x * ηInv)
  have h2 : 1 - η - 1 = -η := sub_sub_cancel_left 1 η
  rw [h1, h2]
  have hneg_eta_k : (-η) ^ (k * A.card) = (-1 : R) ^ A.card := by
    rw [pow_mul, neg_pow, heven.neg_one_pow, one_mul, hroot]
  have hpow_add_rk : (-η) ^ (k * A.card - P.rk (A : Set α)) * (-η) ^ P.rk (A : Set α) =
      (-1 : R) ^ A.card := by
    rw [← pow_add, Nat.sub_add_cancel hka, hneg_eta_k]
  have hpow_r : (-η) ^ P.r = (-η) ^ (P.r - P.rk (A : Set α)) * (-η) ^ P.rk (A : Set α) := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hpair : (-η) ^ (P.r - P.rk (A : Set α)) * (x * ηInv) ^ (P.r - P.rk (A : Set α)) =
      (-x) ^ (P.r - P.rk (A : Set α)) := by
    rw [← mul_pow]
    congr 1
    calc (-η) * (x * ηInv) = -(η * ηInv * x) := by ring
      _ = -x := by rw [hinv, one_mul]
  calc (-η) ^ P.r * ((x * ηInv) ^ (P.r - P.rk (A : Set α)) * (-η) ^ (k * A.card - P.rk (A : Set α)))
      = ((-η) ^ (P.r - P.rk (A : Set α)) * (-η) ^ P.rk (A : Set α)) *
          ((x * ηInv) ^ (P.r - P.rk (A : Set α)) * (-η) ^ (k * A.card - P.rk (A : Set α))) := by
            rw [hpow_r]
    _ = ((-η) ^ (P.r - P.rk (A : Set α)) * (x * ηInv) ^ (P.r - P.rk (A : Set α))) *
          ((-η) ^ (k * A.card - P.rk (A : Set α)) * (-η) ^ P.rk (A : Set α)) := by ring
    _ = (-x) ^ (P.r - P.rk (A : Set α)) * (-1 : R) ^ A.card := by rw [hpair, hpow_add_rk]
    _ = (-1 : R) ^ A.card * (-x) ^ (P.r - P.rk (A : Set α)) := mul_comm _ _

/-! ### 3. Universality Theorem (`thm: poly-universality`) & Extremal Types (§3.3) -/

/-- The cleared-denominator universal `k`-polymatroid invariant polynomial
`a^(k|E| - r(P)) * b^r(P) * T_k(P; (x + b)/b, (y + a)/a)` in `ℤ[x, y, a, b]` (`eq:univpoly`). -/
noncomputable def kPolyUniversalPoly (k : ℕ) (P : Polymatroid α) : MvPolynomial (Fin 4) ℤ :=
  let x : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let a : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let b : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  ∑ A ∈ (groundFinset P).powerset,
    a ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))) *
      b ^ P.rk (A : Set α) *
      x ^ (P.r - P.rk (A : Set α)) *
      y ^ (k * A.card - P.rk (A : Set α))

lemma kPolyUniversalPoly_def (k : ℕ) (P : Polymatroid α) :
    kPolyUniversalPoly k P =
      ∑ A ∈ (groundFinset P).powerset,
        (MvPolynomial.X 2) ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))) *
          (MvPolynomial.X 3) ^ P.rk (A : Set α) *
          (MvPolynomial.X 0) ^ (P.r - P.rk (A : Set α)) *
          (MvPolynomial.X 1) ^ (k * A.card - P.rk (A : Set α)) := rfl

lemma kPolyUniversalPoly_eq_of_iso {P : Polymatroid α} {Q : Polymatroid β}
    (iso : P.Iso Q) (k : ℕ) :
    kPolyUniversalPoly k P = kPolyUniversalPoly k Q := by
  rw [kPolyUniversalPoly_def, kPolyUniversalPoly_def]
  refine iso_powerset_sum_eq iso _ _ fun A B hA _ hcoe ↦ ?_
  have hg_eq : (groundFinset P).card = (groundFinset Q).card := by
    rw [card_groundFinset, card_groundFinset, iso.ncard_ground_eq]
  rw [hg_eq, card_eq_of_coe_eq_iso_image iso hA hcoe, iso.r_eq,
    rk_eq_of_coe_eq_iso_image iso hA hcoe]

lemma eval₂_kPolyUniversalPoly {R : Type*} [CommRing R] (k : ℕ) (P : Polymatroid α) (x y a b : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x, y, a, b] (kPolyUniversalPoly k P) =
      ∑ A ∈ (groundFinset P).powerset,
        a ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))) *
          b ^ P.rk (A : Set α) *
          x ^ (P.r - P.rk (A : Set α)) *
          y ^ (k * A.card - P.rk (A : Set α)) := by
  rw [kPolyUniversalPoly_def]
  change (MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y, a, b])
    (∑ A ∈ (groundFinset P).powerset, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp

lemma kPolyUniversalPoly_of_ground_eq_empty {k : ℕ} {P : Polymatroid α} (hE : P.E = ∅) :
    kPolyUniversalPoly k P = 1 := by
  have hg : groundFinset P = ∅ := by ext e; simp [hE]
  have hr : P.r = 0 := by rw [Polymatroid.r_def, hE, P.rk_empty]
  simp [kPolyUniversalPoly_def, hg, hr]

/-- Rank difference bound `r(P) - r(A) ≤ k * |E \ A|` for `A ⊆ E(P)` in a `k`-polymatroid `P`. -/
lemma r_sub_rk_le_k_mul_card_sdiff {k : ℕ} {P : Polymatroid α} (hP : P.IsKPolymatroid k)
    {A : Finset α} (hA : A ⊆ groundFinset P) :
    P.r - P.rk (A : Set α) ≤ k * ((groundFinset P).card - A.card) := by
  classical
  have hAE : (A : Set α) ⊆ P.E := fun x hx ↦ mem_groundFinset.mp (hA hx)
  have h := hP.rk_union_le_add_mul_ncard_sdiff hAE Set.Subset.rfl
  rw [P.rk_ground] at h
  have hnc : (P.E \ (A : Set α)).ncard = (groundFinset P).card - A.card := by
    rw [show P.E \ (A : Set α) = ((groundFinset P \ A : Finset α) : Set α) by ext x; simp,
      Set.ncard_coe_finset, Finset.card_sdiff_of_subset hA]
  rw [hnc] at h
  omega

/-- Exponent bounds for `Δ_P(e)` and `m_P(e)` in a `k`-polymatroid `P`: `Δ_P(e) ≤ k` and
`P.rk {e} ≤ k`. -/
lemma polyDelta_le_k {k : ℕ} {P : Polymatroid α} (hP : P.IsKPolymatroid k) (e : α) :
    polyDelta P e ≤ k := by
  by_cases he : e ∈ P.E
  · have h := hP.rk_union_le_add_mul_ncard_sdiff (X := P.E \ {e}) (Y := P.E)
      Set.sdiff_subset Set.Subset.rfl
    have hdiff : P.E \ (P.E \ {e}) = {e} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun h ↦ ⟨h ▸ he, fun hn ↦ hn.2 h⟩⟩
    rw [hdiff, Set.ncard_singleton, mul_one, P.rk_ground] at h
    rw [polyDelta_eq]
    omega
  · rw [polyDelta_eq, show P.E \ {e} = P.E by
        ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ he (h' ▸ h)⟩⟩,
      P.rk_ground, Nat.sub_self]
    exact Nat.zero_le k

/-- In any commutative ring `R`, `kPolyUniversalPoly k P` agrees with
`a^(k|E| - r(P)) * b^r(P) * T_k(P; (x + b)/b, (y + a)/a)` whenever `a` and `b` are invertible. -/
theorem eval₂_kPolyUniversalPoly_eq_kPolyTutte {R : Type*} [CommRing R] {k : ℕ}
    {P : Polymatroid α} (hP : P.IsKPolymatroid k) {x y a b aInv bInv : R}
    (ha : a * aInv = 1) (hb : b * bInv = 1) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x, y, a, b] (kPolyUniversalPoly k P) =
      a ^ (k * P.E.ncard - P.r) * b ^ P.r *
        MvPolynomial.eval₂ (Int.castRingHom R) ![(x + b) * bInv, (y + a) * aInv]
          (kPolyTutte k P) := by
  rw [eval₂_kPolyUniversalPoly, eval₂_kPolyTutte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAs : A ⊆ groundFinset P := Finset.mem_powerset.mp hA
  have h1 : (x + b) * bInv - 1 = x * bInv := by
    calc (x + b) * bInv - 1 = x * bInv + b * bInv - 1 := by rw [add_mul]
      _ = x * bInv := by rw [hb, add_sub_cancel_right]
  have h2 : (y + a) * aInv - 1 = y * aInv := by
    calc (y + a) * aInv - 1 = y * aInv + a * aInv - 1 := by rw [add_mul]
      _ = y * aInv := by rw [ha, add_sub_cancel_right]
  rw [h1, h2]
  have hle_r : P.rk (A : Set α) ≤ P.r := P.rk_le_r _
  have hle_k : P.rk (A : Set α) ≤ k * A.card := rk_le_mul_card hP A
  have hle_E : P.r ≤ k * (groundFinset P).card := by
    have := rk_le_mul_card hP (groundFinset P)
    simpa [groundFinset, Set.Finite.coe_toFinset, P.rk_ground] using this
  have hle_diff := r_sub_rk_le_k_mul_card_sdiff hP hAs
  have hA_le_E : A.card ≤ (groundFinset P).card := Finset.card_le_card hAs
  have hpow_a : a ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))) *
      a ^ (k * A.card - P.rk (A : Set α)) = a ^ (k * P.E.ncard - P.r) := by
    rw [← pow_add, ← card_groundFinset]
    congr 1
    have hmul_sub : k * ((groundFinset P).card - A.card) =
        k * (groundFinset P).card - k * A.card := Nat.mul_sub _ _ _
    have hmul_le : k * A.card ≤ k * (groundFinset P).card := Nat.mul_le_mul_left k hA_le_E
    omega
  have ha_cancel :
      aInv ^ (k * A.card - P.rk (A : Set α)) * a ^ (k * A.card - P.rk (A : Set α)) = 1 := by
    rw [← mul_pow, mul_comm aInv a, ha, one_pow]
  have hb_cancel : bInv ^ (P.r - P.rk (A : Set α)) * b ^ (P.r - P.rk (A : Set α)) = 1 := by
    rw [← mul_pow, mul_comm bInv b, hb, one_pow]
  have hpow_b : b ^ P.r = b ^ P.rk (A : Set α) * b ^ (P.r - P.rk (A : Set α)) := by
    rw [← pow_add, Nat.add_sub_cancel' hle_r]
  calc a ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))) *
        b ^ P.rk (A : Set α) * x ^ (P.r - P.rk (A : Set α)) * y ^ (k * A.card - P.rk (A : Set α))
      = a ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))) *
          b ^ P.rk (A : Set α) * x ^ (P.r - P.rk (A : Set α)) *
          y ^ (k * A.card - P.rk (A : Set α)) *
          (bInv ^ (P.r - P.rk (A : Set α)) * b ^ (P.r - P.rk (A : Set α))) *
          (aInv ^ (k * A.card - P.rk (A : Set α)) * a ^ (k * A.card - P.rk (A : Set α))) := by
            rw [hb_cancel, ha_cancel, mul_one, mul_one]
    _ = (a ^ (k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α))) *
          a ^ (k * A.card - P.rk (A : Set α))) *
          (b ^ P.rk (A : Set α) * b ^ (P.r - P.rk (A : Set α))) *
          ((x ^ (P.r - P.rk (A : Set α)) * bInv ^ (P.r - P.rk (A : Set α))) *
            (y ^ (k * A.card - P.rk (A : Set α)) * aInv ^ (k * A.card - P.rk (A : Set α)))) := by
            ring
    _ = a ^ (k * P.E.ncard - P.r) * b ^ P.r *
          ((x * bInv) ^ (P.r - P.rk (A : Set α)) *
            (y * aInv) ^ (k * A.card - P.rk (A : Set α))) := by
            rw [hpow_a, ← hpow_b, ← mul_pow x bInv, ← mul_pow y aInv]

/-- Universal recurrence identity satisfied by `kPolyUniversalPoly k` on every `k`-polymatroid `P`
and `e ∈ P.E` (`eq: reduc-form-poly`). -/
theorem kPolyUniversalPoly_rec {k : ℕ} {P : Polymatroid α} (hP : P.IsKPolymatroid k)
    {e : α} (he : e ∈ P.E) :
    kPolyUniversalPoly k P =
      (MvPolynomial.X 2) ^ (k - polyDelta P e) * (MvPolynomial.X 0) ^ (polyDelta P e) *
        kPolyUniversalPoly k (P.delete {e}) +
      (MvPolynomial.X 3) ^ (k - polyMult k P e) * (MvPolynomial.X 1) ^ (polyMult k P e) *
        kPolyUniversalPoly k (P.contract {e}) := by
  classical
  have hg_del : groundFinset (P.delete {e}) = (groundFinset P).erase e := by
    ext x; simp [Finset.mem_erase, and_comm]
  have hg_con : groundFinset (P.contract {e}) = (groundFinset P).erase e := by
    ext x; simp [Finset.mem_erase, and_comm]
  have hpow : (groundFinset P).powerset =
      ((groundFinset P).erase e).powerset ∪
        (((groundFinset P).erase e).powerset.image (insert e)) := by
    ext A
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hA
      by_cases heA : e ∈ A
      · right
        refine ⟨A.erase e, fun x hx ↦ ?_, Finset.insert_erase heA⟩
        have hxe := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨hxe.1, hA hxe.2⟩
      · left; exact fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ heA (h ▸ hx), hA hx⟩
    · rintro (hA | ⟨B, hB, rfl⟩)
      · exact hA.trans (Finset.erase_subset e _)
      · exact Finset.insert_subset (mem_groundFinset.mpr he) (hB.trans (Finset.erase_subset e _))
  have hdisj : Disjoint ((groundFinset P).erase e).powerset
      (((groundFinset P).erase e).powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro A hA hAim
    simp only [Finset.mem_powerset, Finset.mem_image] at hA hAim
    obtain ⟨B, _, rfl⟩ := hAim
    exact (Finset.notMem_erase e (groundFinset P)) (hA (Finset.mem_insert_self e B))
  have hinj : ∀ B₁ ∈ ((groundFinset P).erase e).powerset,
      ∀ B₂ ∈ ((groundFinset P).erase e).powerset, insert e B₁ = insert e B₂ → B₁ = B₂ := by
    intro B₁ hB₁ B₂ hB₂ hEq
    have h1 : e ∉ B₁ := fun h ↦ Finset.notMem_erase e _ (Finset.mem_powerset.mp hB₁ h)
    have h2 : e ∉ B₂ := fun h ↦ Finset.notMem_erase e _ (Finset.mem_powerset.mp hB₂ h)
    ext x
    by_cases hx : x = e
    · subst hx; simp [h1, h2]
    · simpa [hx] using congrArg (x ∈ ·) hEq
  rw [kPolyUniversalPoly_def, hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
  have hr_del : (P.delete {e}).r = P.rk (P.E \ {e}) := by
    rw [Polymatroid.r_def, Polymatroid.delete_ground]
    exact Polymatroid.delete_rk_of_subset _ Set.Subset.rfl
  have hr_con : (P.contract {e}).r + P.rk {e} = P.r := by
    rw [Polymatroid.r_def, Polymatroid.contract_ground, Polymatroid.contract_rk_add_rk]
    congr 1; ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨by rintro (⟨hx, _⟩ | rfl) <;> [exact hx; exact he],
      fun hx ↦ by by_cases hxe : x = e <;> [exact Or.inr hxe; exact Or.inl ⟨hx, hxe⟩]⟩
  have hcard_er : ((groundFinset P).erase e).card + 1 = (groundFinset P).card :=
    Finset.card_erase_add_one (mem_groundFinset.mpr he)
  have hDelta_eq : polyDelta P e = P.r - P.rk (P.E \ {e}) := polyDelta_eq P e
  have hDelta_le : polyDelta P e ≤ k := polyDelta_le_k hP e
  have he_le : P.rk {e} ≤ k := hP e he
  have hMult_eq : polyMult k P e = k - P.rk {e} := rfl
  congr 1
  · rw [kPolyUniversalPoly_def, hg_del, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hA_er := Finset.mem_powerset.mp hA
    have heA : e ∉ A := fun h ↦ Finset.notMem_erase e _ (hA_er h)
    have hA_sub : (A : Set α) ⊆ P.E \ {e} := by
      intro x hx
      have := Finset.mem_erase.mp (hA_er hx)
      exact ⟨mem_groundFinset.mp this.2, this.1⟩
    rw [Polymatroid.delete_rk_of_subset _ hA_sub, hr_del]
    have hle1 : P.rk (P.E \ {e}) ≤ P.r := P.rk_le_r _
    have hle2 : P.rk (A : Set α) ≤ P.rk (P.E \ {e}) := P.rk_mono hA_sub
    have hleA : A.card ≤ ((groundFinset P).erase e).card := Finset.card_le_card hA_er
    have hle_diff_del := r_sub_rk_le_k_mul_card_sdiff (hP.delete {e}) (hg_del.symm ▸ hA_er)
    rw [hg_del, hr_del, Polymatroid.delete_rk_of_subset _ hA_sub] at hle_diff_del
    have ha_exp : (k - polyDelta P e) +
          (k * (((groundFinset P).erase e).card - A.card) -
            (P.rk (P.E \ {e}) - P.rk (A : Set α))) =
        k * ((groundFinset P).card - A.card) - (P.r - P.rk (A : Set α)) := by
      rw [← hcard_er, hDelta_eq]
      have hcard_s : ((groundFinset P).erase e).card + 1 - A.card =
          (((groundFinset P).erase e).card - A.card) + 1 := by omega
      rw [hcard_s, Nat.mul_add, mul_one]
      omega
    have hx_exp : polyDelta P e + (P.rk (P.E \ {e}) - P.rk (A : Set α)) =
        P.r - P.rk (A : Set α) := by
      rw [hDelta_eq]; omega
    rw [← ha_exp, ← hx_exp, pow_add, pow_add]
    set X2a := (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ) ^ (k - polyDelta P e)
    set X2b := (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ) ^
      (k * (#((groundFinset P).erase e) - #A) - (P.rk (P.E \ {e}) - P.rk (A : Set α)))
    set X3 := (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ) ^ P.rk (A : Set α)
    set X0a := (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ polyDelta P e
    set X0b := (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ (P.rk (P.E \ {e}) - P.rk (A : Set α))
    set X1 := (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ (k * #A - P.rk (A : Set α))
    change X2a * X2b * X3 * (X0a * X0b) * X1 = X2a * X0a * (X2b * X3 * X0b * X1)
    ring
  · rw [kPolyUniversalPoly_def, hg_con, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hB_er := Finset.mem_powerset.mp hB
    have heB : e ∉ B := fun h ↦ Finset.notMem_erase e _ (hB_er h)
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm {e}, Finset.card_insert_of_notMem heB]
    have hrk_ins : (P.contract {e}).rk (B : Set α) + P.rk {e} = P.rk ((B : Set α) ∪ {e}) :=
      P.contract_rk_add_rk {e} (B : Set α)
    have hrk_con_diff : (P.contract {e}).r - (P.contract {e}).rk (B : Set α) =
        P.r - P.rk ((B : Set α) ∪ {e}) := by
      have h1 : (P.contract {e}).rk (B : Set α) ≤ (P.contract {e}).r := rk_finset_le_r _ B
      omega
    have hleB_card : B.card ≤ ((groundFinset P).erase e).card := Finset.card_le_card hB_er
    have hB_con_diff := r_sub_rk_le_k_mul_card_sdiff (hP.contract {e}) (hg_con.symm ▸ hB_er)
    rw [hg_con, hrk_con_diff] at hB_con_diff
    have ha_exp : (groundFinset P).card - (B.card + 1) =
        ((groundFinset P).erase e).card - B.card := by omega
    have hb_exp : (k - polyMult k P e) + (P.contract {e}).rk (B : Set α) =
        P.rk ((B : Set α) ∪ {e}) := by
      rw [hMult_eq]
      have hk_e : k - (k - P.rk {e}) = P.rk {e} := by omega
      rw [hk_e]; omega
    have hy_exp : polyMult k P e + (k * B.card - (P.contract {e}).rk (B : Set α)) =
        k * (B.card + 1) - P.rk ((B : Set α) ∪ {e}) := by
      rw [hMult_eq, Nat.mul_add, mul_one]
      have hBk := rk_le_mul_card (hP.contract {e}) B
      omega
    have hr_sub : P.r - P.rk ((B : Set α) ∪ {e}) =
        (P.contract {e}).r - (P.contract {e}).rk (B : Set α) := hrk_con_diff.symm
    rw [ha_exp, hr_sub, ← hy_exp, ← hb_exp, pow_add, pow_add]
    set X2 := (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ) ^
      (k * (#((groundFinset P).erase e) - #B) -
        ((P.contract {e}).r - (P.contract {e}).rk (B : Set α)))
    set X3a := (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ) ^ (k - polyMult k P e)
    set X3b := (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ) ^ (P.contract {e}).rk (B : Set α)
    set X0 := (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^
      ((P.contract {e}).r - (P.contract {e}).rk (B : Set α))
    set X1a := (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ polyMult k P e
    set X1b := (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^
      (k * #B - (P.contract {e}).rk (B : Set α))
    calc X2 * (X3a * X3b) * X0 * (X1a * X1b)
        = X3a * X1a * (X2 * X3b * X0 * X1b) := by ring

/-- **Theorem (`thm: poly-universality`, uniqueness part)**: any two invariants on a minor-closed
class of `k`-polymatroids satisfying the base value `1` on `∅` and the `(Δ(e), m(e))` recurrence
are equal. -/
theorem kPolyUniversal_unique {k : ℕ} {C : Polymatroid α → Prop}
    (hC_del : ∀ ⦃P⦄, C P → ∀ e ∈ P.E, C (P.delete {e}))
    (hC_con : ∀ ⦃P⦄, C P → ∀ e ∈ P.E, C (P.contract {e}))
    {R : Type*} [CommRing R] {x y a b : R}
    (U₁ U₂ : Polymatroid α → R)
    (h₁_emp : ∀ ⦃P⦄, C P → P.E = ∅ → U₁ P = 1)
    (h₂_emp : ∀ ⦃P⦄, C P → P.E = ∅ → U₂ P = 1)
    (h₁_rec : ∀ ⦃P⦄, C P → ∀ e ∈ P.E,
      U₁ P = a ^ (k - polyDelta P e) * x ^ (polyDelta P e) * U₁ (P.delete {e}) +
        b ^ (k - polyMult k P e) * y ^ (polyMult k P e) * U₁ (P.contract {e}))
    (h₂_rec : ∀ ⦃P⦄, C P → ∀ e ∈ P.E,
      U₂ P = a ^ (k - polyDelta P e) * x ^ (polyDelta P e) * U₂ (P.delete {e}) +
        b ^ (k - polyMult k P e) * y ^ (polyMult k P e) * U₂ (P.contract {e})) :
    ∀ ⦃P⦄, C P → U₁ P = U₂ P := by
  classical
  suffices h : ∀ n : ℕ, ∀ P : Polymatroid α, C P → (groundFinset P).card = n → U₁ P = U₂ P from
    fun P hP ↦ h (groundFinset P).card P hP rfl
  intro n
  induction n with
  | zero =>
    intro P hP hcard
    have hE : P.E = ∅ := by
      ext e
      rw [← mem_groundFinset, Finset.card_eq_zero.mp hcard]
      simp
    exact (h₁_emp hP hE).trans (h₂_emp hP hE).symm
  | succ m ih =>
    intro P hP hcard
    have hne : (groundFinset P).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he_fin⟩ := hne
    have he : e ∈ P.E := mem_groundFinset.mp he_fin
    have hdel_card : (groundFinset (P.delete {e})).card = m := by
      have : groundFinset (P.delete {e}) = (groundFinset P).erase e := by
        ext z; simp [Finset.mem_erase, and_comm]
      rw [this, Finset.card_erase_of_mem he_fin, hcard]; simp
    have hcon_card : (groundFinset (P.contract {e})).card = m := by
      have : groundFinset (P.contract {e}) = (groundFinset P).erase e := by
        ext z; simp [Finset.mem_erase, and_comm]
      rw [this, Finset.card_erase_of_mem he_fin, hcard]; simp
    rw [h₁_rec hP e he, h₂_rec hP e he,
      ih _ (hC_del hP e he) hdel_card, ih _ (hC_con hP e he) hcon_card]

/-- **Corollary (`cor: prod-universal`)**: `kPolyUniversalPoly k` is multiplicative on direct sums
of `k`-polymatroids. -/
theorem kPolyUniversalPoly_disjointSum {k : ℕ} {P₁ P₂ : Polymatroid α}
    (h₁ : P₁.IsKPolymatroid k) (h₂ : P₂.IsKPolymatroid k) (h : Disjoint P₁.E P₂.E) :
    kPolyUniversalPoly k (P₁.disjointSum P₂ h) =
      kPolyUniversalPoly k P₁ * kPolyUniversalPoly k P₂ := by
  classical
  have hg : groundFinset (P₁.disjointSum P₂ h) = groundFinset P₁ ∪ groundFinset P₂ := by
    ext x; simp
  have hdisj : Disjoint (groundFinset P₁) (groundFinset P₂) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp h (mem_groundFinset.mp hx₁) (mem_groundFinset.mp hx₂)
  rw [kPolyUniversalPoly_def, kPolyUniversalPoly_def, kPolyUniversalPoly_def, hg, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun A _ ↦ ((A ∩ groundFinset P₁, A ∩ groundFinset P₂) : Finset α × Finset α))
    (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
    (fun A₁ hA₁ A₂ hA₂ hEq ↦ by
      have hA₁_sub := Finset.mem_powerset.mp hA₁
      have hA₂_sub := Finset.mem_powerset.mp hA₂
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only at h1 h2
      calc A₁ = (A₁ ∩ groundFinset P₁) ∪ (A₁ ∩ groundFinset P₂) := by
                rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA₁_sub]
        _ = (A₂ ∩ groundFinset P₁) ∪ (A₂ ∩ groundFinset P₂) := by rw [h1, h2]
        _ = A₂ := by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA₂_sub])
    (fun p hp ↦ by
      obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hp
      have hA₁' := Finset.mem_powerset.mp hA₁
      have hA₂' := Finset.mem_powerset.mp hA₂
      refine ⟨p.1 ∪ p.2, Finset.mem_powerset.mpr (Finset.union_subset
        (hA₁'.trans Finset.subset_union_left) (hA₂'.trans Finset.subset_union_right)), ?_⟩
      ext x
      · simp only [Finset.mem_inter, Finset.mem_union, mem_groundFinset]
        exact ⟨fun ⟨hx, hxE⟩ ↦ hx.elim id fun hx₂ ↦
          (Set.disjoint_left.mp h hxE (mem_groundFinset.mp (hA₂' hx₂))).elim,
          fun hx ↦ ⟨Or.inl hx, mem_groundFinset.mp (hA₁' hx)⟩⟩
      · simp only [Finset.mem_inter, Finset.mem_union, mem_groundFinset]
        exact ⟨fun ⟨hx, hxE⟩ ↦ hx.elim (fun hx₁ ↦
          (Set.disjoint_left.mp h (mem_groundFinset.mp (hA₁' hx₁)) hxE).elim) id,
          fun hx ↦ ⟨Or.inr hx, mem_groundFinset.mp (hA₂' hx)⟩⟩)
    fun A hA ↦ ?_
  have hA_sub := Finset.mem_powerset.mp hA
  have hcard_g : (groundFinset P₁ ∪ groundFinset P₂).card =
      (groundFinset P₁).card + (groundFinset P₂).card := Finset.card_union_of_disjoint hdisj
  have hpart : A = (A ∩ groundFinset P₁) ∪ (A ∩ groundFinset P₂) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA_sub]
  have hdisjA : Disjoint (A ∩ groundFinset P₁) (A ∩ groundFinset P₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hcardA : A.card = (A ∩ groundFinset P₁).card + (A ∩ groundFinset P₂).card := by
    conv_lhs => rw [hpart]; exact Finset.card_union_of_disjoint hdisjA
  have hrk1 : P₁.rk (A : Set α) = P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α) := by
    rw [← P₁.rk_inter_ground (A : Set α),
      ← P₁.rk_inter_ground ((A ∩ groundFinset P₁ : Finset α) : Set α)]
    congr 1; ext x; simp
  have hrk2 : P₂.rk (A : Set α) = P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α) := by
    rw [← P₂.rk_inter_ground (A : Set α),
      ← P₂.rk_inter_ground ((A ∩ groundFinset P₂ : Finset α) : Set α)]
    congr 1; ext x; simp
  have hr : (P₁.disjointSum P₂ h).r = P₁.r + P₂.r := Polymatroid.disjointSum_r P₁ P₂ h
  have hrk : (P₁.disjointSum P₂ h).rk (A : Set α) =
      P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α) +
      P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α) := by
    rw [Polymatroid.disjointSum_rk, hrk1, hrk2]
  have hle1 : P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α) ≤ P₁.r := P₁.rk_le_r _
  have hle2 : P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α) ≤ P₂.r := P₂.rk_le_r _
  have hk1 := rk_le_mul_card h₁ (A ∩ groundFinset P₁)
  have hk2 := rk_le_mul_card h₂ (A ∩ groundFinset P₂)
  have hd1 := r_sub_rk_le_k_mul_card_sdiff h₁
    (Finset.inter_subset_right (s₁ := A) (s₂ := groundFinset P₁))
  have hd2 := r_sub_rk_le_k_mul_card_sdiff h₂
    (Finset.inter_subset_right (s₁ := A) (s₂ := groundFinset P₂))
  have hc1 : (A ∩ groundFinset P₁).card ≤ (groundFinset P₁).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hc2 : (A ∩ groundFinset P₂).card ≤ (groundFinset P₂).card :=
    Finset.card_le_card Finset.inter_subset_right
  have ha_exp : k * ((groundFinset P₁ ∪ groundFinset P₂).card - A.card) -
        ((P₁.disjointSum P₂ h).r - (P₁.disjointSum P₂ h).rk (A : Set α)) =
      (k * ((groundFinset P₁).card - (A ∩ groundFinset P₁).card) -
        (P₁.r - P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α))) +
      (k * ((groundFinset P₂).card - (A ∩ groundFinset P₂).card) -
        (P₂.r - P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α))) := by
    rw [hcard_g, hcardA, hr, hrk]
    have hs : (groundFinset P₁).card + (groundFinset P₂).card -
        ((A ∩ groundFinset P₁).card + (A ∩ groundFinset P₂).card) =
        ((groundFinset P₁).card - (A ∩ groundFinset P₁).card) +
        ((groundFinset P₂).card - (A ∩ groundFinset P₂).card) := by omega
    rw [hs, Nat.mul_add]; omega
  have hb_exp : (P₁.disjointSum P₂ h).rk (A : Set α) =
      P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α) +
      P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α) := hrk
  have hx_exp : (P₁.disjointSum P₂ h).r - (P₁.disjointSum P₂ h).rk (A : Set α) =
      (P₁.r - P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α)) +
      (P₂.r - P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α)) := by omega
  have hy_exp : k * A.card - (P₁.disjointSum P₂ h).rk (A : Set α) =
      (k * (A ∩ groundFinset P₁).card - P₁.rk ((A ∩ groundFinset P₁ : Finset α) : Set α)) +
      (k * (A ∩ groundFinset P₂).card - P₂.rk ((A ∩ groundFinset P₂ : Finset α) : Set α)) := by
    rw [hcardA, Nat.mul_add, hrk]; omega
  dsimp only
  rw [ha_exp, hx_exp, hy_exp, hrk, pow_add, pow_add, pow_add, pow_add]
  ring

/-- `e ∈ E(P)` is a `k`-loop of `P` if `Δ_P(e) = 0` and `m_P(e) = k` (equivalently `r({e}) = 0`). -/
def IsKLoop (k : ℕ) (P : Polymatroid α) (e : α) : Prop :=
  e ∈ P.E ∧ polyDelta P e = 0 ∧ polyMult k P e = k

/-- `e ∈ E(P)` is a `k`-coloop of `P` if `Δ_P(e) = k` and `m_P(e) = 0`. -/
def IsKColoop (k : ℕ) (P : Polymatroid α) (e : α) : Prop :=
  e ∈ P.E ∧ polyDelta P e = k ∧ polyMult k P e = 0

/-- **Lemma (§3.3, L778)**: if `e` is a `k`-loop or a `k`-coloop in a `k`-polymatroid `P`,
then `P \ e = P / e`. -/
theorem delete_eq_contract_of_isKLoop_or_isKColoop {k : ℕ} {P : Polymatroid α}
    (hP : P.IsKPolymatroid k) {e : α} (h : IsKLoop k P e ∨ IsKColoop k P e) :
    P.delete {e} = P.contract {e} := by
  refine Polymatroid.ext (by simp) fun A hA ↦ ?_
  rw [Polymatroid.delete_ground] at hA
  rw [Polymatroid.delete_rk_of_subset _ hA, Polymatroid.contract_rk]
  have hle_sub : P.rk (A ∪ {e}) ≤ P.rk A + P.rk {e} := P.rk_union_le_add A {e}
  rcases h with ⟨he, _, hMult⟩ | ⟨he, hDelta, hMult⟩
  · have hrk_e : P.rk {e} = 0 := by
      have hk := hP e he
      rw [polyMult] at hMult
      omega
    have hge : P.rk A ≤ P.rk (A ∪ {e}) := P.rk_mono Set.subset_union_left
    omega
  · have hsub := P.rk_submod (A ∪ {e}) (P.E \ {e})
    have hinter : (A ∪ {e}) ∩ (P.E \ {e}) = A := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨(hxA | rfl), ⟨_, hne⟩⟩ <;> [exact hxA; exact (hne rfl).elim],
        fun hxA ↦ ⟨Or.inl hxA, hA hxA⟩⟩
    have hunion : (A ∪ {e}) ∪ (P.E \ {e}) = P.E := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨by rintro ((hxA | rfl) | ⟨hxE, _⟩) <;> [exact (hA hxA).1; exact he; exact hxE],
        fun hxE ↦ by by_cases hxe : x = e <;> [exact Or.inl (Or.inr hxe); exact Or.inr ⟨hxE, hxe⟩]⟩
    rw [hinter, hunion, P.rk_ground] at hsub
    rw [polyDelta_eq] at hDelta
    rw [polyMult] at hMult
    have hk := hP e he
    have hrk_e : P.rk {e} = k := by omega
    have hle_r_sub : P.rk (P.E \ {e}) ≤ P.r := P.rk_le_r _
    have hle_a_union : P.rk A ≤ P.rk (A ∪ {e}) := P.rk_mono Set.subset_union_left
    have hge : P.rk A + P.rk {e} ≤ P.rk (A ∪ {e}) := by omega
    omega

/-- **Corollary (§3.3, L820)**: evaluating `kPolyUniversalPoly k P` at a `k`-coloop or `k`-loop. -/
theorem kPolyUniversalPoly_of_isKColoop {k : ℕ} {P : Polymatroid α} (hP : P.IsKPolymatroid k)
    {e : α} (hc : IsKColoop k P e) :
    kPolyUniversalPoly k P =
      ((MvPolynomial.X 0) ^ k + (MvPolynomial.X 3) ^ k) *
        kPolyUniversalPoly k (P.contract {e}) := by
  have heq := delete_eq_contract_of_isKLoop_or_isKColoop hP (Or.inr hc)
  rw [kPolyUniversalPoly_rec hP hc.1, heq, hc.2.1, hc.2.2, Nat.sub_self, Nat.sub_zero, pow_zero]
  simp only [pow_zero, one_mul, mul_one]
  rw [← add_mul]

/-- **Corollary (§3.3, L820)** (`k`-loop case). -/
theorem kPolyUniversalPoly_of_isKLoop {k : ℕ} {P : Polymatroid α} (hP : P.IsKPolymatroid k)
    {e : α} (hl : IsKLoop k P e) :
    kPolyUniversalPoly k P =
      ((MvPolynomial.X 1) ^ k + (MvPolynomial.X 2) ^ k) * kPolyUniversalPoly k (P.delete {e}) := by
  have heq := delete_eq_contract_of_isKLoop_or_isKColoop hP (Or.inl hl)
  rw [kPolyUniversalPoly_rec hP hl.1, heq, hl.2.1, hl.2.2, Nat.sub_zero, Nat.sub_self, pow_zero]
  simp only [pow_zero, one_mul, mul_one]
  rw [add_comm (MvPolynomial.X 2 ^ k * _), ← add_mul]

end KPolyTutte

end Papers.arxiv_2607_16334

