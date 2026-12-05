module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "Anticoncentration of Random
   Sums in $\mathbb{Z}_p$", arXiv:2602.16595 (v1), https://arxiv.org/abs/2602.16595. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherOrderRectification
public import PaperLib.Combinatorics.Additive.LinearEquationCount
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Papers.arxiv_2602_16595.Defs
public import Papers.arxiv_2602_16595.IntegerBounds

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Known Anticoncentration Inequalities for Cyclic Groups `ZMod k` and `ZMod p`

This module formalizes Subsection 2.1 ("Known inequalities for $\mathbb{Z}_k$ and $\mathbb{Z}_p$")
and the small-`ℓ` triviality analysis (`ℓ < 24`) of Simone Costa, *Anticoncentration of Random
Sums in $\mathbb{Z}_p$* (`arXiv:2602.16595v1`):

1. **Ordered-tuple characterization of Freiman homomorphisms and isomorphisms, and sum-count
   transfer under standard Lean axioms**:
   - Equivalence of Mathlib's multiset-based `IsAddFreimanHom` and `IsAddFreimanIso` with
     `Fin ℓ`-tuple sum preservation and invertible Freiman homomorphisms
     (`isAddFreimanHom_iff_fin_sum`, `isAddFreimanIso_iff_fin_sum`,
     `isAddFreimanIso_iff_exists_inv_fin_sum`).
   - Exact fiber-cardinality preservation and supremum probability transfer across a Freiman
     `ℓ`-isomorphism (`tupleSumCount_eq_of_isAddFreimanIso`,
     `tupleSumCount_le_of_isAddFreimanIso`, `sSup_measureReal_sum_le_of_isAddFreimanIso`).
2. **Higher-order Lev rectification and Theorem 2.7 in `ZMod k` under standard Lean axioms**:
   - Existence of a Freiman `ℓ`-isomorphism from `A ⊆ ZMod k` to `B ⊆ ℤ` when `ℓ ≤ A.card` and all
     prime factors of `k` exceed `A.card ^ A.card` (`exists_freimanIso_zmod_int`).
   - Rectified uniform anticoncentration bound in `ZMod k` (`anticoncentration_zmod_freiman`,
     `exists_anticoncentration_zmod_freiman`) with explicit constant `intAnticoncentrationConst`
     under `2 ≤ A.card`, `2 ≤ ℓ`, `ℓ ≤ A.card`, and `∀ p, p.Prime → p ∣ k → A.card ^ A.card < p`.
   - Pigeonhole counterexample on `A = {0, 1} ⊆ ZMod 5` showing that no bound of order
     `D / (|A| * √(ℓ - 1))` can hold for unbounded `ℓ ≥ 2` without `ℓ ≤ A.card`
     (`not_exists_anticoncentration_zmod_without_len_le_card`).
3. **Lev's prime-field exponential-sum bound, hypothesis counterexamples, and small-`ℓ`
   triviality**:
   - Solution-count bound `lev_solution_bound_zmod_prime` and probability bounds
     `lev_anticoncentration_zmod_prime`, `lev_anticoncentration_zmod_prime_errorTerm`, and
     `sSup_lev_anticoncentration_zmod_prime_errorTerm` in `ZMod p` (`p` prime, `2 ≤ A.card`,
     `1 ≤ ℓ`).
   - Genuine probability-space counterexamples under standard Lean axioms when `A.card = 1`
     (`not_lev_anticoncentration_card_one`) or when the modulus `k = 4` is composite
     (`not_lev_anticoncentration_composite_four`).
   - Direct proof under standard Lean axioms that `1 < ZMod.levErrorTerm ℓ` for every
     `1 ≤ ℓ < 24` (`one_lt_levErrorTerm_of_lt_twentyFour`), making Lev's bound strictly weaker
     than the trivial fiber bound `1 / |A|` (`measureReal_sum_zmod_le_one_div_card`,
     `one_div_card_lt_lev_bound_of_lt_twentyFour`), while `ZMod.levErrorTerm 24 < 1`
     (`levErrorTerm_twentyFour_lt_one`).

## Main declarations

* `Papers.arxiv_2602_16595.isAddFreimanHom_iff_fin_sum`,
  `Papers.arxiv_2602_16595.isAddFreimanIso_iff_fin_sum`,
  `Papers.arxiv_2602_16595.isAddFreimanIso_iff_exists_inv_fin_sum`
* `Papers.arxiv_2602_16595.tupleSumCount_eq_of_isAddFreimanIso`,
  `Papers.arxiv_2602_16595.tupleSumCount_le_of_isAddFreimanIso`,
  `Papers.arxiv_2602_16595.sSup_measureReal_sum_le_of_isAddFreimanIso`
* `Papers.arxiv_2602_16595.exists_freimanIso_zmod_int`,
  `Papers.arxiv_2602_16595.anticoncentration_zmod_freiman`,
  `Papers.arxiv_2602_16595.exists_anticoncentration_zmod_freiman`,
  `Papers.arxiv_2602_16595.not_exists_anticoncentration_zmod_without_len_le_card`
* `Papers.arxiv_2602_16595.tupleSumCount_zmod_eq`,
  `Papers.arxiv_2602_16595.lev_solution_bound_zmod_prime`,
  `Papers.arxiv_2602_16595.lev_anticoncentration_zmod_prime`,
  `Papers.arxiv_2602_16595.lev_anticoncentration_zmod_prime_errorTerm`,
  `Papers.arxiv_2602_16595.sSup_lev_anticoncentration_zmod_prime_errorTerm`
* `Papers.arxiv_2602_16595.not_lev_anticoncentration_card_one`,
  `Papers.arxiv_2602_16595.not_lev_anticoncentration_composite_four`
* `Papers.arxiv_2602_16595.measureReal_sum_zmod_le_one_div_card`,
  `Papers.arxiv_2602_16595.one_lt_levErrorTerm_of_lt_twentyFour`,
  `Papers.arxiv_2602_16595.levErrorTerm_twentyFour_lt_one`,
  `Papers.arxiv_2602_16595.one_div_card_lt_lev_bound_of_lt_twentyFour`

## Source correspondence

* `Anticoncentration.tex`, lines 221–226 (Definition 2.5, Freiman homomorphisms and
  isomorphisms): `isAddFreimanHom_iff_fin_sum`, `isAddFreimanIso_iff_fin_sum`,
  `isAddFreimanIso_iff_exists_inv_fin_sum`, `tupleSumCount_eq_of_isAddFreimanIso`,
  `tupleSumCount_le_of_isAddFreimanIso`, `sSup_measureReal_sum_le_of_isAddFreimanIso`.
* `Anticoncentration.tex`, lines 228–230 (Theorem 2.6, Lev's rectification in
  `ZMod k`): `exists_freimanIso_zmod_int`.
* `Anticoncentration.tex`, lines 232–236 (Theorem 2.7):
  `sSup_measureReal_sum_le_of_isAddFreimanIso`,
  `anticoncentration_zmod_freiman`, `exists_anticoncentration_zmod_freiman`,
  `not_exists_anticoncentration_zmod_without_len_le_card`.
* `Anticoncentration.tex`, lines 239–253 (Theorem 2.8 and Corollary 2.9):
  `lev_solution_bound_zmod_prime`, `lev_anticoncentration_zmod_prime`,
  `lev_anticoncentration_zmod_prime_errorTerm`, `sSup_lev_anticoncentration_zmod_prime_errorTerm`,
  `not_lev_anticoncentration_card_one`, `not_lev_anticoncentration_composite_four`.
* `Anticoncentration.tex`, lines 106, 255, and 541 (`ℓ < 24`
  triviality of `\tilde{C}`): `measureReal_sum_zmod_le_one_div_card`,
  `one_lt_levErrorTerm_of_lt_twentyFour`, `levErrorTerm_twentyFour_lt_one`,
  `one_div_card_lt_lev_bound_of_lt_twentyFour`.
-/

public section

namespace Papers.arxiv_2602_16595

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

universe u

/-! ### 1. Freiman Homomorphisms, Isomorphisms, and Tuple-Sum Transfer -/

private lemma exists_fin_tuple_of_multiset_card {V : Type*} {A : Set V} {ℓ : ℕ}
    {s : Multiset V} (hsA : ∀ ⦃x⦄, x ∈ s → x ∈ A) (hs : Multiset.card s = ℓ) :
    ∃ a : Fin ℓ → V, (∀ i, a i ∈ A) ∧ s = (List.ofFn a : Multiset V) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  have hl : l.length = ℓ := by simpa using hs
  let a : Fin ℓ → V := fun i ↦ l[i.1]'(by omega)
  have hl_eq : List.ofFn a = l := List.ext_getElem (by simp [hl]) (fun _ _ _ ↦ by simp [a])
  refine ⟨a, fun i ↦ hsA (List.getElem_mem _), ?_⟩
  rw [hl_eq]
  rfl

private lemma multiset_ofFn_sum {V : Type*} [AddCommMonoid V] {ℓ : ℕ} (a : Fin ℓ → V) :
    ((List.ofFn a : List V) : Multiset V).sum = ∑ i : Fin ℓ, a i := by
  rw [Multiset.sum_coe, List.sum_ofFn]

private lemma multiset_ofFn_map_sum {V W : Type*} [AddCommMonoid W] {ℓ : ℕ}
    (φ : V → W) (a : Fin ℓ → V) :
    (((List.ofFn a : List V) : Multiset V).map φ).sum = ∑ i : Fin ℓ, φ (a i) := by
  rw [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn]
  rfl

/-- Characterization of an additive Freiman `ℓ`-homomorphism `φ : V → W` mapping `A` into `B` in
terms of `Fin ℓ`-indexed tuple sums: `IsAddFreimanHom ℓ A B φ` holds if and only if equal `ℓ`-term
sums in `A` have equal `φ`-images in `W`. -/
theorem isAddFreimanHom_iff_fin_sum {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    {ℓ : ℕ} {A : Set V} {B : Set W} {φ : V → W} (hAB : Set.MapsTo φ A B) :
    IsAddFreimanHom ℓ A B φ ↔
      ∀ a a' : Fin ℓ → V, (∀ i, a i ∈ A) → (∀ i, a' i ∈ A) →
        ∑ i, a i = ∑ i, a' i → ∑ i, φ (a i) = ∑ i, φ (a' i) := by
  constructor
  · intro hφ a a' ha ha' hsum
    let s : Multiset V := (List.ofFn a : List V)
    let t : Multiset V := (List.ofFn a' : List V)
    have hsA : ∀ ⦃x⦄, x ∈ s → x ∈ A := by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
      exact ha i
    have htA : ∀ ⦃x⦄, x ∈ t → x ∈ A := by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
      exact ha' i
    have hs_card : Multiset.card s = ℓ := by simp [s]
    have ht_card : Multiset.card t = ℓ := by simp [t]
    have hst_sum : s.sum = t.sum := by
      dsimp only [s, t]
      rw [multiset_ofFn_sum, multiset_ofFn_sum]
      exact hsum
    have hmap := hφ.map_sum_eq_map_sum hsA htA hs_card ht_card hst_sum
    dsimp only [s, t] at hmap
    rwa [multiset_ofFn_map_sum, multiset_ofFn_map_sum] at hmap
  · intro hfin
    refine ⟨hAB, fun s t hsA htA hs ht hsum ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := exists_fin_tuple_of_multiset_card hsA hs
    obtain ⟨a', ha', rfl⟩ := exists_fin_tuple_of_multiset_card htA ht
    rw [multiset_ofFn_map_sum, multiset_ofFn_map_sum]
    rw [multiset_ofFn_sum, multiset_ofFn_sum] at hsum
    exact hfin a a' ha ha' hsum

/-- Characterization of an additive Freiman `ℓ`-isomorphism `φ : V → W` realizing a bijection
between `A` and `B` in terms of `Fin ℓ`-indexed tuple sums. -/
theorem isAddFreimanIso_iff_fin_sum {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    {ℓ : ℕ} {A : Set V} {B : Set W} {φ : V → W} (hbij : Set.BijOn φ A B) :
    IsAddFreimanIso ℓ A B φ ↔
      ∀ a a' : Fin ℓ → V, (∀ i, a i ∈ A) → (∀ i, a' i ∈ A) →
        (∑ i, φ (a i) = ∑ i, φ (a' i) ↔ ∑ i, a i = ∑ i, a' i) := by
  constructor
  · intro hφ a a' ha ha'
    let s : Multiset V := (List.ofFn a : List V)
    let t : Multiset V := (List.ofFn a' : List V)
    have hsA : ∀ ⦃x⦄, x ∈ s → x ∈ A := by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
      exact ha i
    have htA : ∀ ⦃x⦄, x ∈ t → x ∈ A := by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
      exact ha' i
    have hiff := hφ.map_sum_eq_map_sum hsA htA (by simp [s]) (by simp [t])
    dsimp only [s, t] at hiff
    rwa [multiset_ofFn_map_sum, multiset_ofFn_map_sum, multiset_ofFn_sum, multiset_ofFn_sum]
      at hiff
  · intro hfin
    refine ⟨hbij, fun s t hsA htA hs ht ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := exists_fin_tuple_of_multiset_card hsA hs
    obtain ⟨a', ha', rfl⟩ := exists_fin_tuple_of_multiset_card htA ht
    rw [multiset_ofFn_map_sum, multiset_ofFn_map_sum, multiset_ofFn_sum, multiset_ofFn_sum]
    exact hfin a a' ha ha'

/-- Equivalence between `IsAddFreimanIso ℓ A B φ` and the existence of a two-sided inverse
`ψ : W → V` between `A` and `B` such that both `φ` and `ψ` preserve `Fin ℓ`-indexed tuple sums. -/
theorem isAddFreimanIso_iff_exists_inv_fin_sum {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    {ℓ : ℕ} {A : Set V} {B : Set W} {φ : V → W} :
    IsAddFreimanIso ℓ A B φ ↔
      Set.MapsTo φ A B ∧
      (∀ a a' : Fin ℓ → V, (∀ i, a i ∈ A) → (∀ i, a' i ∈ A) →
        ∑ i, a i = ∑ i, a' i → ∑ i, φ (a i) = ∑ i, φ (a' i)) ∧
      ∃ ψ : W → V, Set.MapsTo ψ B A ∧ Set.LeftInvOn ψ φ A ∧ Set.RightInvOn ψ φ B ∧
        ∀ b b' : Fin ℓ → W, (∀ i, b i ∈ B) → (∀ i, b' i ∈ B) →
          ∑ i, b i = ∑ i, b' i → ∑ i, ψ (b i) = ∑ i, ψ (b' i) := by
  constructor
  · intro hφ
    have hAB : Set.MapsTo φ A B := hφ.bijOn.mapsTo
    have hφ_sum := (isAddFreimanHom_iff_fin_sum hAB).mp hφ.isAddFreimanHom
    let _ : Nonempty V := ⟨0⟩
    have hψ_iso : IsAddFreimanIso ℓ B A (Function.invFunOn φ A) := hφ.invFunOn
    have hBA : Set.MapsTo (Function.invFunOn φ A) B A := hψ_iso.bijOn.mapsTo
    have hinv : Set.InvOn (Function.invFunOn φ A) φ A B := hφ.bijOn.invOn_invFunOn
    exact ⟨hAB, hφ_sum, Function.invFunOn φ A, hBA, hinv.1, hinv.2,
      (isAddFreimanHom_iff_fin_sum hBA).mp hψ_iso.isAddFreimanHom⟩
  · rintro ⟨hAB, hφ_sum, ψ, hBA, hleft, hright, hψ_sum⟩
    have hf : IsAddFreimanHom ℓ A B φ := (isAddFreimanHom_iff_fin_sum hAB).mpr hφ_sum
    have hg : IsAddFreimanHom ℓ B A ψ := (isAddFreimanHom_iff_fin_sum hBA).mpr hψ_sum
    exact hf.to_isAddFreimanIso ⟨hleft, hright⟩ hg

/-- If `φ` is an additive Freiman `ℓ`-isomorphism between finite sets `A : Finset V` and
`B : Finset W`, then for every tuple `a₀ : Fin ℓ → V` with entries in `A`, the solution fiber at
`∑ i, a₀ i` in `A ^ ℓ` has the same cardinality as the solution fiber at `∑ i, φ (a₀ i)` in
`B ^ ℓ`. -/
theorem tupleSumCount_eq_of_isAddFreimanIso {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    {ℓ : ℕ} {A : Finset V} {B : Finset W} {φ : V → W}
    (hφ : IsAddFreimanIso ℓ (A : Set V) (B : Set W) φ)
    {a₀ : Fin ℓ → V} (ha₀ : ∀ i, a₀ i ∈ A) :
    tupleSumCount A ℓ (∑ i, a₀ i) = tupleSumCount B ℓ (∑ i, φ (a₀ i)) := by
  classical
  have hiff := (isAddFreimanIso_iff_fin_sum hφ.bijOn).mp hφ
  rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumCount_eq_card_tupleSumFinset]
  refine Finset.card_bij (fun (a : Fin ℓ → V) _ ↦ fun i ↦ φ (a i)) ?_ ?_ ?_
  · intro a ha
    rw [mem_tupleSumFinset_iff] at ha ⊢
    refine ⟨fun i ↦ hφ.bijOn.mapsTo (ha.1 i), ?_⟩
    exact (hiff a a₀ (fun i ↦ ha.1 i) (fun i ↦ ha₀ i)).mpr ha.2
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [mem_tupleSumFinset_iff] at ha₁ ha₂
    exact funext fun i ↦ hφ.bijOn.injOn (ha₁.1 i) (ha₂.1 i) (congrFun heq i)
  · intro b hb
    rw [mem_tupleSumFinset_iff] at hb
    have hex : ∀ i : Fin ℓ, ∃ v ∈ A, φ v = b i := fun i ↦ by
      obtain ⟨v, hvA, hv⟩ := hφ.bijOn.surjOn (hb.1 i)
      exact ⟨v, Finset.mem_coe.mp hvA, hv⟩
    choose a haA hφa using hex
    refine ⟨a, mem_tupleSumFinset_iff.mpr ⟨haA, ?_⟩, funext hφa⟩
    apply (hiff a a₀ (fun i ↦ haA i) (fun i ↦ ha₀ i)).mp
    calc
      ∑ i, φ (a i) = ∑ i, b i := Finset.sum_congr rfl fun i _ ↦ hφa i
      _ = ∑ i, φ (a₀ i) := hb.2

/-- An additive Freiman `ℓ`-isomorphism between finite sets `A : Finset V` and `B : Finset W`
preserves cardinality (`B.card = A.card`) and dominates every `ℓ`-tuple representation count over
`A` by some `ℓ`-tuple representation count over `B`. -/
theorem tupleSumCount_le_of_isAddFreimanIso {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    {ℓ : ℕ} {A : Finset V} {B : Finset W} {φ : V → W}
    (hφ : IsAddFreimanIso ℓ (A : Set V) (B : Set W) φ) :
    B.card = A.card ∧ ∀ x : V, ∃ y : W, tupleSumCount A ℓ x ≤ tupleSumCount B ℓ y := by
  classical
  have hcard : B.card = A.card := by
    symm
    refine Finset.card_bij (fun a _ ↦ φ a) ?_ ?_ ?_
    · intro a ha
      exact hφ.bijOn.mapsTo ha
    · intro a₁ ha₁ a₂ ha₂ h
      exact hφ.bijOn.injOn ha₁ ha₂ h
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := hφ.bijOn.surjOn hb
      exact ⟨a, Finset.mem_coe.mp ha, rfl⟩
  refine ⟨hcard, fun x ↦ ?_⟩
  by_cases hne : (tupleSumFinset A ℓ x).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    rw [mem_tupleSumFinset_iff] at ha₀
    refine ⟨∑ i, φ (a₀ i), ?_⟩
    rw [← ha₀.2, tupleSumCount_eq_of_isAddFreimanIso hφ ha₀.1]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, ?_⟩
    rw [tupleSumCount_eq_card_tupleSumFinset, hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma aemeasurable_uniformTupleCoord {α : Type*} [MeasurableSpace α]
    (ℓ : ℕ) {μ : Measure (Fin ℓ → α)} (i : Fin ℓ) :
    AEMeasurable (uniformTupleCoord (α := α) ℓ i) μ := by
  have heq : (uniformTupleCoord (α := α) ℓ i) = fun ω : Fin ℓ → α ↦ ω i :=
    funext (uniformTupleCoord_apply ℓ i)
  rw [heq]
  exact (measurable_pi_apply i).aemeasurable

private lemma measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

/-- **Supremum probability transfer across a Freiman `ℓ`-isomorphism**: if `A : Finset V` (`A`
nonempty) is Freiman `ℓ`-isomorphic to `B : Finset W` and the canonical i.i.d. uniform sum over
`B` has point masses bounded above by `M`, then the sum of any `ℓ` mutually independent
`uniformOn A` random variables on `(Ω, P)` also has point masses bounded above by `M`. -/
theorem sSup_measureReal_sum_le_of_isAddFreimanIso {Ω V W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace W] [MeasurableSingletonClass W] [AddCommMonoid V] [AddCommMonoid W]
    {P : Measure Ω} {A : Finset V} (hA : A.Nonempty)
    {B : Finset W} {ℓ : ℕ} {φ : V → W} (hφ : IsAddFreimanIso ℓ (A : Set V) (B : Set W) φ)
    {Y : Fin ℓ → Ω → V} (hind : iIndepFun Y P) (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set V)) {M : ℝ}
    (hM : sSup (Set.range fun y : W ↦
        (uniformTupleMeasure B ℓ).real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = y}) ≤ M) :
    sSup (Set.range fun x : V ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ M := by
  obtain ⟨hcard, hdom⟩ := tupleSumCount_le_of_isAddFreimanIso hφ
  have hB : B.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hA)
  let _ : IsProbabilityMeasure (uniformTupleMeasure B ℓ) :=
    isProbabilityMeasure_uniformTupleMeasure hB ℓ
  have hbddB : BddAbove (Set.range fun y : W ↦
      (uniformTupleMeasure B ℓ).real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = y}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact measureReal_le_one_of_prob _ _
  refine csSup_le ⟨P.real {ω | ∑ i : Fin ℓ, Y i ω = 0}, 0, rfl⟩ ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hdom x
  have hy_prob :
      (uniformTupleMeasure B ℓ).real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = y} =
        (tupleSumCount B ℓ y : ℝ) / (B.card : ℝ) ^ ℓ :=
    measureReal_sum_eq_card_div_of_uniformOn hB (iIndepFun_uniformTupleCoord hB ℓ)
      (aemeasurable_uniformTupleCoord ℓ) (map_uniformTupleCoord hB ℓ) y
  calc
    P.real {ω | ∑ i : Fin ℓ, Y i ω = x}
      = (tupleSumCount A ℓ x : ℝ) / (A.card : ℝ) ^ ℓ :=
        measureReal_sum_eq_card_div_of_uniformOn hA hind hY hmap x
    _ ≤ (tupleSumCount B ℓ y : ℝ) / (B.card : ℝ) ^ ℓ := by
        rw [hcard]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hy) (by positivity)
    _ = (uniformTupleMeasure B ℓ).real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = y} :=
        hy_prob.symm
    _ ≤ sSup (Set.range fun z : W ↦
          (uniformTupleMeasure B ℓ).real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = z}) :=
        le_csSup hbddB ⟨y, rfl⟩
    _ ≤ M := hM

/-! ### 2. Lev's Higher-Order Rectification in `ZMod k` and Necessity of `ℓ ≤ |A|` -/

/-- **Lev's higher-order rectification in `ZMod k`**: for any `k ≠ 0`, any finite subset
`A : Finset (ZMod k)`, and any order `ℓ ≤ A.card`, if every prime divisor `p` of `k` satisfies
`A.card ^ A.card < p`, then `A` is Freiman `ℓ`-isomorphic to a finite subset `B : Finset ℤ` of the
same cardinality. -/
theorem exists_freimanIso_zmod_int {k : ℕ} [NeZero k] (A : Finset (ZMod k)) {ℓ : ℕ}
    (hℓ : ℓ ≤ A.card) (hp : ∀ p : ℕ, p.Prime → p ∣ k → A.card ^ A.card < p) :
    ∃ (B : Finset ℤ) (φ : ZMod k → ℤ),
      IsAddFreimanIso ℓ (A : Set (ZMod k)) (B : Set ℤ) φ ∧ B.card = A.card := by
  obtain ⟨B, φ, hφ⟩ := ZMod.exists_isAddFreimanIso_int_of_prime_factors_gt A hℓ hp
  exact ⟨B, φ, hφ, (tupleSumCount_le_of_isAddFreimanIso hφ).1⟩

/-- **Rectified uniform anticoncentration in `ZMod k`** (Theorem 2.7): for `k ≠ 0`,
`A : Finset (ZMod k)` with `2 ≤ A.card`, `2 ≤ ℓ`, `ℓ ≤ A.card`, and every prime factor `p` of `k`
exceeding `A.card ^ A.card`, the supremum point mass of the `ℓ`-fold independent uniform sum on
`A` is at most `intAnticoncentrationConst / (|A| * √(ℓ - 1))` under standard Lean axioms. -/
theorem anticoncentration_zmod_freiman {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} [NeZero k] {A : Finset (ZMod k)}
    (hA : 2 ≤ A.card) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ_le : ℓ ≤ A.card)
    (hp : ∀ p : ℕ, p.Prime → p ∣ k → A.card ^ A.card < p)
    {Y : Fin ℓ → Ω → ZMod k} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set (ZMod k))) :
    sSup (Set.range fun x : ZMod k ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      intAnticoncentrationConst / ((A.card : ℝ) * Real.sqrt ((ℓ : ℝ) - 1)) := by
  obtain ⟨B, φ, hφ, hcard⟩ := exists_freimanIso_zmod_int A hℓ_le hp
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB : 2 ≤ B.card := hcard.symm ▸ hA
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let _ : IsProbabilityMeasure (uniformTupleMeasure B ℓ) :=
    isProbabilityMeasure_uniformTupleMeasure hB_ne ℓ
  have hboundB :
      sSup (Set.range fun y : ℤ ↦
          (uniformTupleMeasure B ℓ).real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = y}) ≤
        intAnticoncentrationConst / ((A.card : ℝ) * Real.sqrt ((ℓ : ℝ) - 1)) := by
    rw [← hcard]
    exact anticoncentration_int_uniform hB hℓ (iIndepFun_uniformTupleCoord hB_ne ℓ)
      (aemeasurable_uniformTupleCoord ℓ) (map_uniformTupleCoord hB_ne ℓ)
  exact sSup_measureReal_sum_le_of_isAddFreimanIso hA_ne hφ hind hY hmap hboundB

/-- Existential absolute-constant form of the rectified `ZMod k` anticoncentration bound under
standard Lean axioms. -/
theorem exists_anticoncentration_zmod_freiman :
    ∃ D : ℝ, 0 < D ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {k : ℕ} [NeZero k] {A : Finset (ZMod k)},
        2 ≤ A.card → ∀ {ℓ : ℕ}, 2 ≤ ℓ → ℓ ≤ A.card →
        (∀ p : ℕ, p.Prime → p ∣ k → A.card ^ A.card < p) →
        ∀ (Y : Fin ℓ → Ω → ZMod k), iIndepFun Y P →
        (∀ i : Fin ℓ, AEMeasurable (Y i) P) →
        (∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set (ZMod k))) →
        sSup (Set.range fun x : ZMod k ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
          D / ((A.card : ℝ) * Real.sqrt ((ℓ : ℝ) - 1)) := by
  refine ⟨intAnticoncentrationConst, intAnticoncentrationConst_pos, ?_⟩
  intro Ω _ P _ k _ A hA ℓ hℓ hℓ_le hp Y hind hY hmap
  exact anticoncentration_zmod_freiman hA hℓ hℓ_le hp hind hY hmap

private lemma one_div_card_le_sSup_uniformTupleMeasure_zmod {k : ℕ} [NeZero k]
    {A : Finset (ZMod k)} (hA : A.Nonempty) (ℓ : ℕ) :
    1 / (k : ℝ) ≤ sSup (Set.range fun x : ZMod k ↦
      (uniformTupleMeasure A ℓ).real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = x}) := by
  let P := uniformTupleMeasure A ℓ
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformTupleMeasure hA ℓ
  let S := sSup (Set.range fun x : ZMod k ↦
    P.real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = x})
  have hbdd : BddAbove (Set.range fun x : ZMod k ↦
      P.real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = x}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact measureReal_le_one_of_prob _ _
  have hsum_counts :
      ∑ x : ZMod k, tupleSumCount A ℓ x = A.card ^ ℓ := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Fintype.piFinset fun _ : Fin ℓ ↦ A) (t := (Finset.univ : Finset (ZMod k)))
      (f := fun a : Fin ℓ → ZMod k ↦ ∑ i : Fin ℓ, a i) (fun _ _ ↦ Finset.mem_univ _)
    calc
      ∑ x : ZMod k, tupleSumCount A ℓ x
        = ∑ x : ZMod k, (tupleSumFinset A ℓ x).card :=
          Finset.sum_congr rfl fun x _ ↦ tupleSumCount_eq_card_tupleSumFinset A ℓ x
      _ = (Fintype.piFinset fun _ : Fin ℓ ↦ A).card := by
          simpa [tupleSumFinset_def] using hfib.symm
      _ = A.card ^ ℓ := by simp
  have hA_pos : (0 : ℝ) < (A.card : ℝ) ^ ℓ :=
    pow_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA)) ℓ
  have hsum_prob :
      ∑ x : ZMod k, P.real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = x} = 1 := by
    have hpt : ∀ x : ZMod k,
        P.real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = x} =
          (tupleSumCount A ℓ x : ℝ) / (A.card : ℝ) ^ ℓ := fun x ↦
      measureReal_sum_eq_card_div_of_uniformOn hA (iIndepFun_uniformTupleCoord hA ℓ)
        (aemeasurable_uniformTupleCoord ℓ) (map_uniformTupleCoord hA ℓ) x
    calc
      ∑ x : ZMod k, P.real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = x}
        = ∑ x : ZMod k, (tupleSumCount A ℓ x : ℝ) / (A.card : ℝ) ^ ℓ :=
          Finset.sum_congr rfl fun x _ ↦ hpt x
      _ = (∑ x : ZMod k, (tupleSumCount A ℓ x : ℝ)) / (A.card : ℝ) ^ ℓ :=
          (Finset.sum_div _ _ _).symm
      _ = ((A.card ^ ℓ : ℕ) : ℝ) / (A.card : ℝ) ^ ℓ := by
          rw [← Nat.cast_sum, hsum_counts]
      _ = 1 := by
          rw [Nat.cast_pow, div_self hA_pos.ne']
  have hle_mul : (1 : ℝ) ≤ (k : ℝ) * S := by
    calc
      (1 : ℝ) = ∑ x : ZMod k, P.real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = x} :=
        hsum_prob.symm
      _ ≤ ∑ _x : ZMod k, S :=
        Finset.sum_le_sum fun x _ ↦ le_csSup hbdd ⟨x, rfl⟩
      _ = (k : ℝ) * S := by
        simp [ZMod.card]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  exact (div_le_iff₀ hk_pos).mpr (by linarith)

/-- **Necessity of `ℓ ≤ A.card` for `O(1 / (|A| * √(ℓ - 1)))` cyclic anticoncentration**: for
`k = 5` and `A = {0, 1} ⊆ ZMod 5`, one has `A.card = 2` and every prime divisor `p` of `5`
satisfies `A.card ^ A.card = 4 < 5 = p`, yet there is no constant `D : ℝ` such that
`sup_{x : ZMod 5} P[∑_{i < ℓ} Y_i = x] ≤ D / (|A| * √(ℓ - 1))` holds for all `ℓ ≥ 2`. -/
theorem not_exists_anticoncentration_zmod_without_len_le_card :
    let A : Finset (ZMod 5) := {0, 1}
    A.card = 2 ∧
      (∀ p : ℕ, p.Prime → p ∣ 5 → A.card ^ A.card < p) ∧
      ¬ ∃ D : ℝ, ∀ ℓ : ℕ, 2 ≤ ℓ →
        sSup (Set.range fun x : ZMod 5 ↦
          (uniformTupleMeasure A ℓ).real {ω | ∑ i : Fin ℓ, uniformTupleCoord ℓ i ω = x}) ≤
            D / ((A.card : ℝ) * Real.sqrt ((ℓ : ℝ) - 1)) := by
  dsimp only
  let A : Finset (ZMod 5) := {0, 1}
  have hcard : A.card = 2 := by decide
  have hp : ∀ p : ℕ, p.Prime → p ∣ 5 → A.card ^ A.card < p := by
    intro p hp_prime hp_dvd
    have hp5 : p = 5 := (Nat.Prime.eq_one_or_self_of_dvd (by decide) p hp_dvd).resolve_left
      hp_prime.ne_one
    rw [hcard, hp5]
    norm_num
  refine ⟨hcard, hp, ?_⟩
  rintro ⟨D, hD⟩
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hD_pos : 0 < D
  · let ℓ : ℕ := Nat.ceil ((3 * D) ^ 2) + 2
    have hℓ2 : 2 ≤ ℓ := by omega
    have hlow := one_div_card_le_sSup_uniformTupleMeasure_zmod (k := 5) hA_ne ℓ
    have hup := hD ℓ hℓ2
    rw [hcard] at hup
    have hceil : (3 * D) ^ 2 ≤ (Nat.ceil ((3 * D) ^ 2) : ℝ) := Nat.le_ceil _
    have hsub : (3 * D) ^ 2 < (ℓ : ℝ) - 1 := by
      have hcast : (ℓ : ℝ) = (Nat.ceil ((3 * D) ^ 2) : ℝ) + 2 := by
        dsimp [ℓ]
        push_cast
        ring
      linarith
    have hsqrt_gt : 3 * D < Real.sqrt ((ℓ : ℝ) - 1) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * D)]
      exact Real.sqrt_lt_sqrt (by positivity) hsub
    have hden_pos : 0 < (2 : ℝ) * Real.sqrt ((ℓ : ℝ) - 1) := by linarith
    have hdiv_lt : D / ((2 : ℝ) * Real.sqrt ((ℓ : ℝ) - 1)) < 1 / 5 := by
      rw [div_lt_iff₀ hden_pos]
      linarith
    linarith [show (1 / (5 : ℕ) : ℝ) = 1 / 5 by norm_num]
  · push Not at hD_pos
    have hlow := one_div_card_le_sSup_uniformTupleMeasure_zmod (k := 5) hA_ne 2
    have hup := hD 2 (by omega)
    have hnonpos : D / ((A.card : ℝ) * Real.sqrt ((2 : ℝ) - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hD_pos (by positivity)
    linarith [show (0 : ℝ) < 1 / (5 : ℕ) by norm_num]

/-! ### 3. Lev's Exponential-Sum Bound, Hypothesis Counterexamples, and Small-`ℓ` Triviality -/

/-- Compatibility between `Papers.arxiv_2602_16595.tupleSumCount` and `ZMod.tupleSumCount` on
`Finset (ZMod k)`. -/
@[simp]
theorem tupleSumCount_zmod_eq {k : ℕ} (A : Finset (ZMod k)) (ℓ : ℕ) (x : ZMod k) :
    tupleSumCount A ℓ x = ZMod.tupleSumCount A ℓ x := by
  rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumFinset_def, ZMod.tupleSumCount_def]

/-- **Lev's linear-equation solution-count bound in `ZMod p`**: for prime `p`,
`A : Finset (ZMod p)` with `2 ≤ A.card`, `1 ≤ ℓ`, and `x : ZMod p`, the number of tuples
`a ∈ A ^ ℓ` summing to `x` is at most `|A| ^ ℓ / p + √(8 / (π * ℓ)) * |A| ^ (ℓ - 1) *
(1 + 2 * ℓ ^ (-1 / 2) + (3 / 4) ^ (ℓ / 2 + 3) * ℓ ^ (3 / 2))`. -/
theorem lev_solution_bound_zmod_prime {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : 2 ≤ A.card) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ZMod p) :
    (tupleSumCount A ℓ x : ℝ) ≤
      (A.card : ℝ) ^ ℓ / (p : ℝ) +
        Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) * (A.card : ℝ) ^ (ℓ - 1) *
          (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
            (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
  rw [tupleSumCount_zmod_eq]
  exact ZMod.tupleSumCount_le_lev hA hℓ x

/-- **Lev's anticoncentration bound for i.i.d. uniform sums in `ZMod p`**: for prime `p`,
`A : Finset (ZMod p)` with `2 ≤ A.card`, `1 ≤ ℓ`, and mutually independent `P`-a.e. measurable
random variables `Y : Fin ℓ → Ω → ZMod p` with marginal `uniformOn A`, every `x : ZMod p`
satisfies both the exact counting identity `P.real {∑ i, Y i = x} = tupleSumCount A ℓ x / |A| ^ ℓ`
and the upper bound `1 / p + (1 / |A|) * √(8 / (π * ℓ)) *
(1 + 2 * ℓ ^ (-1 / 2) + (3 / 4) ^ (ℓ / 2 + 3) * ℓ ^ (3 / 2))`. -/
theorem lev_anticoncentration_zmod_prime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} (hA : 2 ≤ A.card) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {Y : Fin ℓ → Ω → ZMod p} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set (ZMod p))) (x : ZMod p) :
    P.real {ω | ∑ i : Fin ℓ, Y i ω = x} =
      (tupleSumCount A ℓ x : ℝ) / (A.card : ℝ) ^ ℓ ∧
    P.real {ω | ∑ i : Fin ℓ, Y i ω = x} ≤
      1 / (p : ℝ) +
        (1 / (A.card : ℝ)) * Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
          (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
            (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨measureReal_sum_eq_card_div_of_uniformOn hA_ne hind hY hmap x,
    ZMod.measureReal_iid_uniformOn_sum_eq_le_lev hA hℓ hind hY hmap x⟩

/-- Compact form `P.real {∑ i, Y i = x} ≤ 1 / p + ZMod.levErrorTerm ℓ / |A|` of Lev's prime-field
anticoncentration bound for `2 ≤ A.card` and `1 ≤ ℓ`. -/
theorem lev_anticoncentration_zmod_prime_errorTerm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} (hA : 2 ≤ A.card) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {Y : Fin ℓ → Ω → ZMod p} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set (ZMod p))) (x : ZMod p) :
    P.real {ω | ∑ i : Fin ℓ, Y i ω = x} ≤
      1 / (p : ℝ) + ZMod.levErrorTerm ℓ / (A.card : ℝ) := by
  have h := ZMod.measureReal_iid_uniformOn_sum_eq_le_levErrorTerm hA hℓ hind hY hmap x
  rwa [one_div_mul_eq_div] at h

/-- Supremum form `sSup_{x : ZMod p} P.real {∑ i, Y i = x} ≤ 1 / p + ZMod.levErrorTerm ℓ / |A|` of
Lev's prime-field anticoncentration bound for `2 ≤ A.card` and `1 ≤ ℓ`. -/
theorem sSup_lev_anticoncentration_zmod_prime_errorTerm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} (hA : 2 ≤ A.card) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {Y : Fin ℓ → Ω → ZMod p} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set (ZMod p))) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      1 / (p : ℝ) + ZMod.levErrorTerm ℓ / (A.card : ℝ) := by
  refine csSup_le ⟨P.real {ω | ∑ i : Fin ℓ, Y i ω = 0}, 0, rfl⟩ ?_
  rintro _ ⟨x, rfl⟩
  exact lev_anticoncentration_zmod_prime_errorTerm hA hℓ hind hY hmap x

/-- **Probability-space counterexample at `A.card = 1`**: for prime `p = 5`, singleton
`A = {0} ⊆ ZMod 5`, and `ℓ = 36`, the i.i.d. uniform sum on `(Fin 36 → ZMod 5,
uniformTupleMeasure A 36)` satisfies `P[∑ i, Y_i = 0] = 1`, strictly exceeding
`1 / 5 + ZMod.levErrorTerm 36 / |A|`. -/
theorem not_lev_anticoncentration_card_one :
    let A : Finset (ZMod 5) := {0}
    Nat.Prime 5 ∧
      A.card = 1 ∧
      (uniformTupleMeasure A 36).real
          {ω | ∑ i : Fin 36, uniformTupleCoord 36 i ω = 0} = 1 ∧
      1 / (5 : ℝ) + ZMod.levErrorTerm 36 / (A.card : ℝ) <
        (uniformTupleMeasure A 36).real
          {ω | ∑ i : Fin 36, uniformTupleCoord 36 i ω = 0} := by
  dsimp only
  let A : Finset (ZMod 5) := {0}
  obtain ⟨hp5, hcard, hcount, hlt⟩ := ZMod.not_tupleSumCount_le_lev_card_one
  change A.card = 1 at hcard
  change ZMod.tupleSumCount A 36 0 = 1 at hcount
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let _ : IsProbabilityMeasure (uniformTupleMeasure A 36) :=
    isProbabilityMeasure_uniformTupleMeasure hA_ne 36
  have hprob : (uniformTupleMeasure A 36).real
      {ω | ∑ i : Fin 36, uniformTupleCoord 36 i ω = 0} = 1 := by
    rw [measureReal_sum_eq_card_div_of_uniformOn hA_ne (iIndepFun_uniformTupleCoord hA_ne 36)
      (aemeasurable_uniformTupleCoord 36) (map_uniformTupleCoord hA_ne 36) 0,
      tupleSumCount_zmod_eq, hcount, hcard]
    norm_num
  refine ⟨hp5, hcard, hprob, ?_⟩
  rw [hprob, hcard, ZMod.levErrorTerm_def]
  rw [hcard, hcount] at hlt
  push_cast at hlt ⊢
  linarith

/-- **Probability-space counterexample for composite modulus `k = 4`**: for `A = {0, 2} ⊆ ZMod 4`
(`A.card = 2`) and `ℓ = 36`, the i.i.d. uniform sum on
`(Fin 36 → ZMod 4, uniformTupleMeasure A 36)` satisfies `P[∑ i, Y_i = 0] = 1 / 2`, strictly
exceeding `1 / 4 + ZMod.levErrorTerm 36 / |A|`. -/
theorem not_lev_anticoncentration_composite_four :
    let A : Finset (ZMod 4) := {0, 2}
    ¬ Nat.Prime 4 ∧
      A.card = 2 ∧
      (uniformTupleMeasure A 36).real
          {ω | ∑ i : Fin 36, uniformTupleCoord 36 i ω = 0} = 1 / 2 ∧
      1 / (4 : ℝ) + ZMod.levErrorTerm 36 / (A.card : ℝ) <
        (uniformTupleMeasure A 36).real
          {ω | ∑ i : Fin 36, uniformTupleCoord 36 i ω = 0} := by
  dsimp only
  let A : Finset (ZMod 4) := {0, 2}
  obtain ⟨hnp4, hcard, hcount, hlt⟩ := ZMod.not_tupleSumCount_le_lev_composite_four
  change A.card = 2 at hcard
  change ZMod.tupleSumCount A 36 0 = 2 ^ 35 at hcount
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let _ : IsProbabilityMeasure (uniformTupleMeasure A 36) :=
    isProbabilityMeasure_uniformTupleMeasure hA_ne 36
  have hprob : (uniformTupleMeasure A 36).real
      {ω | ∑ i : Fin 36, uniformTupleCoord 36 i ω = 0} = 1 / 2 := by
    rw [measureReal_sum_eq_card_div_of_uniformOn hA_ne (iIndepFun_uniformTupleCoord hA_ne 36)
      (aemeasurable_uniformTupleCoord 36) (map_uniformTupleCoord hA_ne 36) 0,
      tupleSumCount_zmod_eq, hcount, hcard]
    norm_num
  refine ⟨hnp4, hcard, hprob, ?_⟩
  rw [hprob, hcard, ZMod.levErrorTerm_def]
  rw [hcard, hcount] at hlt
  push_cast at hlt ⊢
  linarith

/-- **Trivial `1 / |A|` fiber bound in `ZMod k`**: for any `1 ≤ ℓ`, any nonempty `A : Finset
(ZMod k)`, and mutually independent `uniformOn A` random variables `Y : Fin ℓ → Ω → ZMod k`, every
point mass `P.real {∑ i, Y i = x}` is at most `1 / A.card`. -/
theorem measureReal_sum_zmod_le_one_div_card {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {A : Finset (ZMod k)} (hA : A.Nonempty)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Y : Fin ℓ → Ω → ZMod k} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set (ZMod k))) (x : ZMod k) :
    P.real {ω | ∑ i : Fin ℓ, Y i ω = x} ≤ 1 / (A.card : ℝ) := by
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  rw [measureReal_sum_eq_card_div_of_uniformOn hA hind hY hmap x, tupleSumCount_zmod_eq]
  have hfib : (ZMod.tupleSumCount A ℓ x : ℝ) ≤ ((A.card ^ (ℓ - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (ZMod.tupleSumCount_le_pow_pred A hℓ x)
  rw [Nat.cast_pow] at hfib
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel] at hfib
  calc
    (ZMod.tupleSumCount A (m + 1) x : ℝ) / (A.card : ℝ) ^ (m + 1)
      ≤ (A.card : ℝ) ^ m / (A.card : ℝ) ^ (m + 1) :=
        div_le_div_of_nonneg_right hfib (by positivity)
    _ = 1 / (A.card : ℝ) := by
        rw [pow_succ]
        field_simp [hA_pos.ne', pow_ne_zero m hA_pos.ne']

private lemma levErrorTerm_eq_sqrt_pi_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ZMod.levErrorTerm ℓ =
      Real.sqrt (8 / Real.pi) *
        (1 / Real.sqrt (ℓ : ℝ) + 2 / (ℓ : ℝ) +
          Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6) * (ℓ : ℝ) ^ 2)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_pos
  have hpi_nonneg : 0 ≤ 8 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  have hsqrt_div : Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) =
      Real.sqrt (8 / Real.pi) / Real.sqrt (ℓ : ℝ) := by
    rw [← div_div, Real.sqrt_div hpi_nonneg]
  have hrpow_34 : (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) = Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6)) := by
    have hexp : (ℓ : ℝ) / 2 + 3 = ((ℓ + 6 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow]
  have hrpow_32 : (ℓ : ℝ) ^ ((3 : ℝ) / 2) = (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) := by
    have hexp : ((3 : ℝ) / 2) = (1 : ℝ) + 1 / 2 := by norm_num
    rw [hexp, Real.rpow_add hℓ_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hmul_sqrt : Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6)) * (ℓ : ℝ) =
      Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6) * (ℓ : ℝ) ^ 2) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ (3 / 4 : ℝ) ^ (ℓ + 6)), Real.sqrt_sq hℓ_pos.le]
  calc
    ZMod.levErrorTerm ℓ
      = (Real.sqrt (8 / Real.pi) / Real.sqrt (ℓ : ℝ)) *
          (1 + 2 / Real.sqrt (ℓ : ℝ) +
            Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6)) * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ))) := by
        rw [ZMod.levErrorTerm_eq_div_sqrt hℓ, hsqrt_div, hrpow_34, hrpow_32]
    _ = Real.sqrt (8 / Real.pi) *
          (1 / Real.sqrt (ℓ : ℝ) + 2 / (Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) +
            Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6)) * (ℓ : ℝ) *
              (Real.sqrt (ℓ : ℝ) / Real.sqrt (ℓ : ℝ))) := by ring
    _ = Real.sqrt (8 / Real.pi) *
          (1 / Real.sqrt (ℓ : ℝ) + 2 / (ℓ : ℝ) +
            Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6) * (ℓ : ℝ) ^ 2)) := by
        rw [Real.mul_self_sqrt hℓ_pos.le, div_self hsqrt_pos.ne', mul_one, hmul_sqrt]

/-- **Small-`ℓ` triviality of Lev's error constant**: for every `1 ≤ ℓ < 24`, the error constant
`ZMod.levErrorTerm ℓ` strictly exceeds `1`. -/
theorem one_lt_levErrorTerm_of_lt_twentyFour {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ_lt : ℓ < 24) :
    1 < ZMod.levErrorTerm ℓ := by
  rw [levErrorTerm_eq_sqrt_pi_mul hℓ]
  have hpi_lt : Real.pi < 31416 / 10000 := by
    linarith [Real.pi_lt_d4]
  have hdiv_gt : (1595 / 1000 : ℝ) ^ 2 < 8 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    nlinarith
  have hsqrt_pi : (1595 / 1000 : ℝ) < Real.sqrt (8 / Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1595 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) hdiv_gt
  have hsqrt_ℓ_le : Real.sqrt (ℓ : ℝ) ≤ 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    refine Real.sqrt_le_sqrt ?_
    have h25 : (ℓ : ℝ) ≤ 25 := by exact_mod_cast (by omega : ℓ ≤ 25)
    nlinarith
  have hinv_ge : (1 / 5 : ℝ) ≤ 1 / Real.sqrt (ℓ : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓ)) hsqrt_ℓ_le
  have hcore_gt :
      (1000 / 1595 : ℝ) <
        1 / 5 + 2 / (ℓ : ℝ) + Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6) * (ℓ : ℝ) ^ 2) := by
    have hlt_sq :
        (1000 / 1595 - 1 / 5 - 2 / (ℓ : ℝ)) < 0 ∨
          (1000 / 1595 - 1 / 5 - 2 / (ℓ : ℝ)) ^ 2 < (3 / 4 : ℝ) ^ (ℓ + 6) * (ℓ : ℝ) ^ 2 := by
      rcases eq_or_lt_of_le hℓ with rfl | hℓ2
      · exact Or.inl (by norm_num)
      · right
        interval_cases ℓ <;> norm_num
    have hsqrt_gt :
        1000 / 1595 - 1 / 5 - 2 / (ℓ : ℝ) <
          Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6) * (ℓ : ℝ) ^ 2) := by
      rcases hlt_sq with hneg | hsq
      · exact lt_of_lt_of_le hneg (Real.sqrt_nonneg _)
      · by_cases hx0 : 0 ≤ 1000 / 1595 - 1 / 5 - 2 / (ℓ : ℝ)
        · exact (Real.lt_sqrt hx0).mpr hsq
        · push Not at hx0
          exact lt_of_lt_of_le hx0 (Real.sqrt_nonneg _)
    linarith
  have hsum_gt :
      (1000 / 1595 : ℝ) <
        1 / Real.sqrt (ℓ : ℝ) + 2 / (ℓ : ℝ) +
          Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6) * (ℓ : ℝ) ^ 2) := by
    linarith
  have hsum_pos :
      0 < 1 / Real.sqrt (ℓ : ℝ) + 2 / (ℓ : ℝ) +
        Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6) * (ℓ : ℝ) ^ 2) := by
    linarith
  calc
    (1 : ℝ) = (1595 / 1000 : ℝ) * (1000 / 1595) := by norm_num
    _ < (1595 / 1000 : ℝ) *
          (1 / Real.sqrt (ℓ : ℝ) + 2 / (ℓ : ℝ) +
            Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6) * (ℓ : ℝ) ^ 2)) :=
        mul_lt_mul_of_pos_left hsum_gt (by norm_num)
    _ < Real.sqrt (8 / Real.pi) *
          (1 / Real.sqrt (ℓ : ℝ) + 2 / (ℓ : ℝ) +
            Real.sqrt ((3 / 4 : ℝ) ^ (ℓ + 6) * (ℓ : ℝ) ^ 2)) :=
        mul_lt_mul_of_pos_right hsqrt_pi hsum_pos

/-- **Threshold sharpness at `ℓ = 24`**: at `ℓ = 24`, Lev's error constant drops strictly below
`1` (`ZMod.levErrorTerm 24 < 1`). -/
theorem levErrorTerm_twentyFour_lt_one : ZMod.levErrorTerm 24 < 1 := by
  rw [levErrorTerm_eq_sqrt_pi_mul (by omega : 1 ≤ 24)]
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d4]
  have hdiv_lt : 8 / Real.pi < (1596 / 1000 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith
  have hsqrt_pi : Real.sqrt (8 / Real.pi) < 1596 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1596 / 1000)]
    exact Real.sqrt_lt_sqrt (div_nonneg (by norm_num) Real.pi_pos.le) hdiv_lt
  have hsqrt_24 : (489 / 100 : ℝ) < Real.sqrt (24 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 489 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_24 : 1 / Real.sqrt ((24 : ℕ) : ℝ) < 100 / 489 := by
    push_cast
    rw [one_div_lt (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    simpa using hsqrt_24
  have hterm3 :
      Real.sqrt ((3 / 4 : ℝ) ^ (24 + 6) * ((24 : ℕ) : ℝ) ^ 2) = (3 / 4 : ℝ) ^ 15 * 24 := by
    have hsq : (3 / 4 : ℝ) ^ (24 + 6) * ((24 : ℕ) : ℝ) ^ 2 = ((3 / 4 : ℝ) ^ 15 * 24) ^ 2 := by
      push_cast
      ring
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hsum_lt :
      1 / Real.sqrt ((24 : ℕ) : ℝ) + 2 / ((24 : ℕ) : ℝ) +
          Real.sqrt ((3 / 4 : ℝ) ^ (24 + 6) * ((24 : ℕ) : ℝ) ^ 2) <
        100 / 489 + 2 / 24 + (3 / 4 : ℝ) ^ 15 * 24 := by
    rw [hterm3]
    push_cast at hinv_24 ⊢
    linarith
  have hpi_nonneg : 0 ≤ Real.sqrt (8 / Real.pi) := Real.sqrt_nonneg _
  have hsum_pos : (0 : ℝ) < 100 / 489 + 2 / 24 + (3 / 4 : ℝ) ^ 15 * 24 := by norm_num
  calc
    Real.sqrt (8 / Real.pi) *
        (1 / Real.sqrt ((24 : ℕ) : ℝ) + 2 / ((24 : ℕ) : ℝ) +
          Real.sqrt ((3 / 4 : ℝ) ^ (24 + 6) * ((24 : ℕ) : ℝ) ^ 2))
      ≤ Real.sqrt (8 / Real.pi) * (100 / 489 + 2 / 24 + (3 / 4 : ℝ) ^ 15 * 24) :=
        mul_le_mul_of_nonneg_left hsum_lt.le hpi_nonneg
    _ < (1596 / 1000 : ℝ) * (100 / 489 + 2 / 24 + (3 / 4 : ℝ) ^ 15 * 24) :=
        mul_lt_mul_of_pos_right hsqrt_pi hsum_pos
    _ < 1 := by norm_num

/-- **Lev's bound is strictly worse than `1 / |A|` whenever `1 ≤ ℓ < 24`**: for any `p : ℕ`, any
nonempty `A : Finset (ZMod p)`, and any `1 ≤ ℓ < 24`, the right-hand side
`1 / p + ZMod.levErrorTerm ℓ / |A|` strictly exceeds the trivial bound `1 / |A|`. -/
theorem one_div_card_lt_lev_bound_of_lt_twentyFour {p : ℕ} {A : Finset (ZMod p)}
    (hA : A.Nonempty) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ_lt : ℓ < 24) :
    1 / (A.card : ℝ) < 1 / (p : ℝ) + ZMod.levErrorTerm ℓ / (A.card : ℝ) := by
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hdiv_lt : 1 / (A.card : ℝ) < ZMod.levErrorTerm ℓ / (A.card : ℝ) :=
    div_lt_div_of_pos_right (one_lt_levErrorTerm_of_lt_twentyFour hℓ hℓ_lt) hA_pos
  have hp_nonneg : 0 ≤ 1 / (p : ℝ) := by positivity
  linarith

end Papers.arxiv_2602_16595
