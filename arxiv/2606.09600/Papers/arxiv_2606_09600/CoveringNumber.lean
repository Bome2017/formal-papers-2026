module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "Formal Foundations and
   Proof-Carrying Certificates for q-ary Covering Codes in Lean 4", arXiv:2606.09600 (v1),
   https://arxiv.org/abs/2606.09600v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09600.Basic
public import PaperLib.InformationTheory.Coding.CoveringRate

/-!
# Certificate Predicates for Covering Numbers

Formalizes Section 3 (`subsec:qary-covering-number`, `subsec:kspec`) and the basic boundary
certificates of Table 1 (`zeroLower_valid`, `trivialUpper_valid`, `qaryKSpec_empty_space`) of
Andreas Florath, *Formal Foundations and Proof-Carrying Certificates for q-ary Covering Codes
in Lean 4* (`arXiv:2606.09600v1`), together with exact equivalences linking `QaryKUpper`,
`QaryKLower`, and `QaryKSpec` to `TauCeti.minCoveringCard`.

## Main declarations
* `Papers.arxiv_2606_09600.KSpec`, `Papers.arxiv_2606_09600.QaryKSpec`.
* `Papers.arxiv_2606_09600.KUpper`, `Papers.arxiv_2606_09600.QaryKUpper`.
* `Papers.arxiv_2606_09600.KLower`, `Papers.arxiv_2606_09600.QaryKLower`.
* `Papers.arxiv_2606_09600.KSpec.ofUpperLower`, `Papers.arxiv_2606_09600.KSpec.unique`,
  `Papers.arxiv_2606_09600.qaryKSpec_iff_minCoveringCard_eq`,
  `Papers.arxiv_2606_09600.zeroLower_valid`, `Papers.arxiv_2606_09600.trivialUpper_valid`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 3,
  Table 1.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

universe u v

section AbstractCertificates

variable {ι : Type u} [Fintype ι] {β : ι → Type v} [∀ i, DecidableEq (β i)]

/-- Exact covering-number specification: `k` is the minimum cardinality of a finite radius-`r`
covering code in `Word ι β`. -/
def KSpec (r k : ℕ) : Prop :=
  ∃ C : Finset (Word ι β),
    C.card = k ∧
    CoversFinset C r ∧
    ∀ D : Finset (Word ι β), CoversFinset D r → k ≤ D.card

/-- Definitional expansion of `KSpec`. -/
theorem kSpec_def (r k : ℕ) :
    KSpec (ι := ι) (β := β) r k =
      (∃ C : Finset (Word ι β),
        C.card = k ∧ CoversFinset C r ∧ ∀ D : Finset (Word ι β), CoversFinset D r → k ≤ D.card) :=
  by rfl

/-- Upper-bound certificate predicate: there exists a finite radius-`r` covering code of size at
most `k`. -/
def KUpper (r k : ℕ) : Prop :=
  ∃ C : Finset (Word ι β), C.card ≤ k ∧ CoversFinset C r

/-- Definitional expansion of `KUpper`. -/
theorem kUpper_def (r k : ℕ) :
    KUpper (ι := ι) (β := β) r k =
      (∃ C : Finset (Word ι β), C.card ≤ k ∧ CoversFinset C r) :=
  by rfl

/-- Lower-bound certificate predicate: every finite radius-`r` covering code has cardinality at
least `k`. -/
def KLower (r k : ℕ) : Prop :=
  ∀ C : Finset (Word ι β), CoversFinset C r → k ≤ C.card

/-- Definitional expansion of `KLower`. -/
theorem kLower_def (r k : ℕ) :
    KLower (ι := ι) (β := β) r k =
      (∀ C : Finset (Word ι β), CoversFinset C r → k ≤ C.card) :=
  by rfl

/-- Project an exactness certificate `KSpec r k` to the upper bound `KUpper r k`. -/
theorem KSpec.toUpper {r k : ℕ} (h : KSpec (ι := ι) (β := β) r k) :
    KUpper (ι := ι) (β := β) r k :=
  let ⟨C, hcard, hcov, _⟩ := h
  ⟨C, hcard.le, hcov⟩

/-- Project an exactness certificate `KSpec r k` to the lower bound `KLower r k`. -/
theorem KSpec.toLower {r k : ℕ} (h : KSpec (ι := ι) (β := β) r k) :
    KLower (ι := ι) (β := β) r k :=
  let ⟨_, _, _, hmin⟩ := h
  hmin

/-- Combine matching upper and lower bound certificates into an exactness certificate. -/
theorem KSpec.ofUpperLower {r k : ℕ} (hu : KUpper (ι := ι) (β := β) r k)
    (hl : KLower (ι := ι) (β := β) r k) : KSpec (ι := ι) (β := β) r k := by
  obtain ⟨C, hle, hcov⟩ := hu
  have hge : k ≤ C.card := hl C hcov
  exact ⟨C, Nat.le_antisymm hle hge, hcov, hl⟩

/-- Equivalence between `KSpec r k` and `KUpper r k ∧ KLower r k`. -/
theorem kSpec_iff_upper_and_lower {r k : ℕ} :
    KSpec (ι := ι) (β := β) r k ↔
      KUpper (ι := ι) (β := β) r k ∧ KLower (ι := ι) (β := β) r k :=
  ⟨fun h ↦ ⟨h.toUpper, h.toLower⟩, fun ⟨hu, hl⟩ ↦ KSpec.ofUpperLower hu hl⟩

/-- Uniqueness of the exact covering number value. -/
theorem KSpec.unique {r k₁ k₂ : ℕ} (h₁ : KSpec (ι := ι) (β := β) r k₁)
    (h₂ : KSpec (ι := ι) (β := β) r k₂) : k₁ = k₂ := by
  obtain ⟨C₁, hcard₁, hcov₁, hmin₁⟩ := h₁
  obtain ⟨C₂, hcard₂, hcov₂, hmin₂⟩ := h₂
  exact Nat.le_antisymm (hcard₂ ▸ hmin₁ C₂ hcov₂) (hcard₁ ▸ hmin₂ C₁ hcov₁)

/-- Monotonicity of `KUpper` in the size bound `k`. -/
theorem KUpper.mono_card {r k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : KUpper (ι := ι) (β := β) r k₁) :
    KUpper (ι := ι) (β := β) r k₂ :=
  let ⟨C, hle, hcov⟩ := h
  ⟨C, hle.trans hk, hcov⟩

/-- Monotonicity of `KUpper` in the covering radius `r`. -/
theorem KUpper.mono_radius {r₁ r₂ k : ℕ} (hr : r₁ ≤ r₂) (h : KUpper (ι := ι) (β := β) r₁ k) :
    KUpper (ι := ι) (β := β) r₂ k :=
  let ⟨C, hle, hcov⟩ := h
  ⟨C, hle, coversFinset_mono_radius hr hcov⟩

/-- Antitonicity of `KLower` in the size bound `k`. -/
theorem KLower.anti_card {r k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (h : KLower (ι := ι) (β := β) r k₁) :
    KLower (ι := ι) (β := β) r k₂ := fun C hcov ↦
  hk.trans (h C hcov)

/-- Antitonicity of `KLower` in the covering radius `r`. -/
theorem KLower.anti_radius {r₁ r₂ k : ℕ} (hr : r₁ ≤ r₂) (h : KLower (ι := ι) (β := β) r₂ k) :
    KLower (ι := ι) (β := β) r₁ k := fun C hcov ↦
  h C (coversFinset_mono_radius hr hcov)

/-- Every lower bound is at most every upper bound for the same radius. -/
theorem kLower_le_kUpper {r l u : ℕ} (hl : KLower (ι := ι) (β := β) r l)
    (hu : KUpper (ι := ι) (β := β) r u) : l ≤ u :=
  let ⟨C, hle, hcov⟩ := hu
  (hl C hcov).trans hle

/-- Every finite word space admits the trivial zero lower bound. -/
theorem kLower_zero (r : ℕ) : KLower (ι := ι) (β := β) r 0 := fun _ _ ↦ Nat.zero_le _

/-- Every finite word space admits the full-space upper bound `Fintype.card (Word ι β)`. -/
theorem kUpper_univ [DecidableEq ι] [∀ i, Fintype (β i)] (r : ℕ) :
    KUpper (ι := ι) (β := β) r (Fintype.card (Word ι β)) :=
  ⟨Finset.univ, by simp, coversFinset_univ r⟩

end AbstractCertificates

section QaryCertificates

/-- Exactness predicate for the `q`-ary covering number `K_q(n, r) = k`. -/
def QaryKSpec (q n r k : ℕ) : Prop :=
  KSpec (ι := Fin n) (β := fun _ ↦ Fin q) r k

/-- Upper-bound predicate for the `q`-ary covering number `K_q(n, r) ≤ k`. -/
def QaryKUpper (q n r k : ℕ) : Prop :=
  KUpper (ι := Fin n) (β := fun _ ↦ Fin q) r k

/-- Lower-bound predicate for the `q`-ary covering number `K_q(n, r) ≥ k`. -/
def QaryKLower (q n r k : ℕ) : Prop :=
  KLower (ι := Fin n) (β := fun _ ↦ Fin q) r k

/-- Definitional expansion of `QaryKSpec`. -/
theorem qaryKSpec_def (q n r k : ℕ) :
    QaryKSpec q n r k =
      (∃ C : Finset (QaryWord q n),
        C.card = k ∧ CoversFinset C r ∧
          ∀ D : Finset (QaryWord q n), CoversFinset D r → k ≤ D.card) :=
  by rfl

/-- Definitional expansion of `QaryKUpper`. -/
theorem qaryKUpper_def (q n r k : ℕ) :
    QaryKUpper q n r k =
      (∃ C : Finset (QaryWord q n), C.card ≤ k ∧ CoversFinset C r) :=
  by rfl

/-- Definitional expansion of `QaryKLower`. -/
theorem qaryKLower_def (q n r k : ℕ) :
    QaryKLower q n r k =
      (∀ C : Finset (QaryWord q n), CoversFinset C r → k ≤ C.card) :=
  by rfl

/-- Project `QaryKSpec` to `QaryKUpper`. -/
theorem QaryKSpec.toUpper {q n r k : ℕ} (h : QaryKSpec q n r k) : QaryKUpper q n r k :=
  KSpec.toUpper h

/-- Project `QaryKSpec` to `QaryKLower`. -/
theorem QaryKSpec.toLower {q n r k : ℕ} (h : QaryKSpec q n r k) : QaryKLower q n r k :=
  KSpec.toLower h

/-- Combine `QaryKUpper` and `QaryKLower` into `QaryKSpec`. -/
theorem QaryKSpec.ofUpperLower {q n r k : ℕ} (hu : QaryKUpper q n r k)
    (hl : QaryKLower q n r k) : QaryKSpec q n r k :=
  KSpec.ofUpperLower hu hl

/-- Equivalence between `QaryKSpec q n r k` and `QaryKUpper q n r k ∧ QaryKLower q n r k`. -/
theorem qaryKSpec_iff_upper_and_lower {q n r k : ℕ} :
    QaryKSpec q n r k ↔ QaryKUpper q n r k ∧ QaryKLower q n r k :=
  kSpec_iff_upper_and_lower

/-- Uniqueness of the `q`-ary covering number certificate value. -/
theorem QaryKSpec.unique {q n r k₁ k₂ : ℕ} (h₁ : QaryKSpec q n r k₁) (h₂ : QaryKSpec q n r k₂) :
    k₁ = k₂ :=
  KSpec.unique h₁ h₂

/-- Monotonicity of `QaryKUpper` in the size bound `k`. -/
theorem QaryKUpper.mono_card {q n r k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : QaryKUpper q n r k₁) :
    QaryKUpper q n r k₂ :=
  KUpper.mono_card hk h

/-- Monotonicity of `QaryKUpper` in the covering radius `r`. -/
theorem QaryKUpper.mono_radius {q n r₁ r₂ k : ℕ} (hr : r₁ ≤ r₂) (h : QaryKUpper q n r₁ k) :
    QaryKUpper q n r₂ k :=
  KUpper.mono_radius hr h

/-- Antitonicity of `QaryKLower` in the size bound `k`. -/
theorem QaryKLower.anti_card {q n r k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (h : QaryKLower q n r k₁) :
    QaryKLower q n r k₂ :=
  KLower.anti_card hk h

/-- Antitonicity of `QaryKLower` in the covering radius `r`. -/
theorem QaryKLower.anti_radius {q n r₁ r₂ k : ℕ} (hr : r₁ ≤ r₂) (h : QaryKLower q n r₂ k) :
    QaryKLower q n r₁ k :=
  KLower.anti_radius hr h

/-- Lower-bound certificates never exceed upper-bound certificates at the same parameters. -/
theorem qaryKLower_le_qaryKUpper {q n r l u : ℕ} (hl : QaryKLower q n r l)
    (hu : QaryKUpper q n r u) : l ≤ u :=
  kLower_le_kUpper hl hu

/-- Trivial zero lower bound for all `q`, `n`, `r`. -/
theorem zeroLower_valid (q n r : ℕ) : QaryKLower q n r 0 :=
  kLower_zero r

/-- Trivial full-space upper bound `K_q(n, r) ≤ q ^ n` for all `q`, `n`, `r`. -/
theorem trivialUpper_valid (q n r : ℕ) : QaryKUpper q n r (q ^ n) := by
  simpa [QaryKUpper, qaryWord_card] using
    (kUpper_univ (ι := Fin n) (β := fun _ ↦ Fin q) r)

/-- For an empty alphabet `q = 0` and positive length `n > 0`, the exact covering number is `0`. -/
theorem qaryKSpec_empty_space {n : ℕ} (hn : 0 < n) (r : ℕ) : QaryKSpec 0 n r 0 := by
  rw [qaryKSpec_def]
  refine ⟨∅, rfl, (coversFinset_def _ _).mpr fun x ↦ ?_, fun _ _ ↦ Nat.zero_le _⟩
  exact False.elim (Fin.elim0 (x ⟨0, hn⟩))

end QaryCertificates

section CanonicalBridges

private lemma nonempty_of_coversFinset {q n r : ℕ} (hq : 0 < q) {C : Finset (QaryWord q n)}
    (hC : CoversFinset C r) : (C : Set (QaryWord q n)).Nonempty := by
  rw [coversFinset_def] at hC
  obtain ⟨x⟩ := (qaryWord_nonempty_iff q n).mpr (Or.inl hq)
  obtain ⟨c, hc, _⟩ := hC x
  exact ⟨c, hc⟩

/-- For `1 ≤ q`, `QaryKUpper q n r k` holds iff `TauCeti.minCoveringCard q n r ≤ k`. -/
theorem qaryKUpper_iff_minCoveringCard_le {q : ℕ} (hq : 1 ≤ q) (n r k : ℕ) :
    QaryKUpper q n r k ↔ TauCeti.minCoveringCard q n r ≤ k := by
  classical
  constructor
  · rintro ⟨C, hle, hcov⟩
    have hne : (C : Set (QaryWord q n)).Nonempty := nonempty_of_coversFinset hq hcov
    have hrad : TauCeti.coveringRadius (C : Set (QaryWord q n)) ≤ r :=
      (coversFinset_iff_coveringRadius_le hne r).mp hcov
    have hmin : TauCeti.minCoveringCard q n r ≤ C.card := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
        TauCeti.minCoveringCard_le_natCard hne hrad
    exact hmin.trans hle
  · intro hk
    obtain ⟨C, hCne, hcard, hrad⟩ := TauCeti.exists_code_of_minCoveringCard hq n r
    refine ⟨C.toFinset, ?_, ?_⟩
    · rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hcard]
      exact hk
    · have hne' : (C.toFinset : Set (QaryWord q n)).Nonempty := by simpa using hCne
      rw [coversFinset_iff_coveringRadius_le hne' r]
      simpa [Set.coe_toFinset] using hrad

/-- For `1 ≤ q`, `QaryKLower q n r l` holds iff `l ≤ TauCeti.minCoveringCard q n r`. -/
theorem qaryKLower_iff_le_minCoveringCard {q : ℕ} (hq : 1 ≤ q) (n r l : ℕ) :
    QaryKLower q n r l ↔ l ≤ TauCeti.minCoveringCard q n r := by
  classical
  constructor
  · intro hl
    obtain ⟨C, hCne, hcard, hrad⟩ := TauCeti.exists_code_of_minCoveringCard hq n r
    have hne' : (C.toFinset : Set (QaryWord q n)).Nonempty := by simpa using hCne
    have hcov : CoversFinset C.toFinset r :=
      (coversFinset_iff_coveringRadius_le hne' r).mpr (by simpa [Set.coe_toFinset] using hrad)
    have hle := hl C.toFinset hcov
    rwa [Set.toFinset_card, ← Nat.card_eq_fintype_card, hcard] at hle
  · intro hl C hcov
    have hne : (C : Set (QaryWord q n)).Nonempty := nonempty_of_coversFinset hq hcov
    have hrad : TauCeti.coveringRadius (C : Set (QaryWord q n)) ≤ r :=
      (coversFinset_iff_coveringRadius_le hne r).mp hcov
    have hmin : TauCeti.minCoveringCard q n r ≤ C.card := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
        TauCeti.minCoveringCard_le_natCard hne hrad
    exact hl.trans hmin

/-- For `1 ≤ q`, `QaryKSpec q n r k` holds iff `TauCeti.minCoveringCard q n r = k`. -/
theorem qaryKSpec_iff_minCoveringCard_eq {q : ℕ} (hq : 1 ≤ q) (n r k : ℕ) :
    QaryKSpec q n r k ↔ TauCeti.minCoveringCard q n r = k := by
  rw [qaryKSpec_iff_upper_and_lower, qaryKUpper_iff_minCoveringCard_le hq,
    qaryKLower_iff_le_minCoveringCard hq]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ Nat.le_antisymm h₁ h₂, fun h ↦ ⟨h.le, h.ge⟩⟩

end CanonicalBridges

end Papers.arxiv_2606_09600
