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

public import Papers.arxiv_2606_09600.LowerBounds
public import Papers.arxiv_2606_09600.Relations
public import Papers.arxiv_2606_09600.TwoBlockCyclic
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Selected Exact and Interval Covering-Number Certificates

Formalizes the Hamming-code upper bounds and all eleven selected exact and interval covering
certificates of Section 9.5 (`subsec:db-selected-exact`) and Table 5
(`tab:selected-db-certificates`) of Andreas Florath, *Formal Foundations and Proof-Carrying
Certificates for q-ary Covering Codes in Lean 4* (`arXiv:2606.09600v1`), proved under standard
Lean axioms without `native_decide`.

## Main declarations
* Coordinate-and-alphabet transport to `QaryKUpper`:
  `Papers.arxiv_2606_09600.mapWord`,
  `Papers.arxiv_2606_09600.dist_mapWord`,
  `Papers.arxiv_2606_09600.kUpper_mapWord`,
  `Papers.arxiv_2606_09600.kLower_mapWord`,
  `Papers.arxiv_2606_09600.kSpec_mapWord`,
  `Papers.arxiv_2606_09600.qaryKUpper_of_covers`,
  `Papers.arxiv_2606_09600.qaryKUpper_of_coveringRadius_le`,
  `Papers.arxiv_2606_09600.qaryKUpper_of_linearCode`.
* Hamming-code upper bounds transported from canonical `TauCeti` linear codes:
  `Papers.arxiv_2606_09600.binaryHammingUpper_valid`,
  `Papers.arxiv_2606_09600.binaryHamming7Upper_valid`,
  `Papers.arxiv_2606_09600.card_projectivization_fin_two`,
  `Papers.arxiv_2606_09600.projectiveHammingFinTwoUpper_valid`,
  `Papers.arxiv_2606_09600.ternaryHamming4Upper_valid`,
  `Papers.arxiv_2606_09600.quaternaryHamming5Upper_valid`.
* All eleven Table 5 certified bounds:
  `Papers.arxiv_2606_09600.cert_K_2_3_1`,
  `Papers.arxiv_2606_09600.cert_K_2_5_1`,
  `Papers.arxiv_2606_09600.cert_K_2_6_2`,
  `Papers.arxiv_2606_09600.cert_K_2_7_1`,
  `Papers.arxiv_2606_09600.cert_K_3_3_1`,
  `Papers.arxiv_2606_09600.cert_K_3_4_1`,
  `Papers.arxiv_2606_09600.cert_K_4_3_1`,
  `Papers.arxiv_2606_09600.cert_K_4_5_1`,
  `Papers.arxiv_2606_09600.cert_K_5_3_1`,
  `Papers.arxiv_2606_09600.cert_K_6_4_1`,
  `Papers.arxiv_2606_09600.cert_K_9_3_1`,
  and canonical `TauCeti.minCoveringCard` bridges.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 9.5,
  Table 5, Appendix A.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

universe u u' v w

section CoordinateAlphabetTransport

section MapWordBasic

/-- Transport a uniform-alphabet word `x : ι → α` along coordinate equivalence `eι : ι ≃ κ` and
alphabet equivalence `eα : α ≃ β`. -/
def mapWord {ι : Type u} {κ : Type u'} {α : Type v} {β : Type w}
    (eι : ι ≃ κ) (eα : α ≃ β) (x : ι → α) : κ → β :=
  fun k ↦ eα (x (eι.symm k))

/-- Definitional expansion of `mapWord`. -/
theorem mapWord_def {ι : Type u} {κ : Type u'} {α : Type v} {β : Type w}
    (eι : ι ≃ κ) (eα : α ≃ β) (x : ι → α) :
    mapWord eι eα x = fun k ↦ eα (x (eι.symm k)) := by
  rfl

/-- Pointwise evaluation of `mapWord`. -/
@[simp, grind =]
theorem mapWord_apply {ι : Type u} {κ : Type u'} {α : Type v} {β : Type w}
    (eι : ι ≃ κ) (eα : α ≃ β) (x : ι → α) (k : κ) :
    mapWord eι eα x k = eα (x (eι.symm k)) := by
  rfl

/-- Transporting along `(eι, eα)` and then `(eι.symm, eα.symm)` recovers the original word. -/
@[simp]
theorem mapWord_symm_mapWord {ι : Type u} {κ : Type u'} {α : Type v} {β : Type w}
    (eι : ι ≃ κ) (eα : α ≃ β) (x : ι → α) :
    mapWord eι.symm eα.symm (mapWord eι eα x) = x := by
  ext i
  simp

/-- Transporting along `(eι.symm, eα.symm)` and then `(eι, eα)` recovers the target word. -/
@[simp]
theorem mapWord_mapWord_symm {ι : Type u} {κ : Type u'} {α : Type v} {β : Type w}
    (eι : ι ≃ κ) (eα : α ≃ β) (y : κ → β) :
    mapWord eι eα (mapWord eι.symm eα.symm y) = y := by
  ext k
  simp

/-- Transporting along identity equivalences is the identity on words. -/
@[simp]
theorem mapWord_refl {ι : Type u} {α : Type v} (x : ι → α) :
    mapWord (Equiv.refl ι) (Equiv.refl α) x = x := by
  ext i
  simp

/-- Transport along coordinate and alphabet equivalences is injective. -/
theorem mapWord_injective {ι : Type u} {κ : Type u'} {α : Type v} {β : Type w}
    (eι : ι ≃ κ) (eα : α ≃ β) :
    Function.Injective (mapWord eι eα) := by
  intro x y h
  have h' := congrArg (mapWord eι.symm eα.symm) h
  simpa using h'

end MapWordBasic

section MapWordCovering

variable {ι : Type u} [Fintype ι] {κ : Type u'} [Fintype κ]
variable {α : Type v} [DecidableEq α] {β : Type w} [DecidableEq β]

/-- Transporting along coordinate and alphabet equivalences preserves Hamming distance `dist`. -/
theorem dist_mapWord (eι : ι ≃ κ) (eα : α ≃ β) (x y : ι → α) :
    dist (mapWord eι eα x) (mapWord eι eα y) = dist x y := by
  rw [dist_eq_card_filter, dist_eq_card_filter]
  refine Finset.card_bij (fun k _ ↦ eι.symm k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapWord_apply] at hk ⊢
    exact fun heq ↦ hk (congrArg eα heq)
  · intro k₁ _ k₂ _ h
    exact eι.symm.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨eι i, ?_, eι.symm_apply_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapWord_apply,
      eι.symm_apply_apply]
    exact fun heq ↦ hi (eα.injective heq)

/-- Transporting along coordinate and alphabet equivalences preserves Mathlib `hammingDist`. -/
theorem hammingDist_mapWord (eι : ι ≃ κ) (eα : α ≃ β) (x y : ι → α) :
    hammingDist (mapWord eι eα x) (mapWord eι eα y) = hammingDist x y := by
  simpa [dist_def] using dist_mapWord eι eα x y

omit [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β] in
/-- Image cardinality under `mapWord eι eα` equals the original code cardinality. -/
@[simp]
theorem card_image_mapWord [DecidableEq (κ → β)] (eι : ι ≃ κ) (eα : α ≃ β)
    (C : Finset (ι → α)) :
    (C.image (mapWord eι eα)).card = C.card :=
  Finset.card_image_of_injective C (mapWord_injective eι eα)

/-- Transporting a finite covering code along coordinate and alphabet equivalences preserves
covering at radius `r`. -/
theorem coversFinset_mapWord [DecidableEq (κ → β)] (eι : ι ≃ κ) (eα : α ≃ β)
    {C : Finset (ι → α)} {r : ℕ} (hC : CoversFinset C r) :
    CoversFinset (C.image (mapWord eι eα)) r := by
  rw [coversFinset_def] at hC ⊢
  intro y
  obtain ⟨c, hc, hdist⟩ := hC (mapWord eι.symm eα.symm y)
  refine ⟨mapWord eι eα c, Finset.mem_image_of_mem _ hc, ?_⟩
  have h : dist y (mapWord eι eα c) = dist (mapWord eι.symm eα.symm y) c := by
    simpa [mapWord_symm_mapWord] using
      (dist_mapWord eι.symm eα.symm y (mapWord eι eα c)).symm
  simpa [h] using hdist

/-- Equivalence of `CoversFinset` under `mapWord eι eα`. -/
theorem coversFinset_mapWord_iff [DecidableEq (κ → β)]
    (eι : ι ≃ κ) (eα : α ≃ β) (C : Finset (ι → α)) (r : ℕ) :
    CoversFinset (C.image (mapWord eι eα)) r ↔ CoversFinset C r := by
  classical
  constructor
  · intro hC
    have hback := coversFinset_mapWord eι.symm eα.symm hC
    have himg : (C.image (mapWord eι eα)).image (mapWord eι.symm eα.symm) = C := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        simpa using hc
      · intro hx
        exact ⟨mapWord eι eα x, ⟨x, hx, rfl⟩, mapWord_symm_mapWord eι eα x⟩
    rwa [himg] at hback
  · exact coversFinset_mapWord eι eα

/-- Transport `KUpper` along coordinate and alphabet equivalences. -/
theorem kUpper_mapWord (eι : ι ≃ κ) (eα : α ≃ β) {r k : ℕ}
    (h : KUpper (ι := ι) (β := fun _ ↦ α) r k) :
    KUpper (ι := κ) (β := fun _ ↦ β) r k := by
  classical
  rw [kUpper_def] at h ⊢
  obtain ⟨C, hle, hcov⟩ := h
  refine ⟨C.image (mapWord eι eα), ?_, coversFinset_mapWord eι eα hcov⟩
  simpa using hle

/-- Transport `KLower` along coordinate and alphabet equivalences. -/
theorem kLower_mapWord (eι : ι ≃ κ) (eα : α ≃ β) {r k : ℕ}
    (h : KLower (ι := ι) (β := fun _ ↦ α) r k) :
    KLower (ι := κ) (β := fun _ ↦ β) r k := by
  classical
  rw [kLower_def] at h ⊢
  intro D hD
  have hcov := coversFinset_mapWord eι.symm eα.symm hD
  have hle := h (D.image (mapWord eι.symm eα.symm)) hcov
  simpa using hle

/-- Transport `KSpec` along coordinate and alphabet equivalences. -/
theorem kSpec_mapWord (eι : ι ≃ κ) (eα : α ≃ β) {r k : ℕ}
    (h : KSpec (ι := ι) (β := fun _ ↦ α) r k) :
    KSpec (ι := κ) (β := fun _ ↦ β) r k :=
  KSpec.ofUpperLower (kUpper_mapWord eι eα h.toUpper) (kLower_mapWord eι eα h.toLower)

end MapWordCovering

section SetAndLinearTransport

/-- Transport a set-valued covering code `C : Set (ι → α)` over finite coordinate and alphabet
types to a `QaryKUpper q n r U` certificate via `Fintype.equivFinOfCardEq`. -/
theorem qaryKUpper_of_covers {ι : Type u} {α : Type v}
    [Fintype ι] [Fintype α] [DecidableEq α] {n q r U : ℕ}
    (hι : Fintype.card ι = n) (hα : Fintype.card α = q)
    {C : Set (ι → α)} (hcard : Nat.card C ≤ U) (hcov : Covers C r) :
    QaryKUpper q n r U := by
  classical
  have hfin : C.toFinset.card ≤ U := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact hcard
  have hcovFin : CoversFinset C.toFinset r :=
    (coversFinset_iff_coe C.toFinset r).mpr (by simpa [Set.coe_toFinset] using hcov)
  have hk : KUpper (ι := Fin n) (β := fun _ ↦ Fin q) r U :=
    kUpper_mapWord (Fintype.equivFinOfCardEq hι) (Fintype.equivFinOfCardEq hα)
      ((kUpper_def r U).mpr ⟨C.toFinset, hfin, hcovFin⟩)
  rw [kUpper_def] at hk
  exact (qaryKUpper_def q n r U).mpr hk

/-- Transport a nonempty code `C : Set (ι → α)` satisfying `TauCeti.coveringRadius C ≤ r` and
`Nat.card C ≤ U` to `QaryKUpper q n r U`. The nonemptiness assumption guards against
`TauCeti.coveringRadius ∅ = 0`. -/
theorem qaryKUpper_of_coveringRadius_le {ι : Type u} {α : Type v}
    [Fintype ι] [Fintype α] [DecidableEq α] {n q r U : ℕ}
    (hι : Fintype.card ι = n) (hα : Fintype.card α = q)
    {C : Set (ι → α)} (hC : C.Nonempty) (hcard : Nat.card C ≤ U)
    (hrad : TauCeti.coveringRadius C ≤ r) :
    QaryKUpper q n r U :=
  qaryKUpper_of_covers hι hα hcard ((covers_iff_coveringRadius_le hC r).mpr hrad)

/-- Transport a linear code `C : TauCeti.LinearCode F ι` over a finite field `F` to
`QaryKUpper q n r U`. -/
theorem qaryKUpper_of_linearCode {ι : Type u} {F : Type v}
    [Fintype ι] [Field F] [Fintype F] [DecidableEq F] {n q r U : ℕ}
    (hι : Fintype.card ι = n) (hF : Fintype.card F = q)
    (C : TauCeti.LinearCode F ι) (hcard : Nat.card C ≤ U)
    (hrad : TauCeti.coveringRadius (C : Set (ι → F)) ≤ r) :
    QaryKUpper q n r U :=
  qaryKUpper_of_coveringRadius_le hι hF ⟨0, C.zero_mem⟩
    (by simpa [SetLike.coe_sort_coe] using hcard) hrad

end SetAndLinearTransport

end CoordinateAlphabetTransport

section HammingUpperBounds

/-- General binary Hamming upper bound `K_2(2^m - 1, 1) ≤ 2^(2^m - 1 - m)` for `2 ≤ m`,
transported from `TauCeti.binaryHammingCode m`. -/
theorem binaryHammingUpper_valid {m : ℕ} (hm : 2 ≤ m) :
    QaryKUpper 2 (2 ^ m - 1) 1 (2 ^ (2 ^ m - 1 - m)) := by
  have hlen : Fintype.card (TauCeti.NonzeroBitVec m) = 2 ^ m - 1 :=
    TauCeti.card_nonzeroBitVec m
  have hF : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hcard : Nat.card (TauCeti.binaryHammingCode m) ≤ 2 ^ (2 ^ m - 1 - m) :=
    (TauCeti.natCard_binaryHammingCode m).le
  have hrad : TauCeti.coveringRadius
      (TauCeti.binaryHammingCode m : Set (TauCeti.NonzeroBitVec m → ZMod 2)) ≤ 1 :=
    (TauCeti.coveringRadius_binaryHammingCode hm).le
  exact qaryKUpper_of_linearCode hlen hF (TauCeti.binaryHammingCode m) hcard hrad

/-- Binary `[7, 4, 3]_2` Hamming upper bound `K_2(7, 1) ≤ 16` from
`TauCeti.binaryHammingCode 3` (`TauCeti.parameters_binaryHammingCode_three`) (Section 9.5 &
Table 5). -/
theorem binaryHamming7Upper_valid : QaryKUpper 2 7 1 16 := by
  obtain ⟨hlen, -, -, hrad, -⟩ := TauCeti.parameters_binaryHammingCode_three
  have hF : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hcard : Nat.card (TauCeti.binaryHammingCode 3) ≤ 16 := by
    rw [TauCeti.natCard_binaryHammingCode 3]
    decide
  exact qaryKUpper_of_linearCode hlen hF (TauCeti.binaryHammingCode 3) hcard hrad.le

/-- Cardinality of the projective line `Projectivization F (Fin 2 → F)` over a finite field `F`
equals `Fintype.card F + 1`. -/
theorem card_projectivization_fin_two (F : Type*) [Field F] [Fintype F]
    [Fintype (Projectivization F (Fin 2 → F))] :
    Fintype.card (Projectivization F (Fin 2 → F)) = Fintype.card F + 1 := by
  have hcard := Projectivization.card (k := F) (V := Fin 2 → F)
  have hV : Nat.card (Fin 2 → F) = Fintype.card F ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hF : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hP : Nat.card (Projectivization F (Fin 2 → F)) =
      Fintype.card (Projectivization F (Fin 2 → F)) := Nat.card_eq_fintype_card
  rw [hV, hF, hP] at hcard
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hfac : Fintype.card F ^ 2 - 1 = (Fintype.card F + 1) * (Fintype.card F - 1) := by
    zify [Nat.one_le_pow 2 _ (by omega : 0 < Fintype.card F),
      (by omega : 1 ≤ Fintype.card F)]
    ring
  rw [hfac] at hcard
  exact (Nat.mul_right_cancel (by omega : 0 < Fintype.card F - 1) hcard).symm

/-- Projective Hamming upper bound `K_q(q + 1, 1) ≤ q^(q - 1)` from
`TauCeti.projectiveHammingCode F (Fin 2 → F)` for any finite field `F` of cardinality `q`. -/
theorem projectiveHammingFinTwoUpper_valid {F : Type*} [Field F] [Finite F]
    {q : ℕ} (hq : Nat.card F = q) :
    QaryKUpper q (q + 1) 1 (q ^ (q - 1)) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  have hF : Fintype.card F = q := by rwa [← Nat.card_eq_fintype_card]
  have hlen : Fintype.card (Projectivization F (Fin 2 → F)) = q + 1 := by
    rw [card_projectivization_fin_two F, hF]
  have hdim : Module.finrank F (Fin 2 → F) = 2 := by simp
  have hcard : Nat.card (TauCeti.projectiveHammingCode F (Fin 2 → F)) ≤ q ^ (q - 1) := by
    rw [TauCeti.natCard_projectiveHammingCode, hF, hlen, hdim]
    have hsub : q + 1 - 2 = q - 1 := by omega
    rw [hsub]
  have hrad : TauCeti.coveringRadius
      (TauCeti.projectiveHammingCode F (Fin 2 → F) :
        Set (Projectivization F (Fin 2 → F) → F)) ≤ 1 := by
    rw [TauCeti.coveringRadius_projectiveHammingCode
      (by omega : 2 ≤ Module.finrank F (Fin 2 → F))]
  exact qaryKUpper_of_linearCode hlen hF (TauCeti.projectiveHammingCode F (Fin 2 → F))
    hcard hrad

/-- Ternary Hamming upper bound `K_3(4, 1) ≤ 9` from
`TauCeti.projectiveHammingCode (ZMod 3) (Fin 2 → ZMod 3)` (Section 9.5 & Table 5). -/
theorem ternaryHamming4Upper_valid : QaryKUpper 3 4 1 9 := by
  have hF : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  simpa using projectiveHammingFinTwoUpper_valid (F := ZMod 3) hF

/-- Quaternary Hamming upper bound `K_4(5, 1) ≤ 64` from
`TauCeti.projectiveHammingCode (GaloisField 2 2) (Fin 2 → GaloisField 2 2)` (Section 9.5 &
Table 5). -/
theorem quaternaryHamming5Upper_valid : QaryKUpper 4 5 1 64 := by
  have hF : Nat.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card (p := 2) (n := 2) (by decide)
  simpa using projectiveHammingFinTwoUpper_valid (F := GaloisField 2 2) hF

end HammingUpperBounds

section SphereLowerEvaluations

/-- Closed-form radius-`1` sphere-covering lower bound `⌈q ^ n / (1 + n * (q - 1))⌉`. -/
theorem sphereLower_one_radius (q n : ℕ) :
    sphereLower q n 1 = natCeilDiv (q ^ n) (1 + n * (q - 1)) := by
  rw [sphereLower_def, qaryBallVolume_one_radius]

private lemma sphereLower_one_valid {q n L : ℕ}
    (h : natCeilDiv (q ^ n) (1 + n * (q - 1)) = L) : QaryKLower q n 1 L := by
  have hs := sphereLower_valid q n 1
  rwa [sphereLower_one_radius, h] at hs

end SphereLowerEvaluations

section Table5Certificates

/-- Table 5 row 1: exact covering number `K_2(3, 1) = 2`, combining the sphere-covering lower
bound and the constant-symbol upper bound (`constCodeUpper_valid`) (Section 9.5 & Table 5). -/
theorem cert_K_2_3_1 : QaryKSpec 2 3 1 2 :=
  QaryKSpec.ofUpperLower (constCodeUpper_valid (q := 2) (n := 3) (r := 1) (by decide))
    (sphereLower_one_valid (by rw [natCeilDiv_def]; norm_num))

/-- Table 5 row 2: exact covering number `K_2(5, 1) = 7` (Section 9.5 & Table 5). -/
theorem cert_K_2_5_1 : QaryKSpec 2 5 1 7 :=
  QaryKSpec.ofUpperLower binary251Upper_valid smallLowerBinary251Lower_valid

/-- Table 5 row 3: exact covering number `K_2(6, 2) = 4` (Section 9.5 & Table 5). -/
theorem cert_K_2_6_2 : QaryKSpec 2 6 2 4 :=
  QaryKSpec.ofUpperLower binary262Upper_valid smallLowerBinary262Lower_valid

/-- Table 5 row 4: exact covering number `K_2(7, 1) = 16` from the binary Hamming code and the
sphere-covering lower bound (Section 9.5 & Table 5). -/
theorem cert_K_2_7_1 : QaryKSpec 2 7 1 16 :=
  QaryKSpec.ofUpperLower binaryHamming7Upper_valid
    (sphereLower_one_valid (by rw [natCeilDiv_def]; norm_num))

/-- Table 5 row 5: exact covering number `K_3(3, 1) = 5` from the two-block cyclic code and the
ternary overlap-counting lower bound (Section 9.5 & Table 5). -/
theorem cert_K_3_3_1 : QaryKSpec 3 3 1 5 :=
  QaryKSpec.ofUpperLower (by simpa using twoBlockCyclic331Upper_valid 3)
    smallLowerTernary331Lower_valid

/-- Table 5 row 6: exact covering number `K_3(4, 1) = 9` from the ternary Hamming code and the
sphere-covering lower bound (Section 9.5 & Table 5). -/
theorem cert_K_3_4_1 : QaryKSpec 3 4 1 9 :=
  QaryKSpec.ofUpperLower ternaryHamming4Upper_valid
    (sphereLower_one_valid (by rw [natCeilDiv_def]; norm_num))

/-- Table 5 row 7: exact covering number `K_4(3, 1) = 8` from the two-block cyclic code and the
sparse-slice lower bound (Section 9.5 & Table 5). -/
theorem cert_K_4_3_1 : QaryKSpec 4 3 1 8 :=
  QaryKSpec.ofUpperLower (by simpa using twoBlockCyclic331Upper_valid 4)
    sparseSlice431Lower_valid

/-- Table 5 row 8: exact covering number `K_4(5, 1) = 64` from the quaternary Hamming code and
the sphere-covering lower bound (Section 9.5 & Table 5). -/
theorem cert_K_4_5_1 : QaryKSpec 4 5 1 64 :=
  QaryKSpec.ofUpperLower quaternaryHamming5Upper_valid
    (sphereLower_one_valid (by rw [natCeilDiv_def]; norm_num))

/-- Table 5 row 9: certified interval `K_5(3, 1) ∈ [10, 13]` from the sphere-covering lower
bound and the two-block cyclic code (Section 9.5 & Table 5). -/
theorem cert_K_5_3_1 : QaryKLower 5 3 1 10 ∧ QaryKUpper 5 3 1 13 :=
  ⟨sphereLower_one_valid (by rw [natCeilDiv_def]; norm_num),
   by simpa using twoBlockCyclic331Upper_valid 5⟩

/-- Table 5 row 10: certified interval `K_6(4, 1) ∈ [62, 108]` from the sphere-covering lower
bound and free lengthening (`× 6 ^ 1`) of the two-block cyclic seed `K_6(3, 1) ≤ 18`
(Section 9.5 & Table 5). -/
theorem cert_K_6_4_1 : QaryKLower 6 4 1 62 ∧ QaryKUpper 6 4 1 108 :=
  ⟨sphereLower_one_valid (by rw [natCeilDiv_def]; norm_num),
   by simpa using upper_lengthen_free (t := 1) (twoBlockCyclic331Upper_valid 6)⟩

/-- Table 5 row 11: certified interval `K_9(3, 1) ∈ [36, 41]` from the sparse-slice lower bound
and the two-block cyclic code (Section 9.5 & Table 5). -/
theorem cert_K_9_3_1 : QaryKLower 9 3 1 36 ∧ QaryKUpper 9 3 1 41 :=
  ⟨sparseSlice931Lower_valid, by simpa using twoBlockCyclic331Upper_valid 9⟩

end Table5Certificates

section CanonicalBridges

/-- Agreement of `cert_K_2_3_1` with `TauCeti.minCoveringCard_two_three_one`. -/
theorem cert_K_2_3_1_agrees_tauCeti : QaryKSpec 2 3 1 (TauCeti.minCoveringCard 2 3 1) := by
  rw [TauCeti.minCoveringCard_two_three_one]
  exact cert_K_2_3_1

/-- Canonical `TauCeti.minCoveringCard` derivation of `K_2(3, 1) = 2` from `cert_K_2_3_1`. -/
theorem minCoveringCard_two_three_one_eq_cert : TauCeti.minCoveringCard 2 3 1 = 2 :=
  (qaryKSpec_iff_minCoveringCard_eq (by decide) 3 1 2).mp cert_K_2_3_1

/-- Canonical `TauCeti.minCoveringCard` equality `K_2(7, 1) = 16`. -/
theorem minCoveringCard_two_seven_one : TauCeti.minCoveringCard 2 7 1 = 16 :=
  (qaryKSpec_iff_minCoveringCard_eq (by decide) 7 1 16).mp cert_K_2_7_1

/-- Canonical `TauCeti.minCoveringCard` equality `K_3(3, 1) = 5`. -/
theorem minCoveringCard_three_three_one : TauCeti.minCoveringCard 3 3 1 = 5 :=
  (qaryKSpec_iff_minCoveringCard_eq (by decide) 3 1 5).mp cert_K_3_3_1

/-- Canonical `TauCeti.minCoveringCard` equality `K_3(4, 1) = 9`. -/
theorem minCoveringCard_three_four_one : TauCeti.minCoveringCard 3 4 1 = 9 :=
  (qaryKSpec_iff_minCoveringCard_eq (by decide) 4 1 9).mp cert_K_3_4_1

/-- Canonical `TauCeti.minCoveringCard` equality `K_4(3, 1) = 8`. -/
theorem minCoveringCard_four_three_one : TauCeti.minCoveringCard 4 3 1 = 8 :=
  (qaryKSpec_iff_minCoveringCard_eq (by decide) 3 1 8).mp cert_K_4_3_1

/-- Canonical `TauCeti.minCoveringCard` equality `K_4(5, 1) = 64`. -/
theorem minCoveringCard_four_five_one : TauCeti.minCoveringCard 4 5 1 = 64 :=
  (qaryKSpec_iff_minCoveringCard_eq (by decide) 5 1 64).mp cert_K_4_5_1

/-- Canonical `TauCeti.minCoveringCard` interval `K_5(3, 1) ∈ [10, 13]`. -/
theorem minCoveringCard_five_three_one_bounds :
    10 ≤ TauCeti.minCoveringCard 5 3 1 ∧ TauCeti.minCoveringCard 5 3 1 ≤ 13 :=
  ⟨(qaryKLower_iff_le_minCoveringCard (by decide) 3 1 10).mp cert_K_5_3_1.1,
   (qaryKUpper_iff_minCoveringCard_le (by decide) 3 1 13).mp cert_K_5_3_1.2⟩

/-- Canonical `TauCeti.minCoveringCard` interval `K_6(4, 1) ∈ [62, 108]`. -/
theorem minCoveringCard_six_four_one_bounds :
    62 ≤ TauCeti.minCoveringCard 6 4 1 ∧ TauCeti.minCoveringCard 6 4 1 ≤ 108 :=
  ⟨(qaryKLower_iff_le_minCoveringCard (by decide) 4 1 62).mp cert_K_6_4_1.1,
   (qaryKUpper_iff_minCoveringCard_le (by decide) 4 1 108).mp cert_K_6_4_1.2⟩

/-- Canonical `TauCeti.minCoveringCard` interval `K_9(3, 1) ∈ [36, 41]`. -/
theorem minCoveringCard_nine_three_one_bounds :
    36 ≤ TauCeti.minCoveringCard 9 3 1 ∧ TauCeti.minCoveringCard 9 3 1 ≤ 41 :=
  ⟨(qaryKLower_iff_le_minCoveringCard (by decide) 3 1 36).mp cert_K_9_3_1.1,
   (qaryKUpper_iff_minCoveringCard_le (by decide) 3 1 41).mp cert_K_9_3_1.2⟩

end CanonicalBridges

end Papers.arxiv_2606_09600
