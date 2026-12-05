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

public import Papers.arxiv_2606_09600.Product
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Indexed Concatenation for Covering Codes

Formalizes Section 7.1 and Table 2 row 8 of Andreas Florath, *Formal Foundations and Proof-Carrying
Certificates for q-ary Covering Codes in Lean 4* (`arXiv:2606.09600v1`), proved under standard
Lean axioms.

## Main declarations
* `Papers.arxiv_2606_09600.blockConcatWord`, `Papers.arxiv_2606_09600.blockConcatCode`,
  `Papers.arxiv_2606_09600.blockConcatCode_covers`,
  `Papers.arxiv_2606_09600.kUpper_blockConcat`.
* `Papers.arxiv_2606_09600.concatIndexEquiv`, `Papers.arxiv_2606_09600.concatWord`,
  `Papers.arxiv_2606_09600.concatWord_apply_div_mod`, `Papers.arxiv_2606_09600.concatCode`,
  `Papers.arxiv_2606_09600.card_concatCode_le`, `Papers.arxiv_2606_09600.concatCode_covers`,
  `Papers.arxiv_2606_09600.qaryConcat_upper`,
  `Papers.arxiv_2606_09600.qaryConcat_upper_le`,
  `Papers.arxiv_2606_09600.qaryConcat_upper_of_qaryKUpper`,
  `Papers.arxiv_2606_09600.minCoveringCard_concat_le`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 7,
  Table 2 row 8,
  Section 7.1.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

universe u u' v w

section BlockConcat

variable {ι : Type u} {κ : Type u'} {α : Type v} {γ : Type w}

/-- Blockwise concatenation over `ι × κ`: substitute each outer symbol `w b` by `inner (w b)`. -/
def blockConcatWord (inner : γ → κ → α) (w : ι → γ) : Word (ι × κ) (fun _ ↦ α) :=
  fun p ↦ inner (w p.1) p.2

/-- Definitional expansion of `blockConcatWord`. -/
theorem blockConcatWord_def (inner : γ → κ → α) (w : ι → γ) :
    blockConcatWord inner w = fun p ↦ inner (w p.1) p.2 := by
  rfl

/-- Pointwise evaluation of `blockConcatWord`. -/
@[simp, grind =]
theorem blockConcatWord_apply (inner : γ → κ → α) (w : ι → γ) (p : ι × κ) :
    blockConcatWord inner w p = inner (w p.1) p.2 := by
  rfl

/-- Concatenated code over `ι × κ` obtained by substituting outer codewords into `inner`. -/
def blockConcatCode [Fintype ι] [Fintype κ] [DecidableEq α]
    (inner : γ → κ → α) (C_out : Finset (ι → γ)) :
    Finset (Word (ι × κ) (fun _ ↦ α)) :=
  C_out.image (blockConcatWord inner)

/-- Definitional expansion of `blockConcatCode`. -/
theorem blockConcatCode_def [Fintype ι] [Fintype κ] [DecidableEq α]
    (inner : γ → κ → α) (C_out : Finset (ι → γ)) :
    blockConcatCode inner C_out = C_out.image (blockConcatWord inner) := by
  rfl

/-- Membership characterization for `blockConcatCode`. -/
@[simp, grind =]
theorem mem_blockConcatCode_iff [Fintype ι] [Fintype κ] [DecidableEq α]
    {inner : γ → κ → α} {C_out : Finset (ι → γ)} {y : Word (ι × κ) (fun _ ↦ α)} :
    y ∈ blockConcatCode inner C_out ↔ ∃ w ∈ C_out, blockConcatWord inner w = y := by
  rw [blockConcatCode_def]; simp

/-- Cardinality upper bound for `blockConcatCode`. -/
theorem card_blockConcatCode_le [Fintype ι] [Fintype κ] [DecidableEq α]
    (inner : γ → κ → α) (C_out : Finset (ι → γ)) :
    (blockConcatCode inner C_out).card ≤ C_out.card :=
  Finset.card_image_le

private lemma dist_prod_eq_sum [Fintype ι] [Fintype κ] [DecidableEq α]
    (x y : Word (ι × κ) (fun _ ↦ α)) :
    dist x y = ∑ b : ι, dist (fun j ↦ x (b, j)) (fun j ↦ y (b, j)) := by
  rw [dist_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [dist_eq_card_filter, Finset.card_filter]

/-- Abstract block-concatenation covering theorem: an outer radius-`R` cover and an indexed
inner family of covering radius `ρ` yield radius `Fintype.card ι * ρ + R * (Fintype.card κ - ρ)`.
-/
theorem blockConcatCode_covers [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq γ]
    {R ρ : ℕ} (inner : γ → κ → α) (C_out : Finset (ι → γ))
    (h_in : ∀ y : κ → α, ∃ a : γ, dist y (inner a) ≤ ρ) (h_out : CoversFinset C_out R) :
    CoversFinset (blockConcatCode inner C_out)
      (Fintype.card ι * ρ + R * (Fintype.card κ - ρ)) := by
  rw [coversFinset_def] at h_out ⊢
  intro y
  have hchoice : ∀ b : ι, ∃ a : γ, dist (fun j ↦ y (b, j)) (inner a) ≤ ρ := fun b ↦
    h_in (fun j ↦ y (b, j))
  choose z hz using hchoice
  obtain ⟨c_out, hc_out, hdist_out⟩ := h_out z
  refine ⟨blockConcatWord inner c_out, mem_blockConcatCode_iff.mpr ⟨c_out, hc_out, rfl⟩, ?_⟩
  rw [dist_prod_eq_sum]
  have hterm : ∀ b : ι, dist (fun j ↦ y (b, j)) (inner (c_out b)) ≤
      ρ + if z b ≠ c_out b then (Fintype.card κ - ρ) else 0 := by
    intro b
    by_cases hbc : z b = c_out b
    · simpa [hbc] using hz b
    · have hle := dist_le_card (fun j ↦ y (b, j)) (inner (c_out b))
      simp only [hbc, ne_eq, not_false_eq_true, ↓reduceIte]; omega
  calc
    ∑ b : ι, dist (fun j ↦ y (b, j)) (inner (c_out b))
        ≤ ∑ b : ι, (ρ + if z b ≠ c_out b then (Fintype.card κ - ρ) else 0) :=
          Finset.sum_le_sum fun b _ ↦ hterm b
    _ = Fintype.card ι * ρ +
          (Finset.univ.filter fun b : ι ↦ z b ≠ c_out b).card * (Fintype.card κ - ρ) := by
          simp [Finset.sum_add_distrib, Finset.sum_ite]
    _ = Fintype.card ι * ρ + dist z c_out * (Fintype.card κ - ρ) := by rw [dist_eq_card_filter]
    _ ≤ Fintype.card ι * ρ + R * (Fintype.card κ - ρ) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hdist_out) _

/-- Abstract upper-bound rule for indexed block concatenation. -/
theorem kUpper_blockConcat [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq γ]
    {R ρ : ℕ} (inner : γ → κ → α) (C_out : Finset (ι → γ))
    (h_in : ∀ y : κ → α, ∃ a : γ, dist y (inner a) ≤ ρ) (h_out : CoversFinset C_out R) :
    KUpper (ι := ι × κ) (β := fun _ ↦ α)
      (Fintype.card ι * ρ + R * (Fintype.card κ - ρ)) C_out.card :=
  (kUpper_def _ _).mpr ⟨blockConcatCode inner C_out, card_blockConcatCode_le inner C_out,
    blockConcatCode_covers inner C_out h_in h_out⟩

end BlockConcat

section QaryConcat

/-- Coordinate index equivalence pairing `N` blocks of length `m` with `Fin (m * N)`. -/
def concatIndexEquiv (m N : ℕ) : Fin N × Fin m ≃ Fin (m * N) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm N m))

/-- Definitional expansion of `concatIndexEquiv`. -/
theorem concatIndexEquiv_def (m N : ℕ) :
    concatIndexEquiv m N = finProdFinEquiv.trans (finCongr (Nat.mul_comm N m)) := by
  rfl

/-- Pointwise evaluation of `concatIndexEquiv`. -/
@[simp, grind =]
theorem concatIndexEquiv_apply (m N : ℕ) (p : Fin N × Fin m) :
    concatIndexEquiv m N p = Fin.cast (Nat.mul_comm N m) (finProdFinEquiv p) := by
  rfl

/-- Indexed `q`-ary concatenation word replacing each outer symbol `w b` by `inner (w b)`. -/
def concatWord {q Q m N : ℕ} (inner : Fin Q → QaryWord q m) (w : QaryWord Q N) :
    QaryWord q (m * N) :=
  reindexWord (concatIndexEquiv m N) (blockConcatWord inner w)

/-- Definitional expansion of `concatWord`. -/
theorem concatWord_def {q Q m N : ℕ} (inner : Fin Q → QaryWord q m) (w : QaryWord Q N) :
    concatWord inner w = reindexWord (concatIndexEquiv m N) (blockConcatWord inner w) := by
  rfl

/-- Coordinate evaluation of `concatWord` via `(concatIndexEquiv m N).symm`. -/
@[simp, grind =]
theorem concatWord_apply {q Q m N : ℕ} (inner : Fin Q → QaryWord q m) (w : QaryWord Q N)
    (i : Fin (m * N)) :
    concatWord inner w i =
      inner (w ((concatIndexEquiv m N).symm i).1) ((concatIndexEquiv m N).symm i).2 := by
  rw [concatWord_def, reindexWord_apply, blockConcatWord_apply]

/-- Block-coordinate evaluation of `concatWord`. -/
theorem concatWord_concatIndexEquiv {q Q m N : ℕ} (inner : Fin Q → QaryWord q m)
    (w : QaryWord Q N) (p : Fin N × Fin m) :
    concatWord inner w (concatIndexEquiv m N p) = inner (w p.1) p.2 := by
  rw [concatWord_def, reindexWord_apply, Equiv.symm_apply_apply, blockConcatWord_apply]

/-- Explicit `div`/`mod` coordinate evaluation of `concatWord` when `0 < m`. -/
theorem concatWord_apply_div_mod {q Q m N : ℕ} (inner : Fin Q → QaryWord q m)
    (w : QaryWord Q N) (i : Fin (m * N)) (hm : 0 < m) :
    concatWord inner w i =
      inner (w ⟨i.1 / m, Nat.div_lt_of_lt_mul i.isLt⟩) ⟨i.1 % m, Nat.mod_lt i.1 hm⟩ := by
  rw [concatWord_apply, concatIndexEquiv_def]
  simp [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]

/-- Indexed concatenated `q`-ary code formed from inner blocks `inner` and outer code `C_out`. -/
def concatCode {q Q m N : ℕ} (inner : Fin Q → QaryWord q m) (C_out : Finset (QaryWord Q N)) :
    Finset (QaryWord q (m * N)) :=
  C_out.image (concatWord inner)

/-- Definitional expansion of `concatCode`. -/
theorem concatCode_def {q Q m N : ℕ} (inner : Fin Q → QaryWord q m)
    (C_out : Finset (QaryWord Q N)) :
    concatCode inner C_out = C_out.image (concatWord inner) := by
  rfl

/-- Membership characterization for `concatCode`. -/
@[simp, grind =]
theorem mem_concatCode_iff {q Q m N : ℕ} {inner : Fin Q → QaryWord q m}
    {C_out : Finset (QaryWord Q N)} {y : QaryWord q (m * N)} :
    y ∈ concatCode inner C_out ↔ ∃ w ∈ C_out, concatWord inner w = y := by
  rw [concatCode_def]; simp

/-- Cardinality upper bound for `concatCode`. -/
theorem card_concatCode_le {q Q m N : ℕ} (inner : Fin Q → QaryWord q m)
    (C_out : Finset (QaryWord Q N)) : (concatCode inner C_out).card ≤ C_out.card :=
  Finset.card_image_le

/-- Indexed concatenation covering theorem (Table 2 row 8): an outer `Q`-ary length-`N` radius-`R`
cover and indexed `q`-ary inner blocks of length `m` and radius `ρ` give a `q`-ary length-`(m * N)`
cover of radius `N * ρ + R * (m - ρ)`. -/
theorem concatCode_covers {q Q m N R ρ : ℕ} (inner : Fin Q → QaryWord q m)
    (C_out : Finset (QaryWord Q N))
    (h_in : ∀ y : QaryWord q m, ∃ a : Fin Q, dist y (inner a) ≤ ρ)
    (h_out : CoversFinset C_out R) :
    CoversFinset (concatCode inner C_out) (N * ρ + R * (m - ρ)) := by
  have himg : concatCode inner C_out =
      (blockConcatCode inner C_out).image (reindexWord (concatIndexEquiv m N)) := by
    rw [concatCode_def, blockConcatCode_def, Finset.image_image]; rfl
  rw [himg]
  simpa [Fintype.card_fin] using
    coversFinset_reindexWord (concatIndexEquiv m N) (blockConcatCode_covers inner C_out h_in h_out)

/-- Upper-bound certificate packaging indexed concatenation with cardinality `C_out.card`. -/
theorem qaryConcat_upper {q Q m N R ρ : ℕ} (inner : Fin Q → QaryWord q m)
    (C_out : Finset (QaryWord Q N))
    (h_in : ∀ y : QaryWord q m, ∃ a : Fin Q, dist y (inner a) ≤ ρ)
    (h_out : CoversFinset C_out R) :
    QaryKUpper q (m * N) (N * ρ + R * (m - ρ)) C_out.card :=
  (qaryKUpper_def _ _ _ _).mpr ⟨concatCode inner C_out, card_concatCode_le inner C_out,
    concatCode_covers inner C_out h_in h_out⟩

/-- Upper-bound certificate packaging indexed concatenation with `C_out.card ≤ U`. -/
theorem qaryConcat_upper_le {q Q m N R ρ U : ℕ} (inner : Fin Q → QaryWord q m)
    (C_out : Finset (QaryWord Q N)) (hcard : C_out.card ≤ U)
    (h_in : ∀ y : QaryWord q m, ∃ a : Fin Q, dist y (inner a) ≤ ρ)
    (h_out : CoversFinset C_out R) :
    QaryKUpper q (m * N) (N * ρ + R * (m - ρ)) U :=
  (qaryConcat_upper inner C_out h_in h_out).mono_card hcard

/-- Upper-bound transport for indexed concatenation from an outer `QaryKUpper` certificate. -/
theorem qaryConcat_upper_of_qaryKUpper {q Q m N R ρ U : ℕ} (inner : Fin Q → QaryWord q m)
    (h_in : ∀ y : QaryWord q m, ∃ a : Fin Q, dist y (inner a) ≤ ρ)
    (h_out : QaryKUpper Q N R U) :
    QaryKUpper q (m * N) (N * ρ + R * (m - ρ)) U := by
  rw [qaryKUpper_def] at h_out
  obtain ⟨C_out, hcard, hcov⟩ := h_out
  exact qaryConcat_upper_le inner C_out hcard h_in hcov

/-- Canonical `TauCeti.minCoveringCard` bound for indexed concatenation (`1 ≤ q`, `1 ≤ Q`). -/
theorem minCoveringCard_concat_le {q Q m N R ρ : ℕ} (hq : 1 ≤ q) (hQ : 1 ≤ Q)
    (inner : Fin Q → QaryWord q m)
    (h_in : ∀ y : QaryWord q m, ∃ a : Fin Q, dist y (inner a) ≤ ρ) :
    TauCeti.minCoveringCard q (m * N) (N * ρ + R * (m - ρ)) ≤
      TauCeti.minCoveringCard Q N R :=
  (qaryKUpper_iff_minCoveringCard_le hq (m * N) (N * ρ + R * (m - ρ)) _).mp
    (qaryConcat_upper_of_qaryKUpper inner h_in
      ((qaryKUpper_iff_minCoveringCard_le hQ N R _).mpr le_rfl))

end QaryConcat

end Papers.arxiv_2606_09600
