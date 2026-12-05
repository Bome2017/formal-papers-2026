module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Valentini, Marco Chiani, "Practical
   Low-Weight Codes for Energy-Efficient Bus Encoding", arXiv:2606.14203 (v1),
   https://arxiv.org/abs/2606.14203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14203.OptimalAndDBI
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partitioned Inversion (PI) Bus-Encoding Scheme

Formalization of the Partitioned Inversion (PI) scheme, which splits $k$ data bits as uniformly as
possible across $b$ blocks and applies Data Bus Inversion (DBI) independently to each block.

## Main declarations

- `piBlockLen`, `piBlockOffset`: balanced partition block sizes $\lfloor k / b \rfloor + 1$ (for
  the first $k \bmod b$ blocks) and $\lfloor k / b \rfloor$ (for the remaining $b - (k \bmod b)$
  blocks).
- `piWordEquiv`, `piEncodedEquiv`: canonical bijections decomposing $k$-bit data words and
  $(k + b)$-bit bus words into $b$ independent DBI blocks.
- `piEncode`, `piDecode`, `piDecode_piEncode`: Partitioned Inversion encoder, decoder, and exact
  round-trip invertibility.
- `dPI`, `expectedDist_piEncode_eq_dPI`: closed-form average bit-flip distance
  $D_{\mathrm{PI}}(k, b) = [b - (k \bmod b)] D_{\mathrm{DBI}}(\lfloor k / b \rfloor) +
  (k \bmod b) D_{\mathrm{DBI}}(\lfloor k / b \rfloor + 1)$.

## Source correspondence

- Partitioned Inversion scheme in `submittedICC2026Final.tex`, Section III-A (`subsec:Pinv`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14203

/-! ### Balanced Block Partitioning -/

/-- Length of the $r$-th block when partitioning $k$ bits into $b$ blocks as uniformly as
possible: $\lfloor k / b \rfloor + 1$ for $r < k \bmod b$ and $\lfloor k / b \rfloor$ otherwise. -/
def piBlockLen (k b : ℕ) (r : Fin b) : ℕ :=
  k / b + if r.1 < k % b then 1 else 0

theorem piBlockLen_def (k b : ℕ) (r : Fin b) :
    piBlockLen k b r = k / b + if r.1 < k % b then 1 else 0 := by
  unfold piBlockLen
  rfl

/-- Starting bit offset of the $r$-th block in a balanced partition of $k$ bits into $b$ blocks.
-/
def piBlockOffset (k b : ℕ) (r : Fin b) : ℕ :=
  r.1 * (k / b) + min r.1 (k % b)

theorem piBlockOffset_def (k b : ℕ) (r : Fin b) :
    piBlockOffset k b r = r.1 * (k / b) + min r.1 (k % b) := by
  unfold piBlockOffset
  rfl

private lemma piBlockOffset_add_len (k b : ℕ) (r : Fin b) :
    piBlockOffset k b r + piBlockLen k b r = (r.1 + 1) * (k / b) + min (r.1 + 1) (k % b) := by
  rw [piBlockOffset_def, piBlockLen_def]
  by_cases hr : r.1 < k % b <;> simp [hr] <;> ring_nf <;> omega

private lemma piBlockOffset_add_lt {k b : ℕ} (r : Fin b) (t : Fin (piBlockLen k b r)) :
    piBlockOffset k b r + t.1 < k := by
  have h1 : piBlockOffset k b r + t.1 < piBlockOffset k b r + piBlockLen k b r := by omega
  rw [piBlockOffset_add_len] at h1
  have hmul : (r.1 + 1) * (k / b) ≤ b * (k / b) :=
    Nat.mul_le_mul_right (k / b) (Nat.succ_le_of_lt r.2)
  have hmin : min (r.1 + 1) (k % b) ≤ k % b := min_le_right _ _
  have hdiv : b * (k / b) + k % b = k := Nat.div_add_mod k b
  omega

private lemma piBlockOffset_lt_of_lt {k b : ℕ} {r₁ r₂ : Fin b} (hlt : r₁.1 < r₂.1)
    (t₁ : Fin (piBlockLen k b r₁)) (t₂ : Fin (piBlockLen k b r₂)) :
    piBlockOffset k b r₁ + t₁.1 < piBlockOffset k b r₂ + t₂.1 := by
  calc
    piBlockOffset k b r₁ + t₁.1 < piBlockOffset k b r₁ + piBlockLen k b r₁ :=
      Nat.add_lt_add_left t₁.2 _
    _ = (r₁.1 + 1) * (k / b) + min (r₁.1 + 1) (k % b) := piBlockOffset_add_len k b r₁
    _ ≤ r₂.1 * (k / b) + min r₂.1 (k % b) :=
      Nat.add_le_add (Nat.mul_le_mul_right (k / b) (Nat.succ_le_of_lt hlt)) (by omega)
    _ = piBlockOffset k b r₂ := (piBlockOffset_def k b r₂).symm
    _ ≤ piBlockOffset k b r₂ + t₂.1 := Nat.le_add_right _ _

private lemma piBlock_disjoint {k b : ℕ} {r₁ r₂ : Fin b} (hne : r₁ ≠ r₂)
    (t₁ : Fin (piBlockLen k b r₁)) (t₂ : Fin (piBlockLen k b r₂)) :
    piBlockOffset k b r₁ + t₁.1 ≠ piBlockOffset k b r₂ + t₂.1 := by
  have hval : r₁.1 ≠ r₂.1 := Fin.val_ne_of_ne hne
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · exact ne_of_lt (piBlockOffset_lt_of_lt hlt t₁ t₂)
  · exact ne_of_gt (piBlockOffset_lt_of_lt hgt t₂ t₁)

private lemma exists_piBlock_covering {k b : ℕ} (hb : 1 ≤ b) (i : Fin k) :
    ∃ (r : Fin b) (t : Fin (piBlockLen k b r)), piBlockOffset k b r + t.1 = i.1 := by
  have hex : ∃ m : ℕ, m < b ∧ i.1 < (m + 1) * (k / b) + min (m + 1) (k % b) := by
    refine ⟨b - 1, Nat.sub_lt hb (by decide), ?_⟩
    have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb
    have hmod : k % b < b := Nat.mod_lt k hb
    have hdiv : b * (k / b) + k % b = k := Nat.div_add_mod k b
    rw [hb1, min_eq_right (Nat.le_of_lt hmod), hdiv]
    exact i.2
  classical
  rcases Nat.find_spec hex with ⟨hm_lt, hm_hi⟩
  let r : Fin b := ⟨Nat.find hex, hm_lt⟩
  have hlo : piBlockOffset k b r ≤ i.1 := by
    rw [piBlockOffset_def]
    change Nat.find hex * (k / b) + min (Nat.find hex) (k % b) ≤ i.1
    cases hm : Nat.find hex with
    | zero =>
      simp
    | succ m' =>
      have hnot : ¬ (m' < b ∧ i.1 < (m' + 1) * (k / b) + min (m' + 1) (k % b)) :=
        Nat.find_min hex (by omega)
      have hm'b : m' < b := by omega
      omega
  have hhi : i.1 < piBlockOffset k b r + piBlockLen k b r := by
    rw [piBlockOffset_add_len]
    exact hm_hi
  refine ⟨r, ⟨i.1 - piBlockOffset k b r, Nat.sub_lt_left_of_lt_add hlo hhi⟩, ?_⟩
  exact Nat.add_sub_of_le hlo

private noncomputable def piCoordEquiv (k b : ℕ) (hb : 1 ≤ b) :
    ((r : Fin b) × Fin (piBlockLen k b r)) ≃ Fin k :=
  Equiv.ofBijective
    (fun p ↦ ⟨piBlockOffset k b p.1 + p.2.1, piBlockOffset_add_lt p.1 p.2⟩)
    ⟨by
      rintro ⟨r₁, t₁⟩ ⟨r₂, t₂⟩ hEq
      have hval : piBlockOffset k b r₁ + t₁.1 = piBlockOffset k b r₂ + t₂.1 :=
        congrArg Fin.val hEq
      by_cases hr : r₁ = r₂
      · subst hr
        congr 1
        ext
        omega
      · exact absurd hval (piBlock_disjoint hr t₁ t₂),
    by
      intro i
      rcases exists_piBlock_covering hb i with ⟨r, t, ht⟩
      exact ⟨⟨r, t⟩, Fin.ext ht⟩⟩

/-- Equivalence decomposing a $k$-bit data word into $b$ balanced blocks. -/
noncomputable def piWordEquiv (k b : ℕ) (hb : 1 ≤ b) :
    Word k ≃ ∀ r : Fin b, Word (piBlockLen k b r) where
  toFun u r t := u ⟨piBlockOffset k b r + t.1, piBlockOffset_add_lt r t⟩
  invFun U i :=
    let p := (piCoordEquiv k b hb).symm i
    U p.1 p.2
  left_inv u := by
    ext i
    have hp : (piCoordEquiv k b hb) ((piCoordEquiv k b hb).symm i) = i :=
      (piCoordEquiv k b hb).apply_symm_apply i
    exact congrArg u hp
  right_inv U := by
    ext r t
    have hp : (piCoordEquiv k b hb).symm (piCoordEquiv k b hb ⟨r, t⟩) = ⟨r, t⟩ :=
      (piCoordEquiv k b hb).symm_apply_apply ⟨r, t⟩
    exact congrArg (fun p : (r : Fin b) × Fin (piBlockLen k b r) ↦ U p.1 p.2) hp

/-- Equivalence decomposing a $(k + b)$-bit bus word into $b$ DBI block words of lengths
`piBlockLen k b r + 1`. -/
noncomputable def piEncodedEquiv (k b : ℕ) (hb : 1 ≤ b) :
    Word (k + b) ≃ ∀ r : Fin b, Word (piBlockLen k b r + 1) where
  toFun x r :=
    appendWord (piWordEquiv k b hb (splitLeft x) r) (fun _ : Fin 1 ↦ splitRight x r)
  invFun X :=
    appendWord ((piWordEquiv k b hb).symm (fun r ↦ splitLeft (X r))) (fun r ↦ splitRight (X r) 0)
  left_inv x := by
    dsimp only
    have hL : (piWordEquiv k b hb).symm (fun r ↦
        splitLeft (appendWord (piWordEquiv k b hb (splitLeft x) r)
          (fun _ : Fin 1 ↦ splitRight x r))) = splitLeft x := by
      simp_rw [splitLeft_appendWord]
      exact (piWordEquiv k b hb).symm_apply_apply (splitLeft x)
    have hR : (fun r : Fin b ↦
        splitRight (appendWord (piWordEquiv k b hb (splitLeft x) r)
          (fun _ : Fin 1 ↦ splitRight x r)) 0) = splitRight x := by
      ext r
      simp
    rw [hL, hR, appendWord_split]
  right_inv X := by
    ext r j
    dsimp only
    rw [splitLeft_appendWord, splitRight_appendWord, (piWordEquiv k b hb).apply_symm_apply]
    refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) j
    · simp [splitLeft_apply]
    · have ht0 : t = 0 := by ext; omega
      subst ht0
      simp [splitRight_apply]

private def piEncodedCoordFun (k b : ℕ) (p : (r : Fin b) × Fin (piBlockLen k b r + 1)) :
    Fin (k + b) :=
  Fin.addCases
    (fun t ↦ Fin.castAdd b ⟨piBlockOffset k b p.1 + t.1, piBlockOffset_add_lt p.1 t⟩)
    (fun _ ↦ Fin.natAdd k p.1) p.2

private noncomputable def piEncodedCoordEquiv (k b : ℕ) (hb : 1 ≤ b) :
    ((r : Fin b) × Fin (piBlockLen k b r + 1)) ≃ Fin (k + b) :=
  Equiv.ofBijective (piEncodedCoordFun k b)
    ⟨by
      rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ hEq
      induction j₁ using Fin.addCases with
      | left t₁ =>
        induction j₂ using Fin.addCases with
        | left t₂ =>
          dsimp only [piEncodedCoordFun] at hEq
          simp only [Fin.addCases_left] at hEq
          have hval : piBlockOffset k b r₁ + t₁.1 = piBlockOffset k b r₂ + t₂.1 :=
            congrArg Fin.val hEq
          by_cases hr : r₁ = r₂
          · subst hr
            congr 1
            ext
            simp only [Fin.val_castAdd]
            omega
          · exact absurd hval (piBlock_disjoint hr t₁ t₂)
        | right t₂ =>
          dsimp only [piEncodedCoordFun] at hEq
          simp only [Fin.addCases_left, Fin.addCases_right] at hEq
          have hval := congrArg Fin.val hEq
          change piBlockOffset k b r₁ + t₁.1 = k + r₂.1 at hval
          have hlt := piBlockOffset_add_lt r₁ t₁
          omega
      | right t₁ =>
        induction j₂ using Fin.addCases with
        | left t₂ =>
          dsimp only [piEncodedCoordFun] at hEq
          simp only [Fin.addCases_right, Fin.addCases_left] at hEq
          have hval := congrArg Fin.val hEq
          change k + r₁.1 = piBlockOffset k b r₂ + t₂.1 at hval
          have hlt := piBlockOffset_add_lt r₂ t₂
          omega
        | right t₂ =>
          dsimp only [piEncodedCoordFun] at hEq
          simp only [Fin.addCases_right] at hEq
          have hr : r₁ = r₂ := Fin.ext (by
            have hval := congrArg Fin.val hEq
            change k + r₁.1 = k + r₂.1 at hval
            omega)
          subst hr
          congr 1
          ext
          simp only [Fin.val_natAdd]
          omega,
    by
      intro idx
      refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) idx
      · rcases exists_piBlock_covering hb i with ⟨r, t, ht⟩
        refine ⟨⟨r, Fin.castAdd 1 t⟩, ?_⟩
        dsimp only [piEncodedCoordFun]
        simp only [Fin.addCases_left]
        ext
        exact ht
      · refine ⟨⟨r, Fin.natAdd (piBlockLen k b r) 0⟩, ?_⟩
        dsimp only [piEncodedCoordFun]
        simp⟩

private lemma piEncodedEquiv_coord {k b : ℕ} (hb : 1 ≤ b) (x : Word (k + b))
    (p : (r : Fin b) × Fin (piBlockLen k b r + 1)) :
    piEncodedEquiv k b hb x p.1 p.2 = x (piEncodedCoordEquiv k b hb p) := by
  have hcoord : piEncodedCoordEquiv k b hb p = piEncodedCoordFun k b p := rfl
  rw [hcoord]
  rcases p with ⟨r, j⟩
  change appendWord (piWordEquiv k b hb (splitLeft x) r) (fun _ : Fin 1 ↦ splitRight x r) j =
    x (piEncodedCoordFun k b ⟨r, j⟩)
  dsimp only [piEncodedCoordFun]
  induction j using Fin.addCases with
  | left t =>
    simp [piWordEquiv, splitLeft_apply]
  | right t =>
    have ht0 : t = 0 := by ext; omega
    subst ht0
    simp [splitRight_apply]

private lemma hammingDist_piEncodedEquiv {k b : ℕ} (hb : 1 ≤ b) (x y : Word (k + b)) :
    hammingDist x y =
      ∑ r : Fin b, hammingDist (piEncodedEquiv k b hb x r) (piEncodedEquiv k b hb y r) := by
  unfold hammingDist
  have hbij :
      (Finset.univ.filter (fun idx : Fin (k + b) ↦ x idx ≠ y idx)).card =
      (Finset.univ.filter (fun p : (r : Fin b) × Fin (piBlockLen k b r + 1) ↦
        piEncodedEquiv k b hb x p.1 p.2 ≠ piEncodedEquiv k b hb y p.1 p.2)).card := by
    refine Finset.card_bij (fun idx _ ↦ (piEncodedCoordEquiv k b hb).symm idx) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, piEncodedEquiv_coord,
        Equiv.apply_symm_apply] at hidx ⊢
      exact hidx
    · intro idx₁ _ idx₂ _ hEq
      exact (piEncodedCoordEquiv k b hb).symm.injective hEq
    · intro p hp
      refine ⟨piEncodedCoordEquiv k b hb p, ?_, (piEncodedCoordEquiv k b hb).symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, piEncodedEquiv_coord] at hp ⊢
      exact hp
  rw [hbij]
  let emb : ∀ r : Fin b, Fin (piBlockLen k b r + 1) ↪ (r : Fin b) × Fin (piBlockLen k b r + 1) :=
    fun r ↦ ⟨fun j ↦ ⟨r, j⟩, fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).2 |> eq_of_heq⟩
  have hpart :
      Finset.univ.filter (fun p : (r : Fin b) × Fin (piBlockLen k b r + 1) ↦
        piEncodedEquiv k b hb x p.1 p.2 ≠ piEncodedEquiv k b hb y p.1 p.2) =
      Finset.univ.biUnion (fun r : Fin b ↦
        (Finset.univ.filter (fun j : Fin (piBlockLen k b r + 1) ↦
          piEncodedEquiv k b hb x r j ≠ piEncodedEquiv k b hb y r j)).map (emb r)) := by
    ext ⟨r, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
      emb]
    constructor
    · intro hne
      exact ⟨r, j, hne, rfl⟩
    · rintro ⟨r', j', hne, hEq⟩
      injection hEq with hr hj
      subst hr
      cases eq_of_heq hj
      exact hne
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_map]
  · intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, hEq⟩
    injection hEq with h1 _
    exact hne h1.symm

/-! ### Partitioned Inversion Encoder, Decoder & Average Bit-Flips -/

/-- Partitioned Inversion (PI) encoder applying DBI independently to $b$ balanced blocks. -/
noncomputable def piEncode {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k) :
    Word (k + b) :=
  (piEncodedEquiv k b hb).symm
    (fun r ↦ dbiEncode (piEncodedEquiv k b hb xPrev r) (piWordEquiv k b hb u r))

theorem piEncode_def {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k) :
    piEncode hb xPrev u =
      (piEncodedEquiv k b hb).symm
        (fun r ↦ dbiEncode (piEncodedEquiv k b hb xPrev r) (piWordEquiv k b hb u r)) := by
  unfold piEncode
  rfl

/-- Partitioned Inversion (PI) decoder recovering the $k$-bit data word from $b$ DBI blocks. -/
noncomputable def piDecode {k b : ℕ} (hb : 1 ≤ b) (x : Word (k + b)) : Word k :=
  (piWordEquiv k b hb).symm (fun r ↦ dbiDecode (piEncodedEquiv k b hb x r))

theorem piDecode_def {k b : ℕ} (hb : 1 ≤ b) (x : Word (k + b)) :
    piDecode hb x = (piWordEquiv k b hb).symm (fun r ↦ dbiDecode (piEncodedEquiv k b hb x r)) := by
  unfold piDecode
  rfl

/-- Exact round-trip invertibility of the Partitioned Inversion encoder and decoder. -/
theorem piDecode_piEncode {k b : ℕ} (hb : 1 ≤ b) (xPrev : Word (k + b)) (u : Word k) :
    piDecode hb (piEncode hb xPrev u) = u := by
  rw [piDecode_def, piEncode_def, (piEncodedEquiv k b hb).apply_symm_apply]
  simp_rw [dbiDecode_dbiEncode]
  exact (piWordEquiv k b hb).symm_apply_apply u

/-- Closed-form expected bit-flip distance $D_{\mathrm{PI}}(k, b)$ of the Partitioned Inversion
scheme:
$$D_{\mathrm{PI}}(k, b) = [b - (k \bmod b)] D_{\mathrm{DBI}}(\lfloor k / b \rfloor) +
(k \bmod b) D_{\mathrm{DBI}}(\lfloor k / b \rfloor + 1).$$ -/
noncomputable def dPI (k b : ℕ) : ℝ :=
  ((b - k % b : ℕ) : ℝ) * dDBI (k / b) + ((k % b : ℕ) : ℝ) * dDBI (k / b + 1)

theorem dPI_def (k b : ℕ) :
    dPI k b = ((b - k % b : ℕ) : ℝ) * dDBI (k / b) + ((k % b : ℕ) : ℝ) * dDBI (k / b + 1) := by
  unfold dPI
  rfl

private lemma card_fin_lt_mod {k b : ℕ} (hb : 1 ≤ b) :
    (Finset.univ.filter (fun r : Fin b ↦ r.1 < k % b)).card = k % b := by
  have hmod : k % b < b := Nat.mod_lt k hb
  conv_rhs => rw [← Finset.card_range (k % b)]
  refine Finset.card_bij (fun (r : Fin b) _ ↦ r.1) ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
  · intro r₁ _ r₂ _ hEq
    exact Fin.ext hEq
  · intro m hm
    have hmb : m < b := lt_trans (Finset.mem_range.mp hm) hmod
    refine ⟨⟨m, hmb⟩, ?_, rfl⟩
    simp [Finset.mem_range.mp hm]

private lemma sum_piBlock_dbi_eq_dPI {k b : ℕ} (hb : 1 ≤ b) :
    ∑ r : Fin b, dDBI (piBlockLen k b r) = dPI k b := by
  rw [dPI_def]
  have hsplit :
      ∑ r : Fin b, dDBI (piBlockLen k b r) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ r.1 < k % b), dDBI (piBlockLen k b r)) +
          ∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ ¬ r.1 < k % b), dDBI (piBlockLen k b r) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin b ↦ r.1 < k % b) _).symm
  have hlt_sum :
      (∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ r.1 < k % b), dDBI (piBlockLen k b r)) =
        ((k % b : ℕ) : ℝ) * dDBI (k / b + 1) := by
    have hcongr :
        (∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ r.1 < k % b), dDBI (piBlockLen k b r)) =
          ∑ _r ∈ Finset.univ.filter (fun r : Fin b ↦ r.1 < k % b), dDBI (k / b + 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrl : r.1 < k % b := (Finset.mem_filter.mp hr).2
      simp [piBlockLen_def, hrl]
    rw [hcongr, Finset.sum_const, card_fin_lt_mod hb, nsmul_eq_mul]
  have hge_sum :
      (∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ ¬ r.1 < k % b), dDBI (piBlockLen k b r)) =
        ((b - k % b : ℕ) : ℝ) * dDBI (k / b) := by
    have hcongr :
        (∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ ¬ r.1 < k % b), dDBI (piBlockLen k b r)) =
          ∑ _r ∈ Finset.univ.filter (fun r : Fin b ↦ ¬ r.1 < k % b), dDBI (k / b) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrl : ¬ r.1 < k % b := (Finset.mem_filter.mp hr).2
      simp [piBlockLen_def, hrl]
    have hcard : (Finset.univ.filter (fun r : Fin b ↦ ¬ r.1 < k % b)).card = b - k % b := by
      have htot :
          (Finset.univ.filter (fun r : Fin b ↦ r.1 < k % b)).card +
            (Finset.univ.filter (fun r : Fin b ↦ ¬ r.1 < k % b)).card =
          (Finset.univ : Finset (Fin b)).card :=
        Finset.card_filter_add_card_filter_not (fun r : Fin b ↦ r.1 < k % b)
      rw [Finset.card_univ, Fintype.card_fin, card_fin_lt_mod hb] at htot
      omega
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsplit, hlt_sum, hge_sum, add_comm]

private lemma sum_prod_const_right {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → γ → ℝ) :
    (∑ p : α × β, ∑ q : γ × δ, f p.1 q.1) =
      (Fintype.card β : ℝ) * (Fintype.card δ : ℝ) * ∑ a : α, ∑ c : γ, f a c := by
  have hinner : ∀ p : α × β,
      (∑ q : γ × δ, f p.1 q.1) = (Fintype.card δ : ℝ) * ∑ c : γ, f p.1 c := by
    intro p
    rw [Fintype.sum_prod_type]
    have hconst : ∀ c : γ, (∑ _d : δ, f p.1 c) = (Fintype.card δ : ℝ) * f p.1 c := by
      intro c
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hconst]
    exact (Finset.mul_sum Finset.univ (fun c : γ ↦ f p.1 c) (Fintype.card δ : ℝ)).symm
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  have houter : ∀ a : α,
      (∑ _b : β, (Fintype.card δ : ℝ) * ∑ c : γ, f a c) =
        (Fintype.card β : ℝ) * ((Fintype.card δ : ℝ) * ∑ c : γ, f a c) := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [houter]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

private lemma sum_pi_block_expectedDist {b : ℕ} (L : Fin b → ℕ) (r : Fin b) :
    ((∑ X : ∀ j : Fin b, Word (L j + 1), ∑ U : ∀ j : Fin b, Word (L j),
      (hammingDist (dbiEncode (X r) (U r)) (X r) : ℝ)) /
      ((Fintype.card (∀ j : Fin b, Word (L j + 1)) : ℝ) *
        (Fintype.card (∀ j : Fin b, Word (L j)) : ℝ))) = dDBI (L r) := by
  classical
  let eX : (∀ j : Fin b, Word (L j + 1)) ≃
      Word (L r + 1) × (∀ j : {j : Fin b // j ≠ r}, Word (L j.1 + 1)) :=
    Equiv.piSplitAt r (fun j : Fin b ↦ Word (L j + 1))
  let eU : (∀ j : Fin b, Word (L j)) ≃
      Word (L r) × (∀ j : {j : Fin b // j ≠ r}, Word (L j.1)) :=
    Equiv.piSplitAt r (fun j : Fin b ↦ Word (L j))
  let cX : ℝ := (Fintype.card (∀ j : {j : Fin b // j ≠ r}, Word (L j.1 + 1)) : ℝ)
  let cU : ℝ := (Fintype.card (∀ j : {j : Fin b // j ≠ r}, Word (L j.1)) : ℝ)
  have hX_split :
      (∑ X : ∀ j : Fin b, Word (L j + 1), ∑ U : ∀ j : Fin b, Word (L j),
        (hammingDist (dbiEncode (X r) (U r)) (X r) : ℝ)) =
      cX * cU *
        (∑ xr : Word (L r + 1), ∑ ur : Word (L r),
          (hammingDist (dbiEncode xr ur) xr : ℝ)) := by
    have hsumX :
        (∑ X : ∀ j : Fin b, Word (L j + 1), ∑ U : ∀ j : Fin b, Word (L j),
          (hammingDist (dbiEncode (X r) (U r)) (X r) : ℝ)) =
        ∑ pX : Word (L r + 1) × (∀ j : {j : Fin b // j ≠ r}, Word (L j.1 + 1)),
          ∑ pU : Word (L r) × (∀ j : {j : Fin b // j ≠ r}, Word (L j.1)),
            (hammingDist (dbiEncode pX.1 pU.1) pX.1 : ℝ) := by
      have hU : ∀ X : ∀ j : Fin b, Word (L j + 1),
          (∑ U : ∀ j : Fin b, Word (L j),
            (hammingDist (dbiEncode (X r) (U r)) (X r) : ℝ)) =
          ∑ pU : Word (L r) × (∀ j : {j : Fin b // j ≠ r}, Word (L j.1)),
            (hammingDist (dbiEncode (eX X).1 pU.1) (eX X).1 : ℝ) := by
        intro X
        exact Equiv.sum_comp eU (fun pU ↦
          (hammingDist (dbiEncode (eX X).1 pU.1) (eX X).1 : ℝ))
      simp_rw [hU]
      exact Equiv.sum_comp eX (fun pX ↦
        ∑ pU : Word (L r) × (∀ j : {j : Fin b // j ≠ r}, Word (L j.1)),
          (hammingDist (dbiEncode pX.1 pU.1) pX.1 : ℝ))
    rw [hsumX]
    exact sum_prod_const_right (fun xr ur ↦ (hammingDist (dbiEncode xr ur) xr : ℝ))
  have hcardX :
      (Fintype.card (∀ j : Fin b, Word (L j + 1)) : ℝ) = (2 : ℝ) ^ (L r + 1) * cX := by
    dsimp only [cX]
    have hc :
        Fintype.card (∀ j : Fin b, Word (L j + 1)) =
          2 ^ (L r + 1) * Fintype.card (∀ j : {j : Fin b // j ≠ r}, Word (L j.1 + 1)) := by
      rw [Fintype.card_congr eX, Fintype.card_prod, card_word]
    exact_mod_cast hc
  have hcardU :
      (Fintype.card (∀ j : Fin b, Word (L j)) : ℝ) = (2 : ℝ) ^ (L r) * cU := by
    dsimp only [cU]
    have hc :
        Fintype.card (∀ j : Fin b, Word (L j)) =
          2 ^ (L r) * Fintype.card (∀ j : {j : Fin b // j ≠ r}, Word (L j.1)) := by
      rw [Fintype.card_congr eU, Fintype.card_prod, card_word]
    exact_mod_cast hc
  rw [hX_split, hcardX, hcardU]
  have hp1 : cX ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp2 : cU ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2a : (2 : ℝ) ^ (L r + 1) ≠ 0 := by positivity
  have h2b : (2 : ℝ) ^ (L r) ≠ 0 := by positivity
  have heq :
      (cX * cU *
        (∑ xr : Word (L r + 1), ∑ ur : Word (L r),
          (hammingDist (dbiEncode xr ur) xr : ℝ))) /
        (((2 : ℝ) ^ (L r + 1) * cX) * ((2 : ℝ) ^ (L r) * cU)) =
      expectedDist (@dbiEncode (L r)) := by
    rw [expectedDist_def]
    field_simp [hp1, hp2, h2a, h2b]
  rw [heq, expectedDist_dbiEncode_eq_dDBI]

private lemma sum_swap_third {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ x : α, ∑ y : β, ∑ z : γ, f x y z) = ∑ z : γ, ∑ x : α, ∑ y : β, f x y z := by
  have h1 : (∑ x : α, ∑ y : β, ∑ z : γ, f x y z) = ∑ x : α, ∑ z : γ, ∑ y : β, f x y z := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact Finset.sum_comm
  rw [h1, Finset.sum_comm]

/-- Exact expected bit-flip distance of the Partitioned Inversion encoder equals
$D_{\mathrm{PI}}(k, b)$ for all $b \ge 1$. -/
theorem expectedDist_piEncode_eq_dPI {k b : ℕ} (hb : 1 ≤ b) :
    @expectedDist k b (piEncode hb) = dPI k b := by
  rw [expectedDist_def]
  have hdist : ∀ (x : Word (k + b)) (u : Word k),
      (hammingDist (piEncode hb x u) x : ℝ) =
        ∑ r : Fin b,
          (hammingDist (dbiEncode (piEncodedEquiv k b hb x r) (piWordEquiv k b hb u r))
            (piEncodedEquiv k b hb x r) : ℝ) := by
    intro x u
    rw [piEncode_def, hammingDist_piEncodedEquiv hb, (piEncodedEquiv k b hb).apply_symm_apply]
    push_cast
    rfl
  simp_rw [hdist]
  let eX := piEncodedEquiv k b hb
  let eU := piWordEquiv k b hb
  have hsum_reidx :
      (∑ x : Word (k + b), ∑ u : Word k, ∑ r : Fin b,
        (hammingDist (dbiEncode (eX x r) (eU u r)) (eX x r) : ℝ)) =
      ∑ X : ∀ r : Fin b, Word (piBlockLen k b r + 1),
        ∑ U : ∀ r : Fin b, Word (piBlockLen k b r),
          ∑ r : Fin b, (hammingDist (dbiEncode (X r) (U r)) (X r) : ℝ) := by
    have hU : ∀ x : Word (k + b),
        (∑ u : Word k, ∑ r : Fin b,
          (hammingDist (dbiEncode (eX x r) (eU u r)) (eX x r) : ℝ)) =
        ∑ U : ∀ r : Fin b, Word (piBlockLen k b r),
          ∑ r : Fin b, (hammingDist (dbiEncode (eX x r) (U r)) (eX x r) : ℝ) := by
      intro x
      exact Equiv.sum_comp eU (fun U ↦
        ∑ r : Fin b, (hammingDist (dbiEncode (eX x r) (U r)) (eX x r) : ℝ))
    simp_rw [hU]
    exact Equiv.sum_comp eX (fun X ↦ ∑ U : ∀ r : Fin b, Word (piBlockLen k b r),
      ∑ r : Fin b, (hammingDist (dbiEncode (X r) (U r)) (X r) : ℝ))
  have hcard1 :
      (Fintype.card (∀ r : Fin b, Word (piBlockLen k b r + 1)) : ℝ) = (2 : ℝ) ^ (k + b) := by
    have hc : Fintype.card (∀ r : Fin b, Word (piBlockLen k b r + 1)) = 2 ^ (k + b) := by
      rw [← Fintype.card_congr eX, card_word]
    exact_mod_cast hc
  have hcard2 : (Fintype.card (∀ r : Fin b, Word (piBlockLen k b r)) : ℝ) = (2 : ℝ) ^ k := by
    have hc : Fintype.card (∀ r : Fin b, Word (piBlockLen k b r)) = 2 ^ k := by
      rw [← Fintype.card_congr eU, card_word]
    exact_mod_cast hc
  rw [hsum_reidx, ← hcard1, ← hcard2, sum_swap_third, div_eq_mul_inv, Finset.sum_mul]
  have hterm :
      (∑ r : Fin b,
        (∑ X : ∀ j : Fin b, Word (piBlockLen k b j + 1),
          ∑ U : ∀ j : Fin b, Word (piBlockLen k b j),
            (hammingDist (dbiEncode (X r) (U r)) (X r) : ℝ)) *
          ((Fintype.card (∀ r : Fin b, Word (piBlockLen k b r + 1)) : ℝ) *
            (Fintype.card (∀ r : Fin b, Word (piBlockLen k b r)) : ℝ))⁻¹) =
      ∑ r : Fin b, dDBI (piBlockLen k b r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← div_eq_mul_inv]
    exact sum_pi_block_expectedDist (piBlockLen k b) r
  rw [hterm, sum_piBlock_dbi_eq_dPI hb]

/-- For $b = 1$, Partitioned Inversion reduces identically to Data Bus Inversion:
$D_{\mathrm{PI}}(k, 1) = D_{\mathrm{DBI}}(k)$. -/
theorem dPI_one (k : ℕ) : dPI k 1 = dDBI k := by
  simp [dPI_def, Nat.mod_one, Nat.div_one]

/-- Partition block sizes for the paper's benchmark example $k = 16, b = 3$ are $(6, 5, 5)$. -/
theorem piBlockLen_example_16_3 :
    piBlockLen 16 3 0 = 6 ∧ piBlockLen 16 3 1 = 5 ∧ piBlockLen 16 3 2 = 5 := by
  decide

end Papers.arxiv_2606_14203
