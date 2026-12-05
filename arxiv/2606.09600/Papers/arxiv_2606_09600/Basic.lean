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

public import Mathlib.InformationTheory.Hamming
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Data.Fintype.Pi

/-!
# Finite Hamming Spaces and Covering Predicates

Formalizes Section 2 (`sec:hamming-spaces`) and the covering predicates of Section 3
(`subsec:codes-as-subsets`, `subsec:set-and-finset-covers`, `subsec:elementary-ball-lemmas`,
`subsec:cover-radius-monotonicity`, `subsec:full-space-covers`) of
Andreas Florath, *Formal Foundations and Proof-Carrying Certificates for q-ary Covering Codes
in Lean 4* (`arXiv:2606.09600v1`).

## Main declarations
* `Papers.arxiv_2606_09600.Word`, `Papers.arxiv_2606_09600.QaryWord`,
  `Papers.arxiv_2606_09600.dist`, `Papers.arxiv_2606_09600.ball`,
  `Papers.arxiv_2606_09600.ballFinset`, `Papers.arxiv_2606_09600.shellFinset`.
* `Papers.arxiv_2606_09600.Covers`, `Papers.arxiv_2606_09600.CoversFinset`,
  `Papers.arxiv_2606_09600.coversFinset_iff_coe`,
  `Papers.arxiv_2606_09600.coversFinset_iff_coveringRadius_le`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 2,
  Section 3,
  Section 4.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

universe u v

/-- A dependent word over coordinate type `ι` and coordinate alphabets `β : ι → Type v`. -/
abbrev Word (ι : Type u) (β : ι → Type v) : Type (max u v) :=
  (i : ι) → β i

/-- A `q`-ary word of length `n`, i.e., `Fin n → Fin q`. -/
abbrev QaryWord (q n : ℕ) : Type :=
  Fin n → Fin q

section HammingDistance

variable {ι : Type u} [Fintype ι] {β : ι → Type v} [∀ i, DecidableEq (β i)]

/-- Hamming distance between two words `x, y : Word ι β`, reusing Mathlib's `hammingDist`. -/
def dist (x y : Word ι β) : ℕ :=
  hammingDist x y

/-- Definitional expansion of `dist`. -/
theorem dist_def (x y : Word ι β) : dist x y = hammingDist x y := by rfl

/-- Characterization of `dist` as the cardinality of differing coordinates. -/
theorem dist_eq_card_filter (x y : Word ι β) :
    dist x y = (Finset.univ.filter fun i ↦ x i ≠ y i).card := by rfl

/-- Zero self-distance: `dist x x = 0`. -/
@[simp, grind =]
theorem dist_self (x : Word ι β) : dist x x = 0 :=
  hammingDist_self x

/-- Symmetry of Hamming distance: `dist x y = dist y x`. -/
theorem dist_comm (x y : Word ι β) : dist x y = dist y x :=
  hammingDist_comm x y

/-- Triangle inequality for Hamming distance. -/
theorem dist_triangle (x y z : Word ι β) : dist x z ≤ dist x y + dist y z :=
  hammingDist_triangle x y z

/-- Upper bound on Hamming distance by the number of coordinates. -/
theorem dist_le_card (x y : Word ι β) : dist x y ≤ Fintype.card ι :=
  hammingDist_le_card_fintype

/-- Zero-distance characterization: `dist x y = 0 ↔ x = y`. -/
@[simp, grind =]
theorem dist_eq_zero_iff (x y : Word ι β) : dist x y = 0 ↔ x = y :=
  hammingDist_eq_zero

/-- Strict positivity characterization: `0 < dist x y ↔ x ≠ y`. -/
theorem dist_pos_iff (x y : Word ι β) : 0 < dist x y ↔ x ≠ y :=
  hammingDist_pos

/-- Upper bound on `q`-ary Hamming distance by length `n`. -/
theorem qary_dist_le {q n : ℕ} (x y : QaryWord q n) : dist x y ≤ n := by
  simpa [Fintype.card_fin] using dist_le_card x y

end HammingDistance

section BallsAndShells

variable {ι : Type u} [Fintype ι] {β : ι → Type v} [∀ i, DecidableEq (β i)]

/-- Set-valued closed Hamming ball of radius `r` centered at `c`. -/
def ball (c : Word ι β) (r : ℕ) : Set (Word ι β) :=
  {x : Word ι β | dist x c ≤ r}

/-- Definitional expansion of `ball`. -/
theorem ball_def (c : Word ι β) (r : ℕ) : ball c r = {x : Word ι β | dist x c ≤ r} := by rfl

/-- Membership characterization for `ball`. -/
@[simp, grind =]
theorem mem_ball_iff {c x : Word ι β} {r : ℕ} : x ∈ ball c r ↔ dist x c ≤ r := by
  rw [ball_def]; rfl

/-- Every center belongs to every closed ball around itself. -/
theorem center_mem_ball (c : Word ι β) (r : ℕ) : c ∈ ball c r := by
  simp

/-- Radius-zero closed ball is a singleton. -/
@[simp]
theorem ball_zero (c : Word ι β) : ball c 0 = {c} := by
  ext x
  simp

/-- Balls are monotone in the radius. -/
theorem ball_subset_ball_of_le (c : Word ι β) {r s : ℕ} (hrs : r ≤ s) :
    ball c r ⊆ ball c s := fun _ hx ↦
  le_trans (mem_ball_iff.mp hx) hrs

/-- Any ball of radius at least `Fintype.card ι` equals `Set.univ`. -/
theorem ball_eq_univ_of_le (c : Word ι β) {r : ℕ} (hr : Fintype.card ι ≤ r) :
    ball c r = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ mem_ball_iff.mpr ((dist_le_card x c).trans hr)

section FiniteAlphabets

variable [DecidableEq ι] [∀ i, Fintype (β i)]

/-- Finset-valued closed Hamming ball of radius `r` centered at `c`. -/
def ballFinset (c : Word ι β) (r : ℕ) : Finset (Word ι β) :=
  Finset.univ.filter fun x ↦ dist x c ≤ r

/-- Definitional expansion of `ballFinset`. -/
theorem ballFinset_def (c : Word ι β) (r : ℕ) :
    ballFinset c r = Finset.univ.filter fun x ↦ dist x c ≤ r := by rfl

/-- Membership characterization for `ballFinset`. -/
@[simp, grind =]
theorem mem_ballFinset_iff {c x : Word ι β} {r : ℕ} :
    x ∈ ballFinset c r ↔ dist x c ≤ r := by
  rw [ballFinset_def]
  simp

/-- Coercion of `ballFinset c r` to `Set` agrees with `ball c r`. -/
@[simp]
theorem coe_ballFinset (c : Word ι β) (r : ℕ) : (ballFinset c r : Set (Word ι β)) = ball c r := by
  ext x
  simp

/-- Radius-zero finset ball is the singleton `{c}`. -/
@[simp]
theorem ballFinset_zero (c : Word ι β) : ballFinset c 0 = {c} := by
  ext x
  simp

/-- Every center belongs to its finset ball. -/
theorem center_mem_ballFinset (c : Word ι β) (r : ℕ) : c ∈ ballFinset c r := by
  simp

/-- Finset balls are monotone in the radius. -/
theorem ballFinset_subset_ballFinset_of_le (c : Word ι β) {r s : ℕ} (hrs : r ≤ s) :
    ballFinset c r ⊆ ballFinset c s := fun _ hx ↦
  mem_ballFinset_iff.mpr ((mem_ballFinset_iff.mp hx).trans hrs)

/-- Finset ball of radius at least `Fintype.card ι` equals `Finset.univ`. -/
theorem ballFinset_eq_univ_of_le (c : Word ι β) {r : ℕ}
    (hr : Fintype.card ι ≤ r) : ballFinset c r = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun x ↦ mem_ballFinset_iff.mpr ((dist_le_card x c).trans hr)

/-- Bridge between `ballFinset` for uniform alphabets and `TauCeti.hammingBall`. -/
theorem ballFinset_eq_tauCeti_hammingBall {α : Type v} [Fintype α] [DecidableEq α]
    (c : ι → α) (r : ℕ) : ballFinset c r = TauCeti.hammingBall c r := by
  ext x
  rw [mem_ballFinset_iff, TauCeti.mem_hammingBall, dist_def, hammingDist_comm]

/-- Exact-distance Hamming shell of radius `i` centered at `c`. -/
def shellFinset (c : Word ι β) (i : ℕ) : Finset (Word ι β) :=
  Finset.univ.filter fun x ↦ dist x c = i

/-- Definitional expansion of `shellFinset`. -/
theorem shellFinset_def (c : Word ι β) (i : ℕ) :
    shellFinset c i = Finset.univ.filter fun x ↦ dist x c = i := by rfl

/-- Membership characterization for `shellFinset`. -/
@[simp, grind =]
theorem mem_shellFinset_iff {c x : Word ι β} {i : ℕ} :
    x ∈ shellFinset c i ↔ dist x c = i := by
  rw [shellFinset_def]
  simp

/-- Bridge between `shellFinset` for uniform alphabets and `TauCeti.hammingSphere`. -/
theorem shellFinset_eq_tauCeti_hammingSphere {α : Type v} [Fintype α] [DecidableEq α]
    (c : ι → α) (i : ℕ) : shellFinset c i = TauCeti.hammingSphere c i := by
  ext x
  rw [mem_shellFinset_iff, TauCeti.mem_hammingSphere, dist_def, hammingDist_comm]

/-- Distinct exact-distance shells around `c` are pairwise disjoint. -/
theorem pairwiseDisjoint_shellFinset (c : Word ι β) (s : Set ℕ) :
    s.PairwiseDisjoint (shellFinset c) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((mem_shellFinset_iff.mp hx₁).symm.trans (mem_shellFinset_iff.mp hx₂))

/-- Closed Hamming ball decomposes into exact-distance shells up to `min r (Fintype.card ι)`. -/
theorem ballFinset_eq_biUnion_shellFinset (c : Word ι β) (r : ℕ) :
    ballFinset c r = (Finset.range (min r (Fintype.card ι) + 1)).biUnion (shellFinset c) := by
  ext x
  simp only [mem_ballFinset_iff, Finset.mem_biUnion, Finset.mem_range, mem_shellFinset_iff]
  constructor
  · intro hx
    exact ⟨dist x c, Nat.lt_succ_of_le (le_min hx (dist_le_card x c)), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact le_trans (Nat.lt_succ_iff.mp hi) (min_le_left r (Fintype.card ι))

end FiniteAlphabets

end BallsAndShells

section Cardinalities

/-- Cardinality of a finite dependent word space is the product of alphabet cardinalities. -/
theorem word_card {ι : Type u} [Fintype ι] [DecidableEq ι] {β : ι → Type v}
    [∀ i, Fintype (β i)] : Fintype.card (Word ι β) = ∏ i : ι, Fintype.card (β i) :=
  Fintype.card_pi

/-- Cardinality of the `q`-ary length-`n` Hamming space is `q ^ n` (with `0 ^ 0 = 1`). -/
theorem qaryWord_card (q n : ℕ) : Fintype.card (QaryWord q n) = q ^ n := by
  simp [QaryWord, Fintype.card_pi, Fintype.card_fin]

/-- A `q`-ary word space of length `n` is nonempty iff `0 < q ∨ n = 0`. -/
theorem qaryWord_nonempty_iff (q n : ℕ) : Nonempty (QaryWord q n) ↔ 0 < q ∨ n = 0 := by
  constructor
  · intro ⟨x⟩
    by_cases hn : n = 0
    · exact Or.inr hn
    · left
      exact Fin.pos (x ⟨0, Nat.pos_of_ne_zero hn⟩)
  · rintro (hq | rfl)
    · exact ⟨fun _ ↦ ⟨0, hq⟩⟩
    · exact ⟨Fin.elim0⟩

/-- A `q`-ary word space of length `n` is empty iff `q = 0 ∧ 0 < n`. -/
theorem qaryWord_isEmpty_iff (q n : ℕ) : IsEmpty (QaryWord q n) ↔ q = 0 ∧ 0 < n := by
  rw [← not_nonempty_iff, qaryWord_nonempty_iff]
  omega

end Cardinalities

section CoveringPredicates

variable {ι : Type u} [Fintype ι] {β : ι → Type v} [∀ i, DecidableEq (β i)]

/-- Set-valued covering predicate: every word lies within Hamming distance `r` of some `c ∈ C`. -/
def Covers (C : Set (Word ι β)) (r : ℕ) : Prop :=
  ∀ x : Word ι β, ∃ c ∈ C, dist x c ≤ r

/-- Definitional expansion of `Covers`. -/
theorem covers_def (C : Set (Word ι β)) (r : ℕ) :
    Covers C r = ∀ x : Word ι β, ∃ c ∈ C, dist x c ≤ r := by rfl

/-- Union-of-balls equivalence for `Covers`. -/
theorem covers_iff_iUnion_ball (C : Set (Word ι β)) (r : ℕ) :
    Covers C r ↔ (⋃ c ∈ C, ball c r) = Set.univ := by
  rw [covers_def, Set.eq_univ_iff_forall]
  simp

/-- Monotonicity of `Covers` in the code `C`. -/
theorem covers_mono_code {C D : Set (Word ι β)} {r : ℕ} (hCD : C ⊆ D) (hC : Covers C r) :
    Covers D r := fun x ↦
  let ⟨c, hc, hdist⟩ := hC x
  ⟨c, hCD hc, hdist⟩

/-- Monotonicity of `Covers` in the radius `r`. -/
theorem covers_mono_radius {C : Set (Word ι β)} {r s : ℕ} (hrs : r ≤ s) (hC : Covers C r) :
    Covers C s := fun x ↦
  let ⟨c, hc, hdist⟩ := hC x
  ⟨c, hc, le_trans hdist hrs⟩

/-- Finset-valued covering predicate: every word lies within distance `r` of some `c ∈ C`. -/
def CoversFinset (C : Finset (Word ι β)) (r : ℕ) : Prop :=
  ∀ x : Word ι β, ∃ c ∈ C, dist x c ≤ r

/-- Definitional expansion of `CoversFinset`. -/
theorem coversFinset_def (C : Finset (Word ι β)) (r : ℕ) :
    CoversFinset C r = ∀ x : Word ι β, ∃ c ∈ C, dist x c ≤ r := by rfl

/-- Equivalence between `CoversFinset C r` and `Covers (C : Set (Word ι β)) r`. -/
@[simp, grind =]
theorem coversFinset_iff_coe (C : Finset (Word ι β)) (r : ℕ) :
    CoversFinset C r ↔ Covers (C : Set (Word ι β)) r := by
  rw [coversFinset_def, covers_def]
  simp only [Finset.mem_coe]

/-- Monotonicity of `CoversFinset` in the code `C`. -/
theorem coversFinset_mono_code {C D : Finset (Word ι β)} {r : ℕ} (hCD : C ⊆ D)
    (hC : CoversFinset C r) : CoversFinset D r :=
  covers_mono_code hCD hC

/-- Monotonicity of `CoversFinset` in the radius `r`. -/
theorem coversFinset_mono_radius {C : Finset (Word ι β)} {r s : ℕ} (hrs : r ≤ s)
    (hC : CoversFinset C r) : CoversFinset C s :=
  covers_mono_radius hrs hC

/-- The full ambient space `Finset.univ` covers at every radius `r`. -/
theorem coversFinset_univ [DecidableEq ι] [∀ i, Fintype (β i)] (r : ℕ) :
    CoversFinset (Finset.univ : Finset (Word ι β)) r := fun x ↦
  ⟨x, Finset.mem_univ x, by simp⟩

/-- Bridge between `Covers` on uniform alphabets and `TauCeti.coveringRadius ≤ r`. -/
theorem covers_iff_coveringRadius_le {α : Type v} [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} (hC : C.Nonempty) (r : ℕ) :
    Covers C r ↔ TauCeti.coveringRadius C ≤ r := by
  rw [TauCeti.coveringRadius_le_iff hC, covers_def]
  constructor
  · intro h y
    obtain ⟨c, hc, hd⟩ := h y
    exact ⟨c, hc, TauCeti.mem_hammingBall.mpr (by simpa [dist_def, hammingDist_comm] using hd)⟩
  · intro h y
    obtain ⟨c, hc, hy⟩ := h y
    exact ⟨c, hc, by simpa [dist_def, hammingDist_comm] using TauCeti.mem_hammingBall.mp hy⟩

/-- Bridge between `CoversFinset` on uniform alphabets and `TauCeti.coveringRadius ≤ r`. -/
theorem coversFinset_iff_coveringRadius_le {α : Type v} [Fintype α] [DecidableEq α]
    {C : Finset (ι → α)} (hC : C.Nonempty) (r : ℕ) :
    CoversFinset C r ↔ TauCeti.coveringRadius (C : Set (ι → α)) ≤ r :=
  (coversFinset_iff_coe C r).trans (covers_iff_coveringRadius_le hC r)

end CoveringPredicates

end Papers.arxiv_2606_09600
