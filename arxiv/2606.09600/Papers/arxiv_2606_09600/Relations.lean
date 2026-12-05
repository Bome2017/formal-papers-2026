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

public import Papers.arxiv_2606_09600.SmallCases
public import Papers.arxiv_2606_09600.SphereBound
public import Papers.arxiv_2606_09600.Product
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Neighbor Relations for q-ary Covering-Code Certificates

Formalizes the numerical parameter-transport relations (rows 1--7 of Table 2) from Section 7 of
Andreas
Florath, *Formal Foundations and Proof-Carrying Certificates for q-ary Covering Codes in Lean 4*
(`arXiv:2606.09600v1`), proved under standard Lean axioms.

## Main declarations
* Radius monotonicity: `Papers.arxiv_2606_09600.upper_radius_mono`,
  `Papers.arxiv_2606_09600.lower_radius_back`.
* Puncturing: `Papers.arxiv_2606_09600.punctureWord`,
  `Papers.arxiv_2606_09600.dist_punctureWord_le`,
  `Papers.arxiv_2606_09600.upper_puncture`,
  `Papers.arxiv_2606_09600.lower_length_back`,
  `Papers.arxiv_2606_09600.upper_puncture_add`,
  `Papers.arxiv_2606_09600.lower_length_back_add`.
* Free and dummy lengthening: `Papers.arxiv_2606_09600.upper_lengthen_free`,
  `Papers.arxiv_2606_09600.lower_lengthen_free`,
  `Papers.arxiv_2606_09600.upper_lengthen_dummy`,
  `Papers.arxiv_2606_09600.lower_lengthen_dummy`.
* Alphabet projection and expansion: `Papers.arxiv_2606_09600.upper_alphabet_project`,
  `Papers.arxiv_2606_09600.lower_alphabet_project`,
  `Papers.arxiv_2606_09600.upper_alphabet_expand`,
  `Papers.arxiv_2606_09600.lower_alphabet_expand`.
* Direct and repeated products: `Papers.arxiv_2606_09600.upper_direct_product`,
  `Papers.arxiv_2606_09600.upper_repeated_product`.
* Block grouping and ungrouping: `Papers.arxiv_2606_09600.qaryBlockEquiv`,
  `Papers.arxiv_2606_09600.upper_block_group`,
  `Papers.arxiv_2606_09600.lower_block_group`,
  `Papers.arxiv_2606_09600.upper_block_ungroup`,
  `Papers.arxiv_2606_09600.lower_block_ungroup`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 7,
  Table 2 rows 1--7, Appendix A,
  Appendix B.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

section RadiusMonotonicity

/-- Radius monotonicity for upper-bound certificates: enlarging the radius preserves `QaryKUpper`.
-/
theorem upper_radius_mono {q n r s U : ℕ} (hrs : r ≤ s) (h : QaryKUpper q n r U) :
    QaryKUpper q n s U :=
  QaryKUpper.mono_radius hrs h

/-- Radius monotonicity for lower-bound certificates: decreasing the radius preserves `QaryKLower`.
-/
theorem lower_radius_back {q n r s L : ℕ} (hrs : r ≤ s) (h : QaryKLower q n s L) :
    QaryKLower q n r L :=
  QaryKLower.anti_radius hrs h

/-- Additive form of radius monotonicity for upper-bound certificates. -/
theorem upper_radius_add {q n r s U : ℕ} (h : QaryKUpper q n r U) :
    QaryKUpper q n (r + s) U :=
  upper_radius_mono (Nat.le_add_right r s) h

/-- Additive form of backward radius monotonicity for lower-bound certificates. -/
theorem lower_radius_back_add {q n r s L : ℕ} (h : QaryKLower q n (r + s) L) :
    QaryKLower q n r L :=
  lower_radius_back (Nat.le_add_right r s) h

end RadiusMonotonicity

section Puncturing

/-- Puncture a `q`-ary word of length `n` to length `n - t` by retaining its prefix of indices
`< n - t`. -/
def punctureWord {q n t : ℕ} (x : QaryWord q n) : QaryWord q (n - t) :=
  fun i ↦ x ⟨i.1, by omega⟩

/-- Definitional expansion of `punctureWord`. -/
theorem punctureWord_def {q n t : ℕ} (x : QaryWord q n) :
    punctureWord (t := t) x = fun i ↦ x ⟨i.1, by omega⟩ := by
  rfl

/-- Coordinate evaluation of `punctureWord`. -/
@[simp, grind =]
theorem punctureWord_apply {q n t : ℕ} (x : QaryWord q n) (i : Fin (n - t)) :
    punctureWord (t := t) x i = x ⟨i.1, by omega⟩ := by
  rfl

/-- Puncturing does not increase Hamming distance. -/
theorem dist_punctureWord_le {q n t : ℕ} (x y : QaryWord q n) :
    dist (punctureWord (t := t) x) (punctureWord (t := t) y) ≤ dist x y := by
  rw [dist_eq_card_filter, dist_eq_card_filter]
  refine Finset.card_le_card_of_injOn (Fin.castLE (Nat.sub_le n t)) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i _ j _ hij
    exact Fin.castLE_injective (Nat.sub_le n t) hij

/-- Whenever `QaryWord q n` is nonempty or `t < n` (in which case `QaryWord q (n - t)` is empty if
`q = 0`), every punctured word `y : QaryWord q (n - t)` lifts to some `x : QaryWord q n`. -/
theorem exists_punctureWord_eq {q n t : ℕ} (hq : 0 < q ∨ n = 0 ∨ t < n)
    (y : QaryWord q (n - t)) :
    ∃ x : QaryWord q n, punctureWord (t := t) x = y := by
  rcases hq with hqpos | rfl | htn
  · refine ⟨fun j ↦ if hj : j.1 < n - t then y ⟨j.1, hj⟩ else ⟨0, hqpos⟩, ?_⟩
    ext i
    simp [i.isLt]
  · refine ⟨Fin.elim0, ?_⟩
    ext i
    have hlt : i.1 < 0 := by have := i.isLt; omega
    exact (Nat.not_lt_zero _ hlt).elim
  · let a : Fin q := y ⟨0, Nat.sub_pos_of_lt htn⟩
    refine ⟨fun j ↦ if hj : j.1 < n - t then y ⟨j.1, hj⟩ else a, ?_⟩
    ext i
    simp [i.isLt]

/-- Puncturing preserves the finite-code covering property whenever `0 < q ∨ n = 0 ∨ t < n`. -/
theorem coversFinset_puncture {q n t r : ℕ} (hq : 0 < q ∨ n = 0 ∨ t < n)
    {C : Finset (QaryWord q n)} (hC : CoversFinset C r) :
    CoversFinset (C.image (punctureWord (t := t))) r := by
  rw [coversFinset_def] at hC ⊢
  intro y
  obtain ⟨x, rfl⟩ := exists_punctureWord_eq hq y
  obtain ⟨c, hc, hdist⟩ := hC x
  refine ⟨punctureWord (t := t) c, Finset.mem_image_of_mem _ hc, ?_⟩
  exact (dist_punctureWord_le x c).trans hdist

/-- Puncturing upper-bound rule: `K_q(n, r) ≤ U` implies `K_q(n - t, r) ≤ U` whenever
`0 < q ∨ n = 0 ∨ t < n`. -/
theorem upper_puncture {q n t r U : ℕ} (hq : 0 < q ∨ n = 0 ∨ t < n)
    (h : QaryKUpper q n r U) : QaryKUpper q (n - t) r U := by
  rw [qaryKUpper_def] at h ⊢
  obtain ⟨C, hcard, hcov⟩ := h
  exact ⟨C.image (punctureWord (t := t)), Finset.card_image_le.trans hcard,
    coversFinset_puncture hq hcov⟩

/-- Puncturing lower-bound converse: `K_q(n - t, r) ≥ L` implies `K_q(n, r) ≥ L` whenever
`0 < q ∨ n = 0 ∨ t < n`. -/
theorem lower_length_back {q n t r L : ℕ} (hq : 0 < q ∨ n = 0 ∨ t < n)
    (h : QaryKLower q (n - t) r L) : QaryKLower q n r L := by
  rw [qaryKLower_def] at h ⊢
  intro C hcov
  exact (h (C.image (punctureWord (t := t))) (coversFinset_puncture hq hcov)).trans
    Finset.card_image_le

/-- Additive puncturing upper-bound rule: `K_q(n + t, r) ≤ U` implies `K_q(n, r) ≤ U` whenever
`0 < q ∨ t = 0 ∨ 0 < n`. -/
theorem upper_puncture_add {q n t r U : ℕ} (hq : 0 < q ∨ t = 0 ∨ 0 < n)
    (h : QaryKUpper q (n + t) r U) : QaryKUpper q n r U := by
  have hq' : 0 < q ∨ n + t = 0 ∨ t < n + t := by omega
  simpa [Nat.add_sub_cancel] using upper_puncture hq' h

/-- Additive lengthening lower-bound rule: `K_q(n, r) ≥ L` implies `K_q(n + t, r) ≥ L` whenever
`0 < q ∨ t = 0 ∨ 0 < n`. -/
theorem lower_length_back_add {q n t r L : ℕ} (hq : 0 < q ∨ t = 0 ∨ 0 < n)
    (h : QaryKLower q n r L) : QaryKLower q (n + t) r L := by
  have hq' : 0 < q ∨ n + t = 0 ∨ t < n + t := by omega
  have h' : QaryKLower q ((n + t) - t) r L := by simpa [Nat.add_sub_cancel] using h
  exact lower_length_back hq' h'

end Puncturing

section FreeLengthening

/-- Free lengthening upper-bound rule: `K_q(n, r) ≤ U` implies `K_q(n + t, r) ≤ q ^ t * U`. -/
theorem upper_lengthen_free {q n t r U : ℕ} (h : QaryKUpper q n r U) :
    QaryKUpper q (n + t) r (q ^ t * U) := by
  simpa [Nat.mul_comm] using qaryProduct_upper h (trivialUpper_valid q t 0)

/-- Free lengthening lower-bound converse: `K_q(n + t, r) ≥ L` implies
`K_q(n, r) ≥ natCeilDiv L (q ^ t)`. -/
theorem lower_lengthen_free {q n t r L : ℕ} (h : QaryKLower q (n + t) r L) :
    QaryKLower q n r (natCeilDiv L (q ^ t)) := by
  rw [qaryKLower_def] at h ⊢
  intro C hcov
  rcases Nat.eq_zero_or_pos (q ^ t) with hpow | hpow
  · rw [hpow, natCeilDiv_zero]
    exact Nat.zero_le _
  · have hprod : CoversFinset (qaryProductCode C (Finset.univ : Finset (QaryWord q t))) r := by
      simpa using qaryProductCode_covers C (Finset.univ : Finset (QaryWord q t))
        hcov (coversFinset_univ 0)
    have hL : L ≤ C.card * q ^ t := by
      simpa [card_qaryProductCode, qaryWord_card] using h _ hprod
    exact natCeilDiv_le_of_le_mul hpow hL

end FreeLengthening

section DummyLengthening

/-- Dummy lengthening upper-bound rule: `K_q(n, r) ≤ U` implies `K_q(n + t, r + t) ≤ U`. -/
theorem upper_lengthen_dummy {q n t r U : ℕ} (h : QaryKUpper q n r U) :
    QaryKUpper q (n + t) (r + t) U := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa using h
    · exact (qaryKSpec_empty_space (by omega : 0 < n + t) (r + t)).toUpper.mono_card
        (Nat.zero_le U)
  · simpa using qaryProduct_upper h (largeRadiusUpper_valid (Or.inl hq) (le_refl t))

/-- Dummy lengthening lower-bound converse: `K_q(n + t, r + t) ≥ L` implies `K_q(n, r) ≥ L`. -/
theorem lower_lengthen_dummy {q n t r L : ℕ} (h : QaryKLower q (n + t) (r + t) L) :
    QaryKLower q n r L := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa using h
    · have hL : L ≤ 0 :=
        qaryKLower_le_qaryKUpper h (qaryKSpec_empty_space (by omega : 0 < n + t) (r + t)).toUpper
      rw [qaryKLower_def]
      intro C _
      exact hL.trans (Nat.zero_le _)
  · rw [qaryKLower_def] at h ⊢
    intro C hcov
    let P : Finset (QaryWord q t) := {constQaryWord q t ⟨0, hq⟩}
    have hP : CoversFinset P t := by
      simpa [P, Fintype.card_fin] using singleton_coversFinset (constQaryWord q t ⟨0, hq⟩)
    have hprod : CoversFinset (qaryProductCode C P) (r + t) :=
      qaryProductCode_covers C P hcov hP
    simpa [P] using h (qaryProductCode C P) hprod

end DummyLengthening

section AlphabetTransforms

private lemma dist_comp_le {ι : Type*} [Fintype ι] {α β : Type*}
    [DecidableEq α] [DecidableEq β] (f : α → β) (x y : ι → α) :
    dist (fun i ↦ f (x i)) (fun i ↦ f (y i)) ≤ dist x y := by
  rw [dist_eq_card_filter, dist_eq_card_filter]
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun hxy ↦ hi (congrArg f hxy)

private lemma coversFinset_image_of_rightInv {ι : Type*} [Fintype ι] {α β : Type*}
    [DecidableEq α] [DecidableEq β] (f : α → β) (g : β → α) (hfg : ∀ b, f (g b) = b)
    {C : Finset (ι → α)} {r : ℕ} (hC : CoversFinset C r) :
    CoversFinset (C.image fun c i ↦ f (c i)) r := by
  rw [coversFinset_def] at hC ⊢
  intro y
  let x : ι → α := fun i ↦ g (y i)
  obtain ⟨c, hc, hdist⟩ := hC x
  refine ⟨fun i ↦ f (c i), Finset.mem_image_of_mem _ hc, ?_⟩
  have hy : y = fun i ↦ f (x i) := by
    ext i
    exact (hfg (y i)).symm
  rw [hy]
  exact (dist_comp_le f x c).trans hdist

private def projSym {a q : ℕ} (ha : 0 < a) (x : Fin q) : Fin a :=
  if h : x.1 < a then ⟨x.1, h⟩ else ⟨0, ha⟩

private lemma projSym_castLE {a q : ℕ} (ha : 0 < a) (haq : a ≤ q) (y : Fin a) :
    projSym ha (Fin.castLE haq y) = y := by
  simp [projSym]

/-- Alphabet projection upper-bound rule: if `a ≤ q`, then `K_q(n, r) ≤ U` implies
`K_a(n, r) ≤ U`. -/
theorem upper_alphabet_project {a q n r U : ℕ} (haq : a ≤ q) (h : QaryKUpper q n r U) :
    QaryKUpper a n r U := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1U : 1 ≤ U := qaryKLower_le_qaryKUpper (largeRadiusLower_valid (Or.inr rfl)) h
      exact (largeRadiusUpper_valid (Or.inr rfl) (Nat.zero_le r)).mono_card h1U
    · exact (qaryKSpec_empty_space hn r).toUpper.mono_card (Nat.zero_le U)
  · rw [qaryKUpper_def] at h ⊢
    obtain ⟨C, hcard, hcov⟩ := h
    exact ⟨C.image fun c i ↦ projSym ha (c i), Finset.card_image_le.trans hcard,
      coversFinset_image_of_rightInv (projSym ha) (Fin.castLE haq) (projSym_castLE ha haq) hcov⟩

/-- Alphabet projection lower-bound converse: if `a ≤ q`, then `K_a(n, r) ≥ L` implies
`K_q(n, r) ≥ L`. -/
theorem lower_alphabet_project {a q n r L : ℕ} (haq : a ≤ q) (h : QaryKLower a n r L) :
    QaryKLower q n r L := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hL1 : L ≤ 1 := qaryKLower_le_qaryKUpper h (qaryKSpec_length_zero 0 r).toUpper
      exact (largeRadiusLower_valid (Or.inr rfl)).anti_card hL1
    · have hL0 : L ≤ 0 := qaryKLower_le_qaryKUpper h (qaryKSpec_empty_space hn r).toUpper
      exact (zeroLower_valid q n r).anti_card hL0
  · rw [qaryKLower_def] at h ⊢
    intro C hcov
    have hcov' : CoversFinset (C.image fun c i ↦ projSym ha (c i)) r :=
      coversFinset_image_of_rightInv (projSym ha) (Fin.castLE haq) (projSym_castLE ha haq) hcov
    exact (h _ hcov').trans Finset.card_image_le

private def expandSym {q s Q : ℕ} (hQpos : 0 < Q) (a : Fin q) (b : Fin s) : Fin Q :=
  if hlt : a.1 * s + b.1 < Q then ⟨a.1 * s + b.1, hlt⟩ else ⟨0, hQpos⟩

private lemma pos_left_of_pos_le_mul {Q s q : ℕ} (hQpos : 0 < Q) (hQ : Q ≤ s * q) : 0 < s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp at hQ; omega
  · exact hs

private lemma div_lt_of_lt_le_mul {y Q s q : ℕ} (hy : y < Q) (hQ : Q ≤ s * q) : y / s < q :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_le hy (Nat.mul_comm s q ▸ hQ))

private lemma expandSym_div_mod {q s Q : ℕ} (hQpos : 0 < Q) (hQ : Q ≤ s * q) (y : Fin Q) :
    expandSym hQpos ⟨y.1 / s, div_lt_of_lt_le_mul y.isLt hQ⟩
      ⟨y.1 % s, Nat.mod_lt _ (pos_left_of_pos_le_mul hQpos hQ)⟩ = y := by
  ext
  simp [expandSym, Nat.div_add_mod']

private lemma coversFinset_expand {q s Q n r : ℕ} (hQpos : 0 < Q) (hQ : Q ≤ s * q)
    {C : Finset (QaryWord q n)} (hC : CoversFinset C r) :
    CoversFinset
      ((C ×ˢ (Finset.univ : Finset (Fin n → Fin s))).image
        fun p i ↦ expandSym hQpos (p.1 i) (p.2 i)) r := by
  have hs : 0 < s := pos_left_of_pos_le_mul hQpos hQ
  rw [coversFinset_def] at hC ⊢
  intro y
  let x : QaryWord q n := fun i ↦ ⟨(y i).1 / s, div_lt_of_lt_le_mul (y i).isLt hQ⟩
  let τ : Fin n → Fin s := fun i ↦ ⟨(y i).1 % s, Nat.mod_lt _ hs⟩
  obtain ⟨c, hc, hdist⟩ := hC x
  refine ⟨fun i ↦ expandSym hQpos (c i) (τ i), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨(c, τ), Finset.mem_product.mpr ⟨hc, Finset.mem_univ τ⟩, rfl⟩
  · have hy : y = fun i ↦ expandSym hQpos (x i) (τ i) := by
      funext i
      exact (expandSym_div_mod hQpos hQ (y i)).symm
    calc
      dist y (fun i ↦ expandSym hQpos (c i) (τ i))
          = dist (fun i ↦ expandSym hQpos (x i) (τ i))
              (fun i ↦ expandSym hQpos (c i) (τ i)) := by rw [← hy]
      _ ≤ dist x c := by
        rw [dist_eq_card_filter, dist_eq_card_filter]
        refine Finset.card_le_card ?_
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact fun hxc ↦ hi (by simp [hxc])
      _ ≤ r := hdist

/-- Alphabet expansion upper-bound rule: if `Q ≤ s * q`, then `K_q(n, r) ≤ U` implies
`K_Q(n, r) ≤ s ^ n * U`. -/
theorem upper_alphabet_expand {q s Q n r U : ℕ} (hQ : Q ≤ s * q) (h : QaryKUpper q n r U) :
    QaryKUpper Q n r (s ^ n * U) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQpos
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1U : 1 ≤ U := qaryKLower_le_qaryKUpper (largeRadiusLower_valid (Or.inr rfl)) h
      simpa using (largeRadiusUpper_valid (Or.inr rfl) (Nat.zero_le r)).mono_card h1U
    · exact (qaryKSpec_empty_space hn r).toUpper.mono_card (Nat.zero_le _)
  · rw [qaryKUpper_def] at h ⊢
    obtain ⟨C, hcard, hcov⟩ := h
    let S : Finset (Fin n → Fin s) := Finset.univ
    refine ⟨(C ×ˢ S).image fun p i ↦ expandSym hQpos (p.1 i) (p.2 i), ?_,
      coversFinset_expand hQpos hQ hcov⟩
    calc
      ((C ×ˢ S).image fun p i ↦ expandSym hQpos (p.1 i) (p.2 i)).card
          ≤ (C ×ˢ S).card := Finset.card_image_le
      _ = C.card * s ^ n := by simp [S, Fintype.card_pi, Fintype.card_fin]
      _ = s ^ n * C.card := Nat.mul_comm _ _
      _ ≤ s ^ n * U := Nat.mul_le_mul_left _ hcard

/-- Alphabet expansion lower-bound converse: if `Q ≤ s * q`, then `K_Q(n, r) ≥ L` implies
`K_q(n, r) ≥ natCeilDiv L (s ^ n)`. -/
theorem lower_alphabet_expand {q s Q n r L : ℕ} (hQ : Q ≤ s * q) (h : QaryKLower Q n r L) :
    QaryKLower q n r (natCeilDiv L (s ^ n)) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQpos
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hL1 : L ≤ 1 := qaryKLower_le_qaryKUpper h (qaryKSpec_length_zero 0 r).toUpper
      simpa using (largeRadiusLower_valid (Or.inr rfl)).anti_card hL1
    · have hL0 : L ≤ 0 := qaryKLower_le_qaryKUpper h (qaryKSpec_empty_space hn r).toUpper
      have hdiv : natCeilDiv L (s ^ n) = 0 := by
        have hL : L = 0 := Nat.eq_zero_of_le_zero hL0
        simp [hL]
      rw [hdiv]
      exact zeroLower_valid q n r
  · have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp at hQ; omega
      · exact hs
    rw [qaryKLower_def] at h ⊢
    intro C hcov
    let S : Finset (Fin n → Fin s) := Finset.univ
    let C' : Finset (QaryWord Q n) := (C ×ˢ S).image fun p i ↦ expandSym hQpos (p.1 i) (p.2 i)
    have hcov' : CoversFinset C' r := coversFinset_expand hQpos hQ hcov
    have hL : L ≤ C.card * s ^ n := by
      calc
        L ≤ C'.card := h C' hcov'
        _ ≤ (C ×ˢ S).card := Finset.card_image_le
        _ = C.card * s ^ n := by simp [S, Fintype.card_pi, Fintype.card_fin]
    exact natCeilDiv_le_of_le_mul (pow_pos hs n) hL

end AlphabetTransforms

section DirectAndRepeatedProducts

/-- Direct-product upper-bound rule: `K_q(n₁, r₁) ≤ U₁` and `K_q(n₂, r₂) ≤ U₂` imply
`K_q(n₁ + n₂, r₁ + r₂) ≤ U₁ * U₂`. -/
theorem upper_direct_product {q n₁ n₂ r₁ r₂ U₁ U₂ : ℕ}
    (h₁ : QaryKUpper q n₁ r₁ U₁) (h₂ : QaryKUpper q n₂ r₂ U₂) :
    QaryKUpper q (n₁ + n₂) (r₁ + r₂) (U₁ * U₂) :=
  qaryProduct_upper h₁ h₂

/-- Repeated-product upper-bound rule: `K_q(n, r) ≤ U` implies `K_q(m * n, m * r) ≤ U ^ m`. -/
theorem upper_repeated_product {q n r U : ℕ} (m : ℕ) (h : QaryKUpper q n r U) :
    QaryKUpper q (m * n) (m * r) (U ^ m) := by
  induction m with
  | zero =>
    simpa using largeRadiusUpper_valid (Or.inr rfl) le_rfl
  | succ m ih =>
    simpa [Nat.succ_mul, pow_succ] using upper_direct_product ih h

end DirectAndRepeatedProducts

section BlockTransforms

/-- Computable positional equivalence between `m`-tuples over `Fin q` and `Fin (q ^ m)`. -/
def blockTupleEquiv (q : ℕ) : (m : ℕ) → (Fin m → Fin q) ≃ Fin (q ^ m)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun i ↦ Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm }
  | m + 1 =>
    (((Fin.consEquiv (fun _ ↦ Fin q)).symm).trans
      (Equiv.prodCongr (Equiv.refl (Fin q)) (blockTupleEquiv q m))).trans
      (finProdFinEquiv.trans (finCongr (pow_succ' q m).symm))

/-- Definitional expansion of `blockTupleEquiv` at `m = 0`. -/
theorem blockTupleEquiv_zero (q : ℕ) :
    blockTupleEquiv q 0 =
      { toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ ↦ Fin.elim0
        left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun i ↦
          Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm } := by
  rfl

/-- Definitional recursion step of `blockTupleEquiv` at `m + 1`. -/
theorem blockTupleEquiv_succ (q m : ℕ) :
    blockTupleEquiv q (m + 1) =
      (((Fin.consEquiv (fun _ ↦ Fin q)).symm).trans
        (Equiv.prodCongr (Equiv.refl (Fin q)) (blockTupleEquiv q m))).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' q m).symm)) := by
  simp only [blockTupleEquiv]

/-- Coordinate index equivalence pairing `n` blocks of length `m` with `Fin (m * n)`. -/
def blockIndexEquiv (m n : ℕ) : Fin n × Fin m ≃ Fin (m * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))

/-- Definitional expansion of `blockIndexEquiv`. -/
theorem blockIndexEquiv_def (m n : ℕ) :
    blockIndexEquiv m n = finProdFinEquiv.trans (finCongr (Nat.mul_comm n m)) := by
  rfl

/-- Pointwise evaluation of `blockIndexEquiv`. -/
@[simp, grind =]
theorem blockIndexEquiv_apply (m n : ℕ) (p : Fin n × Fin m) :
    blockIndexEquiv m n p = Fin.cast (Nat.mul_comm n m) (finProdFinEquiv p) := by
  rfl

/-- Equivalence grouping `m * n` `q`-ary coordinates into `n` blocks over alphabet `Fin (q ^ m)`.
-/
def qaryBlockEquiv (q m n : ℕ) : QaryWord q (m * n) ≃ QaryWord (q ^ m) n :=
  ((Equiv.arrowCongr (blockIndexEquiv m n).symm (Equiv.refl (Fin q))).trans
    (Equiv.curry (Fin n) (Fin m) (Fin q))).trans
    (Equiv.piCongrRight fun _ ↦ blockTupleEquiv q m)

/-- Definitional expansion of `qaryBlockEquiv`. -/
theorem qaryBlockEquiv_def (q m n : ℕ) :
    qaryBlockEquiv q m n =
      ((Equiv.arrowCongr (blockIndexEquiv m n).symm (Equiv.refl (Fin q))).trans
        (Equiv.curry (Fin n) (Fin m) (Fin q))).trans
        (Equiv.piCongrRight fun _ ↦ blockTupleEquiv q m) := by
  rfl

/-- Blockwise evaluation of `qaryBlockEquiv`. -/
@[simp, grind =]
theorem qaryBlockEquiv_apply (q m n : ℕ) (x : QaryWord q (m * n)) (i : Fin n) :
    qaryBlockEquiv q m n x i = blockTupleEquiv q m (fun j ↦ x (blockIndexEquiv m n (i, j))) := by
  rfl

/-- Coordinate recovery identity for `(qaryBlockEquiv q m n).symm`. -/
theorem qaryBlockEquiv_symm_apply (q m n : ℕ) (y : QaryWord (q ^ m) n)
    (i : Fin n) (j : Fin m) :
    (qaryBlockEquiv q m n).symm y (blockIndexEquiv m n (i, j)) =
      (blockTupleEquiv q m).symm (y i) j := by
  have h := congrFun (congrFun (congrArg (fun z ↦ fun a b ↦
    (blockTupleEquiv q m).symm (z a) b) ((qaryBlockEquiv q m n).apply_symm_apply y)) i) j
  simpa using h

/-- Grouping `m` coordinates into one `q ^ m`-ary symbol does not increase Hamming distance. -/
theorem dist_qaryBlockEquiv_le {q m n : ℕ} (x y : QaryWord q (m * n)) :
    dist (qaryBlockEquiv q m n x) (qaryBlockEquiv q m n y) ≤ dist x y := by
  rw [dist_eq_card_filter, dist_eq_card_filter]
  let B : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ qaryBlockEquiv q m n x i ≠ qaryBlockEquiv q m n y i
  let D : Finset (Fin (m * n)) := Finset.univ.filter fun k ↦ x k ≠ y k
  have hsub : B ⊆ D.image (fun k ↦ ((blockIndexEquiv m n).symm k).1) := by
    intro i hi
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, qaryBlockEquiv_apply] at hi
    have hfun : (fun j ↦ x (blockIndexEquiv m n (i, j))) ≠
        (fun j ↦ y (blockIndexEquiv m n (i, j))) := fun heq ↦ hi (congrArg _ heq)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hfun
    refine Finset.mem_image.mpr ⟨blockIndexEquiv m n (i, j), ?_, ?_⟩
    · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    · simp only [Equiv.symm_apply_apply]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Coordinate Hamming distance is at most `m` times block Hamming distance. -/
theorem dist_le_mul_dist_qaryBlockEquiv {q m n : ℕ} (x y : QaryWord q (m * n)) :
    dist x y ≤ m * dist (qaryBlockEquiv q m n x) (qaryBlockEquiv q m n y) := by
  let B : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ qaryBlockEquiv q m n x i ≠ qaryBlockEquiv q m n y i
  let D' : Finset (Fin n × Fin m) :=
    Finset.univ.filter fun p ↦ x (blockIndexEquiv m n p) ≠ y (blockIndexEquiv m n p)
  have hcard : dist x y = D'.card := by
    rw [← dist_reindexWord (blockIndexEquiv m n).symm x y, dist_eq_card_filter]
    congr 1
    ext p
    simp [D']
  have hsub : D' ⊆ B ×ˢ (Finset.univ : Finset (Fin m)) := by
    rintro ⟨i, j⟩ hp
    simp only [D', Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ j⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, qaryBlockEquiv_apply]
    intro heq
    have hfun := (blockTupleEquiv q m).injective heq
    exact hp (congrFun hfun j)
  rw [hcard, dist_eq_card_filter]
  calc
    D'.card ≤ (B ×ˢ (Finset.univ : Finset (Fin m))).card := Finset.card_le_card hsub
    _ = B.card * m := by simp
    _ = m * B.card := Nat.mul_comm _ _

/-- Block grouping preserves covering at the same radius `r`. -/
theorem coversFinset_qaryBlockEquiv {q m n r : ℕ}
    {C : Finset (QaryWord q (m * n))} (hC : CoversFinset C r) :
    CoversFinset (C.image (qaryBlockEquiv q m n)) r := by
  rw [coversFinset_def] at hC ⊢
  intro y
  obtain ⟨c, hc, hdist⟩ := hC ((qaryBlockEquiv q m n).symm y)
  refine ⟨qaryBlockEquiv q m n c, Finset.mem_image_of_mem _ hc, ?_⟩
  have hy : y = qaryBlockEquiv q m n ((qaryBlockEquiv q m n).symm y) :=
    ((qaryBlockEquiv q m n).apply_symm_apply y).symm
  rw [hy]
  exact (dist_qaryBlockEquiv_le _ c).trans hdist

/-- Block ungrouping transports a radius-`r` block cover to a radius-`(m * r)` coordinate cover. -/
theorem coversFinset_qaryBlockEquiv_symm {q m n r : ℕ}
    {C : Finset (QaryWord (q ^ m) n)} (hC : CoversFinset C r) :
    CoversFinset (C.image (qaryBlockEquiv q m n).symm) (m * r) := by
  rw [coversFinset_def] at hC ⊢
  intro x
  obtain ⟨c, hc, hdist⟩ := hC (qaryBlockEquiv q m n x)
  refine ⟨(qaryBlockEquiv q m n).symm c, Finset.mem_image_of_mem _ hc, ?_⟩
  have hmul :
      dist x ((qaryBlockEquiv q m n).symm c) ≤
        m * dist (qaryBlockEquiv q m n x) (qaryBlockEquiv q m n ((qaryBlockEquiv q m n).symm c)) :=
    dist_le_mul_dist_qaryBlockEquiv x ((qaryBlockEquiv q m n).symm c)
  simp only [Equiv.apply_symm_apply] at hmul
  exact hmul.trans (Nat.mul_le_mul_left m hdist)

/-- Block grouping upper-bound rule: `K_q(m * n, r) ≤ U` implies `K_{q ^ m}(n, r) ≤ U`. -/
theorem upper_block_group {q m n r U : ℕ} (h : QaryKUpper q (m * n) r U) :
    QaryKUpper (q ^ m) n r U := by
  rw [qaryKUpper_def] at h ⊢
  obtain ⟨C, hcard, hcov⟩ := h
  exact ⟨C.image (qaryBlockEquiv q m n), Finset.card_image_le.trans hcard,
    coversFinset_qaryBlockEquiv hcov⟩

/-- Block grouping lower-bound converse: `K_{q ^ m}(n, r) ≥ L` implies `K_q(m * n, r) ≥ L`. -/
theorem lower_block_group {q m n r L : ℕ} (h : QaryKLower (q ^ m) n r L) :
    QaryKLower q (m * n) r L := by
  rw [qaryKLower_def] at h ⊢
  intro C hcov
  exact (h (C.image (qaryBlockEquiv q m n)) (coversFinset_qaryBlockEquiv hcov)).trans
    Finset.card_image_le

/-- Block ungrouping upper-bound rule: `K_{q ^ m}(n, r) ≤ U` implies `K_q(m * n, m * r) ≤ U`. -/
theorem upper_block_ungroup {q m n r U : ℕ} (h : QaryKUpper (q ^ m) n r U) :
    QaryKUpper q (m * n) (m * r) U := by
  rw [qaryKUpper_def] at h ⊢
  obtain ⟨C, hcard, hcov⟩ := h
  exact ⟨C.image (qaryBlockEquiv q m n).symm, Finset.card_image_le.trans hcard,
    coversFinset_qaryBlockEquiv_symm hcov⟩

/-- Block ungrouping lower-bound converse: `K_q(m * n, m * r) ≥ L` implies
`K_{q ^ m}(n, r) ≥ L`. -/
theorem lower_block_ungroup {q m n r L : ℕ} (h : QaryKLower q (m * n) (m * r) L) :
    QaryKLower (q ^ m) n r L := by
  rw [qaryKLower_def] at h ⊢
  intro C hcov
  exact (h (C.image (qaryBlockEquiv q m n).symm) (coversFinset_qaryBlockEquiv_symm hcov)).trans
    Finset.card_image_le

end BlockTransforms

section CanonicalBridges

private lemma qaryKUpper_minCoveringCard {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    QaryKUpper q n r (TauCeti.minCoveringCard q n r) :=
  (qaryKUpper_iff_minCoveringCard_le hq n r _).mpr le_rfl

/-- Canonical `TauCeti.minCoveringCard` radius monotonicity for `1 ≤ q`. -/
theorem minCoveringCard_mono_radius {q : ℕ} (hq : 1 ≤ q) {n r s : ℕ} (hrs : r ≤ s) :
    TauCeti.minCoveringCard q n s ≤ TauCeti.minCoveringCard q n r :=
  (qaryKUpper_iff_minCoveringCard_le hq n s _).mp
    (upper_radius_mono hrs (qaryKUpper_minCoveringCard hq n r))

/-- Canonical `TauCeti.minCoveringCard` puncturing inequality for `1 ≤ q`. -/
theorem minCoveringCard_puncture_le {q : ℕ} (hq : 1 ≤ q) (n t r : ℕ) :
    TauCeti.minCoveringCard q (n - t) r ≤ TauCeti.minCoveringCard q n r :=
  (qaryKUpper_iff_minCoveringCard_le hq (n - t) r _).mp
    (upper_puncture (Or.inl hq) (qaryKUpper_minCoveringCard hq n r))

/-- Canonical `TauCeti.minCoveringCard` free lengthening inequality for `1 ≤ q`. -/
theorem minCoveringCard_lengthen_free_le {q : ℕ} (hq : 1 ≤ q) (n t r : ℕ) :
    TauCeti.minCoveringCard q (n + t) r ≤ q ^ t * TauCeti.minCoveringCard q n r :=
  (qaryKUpper_iff_minCoveringCard_le hq (n + t) r _).mp
    (upper_lengthen_free (qaryKUpper_minCoveringCard hq n r))

/-- Canonical `TauCeti.minCoveringCard` dummy lengthening inequality for `1 ≤ q`. -/
theorem minCoveringCard_lengthen_dummy_le {q : ℕ} (hq : 1 ≤ q) (n t r : ℕ) :
    TauCeti.minCoveringCard q (n + t) (r + t) ≤ TauCeti.minCoveringCard q n r :=
  (qaryKUpper_iff_minCoveringCard_le hq (n + t) (r + t) _).mp
    (upper_lengthen_dummy (qaryKUpper_minCoveringCard hq n r))

/-- Canonical `TauCeti.minCoveringCard` alphabet projection inequality for `1 ≤ a ≤ q`. -/
theorem minCoveringCard_alphabet_project_le {a q : ℕ} (ha : 1 ≤ a) (haq : a ≤ q) (n r : ℕ) :
    TauCeti.minCoveringCard a n r ≤ TauCeti.minCoveringCard q n r :=
  (qaryKUpper_iff_minCoveringCard_le ha n r _).mp
    (upper_alphabet_project haq (qaryKUpper_minCoveringCard (ha.trans haq) n r))

/-- Canonical `TauCeti.minCoveringCard` alphabet expansion inequality for `1 ≤ q`, `1 ≤ Q ≤ s * q`.
-/
theorem minCoveringCard_alphabet_expand_le {q s Q : ℕ} (hq : 1 ≤ q) (hQpos : 1 ≤ Q)
    (hQ : Q ≤ s * q) (n r : ℕ) :
    TauCeti.minCoveringCard Q n r ≤ s ^ n * TauCeti.minCoveringCard q n r :=
  (qaryKUpper_iff_minCoveringCard_le hQpos n r _).mp
    (upper_alphabet_expand hQ (qaryKUpper_minCoveringCard hq n r))

/-- Canonical `TauCeti.minCoveringCard` direct-product inequality for `1 ≤ q`. -/
theorem minCoveringCard_direct_product_le {q : ℕ} (hq : 1 ≤ q) (n₁ n₂ r₁ r₂ : ℕ) :
    TauCeti.minCoveringCard q (n₁ + n₂) (r₁ + r₂) ≤
      TauCeti.minCoveringCard q n₁ r₁ * TauCeti.minCoveringCard q n₂ r₂ :=
  (qaryKUpper_iff_minCoveringCard_le hq (n₁ + n₂) (r₁ + r₂) _).mp
    (upper_direct_product (qaryKUpper_minCoveringCard hq n₁ r₁)
      (qaryKUpper_minCoveringCard hq n₂ r₂))

/-- Canonical `TauCeti.minCoveringCard` repeated-product inequality for `1 ≤ q`. -/
theorem minCoveringCard_repeated_product_le {q : ℕ} (hq : 1 ≤ q) (m n r : ℕ) :
    TauCeti.minCoveringCard q (m * n) (m * r) ≤ TauCeti.minCoveringCard q n r ^ m :=
  (qaryKUpper_iff_minCoveringCard_le hq (m * n) (m * r) _).mp
    (upper_repeated_product m (qaryKUpper_minCoveringCard hq n r))

/-- Canonical `TauCeti.minCoveringCard` block-grouping inequality for `1 ≤ q`. -/
theorem minCoveringCard_block_group_le {q : ℕ} (hq : 1 ≤ q) (m n r : ℕ) :
    TauCeti.minCoveringCard (q ^ m) n r ≤ TauCeti.minCoveringCard q (m * n) r :=
  (qaryKUpper_iff_minCoveringCard_le (Nat.one_le_pow m q hq) n r _).mp
    (upper_block_group (qaryKUpper_minCoveringCard hq (m * n) r))

/-- Canonical `TauCeti.minCoveringCard` block-ungrouping inequality for `1 ≤ q`. -/
theorem minCoveringCard_block_ungroup_le {q : ℕ} (hq : 1 ≤ q) (m n r : ℕ) :
    TauCeti.minCoveringCard q (m * n) (m * r) ≤ TauCeti.minCoveringCard (q ^ m) n r :=
  (qaryKUpper_iff_minCoveringCard_le hq (m * n) (m * r) _).mp
    (upper_block_ungroup (qaryKUpper_minCoveringCard (Nat.one_le_pow m q hq) n r))

end CanonicalBridges

end Papers.arxiv_2606_09600
