module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.OddAntipath
public import Papers.arxiv_2607_24738.Sharpness
public import Papers.arxiv_2607_24738.SurplusCounting
public import Papers.arxiv_2607_24738.TwoFatEnds

/-!
# Long Antipaths in Oriented Graphs: Main Theorem and Stein's Conjecture

Main theorem of Gao and Lo (`arXiv:2607.24738v1`), proved completely under standard Lean axioms:

1. **Odd and even antipath classification** (line 139 remark): every odd-length anti-directed
   oriented path on `2 * ℓ + 2` vertices is isomorphic to `antipath true (2 * ℓ + 1)`, whereas
   every positive even-length anti-directed oriented path on `2 * ℓ + 1` vertices is isomorphic to
   exactly one of the two non-isomorphic antipaths `antipath true (2 * ℓ)` or
   `antipath false (2 * ℓ)`.
2. **Theorem 1.3 (, confirming Conjecture 1.2 )**:
   every finite oriented digraph `D` with `1 ≤ k ≤ D.minPseudoSemidegree` contains an antipath of
   length `2 * k - 1` (and a copy of every anti-directed oriented path on `2 * k` vertices), with
   a `[Nonempty V]` formulation covering all `k : ℕ`, directly establishing
   `Digraph.SteinPseudoSemidegreeAntipathConjecture`.
3. **Stein's Conjecture (Conjecture 1.1 ) for antipaths**: every finite
   oriented digraph `D` with `1 ≤ D.minSemidegree` contains a copy of every anti-directed
   oriented path of length `2 * D.minSemidegree - 1` (and more generally length `2 * k - 1` for
   `1 ≤ k ≤ D.minSemidegree`), directly establishing `Digraph.SteinAntipathConjecture`.
4. **Combined tightness witness**: on `sharpnessDigraph k` (`1 ≤ k`), Theorem 1.3 gives a
   `(2 * k - 1)`-antipath while Proposition 1.4 rules out `(2 * k)`-antipaths and
   `(2 * k)`-anticycles.

## Main declarations

- `Papers.arxiv_2607_24738.isAntiDirected_isOrientedPath_iso_antipath_odd`
- `Papers.arxiv_2607_24738.isAntiDirected_isOrientedPath_iso_of_card_eq_even`
- `Papers.arxiv_2607_24738.isAntiDirected_isOrientedPath_iso_antipath_even`
- `Papers.arxiv_2607_24738.not_nonempty_iso_antipath_even`
- `Papers.arxiv_2607_24738.containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree`
- `Papers.arxiv_2607_24738.containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree_nonempty`
- `Papers.arxiv_2607_24738.containsCopy_antipath_of_le_pseudoSemidegree`
- `Papers.arxiv_2607_24738.containsCopy_of_isOrientedPath_isAntiDirected_of_le_pseudoSemidegree`
- `Papers.arxiv_2607_24738.steinPseudoSemidegreeAntipathConjecture`
- `Papers.arxiv_2607_24738.containsAntipath_two_mul_sub_one_of_le_minSemidegree`
- `Papers.arxiv_2607_24738.containsAntipath_two_mul_sub_one_of_one_le_minSemidegree`
- `Papers.arxiv_2607_24738.containsCopy_orientedPath_of_isAntiDirected_of_one_le_minSemidegree`
- `Papers.arxiv_2607_24738.containsCopy_of_isOrientedPath_isAntiDirected_of_le_minSemidegree`
- `Papers.arxiv_2607_24738.steinAntipathConjecture`
- `Papers.arxiv_2607_24738.sharpnessDigraph_containsAntipath_and_not_succ`

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 1, Conjecture 1.1 (, lines 118–120), remark on antipath
    isomorphism classes (line 139), Conjecture 1.2 (, lines 135–137), and
    Theorem 1.3 (, lines 150–152).
  - Section 2, Proof of Theorem 1.3 (lines 896–903 and 1067–1112).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### Section 1: Classification of Odd and Even Antipaths (Line 139) -/

section Classification

private lemma eq_antipathDirs_of_isAntiDirected {k : ℕ} {dirs : Fin k → Bool}
    (hanti : (orientedPath k dirs).IsAntiDirected) :
    ∃ b : Bool, dirs = antipathDirs b k := by
  rw [isAntiDirected_orientedPath_iff] at hanti
  cases k with
  | zero => exact ⟨true, funext fun i ↦ i.elim0⟩
  | succ m =>
    refine ⟨dirs 0, funext fun i ↦ ?_⟩
    have hstep : ∀ (t : ℕ) (ht : t < m + 1),
        dirs ⟨t, ht⟩ = if t % 2 = 0 then dirs 0 else !dirs 0 := fun t ht ↦ by
      induction t with
      | zero => rfl
      | succ j ih =>
        have hne := hanti j ht
        rw [ih (Nat.lt_of_succ_lt ht)] at hne
        have hmod : (j + 1) % 2 = 0 ↔ j % 2 ≠ 0 := by omega
        by_cases hj : j % 2 = 0
        · have hj1 : (j + 1) % 2 ≠ 0 := by omega
          simp only [hj, hj1, ↓reduceIte] at hne ⊢
          cases hd0 : dirs 0 <;> cases hdj : dirs ⟨j + 1, ht⟩ <;> simp_all
        · have hj1 : (j + 1) % 2 = 0 := by omega
          simp only [hj, hj1, ↓reduceIte] at hne ⊢
          cases hd0 : dirs 0 <;> cases hdj : dirs ⟨j + 1, ht⟩ <;> simp_all
    exact hstep i.val i.isLt

private def antipathCastIso {m₁ m₂ : ℕ} (h : m₁ = m₂) (b : Bool) :
    (antipath b m₁).Iso (antipath b m₂) := by
  subst h
  exact RelIso.refl _

/-- Every anti-directed oriented path on `2 * ℓ + 2` vertices is isomorphic to
`antipath true (2 * ℓ + 1)`. -/
theorem isAntiDirected_isOrientedPath_iso_antipath_odd {U : Type*} [Fintype U] {P : Digraph U}
    (hP : P.IsOrientedPath) (hanti : P.IsAntiDirected) {ℓ : ℕ}
    (hcard : Fintype.card U = 2 * ℓ + 2) :
    Nonempty (P.Iso (antipath true (2 * ℓ + 1))) := by
  obtain ⟨dirs, ⟨φ⟩⟩ := hP.exists_iso_orientedPath (by omega : 1 ≤ Fintype.card U)
  obtain ⟨b, hb⟩ := eq_antipathDirs_of_isAntiDirected (φ.isAntiDirected_iff.mp hanti)
  rw [hb, ← antipath_def] at φ
  have ψ := φ.trans (antipathCastIso (by omega : Fintype.card U - 1 = 2 * ℓ + 1) b)
  cases b
  · exact ⟨ψ.trans (antipathOddIso ℓ).symm⟩
  · exact ⟨ψ⟩

/-- Any two anti-directed oriented paths on `2 * ℓ + 2` vertices are isomorphic. -/
theorem isAntiDirected_isOrientedPath_iso_of_card_eq_even {U W : Type*} [Fintype U] [Fintype W]
    {P : Digraph U} {Q : Digraph W} (hP : P.IsOrientedPath) (hPanti : P.IsAntiDirected)
    (hQ : Q.IsOrientedPath) (hQanti : Q.IsAntiDirected) {ℓ : ℕ}
    (hU : Fintype.card U = 2 * ℓ + 2) (hW : Fintype.card W = 2 * ℓ + 2) :
    Nonempty (P.Iso Q) := by
  obtain ⟨φ⟩ := isAntiDirected_isOrientedPath_iso_antipath_odd hP hPanti hU
  obtain ⟨ψ⟩ := isAntiDirected_isOrientedPath_iso_antipath_odd hQ hQanti hW
  exact ⟨φ.trans ψ.symm⟩

/-- Every anti-directed oriented path on `2 * ℓ + 1` vertices is isomorphic to either
`antipath true (2 * ℓ)` or `antipath false (2 * ℓ)`. -/
theorem isAntiDirected_isOrientedPath_iso_antipath_even {U : Type*} [Fintype U] {P : Digraph U}
    (hP : P.IsOrientedPath) (hanti : P.IsAntiDirected) {ℓ : ℕ}
    (hcard : Fintype.card U = 2 * ℓ + 1) :
    Nonempty (P.Iso (antipath true (2 * ℓ))) ∨ Nonempty (P.Iso (antipath false (2 * ℓ))) := by
  obtain ⟨dirs, ⟨φ⟩⟩ := hP.exists_iso_orientedPath (by omega : 1 ≤ Fintype.card U)
  obtain ⟨b, hb⟩ := eq_antipathDirs_of_isAntiDirected (φ.isAntiDirected_iff.mp hanti)
  rw [hb, ← antipath_def] at φ
  have ψ := φ.trans (antipathCastIso (by omega : Fintype.card U - 1 = 2 * ℓ) b)
  cases b
  · exact .inr ⟨ψ⟩
  · exact .inl ⟨ψ⟩

private lemma outDegree_pos_antipath_even_true_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (i : Fin (2 * ℓ + 1)) :
    0 < (antipath true (2 * ℓ)).outDegree i ↔ i.val % 2 = 0 := by
  rw [outDegree_pos_iff]
  constructor
  · rintro ⟨j, hij⟩
    rw [antipath_adj] at hij
    rcases hij with ⟨_, _, hif⟩ | ⟨hi, _, hif⟩
    · by_contra hodd
      simp [hodd] at hif
    · by_contra hodd
      have hj : j.val % 2 = 0 := by omega
      simp [hj] at hif
  · intro heven
    by_cases hlt : i.val < 2 * ℓ
    · refine ⟨⟨i.val + 1, by omega⟩, (antipath_adj _ _ _ _).mpr (.inl ⟨rfl, hlt, ?_⟩)⟩
      simp [heven]
    · have hi_eq : i.val = 2 * ℓ := by omega
      have hpred_mod : (2 * ℓ - 1) % 2 ≠ 0 := by omega
      refine ⟨⟨2 * ℓ - 1, by omega⟩,
        (antipath_adj _ _ _ _).mpr
          (.inr ⟨by dsimp; omega, by dsimp; omega, by simp [hpred_mod]⟩)⟩

private lemma outDegree_pos_antipath_even_false_iff {ℓ : ℕ} (i : Fin (2 * ℓ + 1)) :
    0 < (antipath false (2 * ℓ)).outDegree i ↔ i.val % 2 = 1 := by
  rw [outDegree_pos_iff]
  constructor
  · rintro ⟨j, hij⟩
    rw [antipath_adj] at hij
    rcases hij with ⟨_, _, hif⟩ | ⟨hi, _, hif⟩
    · by_contra hne
      have heven : i.val % 2 = 0 := by omega
      simp [heven] at hif
    · by_contra hne
      have hj : j.val % 2 ≠ 0 := by omega
      simp [hj] at hif
  · intro hodd
    have hi_pos : 1 ≤ i.val := by omega
    have hpred_mod : (i.val - 1) % 2 = 0 := by omega
    refine ⟨⟨i.val - 1, by omega⟩,
      (antipath_adj _ _ _ _).mpr
        (.inr ⟨by dsimp; omega, by dsimp; omega, by simp [hpred_mod]⟩)⟩

/-- For positive even length `2 * ℓ` (`1 ≤ ℓ`), `antipath true (2 * ℓ)` and
`antipath false (2 * ℓ)` are not isomorphic. -/
theorem not_nonempty_iso_antipath_even {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ Nonempty ((antipath true (2 * ℓ)).Iso (antipath false (2 * ℓ))) := by
  rintro ⟨φ⟩
  let S₁ : Finset (Fin (2 * ℓ + 1)) :=
    Finset.univ.filter fun i ↦ 0 < (antipath true (2 * ℓ)).outDegree i
  let S₂ : Finset (Fin (2 * ℓ + 1)) :=
    Finset.univ.filter fun i ↦ 0 < (antipath false (2 * ℓ)).outDegree i
  have hcard_eq : #S₁ = #S₂ := by
    refine Finset.card_bij (fun i _ ↦ φ i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ φ.injective h) (fun j hj ↦ ?_)
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, (φ.outDegree_eq i).symm ▸ hi.2⟩
    · rw [Finset.mem_filter] at hj
      refine ⟨φ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply j⟩
      rw [← φ.outDegree_eq (φ.symm j), φ.apply_symm_apply]
      exact hj.2
  have hS₁ : S₁ = Finset.univ.image fun t : Fin (ℓ + 1) ↦ ⟨2 * t.val, by omega⟩ := by
    ext i
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and,
      outDegree_pos_antipath_even_true_iff hℓ, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨t, rfl⟩
      dsimp; omega
  have hS₂ : S₂ = Finset.univ.image fun t : Fin ℓ ↦ ⟨2 * t.val + 1, by omega⟩ := by
    ext i
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and,
      outDegree_pos_antipath_even_false_iff, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨t, rfl⟩
      dsimp; omega
  have hcard₁ : #S₁ = ℓ + 1 := by
    rw [hS₁, Finset.card_image_of_injective _ fun a b h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega), Finset.card_fin]
  have hcard₂ : #S₂ = ℓ := by
    rw [hS₂, Finset.card_image_of_injective _ fun a b h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega), Finset.card_fin]
  omega

end Classification

/-! ### Section 2: Main Theorem (, Confirming ) -/

section MainTheorem

/-- **Theorem 1.3 (, confirming Conjecture 1.2 )**:
every finite oriented digraph `D` with minimum pseudo-semidegree at least `k ≥ 1` contains an
antipath of length `2 * k - 1`. -/
theorem containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree {V : Type*} [Fintype V]
    {D : Digraph V} {k : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) :
    D.ContainsAntipath (2 * k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa using containsAntipath_one_of_one_le_minPseudoSemidegree hD (hk.trans hpseudo)
  · by_contra hno
    obtain ⟨m, _, hmax⟩ :=
      exists_isMaxAntipathLength_of_one_le_pseudoSemidegree hD (hk.trans hpseudo)
    have hlt : m < 2 * k - 1 :=
      Nat.lt_of_not_ge fun hle ↦ hno (hmax.containsAntipath.of_le hle)
    obtain ⟨ℓ, rfl⟩ := hmax.odd_of_lt_two_mul_sub_one hD hk hpseudo hlt
    obtain ⟨V₀, v, V_last, hblow, hV₀, hV_last⟩ :=
      exists_isTwoEndAntipathBlowup_two_le_both hD hk hpseudo hmax hlt
    exact not_isMaxAntipathLength_of_two_fat_ends hD hk hpseudo hmax hlt hblow hV₀ hV_last

/-- Nonempty-digraph version of Theorem 1.3 for all `k : ℕ` (including `k = 0`, where
`2 * 0 - 1 = 0`). -/
theorem containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree_nonempty {V : Type*} [Fintype V]
    [Nonempty V] {D : Digraph V} {k : ℕ} (hD : D.IsOriented)
    (hpseudo : k ≤ D.minPseudoSemidegree) :
    D.ContainsAntipath (2 * k - 1) := by
  cases k with
  | zero =>
    obtain ⟨v₀⟩ := ‹Nonempty V›
    simpa using (isAlternatingList_singleton D true v₀).containsAntipath
  | succ k' =>
    exact containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree hD (Nat.succ_pos k') hpseudo

/-- Every finite oriented digraph `D` with `1 ≤ k ≤ D.minPseudoSemidegree` contains a copy of
`antipath b (2 * k - 1)` for both starting orientations `b : Bool`. -/
theorem containsCopy_antipath_of_le_pseudoSemidegree {V : Type*} [Fintype V] {D : Digraph V}
    {k : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (b : Bool) : (antipath b (2 * k - 1)).ContainsCopy D := by
  have h := containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree hD hk hpseudo
  have hodd : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hodd] at h ⊢
  have htrue := (containsAntipath_odd_iff D (k - 1)).mp h
  cases b
  · exact (antipathOddIso (k - 1)).containsCopy_iff_left.mp htrue
  · exact htrue

/-- Every finite oriented digraph `D` with `1 ≤ k ≤ D.minPseudoSemidegree` contains a copy of every
anti-directed oriented path `P` on `2 * k` vertices (length `2 * k - 1`). -/
theorem containsCopy_of_isOrientedPath_isAntiDirected_of_le_pseudoSemidegree
    {U V : Type*} [Fintype U] [Fintype V] {P : Digraph U} {D : Digraph V}
    (hP : P.IsOrientedPath) (hanti : P.IsAntiDirected) {k : ℕ}
    (hcard : Fintype.card U = 2 * k) (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) : P.ContainsCopy D := by
  obtain ⟨φ⟩ := isAntiDirected_isOrientedPath_iso_antipath_odd hP hanti (ℓ := k - 1) (by omega)
  exact φ.containsCopy_iff_left.mpr
    ((by omega : 2 * (k - 1) + 1 = 2 * k - 1) ▸
      containsCopy_antipath_of_le_pseudoSemidegree hD hk hpseudo true)

/-- **Confirmation of Conjecture 1.2**:
`Digraph.SteinPseudoSemidegreeAntipathConjecture` holds unconditionally. -/
theorem steinPseudoSemidegreeAntipathConjecture :
    Digraph.SteinPseudoSemidegreeAntipathConjecture :=
  steinPseudoSemidegreeAntipathConjecture_iff_two_mul_sub_one.{0}.mpr
    fun _ _ _ hD hdeg ↦ containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree hD hdeg le_rfl

end MainTheorem

/-! ### Section 3: Stein's Conjecture for Antipaths and Tightness -/

section SteinForAntipaths

/-- **Stein's oriented path conjecture (Conjecture 1.1) for antipaths**: every finite oriented
digraph `D` with `1 ≤ k ≤ D.minSemidegree` contains a `(2 * k - 1)`-antipath. -/
theorem containsAntipath_two_mul_sub_one_of_le_minSemidegree {V : Type*} [Fintype V]
    {D : Digraph V} {k : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hdeg : k ≤ D.minSemidegree) :
    D.ContainsAntipath (2 * k - 1) :=
  containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree hD hk
    (hdeg.trans D.minSemidegree_le_minPseudoSemidegree)

/-- Every finite oriented digraph `D` with `1 ≤ D.minSemidegree` contains an antipath of length
`2 * D.minSemidegree - 1`. -/
theorem containsAntipath_two_mul_sub_one_of_one_le_minSemidegree {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) (hdeg : 1 ≤ D.minSemidegree) :
    D.ContainsAntipath (2 * D.minSemidegree - 1) :=
  containsAntipath_two_mul_sub_one_of_le_minSemidegree hD hdeg le_rfl

/-- **Specialization of `Digraph.SteinOrientedPathConjecture` to anti-directed oriented paths**:
every finite oriented digraph `D` with `1 ≤ D.minSemidegree` contains a copy of every
anti-directed canonical oriented path of length `2 * D.minSemidegree - 1`. -/
theorem containsCopy_orientedPath_of_isAntiDirected_of_one_le_minSemidegree
    {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsOriented) (hdeg : 1 ≤ D.minSemidegree)
    (dirs : Fin (2 * D.minSemidegree - 1) → Bool)
    (hanti : (orientedPath (2 * D.minSemidegree - 1) dirs).IsAntiDirected) :
    (orientedPath (2 * D.minSemidegree - 1) dirs).ContainsCopy D :=
  containsCopy_of_isOrientedPath_isAntiDirected_of_le_pseudoSemidegree
    (isOrientedPath_orientedPath (2 * D.minSemidegree - 1) dirs) hanti
    (k := D.minSemidegree) (by rw [Fintype.card_fin]; omega) hD hdeg
    D.minSemidegree_le_minPseudoSemidegree

/-- Every finite oriented digraph `D` with `1 ≤ k ≤ D.minSemidegree` contains a copy of every
anti-directed oriented path `P` on `2 * k` vertices (length `2 * k - 1`). -/
theorem containsCopy_of_isOrientedPath_isAntiDirected_of_le_minSemidegree
    {U V : Type*} [Fintype U] [Fintype V] {P : Digraph U} {D : Digraph V}
    (hP : P.IsOrientedPath) (hanti : P.IsAntiDirected) {k : ℕ}
    (hcard : Fintype.card U = 2 * k) (hD : D.IsOriented) (hk : 1 ≤ k)
    (hdeg : k ≤ D.minSemidegree) : P.ContainsCopy D :=
  containsCopy_of_isOrientedPath_isAntiDirected_of_le_pseudoSemidegree hP hanti hcard hD hk
    (hdeg.trans D.minSemidegree_le_minPseudoSemidegree)

/-- **Stein's Antipath Conjecture (Conjecture 1.1 for antipaths)**:
`Digraph.SteinAntipathConjecture` holds unconditionally. -/
theorem steinAntipathConjecture : Digraph.SteinAntipathConjecture :=
  steinPseudoSemidegreeAntipathConjecture.steinAntipathConjecture

/-- Combined tightness verification on `sharpnessDigraph k` (`1 ≤ k`): the digraph is oriented,
has `minSemidegree = pseudoSemidegree = k`, contains a `(2 * k - 1)`-antipath, and contains neither
a `(2 * k)`-antipath nor a `(2 * k)`-anticycle. -/
theorem sharpnessDigraph_containsAntipath_and_not_succ {k : ℕ} (hk : 1 ≤ k) :
    (sharpnessDigraph k).IsOriented ∧
      (sharpnessDigraph k).minSemidegree = k ∧
      (sharpnessDigraph k).minPseudoSemidegree = k ∧
      (sharpnessDigraph k).ContainsAntipath (2 * k - 1) ∧
      ¬ (sharpnessDigraph k).ContainsAntipath (2 * k) ∧
      ¬ (sharpnessDigraph k).ContainsAnticycle (2 * k) :=
  ⟨isOriented_sharpnessDigraph k, minSemidegree_sharpnessDigraph hk,
    pseudoSemidegree_sharpnessDigraph hk,
    containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree (isOriented_sharpnessDigraph k) hk
      (pseudoSemidegree_sharpnessDigraph hk).ge,
    not_containsAntipath_sharpnessDigraph hk, not_containsAnticycle_sharpnessDigraph hk⟩

end SteinForAntipaths

end Papers.arxiv_2607_24738
