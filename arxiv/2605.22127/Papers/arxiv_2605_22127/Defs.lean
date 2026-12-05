module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Subbaiah Yerrapati, Rahul Dixit,
   Ajay Kumar Shukla, "Twisted Frobenius-Schur Indicators and Character Degree Sums in Dihedral
   Groups", arXiv:2605.22127, https://arxiv.org/abs/2605.22127. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.InvolutionCount
public import PaperLib.RepresentationTheory.CharacterTable.LinearDegree

/-!
# Twisted Involutions, Character Degree Sums, and Section 1 Preliminaries

This module introduces the twisted involution set `S_α = {g ∈ G | α(g) = g⁻¹}` and its count
`m_α = |S_α|`, the sum `T(G)` of degrees of irreducible complex representations of a finite group
`G`, isomorphism invariance of both invariants, the connection to Frobenius-Schur indicators, and
the elementary group-theoretic and number-theoretic preliminaries from Section 1 of
`arXiv:2605.22127`.

## Main declarations

* `twistedInvolutionSet`, `twistedInvolutionCount`: the set `S_α` of `α`-twisted involutions and
  its cardinality `m_α`.
* `mulAutCongr`: transport of automorphisms along a group isomorphism `G ≃* H`.
* `characterDegreeSum`: the sum `T(G)` of degrees of all irreducible complex representations of `G`.
* `frobeniusSchurIndicatorRow_eq_inv_mul_sum`, `frobeniusSchurIndicatorRow_trichotomy`,
  `card_identity_involutions_eq_sum_frobeniusSchur`: Eq. (1) Frobenius-Schur indicator identity,
  `{1, 0, -1}` trichotomy, and the classical involution-count formula.
* `isCyclic_of_card_eq_prime`, `isMulCommutative_of_card_eq_prime`,
  `isMulCommutative_of_card_eq_prime_sq`: cyclic and abelian classification for orders `p` and `p²`.
* `add_le_lcm_add_gcd`, `gcd_add_gcd_le_add_gcd`, `gcd_pred_succ_eq`: Section 1 `gcd`/`lcm`
  lemmas.
* `card_irreducibleCharacters_eq_card_conjClasses`,
  `characterDegree_eq_one_of_abelian`, `irrep_finrank_eq_one_of_abelian`,
  `abelian_twistedInvolutionCount_le_characterDegreeSum`: representation-theoretic preliminaries
  and the general abelian inequality `m_α ≤ T(G)`.

## Source correspondence

* `main.tex` (Section 1):
  - Eq. (1.1), lines 83-87: `frobeniusSchurIndicatorRow_eq_inv_mul_sum`,
    `frobeniusSchurIndicatorRow_trichotomy`, `card_identity_involutions_eq_sum_frobeniusSchur`.
  - Proposition 1.1 (lines 111-113): `isCyclic_of_card_eq_prime`.
  - Corollary 1.2 (lines 114-116): `isMulCommutative_of_card_eq_prime`.
  - Proposition 1.3 (lines 117-119): `isMulCommutative_of_card_eq_prime_sq`.
  - Lemma 1.6 (lines 156-165): `add_le_lcm_add_gcd`.
  - Proposition 1.7 (lines 166-186): `gcd_add_gcd_le_add_gcd`.
  - Proposition 1.8 (lines 187-199): `gcd_pred_succ_eq`.
  - Definition 1.9 (lines 200-203): `twistedInvolutionSet`, `twistedInvolutionCount`.
  - Proposition 1.10 (lines 204-206): `card_irreducibleCharacters_eq_card_conjClasses`.
  - Proposition 1.11 (lines 207-209):
    `characterDegree_eq_one_of_abelian`, `irrep_finrank_eq_one_of_abelian`.
  - Lemma 2.6 (lines 296-301): `abelian_twistedInvolutionCount_le_characterDegreeSum`.
-/

public section

namespace Papers.arxiv_2605_22127

open TauCeti

/-! ### 1. Twisted Involutions and Character Degree Sums -/

section CoreDefs

variable {G : Type*} [Group G]

/-- The set `S_α = {g ∈ G | α(g) = g⁻¹}` of `α`-twisted involutions of a group `G` for an
automorphism `α : MulAut G`. -/
def twistedInvolutionSet (α : MulAut G) : Set G :=
  {g : G | α g = g⁻¹}

/-- Defining equation for `twistedInvolutionSet`. -/
theorem twistedInvolutionSet_def (α : MulAut G) :
    twistedInvolutionSet α = {g : G | α g = g⁻¹} :=
  (rfl)

/-- Membership criterion for `twistedInvolutionSet`. -/
@[simp, grind =]
theorem mem_twistedInvolutionSet_iff {α : MulAut G} {g : G} :
    g ∈ twistedInvolutionSet α ↔ α g = g⁻¹ :=
  Iff.rfl

/-- The number `m_α = |S_α|` of `α`-twisted involutions of `G`. -/
noncomputable def twistedInvolutionCount (α : MulAut G) : ℕ :=
  Nat.card {g : G // g ∈ twistedInvolutionSet α}

/-- Defining equation for `twistedInvolutionCount`. -/
theorem twistedInvolutionCount_def (α : MulAut G) :
    twistedInvolutionCount α = Nat.card {g : G // g ∈ twistedInvolutionSet α} :=
  (rfl)

/-- `twistedInvolutionCount α` equals `Nat.card (twistedInvolutionSet α)`. -/
theorem twistedInvolutionCount_eq_card_set (α : MulAut G) :
    twistedInvolutionCount α = Nat.card (twistedInvolutionSet α) :=
  (rfl)

/-- For finite `G`, the number of `α`-twisted involutions is at most `Nat.card G`. -/
theorem twistedInvolutionCount_le_card [Finite G] (α : MulAut G) :
    twistedInvolutionCount α ≤ Nat.card G := by
  rw [twistedInvolutionCount_def]
  exact Finite.card_subtype_le _

/-- For the identity automorphism `1 : MulAut G`, `twistedInvolutionCount 1` counts elements
satisfying `g * g = 1`. -/
theorem twistedInvolutionCount_one_eq_card_sq_eq_one :
    twistedInvolutionCount (1 : MulAut G) = Nat.card {g : G // g * g = 1} := by
  rw [twistedInvolutionCount_def]
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquivRight fun g ↦ ?_
  simp [eq_inv_iff_mul_eq_one]

/-- Transport of group automorphisms along a group isomorphism `e : G ≃* H`. -/
def mulAutCongr {H : Type*} [Group H] (e : G ≃* H) : MulAut G ≃* MulAut H where
  toFun α := e.symm.trans (α.trans e)
  invFun β := e.trans (β.trans e.symm)
  left_inv α := MulEquiv.ext fun g ↦ by simp
  right_inv β := MulEquiv.ext fun h ↦ by simp
  map_mul' α₁ α₂ := MulEquiv.ext fun h ↦ by simp

/-- Evaluation of `mulAutCongr e α` at `h : H`. -/
@[simp, grind =]
theorem mulAutCongr_apply {H : Type*} [Group H] (e : G ≃* H) (α : MulAut G) (h : H) :
    mulAutCongr e α h = e (α (e.symm h)) :=
  (rfl)

/-- Evaluation of `(mulAutCongr e).symm β` at `g : G`. -/
@[simp, grind =]
theorem mulAutCongr_symm_apply {H : Type*} [Group H] (e : G ≃* H) (β : MulAut H) (g : G) :
    (mulAutCongr e).symm β g = e.symm (β (e g)) :=
  (rfl)

/-- Conjugating an automorphism `α : MulAut G` along a group isomorphism `e : G ≃* H` preserves
the number of twisted involutions. -/
theorem twistedInvolutionCount_mulAutCongr {H : Type*} [Group H]
    (e : G ≃* H) (α : MulAut G) :
    twistedInvolutionCount (mulAutCongr e α) = twistedInvolutionCount α := by
  rw [twistedInvolutionCount_def, twistedInvolutionCount_def]
  refine (Nat.card_congr ?_).symm
  refine
    { toFun := fun g ↦ ⟨e g.1, ?_⟩
      invFun := fun h ↦ ⟨e.symm h.1, ?_⟩
      left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.1)
      right_inv := fun h ↦ Subtype.ext (e.apply_symm_apply h.1) }
  · have hg : α g.1 = g.1⁻¹ := g.2
    rw [mem_twistedInvolutionSet_iff, mulAutCongr_apply, e.symm_apply_apply, hg, map_inv]
  · have hh : mulAutCongr e α h.1 = h.1⁻¹ := h.2
    rw [mem_twistedInvolutionSet_iff]
    apply e.injective
    rw [map_inv]
    simpa [mulAutCongr_apply] using hh

end CoreDefs

section CharacterDegreeSum

/-- The sum `T(G)` of the degrees of all irreducible complex representations of a finite group
`G`. -/
noncomputable def characterDegreeSum (G : Type*) [Group G] [Finite G] : ℕ :=
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  ∑ i : Fin (Nat.card (ConjClasses G)), TauCeti.characterDegree ℂ i

/-- Unfolding `characterDegreeSum` with an explicit `Invertible` instance. -/
theorem characterDegreeSum_eq_sum (G : Type*) [Group G] [Finite G]
    [inst : Invertible (Nat.card G : ℂ)] :
    characterDegreeSum G =
      ∑ i : Fin (Nat.card (ConjClasses G)), TauCeti.characterDegree ℂ i := by
  unfold characterDegreeSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr!
  exact Subsingleton.elim _ inst

/-- Every finite group has positive character degree sum `0 < T(G)`. -/
theorem characterDegreeSum_pos (G : Type*) [Group G] [Finite G] :
    0 < characterDegreeSum G := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [characterDegreeSum_eq_sum]
  obtain ⟨i₀, _⟩ := TauCeti.exists_irreducibleCharacter_eq_one ℂ G
  exact Finset.sum_pos' (fun i _ ↦ (TauCeti.characterDegree_pos ℂ i).le)
    ⟨i₀, Finset.mem_univ i₀, TauCeti.characterDegree_pos ℂ i₀⟩

/-- A group isomorphism `e : G ≃* H` between finite groups preserves `T(G)`. -/
theorem characterDegreeSum_congr {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : characterDegreeSum G = characterDegreeSum H := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [characterDegreeSum_eq_sum, characterDegreeSum_eq_sum]
  let fwdFun (i : Fin (Nat.card (ConjClasses G))) : Fin (Nat.card (ConjClasses H)) :=
    let ρ : Representation ℂ H (Fin (TauCeti.characterDegree ℂ i) → ℂ) :=
      (TauCeti.irreducibleRepresentation ℂ i).comp (e.symm : H →* G)
    have : ρ.IsIrreducible :=
      (e.symm.isIrreducible_comp_equiv_iff
        (TauCeti.irreducibleRepresentation ℂ i)).mpr inferInstance
    (TauCeti.finEquivIrreducibleCharacters ℂ H).symm
      ⟨ρ.character, TauCeti.character_mem_irreducibleCharacters ρ⟩
  let bwdFun (j : Fin (Nat.card (ConjClasses H))) : Fin (Nat.card (ConjClasses G)) :=
    let ρ : Representation ℂ G (Fin (TauCeti.characterDegree ℂ j) → ℂ) :=
      (TauCeti.irreducibleRepresentation ℂ j).comp (e : G →* H)
    have : ρ.IsIrreducible :=
      (e.isIrreducible_comp_equiv_iff
        (TauCeti.irreducibleRepresentation ℂ j)).mpr inferInstance
    (TauCeti.finEquivIrreducibleCharacters ℂ G).symm
      ⟨ρ.character, TauCeti.character_mem_irreducibleCharacters ρ⟩
  have hfwd : ∀ i h, TauCeti.irreducibleCharacter ℂ (fwdFun i) h =
      TauCeti.irreducibleCharacter ℂ i (e.symm h) := by
    intro i h
    let ρ : Representation ℂ H (Fin (TauCeti.characterDegree ℂ i) → ℂ) :=
      (TauCeti.irreducibleRepresentation ℂ i).comp (e.symm : H →* G)
    have : ρ.IsIrreducible :=
      (e.symm.isIrreducible_comp_equiv_iff
        (TauCeti.irreducibleRepresentation ℂ i)).mpr inferInstance
    have hkey := congrFun (congrArg Subtype.val
      ((TauCeti.finEquivIrreducibleCharacters ℂ H).apply_symm_apply
        ⟨ρ.character, TauCeti.character_mem_irreducibleCharacters ρ⟩)) h
    rw [TauCeti.coe_finEquivIrreducibleCharacters_apply] at hkey
    refine hkey.trans ?_
    exact congrFun (TauCeti.character_irreducibleRepresentation ℂ i) (e.symm h)
  have hbwd : ∀ j g, TauCeti.irreducibleCharacter ℂ (bwdFun j) g =
      TauCeti.irreducibleCharacter ℂ j (e g) := by
    intro j g
    let ρ : Representation ℂ G (Fin (TauCeti.characterDegree ℂ j) → ℂ) :=
      (TauCeti.irreducibleRepresentation ℂ j).comp (e : G →* H)
    have : ρ.IsIrreducible :=
      (e.isIrreducible_comp_equiv_iff
        (TauCeti.irreducibleRepresentation ℂ j)).mpr inferInstance
    have hkey := congrFun (congrArg Subtype.val
      ((TauCeti.finEquivIrreducibleCharacters ℂ G).apply_symm_apply
        ⟨ρ.character, TauCeti.character_mem_irreducibleCharacters ρ⟩)) g
    rw [TauCeti.coe_finEquivIrreducibleCharacters_apply] at hkey
    refine hkey.trans ?_
    exact congrFun (TauCeti.character_irreducibleRepresentation ℂ j) (e g)
  let eqv : Fin (Nat.card (ConjClasses G)) ≃ Fin (Nat.card (ConjClasses H)) :=
    { toFun := fwdFun
      invFun := bwdFun
      left_inv := fun i ↦ TauCeti.irreducibleCharacter_injective ℂ <| funext fun g ↦ by
        rw [hbwd, hfwd, e.symm_apply_apply]
      right_inv := fun j ↦ TauCeti.irreducibleCharacter_injective ℂ <| funext fun h ↦ by
        rw [hfwd, hbwd, e.apply_symm_apply] }
  refine Fintype.sum_equiv eqv _ _ fun i ↦ ?_
  have h1 : (TauCeti.characterDegree ℂ i : ℂ) =
      (TauCeti.characterDegree ℂ (eqv i) : ℂ) := by
    rw [← TauCeti.irreducibleCharacter_one ℂ i, ← TauCeti.irreducibleCharacter_one ℂ (eqv i)]
    have h := (hfwd i 1).symm
    rwa [map_one] at h
  exact Nat.cast_injective h1

section

variable {G : Type*} [Group G]

/-- Averaged-square formula (Eq. (1)) for the Frobenius-Schur indicator of an irreducible
complex character of a finite group `G`. -/
theorem frobeniusSchurIndicatorRow_eq_inv_mul_sum [Fintype G]
    [Invertible (Nat.card G : ℂ)] (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.frobeniusSchurIndicatorRow ℂ i =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, TauCeti.irreducibleCharacter ℂ i (g ^ 2) := by
  simpa [TauCeti.characterTable_apply] using
    TauCeti.frobeniusSchurIndicatorRow_eq_inv_mul_sum_characterTable (k := ℂ) (G := G) i

/-- Frobenius-Schur indicator trichotomy: every complex irreducible representation has
indicator `1`, `0`, or `-1`. -/
theorem frobeniusSchurIndicatorRow_trichotomy [Fintype G]
    [Invertible (Nat.card G : ℂ)] (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.frobeniusSchurIndicatorRow ℂ i = 1 ∨
      TauCeti.frobeniusSchurIndicatorRow ℂ i = 0 ∨
      TauCeti.frobeniusSchurIndicatorRow ℂ i = -1 :=
  TauCeti.frobeniusSchurIndicatorRow_eq_one_or_eq_zero_or_eq_neg_one ℂ i

/-- Frobenius-Schur indicator formula for the number of identity-twisted involutions in any
finite group `G`: `m_e = ∑ᵢ ν₂(χᵢ) · deg(χᵢ)`. -/
theorem card_identity_involutions_eq_sum_frobeniusSchur [Fintype G]
    [Invertible (Nat.card G : ℂ)] :
    (twistedInvolutionCount (1 : MulAut G) : ℂ) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.frobeniusSchurIndicatorRow ℂ i * (TauCeti.characterDegree ℂ i : ℂ) := by
  rw [twistedInvolutionCount_one_eq_card_sq_eq_one]
  exact TauCeti.card_squareRoot_one_eq_sum_frobeniusSchurIndicatorRow_mul_characterDegree ℂ G

end

end CharacterDegreeSum

/-! ### 2. Elementary Group Theory Preliminaries -/

section GroupPrelims

/-- Any group of prime order `p` is cyclic (Artin, Corollary 2.8.11). -/
theorem isCyclic_of_card_eq_prime {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p) : IsCyclic G :=
  have : Fact p.Prime := ⟨hp⟩
  isCyclic_of_prime_card hG

/-- Any group of prime order `p` is abelian (Corollary 1.2). -/
theorem isMulCommutative_of_card_eq_prime {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p) : IsMulCommutative G :=
  have : IsCyclic G := isCyclic_of_card_eq_prime hp hG
  inferInstance

/-- Any group of order `p²` (for a prime `p`) is abelian (Proposition 1.3). -/
theorem isMulCommutative_of_card_eq_prime_sq {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ 2) : IsMulCommutative G :=
  have : Fact p.Prime := ⟨hp⟩
  IsPGroup.isMulCommutative_of_card_eq_prime_sq hG

end GroupPrelims

/-! ### 3. Number-Theoretic Support Lemmas -/

section NumberTheory

/-- For natural numbers `x₁, x₂`, `x₁ + x₂ ≤ lcm x₁ x₂ + gcd x₁ x₂` (Lemma 1.6). -/
theorem add_le_lcm_add_gcd (x₁ x₂ : ℕ) :
    x₁ + x₂ ≤ Nat.lcm x₁ x₂ + Nat.gcd x₁ x₂ := by
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · simp
  rcases eq_or_ne x₂ 0 with rfl | hx₂
  · simp
  set d := Nat.gcd x₁ x₂
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left x₂ (Nat.pos_of_ne_zero hx₁)
  obtain ⟨a₁, ha₁⟩ := Nat.gcd_dvd_left x₁ x₂
  obtain ⟨a₂, ha₂⟩ := Nat.gcd_dvd_right x₁ x₂
  change x₁ = d * a₁ at ha₁
  change x₂ = d * a₂ at ha₂
  have ha₁_pos : 0 < a₁ := by
    by_contra h
    have ha₁0 : a₁ = 0 := by omega
    rw [ha₁0, mul_zero] at ha₁
    exact hx₁ ha₁
  have ha₂_pos : 0 < a₂ := by
    by_contra h
    have ha₂0 : a₂ = 0 := by omega
    rw [ha₂0, mul_zero] at ha₂
    exact hx₂ ha₂
  have hlcm : d * Nat.lcm x₁ x₂ = x₁ * x₂ := Nat.gcd_mul_lcm x₁ x₂
  have hmul : x₁ * x₂ = d * (d * a₁ * a₂) := by
    conv_lhs => rw [ha₁, ha₂]
    ring
  have hlcm_eq : Nat.lcm x₁ x₂ = d * (a₁ * a₂) := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    rw [hlcm, hmul]
    ring
  have hineq : a₁ + a₂ ≤ a₁ * a₂ + 1 := by nlinarith
  calc x₁ + x₂ = d * (a₁ + a₂) := by conv_lhs => rw [ha₁, ha₂]; rw [← mul_add]
    _ ≤ d * (a₁ * a₂ + 1) := Nat.mul_le_mul_left d hineq
    _ = Nat.lcm x₁ x₂ + d := by rw [hlcm_eq]; ring

/-- For natural numbers `x₁, x₂, x₃` with `0 < x₂` and `0 < x₁ ∨ 0 < x₃` (in particular for
positive integers), `gcd x₁ x₂ + gcd x₃ x₂ ≤ x₂ + gcd x₁ x₃` (Proposition 1.7). -/
theorem gcd_add_gcd_le_add_gcd {x₁ x₂ x₃ : ℕ}
    (hx₂ : 0 < x₂) (hx₁₃ : 0 < x₁ ∨ 0 < x₃) :
    Nat.gcd x₁ x₂ + Nat.gcd x₃ x₂ ≤ x₂ + Nat.gcd x₁ x₃ := by
  set g₁ := Nat.gcd x₁ x₂
  set g₂ := Nat.gcd x₃ x₂
  set g₃ := Nat.gcd x₁ x₃
  have hlcm_dvd : Nat.lcm g₁ g₂ ∣ x₂ :=
    Nat.lcm_dvd (Nat.gcd_dvd_right x₁ x₂) (Nat.gcd_dvd_right x₃ x₂)
  have hlcm_le : Nat.lcm g₁ g₂ ≤ x₂ := Nat.le_of_dvd hx₂ hlcm_dvd
  have hgcd_dvd : Nat.gcd g₁ g₂ ∣ g₃ :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left g₁ g₂).trans (Nat.gcd_dvd_left x₁ x₂))
      ((Nat.gcd_dvd_right g₁ g₂).trans (Nat.gcd_dvd_left x₃ x₂))
  have hg₃_pos : 0 < g₃ := by
    rcases hx₁₃ with hx₁ | hx₃
    · exact Nat.gcd_pos_of_pos_left x₃ hx₁
    · exact Nat.gcd_pos_of_pos_right x₁ hx₃
  have hgcd_le : Nat.gcd g₁ g₂ ≤ g₃ := Nat.le_of_dvd hg₃_pos hgcd_dvd
  exact (add_le_lcm_add_gcd g₁ g₂).trans (Nat.add_le_add hlcm_le hgcd_le)

/-- For every natural number `x`, `gcd (x - 1) (x + 1)` is `2` if `x` is odd and `1` if `x` is
even (Proposition 1.8). -/
theorem gcd_pred_succ_eq (x : ℕ) :
    Nat.gcd (x - 1) (x + 1) = if Odd x then 2 else 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hadd : x + 1 = 2 + (x - 1) := by omega
  have hgcd : Nat.gcd (x - 1) (x + 1) = Nat.gcd (x - 1) 2 := by
    rw [hadd, Nat.gcd_add_self_right]
  rw [hgcd]
  by_cases hodd : Odd x
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hodd).elim)]
    have heven : Even (x - 1) := by
      obtain ⟨k, rfl⟩ := hodd
      exact ⟨k, by omega⟩
    exact Nat.gcd_eq_right (even_iff_two_dvd.mp heven)
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hodd h).elim)]
    have heven : Even x := Nat.not_odd_iff_even.mp hodd
    have hodd_pred : Odd (x - 1) := by
      obtain ⟨k, rfl⟩ := heven
      have hk : 1 ≤ k := by omega
      exact ⟨k - 1, by omega⟩
    have hcop : Nat.Coprime 2 (x - 1) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (fun hdvd ↦ Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd) hodd_pred)
    exact hcop.symm

end NumberTheory

/-! ### 4. Irreducible Representations and Abelian Inequality -/

section AbelianResults

variable {G : Type*} [Group G] [Finite G]

/-- The number of irreducible complex characters of a finite group `G` equals the number of its
conjugacy classes (Proposition 1.10). -/
theorem card_irreducibleCharacters_eq_card_conjClasses :
    Nat.card (TauCeti.irreducibleCharacters ℂ G) = Nat.card (ConjClasses G) := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact TauCeti.card_irreducibleCharacters ℂ G

/-- Every row of the complex character table of a finite abelian group has degree `1`
(Proposition 1.11). -/
theorem characterDegree_eq_one_of_abelian [IsMulCommutative G]
    [Invertible (Nat.card G : ℂ)] (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.characterDegree ℂ i = 1 := by
  have _ := ‹Finite G›
  exact TauCeti.characterDegree_eq_one_of_isMulCommutative i

/-- Every irreducible complex representation of a finite abelian group has dimension `1`
(Proposition 1.11). -/
theorem irrep_finrank_eq_one_of_abelian [IsMulCommutative G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    Module.finrank ℂ V = 1 := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ
    (TauCeti.character_mem_irreducibleCharacters ρ)
  have h1 : (Module.finrank ℂ V : ℂ) = ((1 : ℕ) : ℂ) := by
    calc (Module.finrank ℂ V : ℂ)
        = ρ.character 1 := (Representation.char_one ρ).symm
      _ = TauCeti.irreducibleCharacter ℂ i 1 := congrFun hi.symm 1
      _ = (TauCeti.characterDegree ℂ i : ℂ) := TauCeti.irreducibleCharacter_one ℂ i
      _ = ((1 : ℕ) : ℂ) := by rw [characterDegree_eq_one_of_abelian i]
  exact Nat.cast_injective h1

/-- For any finite abelian group `G`, the sum of degrees of its irreducible complex
representations equals `|G|`. -/
theorem characterDegreeSum_eq_card_of_abelian [IsMulCommutative G] :
    characterDegreeSum G = Nat.card G := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [characterDegreeSum_eq_sum]
  calc ∑ i : Fin (Nat.card (ConjClasses G)), TauCeti.characterDegree ℂ i
      = ∑ _ : Fin (Nat.card (ConjClasses G)), 1 :=
        Finset.sum_congr rfl fun i _ ↦ characterDegree_eq_one_of_abelian i
    _ = Nat.card (ConjClasses G) := by simp
    _ = Nat.card G := (TauCeti.isMulCommutative_iff_card_conjClasses_eq_card (k := ℂ)).mp
        inferInstance

/-- For any finite abelian group `G` and any automorphism `α : MulAut G`,
`T(G) ≥ m_α` (Lemma 2.6). -/
theorem abelian_twistedInvolutionCount_le_characterDegreeSum [IsMulCommutative G]
    (α : MulAut G) :
    twistedInvolutionCount α ≤ characterDegreeSum G := by
  rw [characterDegreeSum_eq_card_of_abelian]
  exact twistedInvolutionCount_le_card α

end AbelianResults

end Papers.arxiv_2605_22127
