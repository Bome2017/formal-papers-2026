module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Wenhua Zhao, "An affirmative
   answer to a question on connectivity of p-subgroup posets with irreducible characters",
   arXiv:2602.13354v1, https://arxiv.org/abs/2602.13354. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Irreducible

/-!
# Complex Character Inner Product and Constituent Bridges

This module defines the normalized Hermitian inner product $[\alpha, \beta]$ on complex-valued
functions of a finite group $G$ used in `arXiv:2602.13354v1` and establishes its orthogonality
and constituent-decomposition bridges over `TauCeti.irreducibleCharacters ℂ G` and `FDRep ℂ G`:

* `charInner`: the normalized Hermitian inner product $[\alpha, \beta] = |G|^{-1} \sum_{g \in G}
  \alpha(g) \overline{\beta(g)}$.
* `exists_simple_fdRep_of_mem_irr` and `comp_mem_irr_of_mulEquiv`: realization of irreducible
  characters as `FDRep ℂ G` trace characters and transport along group isomorphisms.
* `resFDRepHom`: restriction of `FDRep ℂ G` along a group homomorphism `φ : H →* G`.
* `charInner_fdRep_eq_finrank`, `charInner_irr_self`, `charInner_irr_eq_zero`, and
  `charInner_irr_ne_zero_iff`: intertwining-dimension identity and Schur orthogonality.
* `exists_mem_irr_of_charInner_fdRep_ne_zero`, `exists_mem_irr_charInner_ne_zero_of_fdRep`,
  `exists_common_constituent_of_charInner_fdRep_ne_zero`,
  `charInner_fdRep_ne_zero_of_common_constituent`, `charInner_res_trans_ne_zero`, and
  `exists_intermediate_constituent`: irreducible constituent existence, interpolation, and
  transitivity across subgroups.

## Source correspondence

* Background character inner product and constituent properties used in
  `An_affirmative_answer.tex`
  (Section 1, lines 225–244; Section 2, Lemma 2.1 at lines 263–268 and Theorems 2.1 at lines
  272–289, 2.2 at lines 297–341, 2.3 at lines 349–407).
-/

public section

namespace Papers.arxiv_2602_13354

open CategoryTheory TauCeti

universe u

section InnerProduct

/-- The normalized Hermitian inner product $[\alpha, \beta] = |G|^{-1} \sum_{g \in G}
\alpha(g) \overline{\beta(g)}$ on complex-valued functions of a finite group `G`. -/
noncomputable def charInner {G : Type u} [Finite G] (α β : G → ℂ) : ℂ :=
  let _ : Fintype G := Fintype.ofFinite G
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, α g * starRingEnd ℂ (β g)

section FintypeInnerProduct

variable {G : Type u} [Fintype G]

/-- Formula for `charInner` with an explicit `Fintype` instance. -/
theorem charInner_apply (α β : G → ℂ) :
    charInner α β = (Nat.card G : ℂ)⁻¹ * ∑ g : G, α g * starRingEnd ℂ (β g) := by
  delta charInner
  convert rfl

/-- Identification of `charInner` with `TauCeti.ClassFunction.characterPairing` when the second
argument satisfies $\overline{f_2(g)} = f_2(g^{-1})$. -/
theorem charInner_eq_characterPairing [Group G]
    (f₁ f₂ : TauCeti.ClassFunction ℂ G)
    (hconj : ∀ g : G, starRingEnd ℂ (f₂.1 g) = f₂.1 g⁻¹) :
    charInner f₁.1 f₂.1 = TauCeti.ClassFunction.characterPairing f₁ f₂ := by
  rw [charInner_apply, TauCeti.ClassFunction.characterPairing_apply]
  congr 1
  exact Finset.sum_congr rfl fun g _ ↦ by rw [hconj g]

end FintypeInnerProduct

variable {G : Type u} [Finite G]

/-- Conjugate symmetry of `charInner`: $[\beta, \alpha] = \overline{[\alpha, \beta]}$. -/
theorem charInner_conj_symm (α β : G → ℂ) :
    charInner β α = starRingEnd ℂ (charInner α β) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [charInner_apply, charInner_apply, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- Nonvanishing of `charInner` is symmetric in its arguments. -/
theorem charInner_ne_zero_symm {α β : G → ℂ} :
    charInner α β ≠ 0 ↔ charInner β α ≠ 0 := by
  rw [charInner_conj_symm α β, ne_eq, ne_eq, map_eq_zero]

/-- Zero in the left argument gives zero inner product. -/
@[simp]
theorem charInner_zero_left (β : G → ℂ) : charInner (0 : G → ℂ) β = 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  simp [charInner_apply]

/-- Additivity of `charInner` in the left argument. -/
theorem charInner_add_left (α₁ α₂ β : G → ℂ) :
    charInner (α₁ + α₂) β = charInner α₁ β + charInner α₂ β := by
  let _ : Fintype G := Fintype.ofFinite G
  simp only [charInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Additivity of `charInner` in the right argument. -/
theorem charInner_add_right (α β₁ β₂ : G → ℂ) :
    charInner α (β₁ + β₂) = charInner α β₁ + charInner α β₂ := by
  let _ : Fintype G := Fintype.ofFinite G
  simp only [charInner_apply, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- Finite-sum linearity of `charInner` in the left argument. -/
theorem charInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → G → ℂ) (β : G → ℂ) :
    charInner (∑ i ∈ s, f i) β = ∑ i ∈ s, charInner (f i) β := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, charInner_add_left, ih, Finset.sum_insert ha]

/-- Scalar-multiplication compatibility of `charInner` in the left argument. -/
theorem charInner_smul_left (c : ℂ) (α β : G → ℂ) :
    charInner (c • α) β = c * charInner α β := by
  let _ : Fintype G := Fintype.ofFinite G
  simp only [charInner_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Natural-number scalar compatibility of `charInner` in the left argument. -/
theorem charInner_nsmul_left (n : ℕ) (α β : G → ℂ) :
    charInner (n • α) β = (n : ℂ) * charInner α β := by
  have h : (n • α : G → ℂ) = (n : ℂ) • α := by
    ext g
    simp [nsmul_eq_mul]
  rw [h, charInner_smul_left]

end InnerProduct

section RealizationAndOrthogonality

variable {G : Type u} [Group G]

/-- Every character in `TauCeti.irreducibleCharacters ℂ G` is afforded by some simple object in
`FDRep ℂ G`. -/
theorem exists_simple_fdRep_of_mem_irr {χ : G → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) :
    ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧ V.character = χ := by
  obtain ⟨_, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  let V : FDRep ℂ G := FDRep.of ρ
  have hV : Simple V := (FDRep.simple_iff_isIrreducible V).mpr (by rw [FDRep.of_ρ']; exact hρ)
  exact ⟨V, hV, rfl⟩

/-- Transport an irreducible character along a group equivalence `e : H ≃* G`. -/
theorem comp_mem_irr_of_mulEquiv {H : Type*} [Group H] (e : H ≃* G) {χ : G → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) :
    (χ ∘ e) ∈ TauCeti.irreducibleCharacters ℂ H := by
  obtain ⟨V, hV, rfl⟩ := exists_simple_fdRep_of_mem_irr hχ
  let ρV : Representation ℂ G V.V := V.ρ
  let ρW : Representation ℂ H V.V := ρV.comp e.toMonoidHom
  have hV_irr : ρV.IsIrreducible := (FDRep.simple_iff_isIrreducible V).mp hV
  have hW_irr : ρW.IsIrreducible := by
    have _ := hV_irr.nontrivial
    refine ⟨fun S ↦ ?_⟩
    let S' : Subrepresentation ρV :=
      { toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun g v hv ↦ by
          have hg : g = e (e.symm g) := (e.apply_symm_apply g).symm
          rw [hg]
          exact S.apply_mem_toSubmodule (e.symm g) hv }
    refine (eq_bot_or_eq_top S').imp (fun hbot ↦ ?_) (fun htop ↦ ?_)
    · exact Subrepresentation.toSubmodule_injective
        ((congrArg Subrepresentation.toSubmodule hbot).trans Subrepresentation.toSubmodule_bot.symm)
    · exact Subrepresentation.toSubmodule_injective
        ((congrArg Subrepresentation.toSubmodule htop).trans Subrepresentation.toSubmodule_top.symm)
  have hW_mem : ρW.character ∈ TauCeti.irreducibleCharacters ℂ H :=
    let _ := hW_irr
    TauCeti.character_mem_irreducibleCharacters ρW
  have hchar : ρW.character = V.character ∘ e := by
    ext h
    simp [ρW, ρV, Representation.character, FDRep.character]
  rwa [← hchar]

/-- Restrict a finite-dimensional representation along a monoid homomorphism `φ : H →* G`. -/
noncomputable def resFDRepHom {H : Type*} [Group H] (φ : H →* G) (V : FDRep ℂ G) :
    FDRep ℂ H :=
  (Action.res (FGModuleCat ℂ) φ).obj V

/-- Character evaluation for `resFDRepHom`. -/
@[simp]
theorem character_resFDRepHom {H : Type*} [Group H] (φ : H →* G) (V : FDRep ℂ G) :
    (resFDRepHom φ V).character = V.character ∘ φ := by
  ext h
  exact FDRep.character_actionRes V φ h

/-- Vector-space dimension is preserved by `resFDRepHom`. -/
@[simp]
theorem finrank_resFDRepHom {H : Type*} [Group H] (φ : H →* G) (V : FDRep ℂ G) :
    Module.finrank ℂ (resFDRepHom φ V) = Module.finrank ℂ V := by
  delta resFDRepHom
  rfl

/-- A simple `FDRep ℂ G` has positive dimension. -/
theorem finrank_pos_of_simple (V : FDRep ℂ G) [Simple V] :
    0 < Module.finrank ℂ V := by
  have hV_irr : Representation.IsIrreducible (V.ρ : Representation ℂ G V.V) :=
    (FDRep.simple_iff_isIrreducible V).mp ‹_›
  exact hV_irr.finrank_pos

variable [Finite G]

/-- For finite-dimensional complex representations `V` and `W`, `charInner V.character W.character`
equals the intertwining dimension `Module.finrank ℂ (W ⟶ V)` cast into `ℂ`. -/
theorem charInner_fdRep_eq_finrank (V W : FDRep ℂ G) :
    charInner V.character W.character = (Module.finrank ℂ (W ⟶ V) : ℂ) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hV : (ClassFunction.ofFDRep V).1 = V.character :=
    funext (ClassFunction.ofFDRep_apply V)
  have hW : (ClassFunction.ofFDRep W).1 = W.character :=
    funext (ClassFunction.ofFDRep_apply W)
  have hconj : ∀ g : G, starRingEnd ℂ ((ClassFunction.ofFDRep W).1 g) =
      (ClassFunction.ofFDRep W).1 g⁻¹ := fun g ↦ by
    rw [hW]
    exact TauCeti.conj_apply_of_mem_virtualCharacters (TauCeti.character_mem_virtualCharacters W) g
  rw [← hV, ← hW, charInner_eq_characterPairing (ClassFunction.ofFDRep V)
    (ClassFunction.ofFDRep W) hconj, ClassFunction.characterPairing_ofFDRep_eq_finrank]

/-- For finite-dimensional complex representations `V` and `W`, `charInner V.character W.character`
is nonzero if and only if `0 < Module.finrank ℂ (W ⟶ V)`. -/
theorem charInner_fdRep_ne_zero_iff (V W : FDRep ℂ G) :
    charInner V.character W.character ≠ 0 ↔ 0 < Module.finrank ℂ (W ⟶ V) := by
  rw [charInner_fdRep_eq_finrank, ne_eq, Nat.cast_eq_zero, Nat.pos_iff_ne_zero]

/-- Self inner product of an irreducible character is `1`. -/
@[simp]
theorem charInner_irr_self {α : G → ℂ}
    (hα : α ∈ TauCeti.irreducibleCharacters ℂ G) :
    charInner α α = 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨V, _, rfl⟩ := exists_simple_fdRep_of_mem_irr hα
  have hV : (ClassFunction.ofFDRep V).1 = V.character :=
    funext (ClassFunction.ofFDRep_apply V)
  have hconj : ∀ g : G, starRingEnd ℂ ((ClassFunction.ofFDRep V).1 g) =
      (ClassFunction.ofFDRep V).1 g⁻¹ := fun g ↦ by
    rw [hV]
    exact TauCeti.conj_apply_of_mem_virtualCharacters (TauCeti.character_mem_virtualCharacters V) g
  rw [← hV, charInner_eq_characterPairing (ClassFunction.ofFDRep V) (ClassFunction.ofFDRep V) hconj]
  exact ClassFunction.characterPairing_ofFDRep_self V

/-- Distinct irreducible characters are orthogonal under `charInner`. -/
theorem charInner_irr_eq_zero {α β : G → ℂ}
    (hα : α ∈ TauCeti.irreducibleCharacters ℂ G)
    (hβ : β ∈ TauCeti.irreducibleCharacters ℂ G)
    (hne : α ≠ β) :
    charInner α β = 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨V, _, rfl⟩ := exists_simple_fdRep_of_mem_irr hα
  obtain ⟨W, _, rfl⟩ := exists_simple_fdRep_of_mem_irr hβ
  have hempty : IsEmpty (V ≅ W) := ⟨fun e ↦ hne (FDRep.char_iso e)⟩
  have hV : (ClassFunction.ofFDRep V).1 = V.character :=
    funext (ClassFunction.ofFDRep_apply V)
  have hW : (ClassFunction.ofFDRep W).1 = W.character :=
    funext (ClassFunction.ofFDRep_apply W)
  have hconj : ∀ g : G, starRingEnd ℂ ((ClassFunction.ofFDRep W).1 g) =
      (ClassFunction.ofFDRep W).1 g⁻¹ := fun g ↦ by
    rw [hW]
    exact TauCeti.conj_apply_of_mem_virtualCharacters (TauCeti.character_mem_virtualCharacters W) g
  rw [← hV, ← hW, charInner_eq_characterPairing (ClassFunction.ofFDRep V) (ClassFunction.ofFDRep W)
    hconj]
  exact ClassFunction.characterPairing_ofFDRep_eq_zero V W hempty

/-- Nonvanishing of `charInner` on irreducible characters characterizes equality. -/
@[simp]
theorem charInner_irr_ne_zero_iff {α β : G → ℂ}
    (hα : α ∈ TauCeti.irreducibleCharacters ℂ G)
    (hβ : β ∈ TauCeti.irreducibleCharacters ℂ G) :
    charInner α β ≠ 0 ↔ α = β := by
  constructor
  · intro hne
    by_contra hneq
    exact hne (charInner_irr_eq_zero hα hβ hneq)
  · rintro rfl
    rw [charInner_irr_self hα]
    exact one_ne_zero

end RealizationAndOrthogonality

section ConstituentsAndReciprocity

variable {G : Type u} [Group G] [Finite G]

/-- Multiplicity expansion of `V.character` over the enumerated irreducible characters. -/
private theorem fdRep_character_eq_sum (V : FDRep ℂ G) :
    V.character =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        Module.finrank ℂ (Representation.IntertwiningMap V.ρ
          (TauCeti.irreducibleRepresentation ℂ i)) • TauCeti.irreducibleCharacter ℂ i := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact TauCeti.character_eq_sum_nsmul_irreducibleCharacter V

/-- Orthogonality coefficient extraction for an expansion over enumerated irreducible characters. -/
private theorem charInner_sum_nsmul_irr_eq (m : Fin (Nat.card (ConjClasses G)) → ℕ)
    (i : Fin (Nat.card (ConjClasses G))) :
    charInner (∑ j, m j • TauCeti.irreducibleCharacter ℂ j)
      (TauCeti.irreducibleCharacter ℂ i) = (m i : ℂ) := by
  classical
  rw [charInner_sum_left]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
    (fun hmem ↦ absurd (Finset.mem_univ i) hmem)).trans ?_
  · rw [charInner_nsmul_left, charInner_irr_eq_zero (TauCeti.irreducibleCharacter_mem ℂ j)
      (TauCeti.irreducibleCharacter_mem ℂ i)
      (fun heq ↦ hji (TauCeti.irreducibleCharacter_injective ℂ heq)), mul_zero]
  · rw [charInner_nsmul_left, charInner_irr_self (TauCeti.irreducibleCharacter_mem ℂ i), mul_one]

/-- If `charInner V.character f ≠ 0` for a finite-dimensional representation `V`, there exists an
irreducible character `χ` appearing as a constituent of `V` with `charInner χ f ≠ 0`. -/
theorem exists_mem_irr_of_charInner_fdRep_ne_zero (V : FDRep ℂ G) (f : G → ℂ)
    (hf : charInner V.character f ≠ 0) :
    ∃ χ ∈ TauCeti.irreducibleCharacters ℂ G,
      charInner V.character χ ≠ 0 ∧ charInner χ f ≠ 0 := by
  classical
  let m : Fin (Nat.card (ConjClasses G)) → ℕ := fun i ↦
    Module.finrank ℂ (Representation.IntertwiningMap V.ρ (TauCeti.irreducibleRepresentation ℂ i))
  have hdecomp : V.character = ∑ i, m i • TauCeti.irreducibleCharacter ℂ i :=
    fdRep_character_eq_sum V
  have hsum : ∑ i, (m i : ℂ) * charInner (TauCeti.irreducibleCharacter ℂ i) f ≠ 0 := by
    rw [hdecomp, charInner_sum_left] at hf
    simpa only [charInner_nsmul_left] using hf
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨TauCeti.irreducibleCharacter ℂ i, TauCeti.irreducibleCharacter_mem ℂ i, ?_,
    right_ne_zero_of_mul hi⟩
  rw [hdecomp, charInner_sum_nsmul_irr_eq]
  exact left_ne_zero_of_mul hi

/-- Every positive-dimensional representation `V : FDRep ℂ G` has an irreducible constituent. -/
theorem exists_mem_irr_charInner_ne_zero_of_fdRep (V : FDRep ℂ G)
    (hV : 0 < Module.finrank ℂ V) :
    ∃ χ ∈ TauCeti.irreducibleCharacters ℂ G, charInner V.character χ ≠ 0 := by
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  have hid_ne : (𝟙 V : V ⟶ V) ≠ 0 := by
    intro hzero
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 : (𝟙 V : V ⟶ V).hom.hom v = v := rfl
    have h2 : (0 : V ⟶ V).hom.hom v = 0 := rfl
    rw [hzero] at h1
    exact hv (h1.symm.trans h2)
  have hhom_pos : 0 < Module.finrank ℂ (V ⟶ V) :=
    Module.finrank_pos_iff.mpr ⟨⟨𝟙 V, 0, hid_ne⟩⟩
  have hself : charInner V.character V.character ≠ 0 :=
    (charInner_fdRep_ne_zero_iff V V).mpr hhom_pos
  obtain ⟨χ, hχ, hVχ, -⟩ := exists_mem_irr_of_charInner_fdRep_ne_zero V V.character hself
  exact ⟨χ, hχ, hVχ⟩

/-- If two representations `V W : FDRep ℂ G` satisfy `charInner V.character W.character ≠ 0`,
they share a common irreducible constituent. -/
theorem exists_common_constituent_of_charInner_fdRep_ne_zero (V W : FDRep ℂ G)
    (hne : charInner V.character W.character ≠ 0) :
    ∃ γ ∈ TauCeti.irreducibleCharacters ℂ G,
      charInner V.character γ ≠ 0 ∧ charInner W.character γ ≠ 0 := by
  obtain ⟨γ, hγ, hVγ, hγW⟩ := exists_mem_irr_of_charInner_fdRep_ne_zero V W.character hne
  exact ⟨γ, hγ, hVγ, charInner_ne_zero_symm.mp hγW⟩

/-- If two representations `V W : FDRep ℂ G` share a common irreducible constituent `γ`, then
`charInner V.character W.character ≠ 0`. -/
theorem charInner_fdRep_ne_zero_of_common_constituent (V W : FDRep ℂ G) {γ : G → ℂ}
    (hγ : γ ∈ TauCeti.irreducibleCharacters ℂ G)
    (hVγ : charInner V.character γ ≠ 0) (hWγ : charInner W.character γ ≠ 0) :
    charInner V.character W.character ≠ 0 := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i₀, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hγ
  let m : Fin (Nat.card (ConjClasses G)) → ℕ := fun i ↦
    Module.finrank ℂ (Representation.IntertwiningMap V.ρ (TauCeti.irreducibleRepresentation ℂ i))
  have hdecomp : V.character = ∑ i, m i • TauCeti.irreducibleCharacter ℂ i :=
    fdRep_character_eq_sum V
  let n : Fin (Nat.card (ConjClasses G)) → ℕ := fun i ↦
    Module.finrank ℂ (W ⟶ FDRep.of (TauCeti.irreducibleRepresentation ℂ i))
  have hsum : charInner V.character W.character = ((∑ i, m i * n i : ℕ) : ℂ) := by
    rw [hdecomp, charInner_sum_left]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [charInner_nsmul_left, ← TauCeti.character_irreducibleRepresentation ℂ i,
      ← FDRep.character_of (TauCeti.irreducibleRepresentation ℂ i),
      charInner_fdRep_eq_finrank]
  have hmi₀ : 0 < m i₀ := by
    rw [hdecomp, charInner_sum_nsmul_irr_eq] at hVγ
    exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hVγ)
  have hni₀ : 0 < n i₀ := by
    rw [← charInner_fdRep_ne_zero_iff, FDRep.character_of,
      TauCeti.character_irreducibleRepresentation]
    exact charInner_ne_zero_symm.mp hWγ
  have hterm_pos : 0 < m i₀ * n i₀ := Nat.mul_pos hmi₀ hni₀
  have hnat_pos : 0 < ∑ i, m i * n i :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun i ↦ m i * n i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  rw [hsum, ne_eq, Nat.cast_eq_zero]
  exact hnat_pos.ne'

/-- Transitivity of constituent relation across a chain of subgroups `K ≤ M ≤ H`. -/
theorem charInner_res_trans_ne_zero {K M H : Subgroup G} (hKM : K ≤ M) (hMH : M ≤ H)
    {φ : H → ℂ} (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ ↥H)
    {η : M → ℂ} (hη : η ∈ TauCeti.irreducibleCharacters ℂ ↥M)
    {ψ : K → ℂ} (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ ↥K)
    (hφη : charInner (φ ∘ Subgroup.inclusion hMH) η ≠ 0)
    (hηψ : charInner (η ∘ Subgroup.inclusion hKM) ψ ≠ 0) :
    charInner (φ ∘ Subgroup.inclusion (hKM.trans hMH)) ψ ≠ 0 := by
  let _ : Invertible (Nat.card ↥M : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨V, -, rfl⟩ := exists_simple_fdRep_of_mem_irr hφ
  obtain ⟨W, -, rfl⟩ := exists_simple_fdRep_of_mem_irr hψ
  let V_M : FDRep ℂ ↥M := resFDRepHom (Subgroup.inclusion hMH) V
  have hV_M : V_M.character = V.character ∘ Subgroup.inclusion hMH := character_resFDRepHom _ _
  obtain ⟨i₀, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hη
  let m : Fin (Nat.card (ConjClasses ↥M)) → ℕ := fun i ↦
    Module.finrank ℂ (Representation.IntertwiningMap V_M.ρ
      (TauCeti.irreducibleRepresentation ℂ i))
  have hdecomp : V_M.character = ∑ i, m i • TauCeti.irreducibleCharacter ℂ i :=
    fdRep_character_eq_sum V_M
  let d : Fin (Nat.card (ConjClasses ↥M)) → ℕ := fun i ↦
    Module.finrank ℂ
      (W ⟶ resFDRepHom (Subgroup.inclusion hKM) (FDRep.of (TauCeti.irreducibleRepresentation ℂ i)))
  have hcomp_eq : V.character ∘ Subgroup.inclusion (hKM.trans hMH) =
      V_M.character ∘ Subgroup.inclusion hKM := by
    ext k
    rfl
  have hdecomp_K : V_M.character ∘ Subgroup.inclusion hKM =
      ∑ i, m i • (TauCeti.irreducibleCharacter ℂ i ∘ Subgroup.inclusion hKM) := by
    ext k
    simp [hdecomp, Finset.sum_apply]
  have hsum : charInner (V.character ∘ Subgroup.inclusion (hKM.trans hMH)) W.character =
      ((∑ i, m i * d i : ℕ) : ℂ) := by
    rw [hcomp_eq, hdecomp_K, charInner_sum_left]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hres : TauCeti.irreducibleCharacter ℂ i ∘ Subgroup.inclusion hKM =
        (resFDRepHom (Subgroup.inclusion hKM)
          (FDRep.of (TauCeti.irreducibleRepresentation ℂ i))).character := by
      rw [character_resFDRepHom, FDRep.character_of, TauCeti.character_irreducibleRepresentation]
    rw [charInner_nsmul_left, hres, charInner_fdRep_eq_finrank]
  have hmi₀ : 0 < m i₀ := by
    rw [← hV_M, hdecomp, charInner_sum_nsmul_irr_eq] at hφη
    exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hφη)
  have hdi₀ : 0 < d i₀ := by
    rw [← charInner_fdRep_ne_zero_iff, character_resFDRepHom, FDRep.character_of,
      TauCeti.character_irreducibleRepresentation]
    exact hηψ
  have hnat_pos : 0 < ∑ i, m i * d i :=
    lt_of_lt_of_le (Nat.mul_pos hmi₀ hdi₀)
      (Finset.single_le_sum (f := fun i ↦ m i * d i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  rw [hsum, ne_eq, Nat.cast_eq_zero]
  exact hnat_pos.ne'

/-- If `K ≤ H ≤ G` and `γ : K → ℂ` satisfies `[V_K, γ] ≠ 0` for a representation `V : FDRep ℂ H`,
there exists an irreducible constituent `η ∈ Irr(H)` of `V` with `[η_K, γ] ≠ 0`. -/
theorem exists_intermediate_constituent {K H : Subgroup G} (hKH : K ≤ H) (V : FDRep ℂ H)
    {γ : K → ℂ} (hVγ : charInner (V.character ∘ Subgroup.inclusion hKH) γ ≠ 0) :
    ∃ η ∈ TauCeti.irreducibleCharacters ℂ ↥H,
      charInner V.character η ≠ 0 ∧ charInner (η ∘ Subgroup.inclusion hKH) γ ≠ 0 := by
  let _ : Invertible (Nat.card ↥H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let m : Fin (Nat.card (ConjClasses ↥H)) → ℕ := fun i ↦
    Module.finrank ℂ (Representation.IntertwiningMap V.ρ (TauCeti.irreducibleRepresentation ℂ i))
  have hdecomp : V.character = ∑ i, m i • TauCeti.irreducibleCharacter ℂ i :=
    fdRep_character_eq_sum V
  have hdecomp_K : V.character ∘ Subgroup.inclusion hKH =
      ∑ i, m i • (TauCeti.irreducibleCharacter ℂ i ∘ Subgroup.inclusion hKH) := by
    ext k
    simp [hdecomp, Finset.sum_apply]
  have hsum : ∑ i, (m i : ℂ) *
      charInner (TauCeti.irreducibleCharacter ℂ i ∘ Subgroup.inclusion hKH) γ ≠ 0 := by
    rw [hdecomp_K, charInner_sum_left] at hVγ
    simpa only [charInner_nsmul_left] using hVγ
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨TauCeti.irreducibleCharacter ℂ i, TauCeti.irreducibleCharacter_mem ℂ i, ?_,
    right_ne_zero_of_mul hi⟩
  rw [hdecomp, charInner_sum_nsmul_irr_eq]
  exact left_ne_zero_of_mul hi

end ConstituentsAndReciprocity

end Papers.arxiv_2602_13354
