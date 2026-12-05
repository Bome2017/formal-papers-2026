module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.Defs
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.Tactic.Ring
import all PaperLib.InformationTheory.Coding.Hull

/-!
# Symplectic Geometry over `𝔽_q` and Radical–Symplectic Splitting (Section 2.1)

Formalization of Section 2.1 of Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect
ebits* (`arXiv:2605.23119v1`).

## Main declarations

- `Papers.arxiv_2605_23119.symplecticInner_def`, `Papers.arxiv_2605_23119.symplecticWeight_def`,
  `Papers.arxiv_2605_23119.symplecticBilinForm_apply`,
  `Papers.arxiv_2605_23119.mem_symplecticDual_iff`,
  `Papers.arxiv_2605_23119.finrank_add_finrank_symplecticDual`: basic API for symplectic inner
  products, weights, duals, and radicals on `SymplecticSpace F J` backed by
  `TauCeti.symplecticForm`, `TauCeti.symplecticDual`, `TauCeti.symplecticHull`, and
  `TauCeti.symplecticWeight`.
- `Papers.arxiv_2605_23119.eaqeccEbits_eq`, `Papers.arxiv_2605_23119.eaqeccLogicalDim_eq`:
  bridges from radical–symplectic splitting parameters `(l, c)` to `TauCeti.eaqeccEbits` and
  `TauCeti.eaqeccLogicalDim`.
- `Papers.arxiv_2605_23119.exists_symplectic_decomp`: radical–symplectic splitting
  `S = S_I ⊕ S_E`.
- `Papers.arxiv_2605_23119.exists_symplectic_basis_of_isSymplecticNonIsotropic`: symplectic bases
  `{e_i, f_i}_{i=1}^c` of non-isotropic subspaces over `𝔽_q`.
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### 1. Symplectic Geometry over `𝔽_q` (Section 2.1) -/

section SymplecticGeometry

variable {F J : Type*} [CommRing F] [Fintype J]

/-- Definitional expansion of `Papers.arxiv_2605_23119.symplecticInner`. -/
theorem symplecticInner_def (x y : SymplecticSpace F J) :
    symplecticInner x y = ∑ j : J, (x.1 j * y.2 j - x.2 j * y.1 j) := rfl

@[simp, grind =]
theorem symplecticInner_zero_left (y : SymplecticSpace F J) : symplecticInner 0 y = 0 := by
  simp [symplecticInner_def]

@[simp, grind =]
theorem symplecticInner_zero_right (x : SymplecticSpace F J) : symplecticInner x 0 = 0 := by
  simp [symplecticInner_def]

@[simp, grind =]
theorem symplecticInner_self (x : SymplecticSpace F J) : symplecticInner x x = 0 := by
  simp [symplecticInner_def, mul_comm]

/-- Skew-symmetry `symplecticInner y x = -symplecticInner x y`. -/
theorem symplecticInner_neg_swap (x y : SymplecticSpace F J) :
    symplecticInner y x = -symplecticInner x y := by
  simp only [symplecticInner_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem symplecticInner_add_left (x₁ x₂ y : SymplecticSpace F J) :
    symplecticInner (x₁ + x₂) y = symplecticInner x₁ y + symplecticInner x₂ y := by
  simp only [symplecticInner_def, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem symplecticInner_add_right (x y₁ y₂ : SymplecticSpace F J) :
    symplecticInner x (y₁ + y₂) = symplecticInner x y₁ + symplecticInner x y₂ := by
  simp only [symplecticInner_def, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem symplecticInner_smul_left (c : F) (x y : SymplecticSpace F J) :
    symplecticInner (c • x) y = c * symplecticInner x y := by
  simp only [symplecticInner_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem symplecticInner_smul_right (c : F) (x y : SymplecticSpace F J) :
    symplecticInner x (c • y) = c * symplecticInner x y := by
  simp only [symplecticInner_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end SymplecticGeometry

section SymplecticBilinearField

variable (F J : Type*) [Field F] [Fintype J]

/-- Evaluates `symplecticBilinForm` via `symplecticInner`. -/
@[grind =]
theorem symplecticBilinForm_apply (x y : SymplecticSpace F J) :
    symplecticBilinForm F J x y = symplecticInner x y := by
  rw [TauCeti.symplecticForm_apply, symplecticInner_def, dotProduct, dotProduct,
    ← Finset.sum_sub_distrib]

variable {F J}

/-- Definitional expansion of `Papers.arxiv_2605_23119.symplecticWeight`. -/
theorem symplecticWeight_def [inst : DecidableEq F] (x : SymplecticSpace F J) :
    symplecticWeight x = (Finset.univ.filter fun j : J ↦ x.1 j ≠ 0 ∨ x.2 j ≠ 0).card := by
  rw [symplecticWeight_eq_tauCeti, @TauCeti.symplecticWeight_def F J _ _ (Classical.decEq F)]
  simp only [hammingNorm]
  refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
  simp [Prod.ext_iff, imp_iff_not_or]

@[simp]
theorem symplecticWeight_zero : symplecticWeight (0 : SymplecticSpace F J) = 0 := by
  rw [symplecticWeight_eq_tauCeti, @TauCeti.symplecticWeight_zero F J _ _ (Classical.decEq F)]

@[simp]
theorem symplecticWeight_eq_zero_iff (x : SymplecticSpace F J) :
    symplecticWeight x = 0 ↔ x = 0 := by
  rw [symplecticWeight_eq_tauCeti,
    @TauCeti.symplecticWeight_eq_zero_iff F J _ _ (Classical.decEq F)]

/-- Symplectic weight is invariant under nonzero scalar multiplication over a field. -/
theorem symplecticWeight_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (x : SymplecticSpace K J) :
    symplecticWeight (c • x) = symplecticWeight x := by
  classical
  simp only [symplecticWeight_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_ne_zero_iff, ne_eq, hc, not_false_eq_true, true_and]

/-- The symplectic bilinear form is alternating (`B(x, x) = 0`). -/
theorem symplecticBilinForm_isAlt : (symplecticBilinForm F J).IsAlt :=
  TauCeti.isAlt_symplecticForm

/-- The symplectic bilinear form is nondegenerate. -/
theorem symplecticBilinForm_nondegenerate : (symplecticBilinForm F J).Nondegenerate :=
  TauCeti.nondegenerate_symplecticForm

/-- Definitional expansion of `Papers.arxiv_2605_23119.symplecticDual`. -/
theorem symplecticDual_def (S : Submodule F (SymplecticSpace F J)) :
    symplecticDual S = (symplecticBilinForm F J).orthogonal S := by
  ext v
  rw [TauCeti.mem_symplecticDual, LinearMap.BilinForm.mem_orthogonal_iff]

/-- Membership characterization for `symplecticDual S` via `symplecticInner`. -/
@[grind =]
theorem mem_symplecticDual_iff {S : Submodule F (SymplecticSpace F J)} {x : SymplecticSpace F J} :
    x ∈ symplecticDual S ↔ ∀ y ∈ S, symplecticInner x y = 0 := by
  rw [TauCeti.mem_symplecticDual]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have := h y hy
    rw [symplecticBilinForm_apply, symplecticInner_neg_swap, neg_eq_zero] at this
    exact this
  · rw [symplecticBilinForm_apply, symplecticInner_neg_swap, h y hy, neg_zero]

/-- Double symplectic dual identity `(S^{⊥_s})^{⊥_s} = S`. -/
theorem symplecticDual_symplecticDual (S : Submodule F (SymplecticSpace F J)) :
    symplecticDual (symplecticDual S) = S :=
  TauCeti.symplecticDual_symplecticDual S

/-- Dimension identity `dim S + dim S^{⊥_s} = 2 |J|`. -/
theorem finrank_add_finrank_symplecticDual (S : Submodule F (SymplecticSpace F J)) :
    Module.finrank F S + Module.finrank F (symplecticDual S) = 2 * Fintype.card J := by
  rw [symplecticDual_def]
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal
    symplecticBilinForm_isAlt.isRefl S
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot symplecticBilinForm_nondegenerate,
    inf_bot_eq, finrank_bot, add_zero, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, ← two_mul] at h
  exact h

/-- Definitional expansion of `Papers.arxiv_2605_23119.IsSymplecticIsotropic`. -/
theorem isSymplecticIsotropic_def (S : Submodule F (SymplecticSpace F J)) :
    IsSymplecticIsotropic S ↔ S ≤ symplecticDual S := Iff.rfl

theorem isSymplecticIsotropic_iff {S : Submodule F (SymplecticSpace F J)} :
    IsSymplecticIsotropic S ↔ ∀ x ∈ S, ∀ y ∈ S, symplecticInner x y = 0 :=
  forall₂_congr fun _ _ ↦ mem_symplecticDual_iff

/-- Definitional expansion of `Papers.arxiv_2605_23119.IsSymplecticNonIsotropic`. -/
theorem isSymplecticNonIsotropic_def (S : Submodule F (SymplecticSpace F J)) :
    IsSymplecticNonIsotropic S ↔ Disjoint S (symplecticDual S) := Iff.rfl

theorem isSymplecticNonIsotropic_iff {S : Submodule F (SymplecticSpace F J)} :
    IsSymplecticNonIsotropic S ↔ S ⊓ symplecticDual S = ⊥ :=
  disjoint_iff

/-- Definitional expansion of `Papers.arxiv_2605_23119.symplecticRadical`. -/
theorem symplecticRadical_def (S : Submodule F (SymplecticSpace F J)) :
    symplecticRadical S = S ⊓ symplecticDual S :=
  TauCeti.symplecticHull_def S

/-- The radical `S_I = S ⊓ S^{⊥_s}` is always totally isotropic. -/
theorem symplecticRadical_isSymplecticIsotropic (S : Submodule F (SymplecticSpace F J)) :
    IsSymplecticIsotropic (symplecticRadical S) := by
  rw [isSymplecticIsotropic_iff]
  intro x hx y hy
  rw [symplecticRadical_def, Submodule.mem_inf] at hx hy
  exact mem_symplecticDual_iff.mp hx.2 y hy.1

/-- Bridge between the radical–symplectic dimension splitting `(l, c)` and
`TauCeti.eaqeccEbits`. -/
theorem eaqeccEbits_eq {S : Submodule F (SymplecticSpace F J)} {l c : ℕ}
    (hl : Module.finrank F (symplecticRadical S) = l)
    (hS : Module.finrank F S = l + 2 * c) :
    TauCeti.eaqeccEbits S = c := by
  have hdef : TauCeti.eaqeccEbits S =
      (Module.finrank F S - Module.finrank F (symplecticRadical S)) / 2 := rfl
  rw [hdef, hS, hl, Nat.add_sub_cancel_left]
  exact Nat.mul_div_cancel_left c Nat.zero_lt_two

/-- Bridge between the radical–symplectic dimension splitting `(l, c)` and
`TauCeti.eaqeccLogicalDim`. -/
theorem eaqeccLogicalDim_eq {S : Submodule F (SymplecticSpace F J)} {l c : ℕ}
    (hl : Module.finrank F (symplecticRadical S) = l)
    (hS : Module.finrank F S = l + 2 * c) :
    TauCeti.eaqeccLogicalDim S = Fintype.card J - c - l := by
  have hdef : TauCeti.eaqeccLogicalDim S =
      (Module.finrank F (symplecticDual S) - Module.finrank F (symplecticRadical S)) / 2 := rfl
  have hsum := finrank_add_finrank_symplecticDual S
  have hle : Module.finrank F (symplecticRadical S) ≤ Module.finrank F (symplecticDual S) :=
    Submodule.finrank_mono (symplecticRadical_def S ▸ inf_le_right)
  have hsub : Module.finrank F (symplecticDual S) - Module.finrank F (symplecticRadical S) =
      2 * (Fintype.card J - c - l) := by
    omega
  rw [hdef, hsub]
  exact Nat.mul_div_cancel_left (Fintype.card J - c - l) Nat.zero_lt_two

/-- Radical–symplectic decomposition `S = S_I ⊕ S_E` of any subspace `S ≤ SymplecticSpace F J`. -/
theorem exists_symplectic_decomp (S : Submodule F (SymplecticSpace F J)) :
    ∃ S_E : Submodule F (SymplecticSpace F J),
      S_E ≤ S ∧ IsSymplecticNonIsotropic S_E ∧
      Disjoint (symplecticRadical S) S_E ∧ symplecticRadical S ⊔ S_E = S := by
  let Rsub : Submodule F S := (symplecticRadical S).comap S.subtype
  obtain ⟨Esub, hcompl⟩ := Rsub.exists_isCompl
  let S_E : Submodule F (SymplecticSpace F J) := Esub.map S.subtype
  have hSE_le : S_E ≤ S := fun _ hx ↦ by
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
    exact y.2
  have hdisj : Disjoint (symplecticRadical S) S_E := by
    rw [Submodule.disjoint_def]
    intro x hxR hxE
    obtain ⟨⟨y, hyS⟩, hyE, rfl⟩ := Submodule.mem_map.mp hxE
    have hyR : (⟨y, hyS⟩ : S) ∈ Rsub := hxR
    have h0 : (⟨y, hyS⟩ : S) = 0 := Submodule.disjoint_def.mp hcompl.disjoint _ hyR hyE
    exact congrArg Subtype.val h0
  have hsup : symplecticRadical S ⊔ S_E = S := by
    rw [symplecticRadical_def]
    apply le_antisymm (sup_le inf_le_left hSE_le)
    intro x hxS
    have h1 : (⟨x, hxS⟩ : S) ∈ Rsub ⊔ Esub := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    have hxy : x = (a : SymplecticSpace F J) + b := (congrArg Subtype.val hab).symm
    rw [hxy]
    have ha' : (a : SymplecticSpace F J) ∈ S ⊓ symplecticDual S := by
      rw [← symplecticRadical_def]; exact ha
    exact Submodule.add_mem _ (Submodule.mem_sup_left ha')
      (Submodule.mem_sup_right ⟨b, hb, rfl⟩)
  have hnoniso : IsSymplecticNonIsotropic S_E := by
    rw [isSymplecticNonIsotropic_iff, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxE, hxEdual⟩ := Submodule.mem_inf.mp hx
    have hxS : x ∈ S := hSE_le hxE
    have hxSdual : x ∈ symplecticDual S := by
      rw [mem_symplecticDual_iff]
      intro y hyS
      rw [← hsup] at hyS
      obtain ⟨yR, hyR, yE, hyE, rfl⟩ := Submodule.mem_sup.mp hyS
      rw [symplecticRadical_def, Submodule.mem_inf] at hyR
      rw [symplecticInner_add_right]
      have h1 : symplecticInner x yR = 0 := by
        rw [symplecticInner_neg_swap, mem_symplecticDual_iff.mp hyR.2 x hxS, neg_zero]
      have h2 : symplecticInner x yE = 0 := mem_symplecticDual_iff.mp hxEdual yE hyE
      rw [h1, h2, add_zero]
    exact Submodule.disjoint_def.mp hdisj x (by rw [symplecticRadical_def]; exact ⟨hxS,
      hxSdual⟩) hxE
  exact ⟨S_E, hSE_le, hnoniso, hdisj, hsup⟩

private lemma subtype_val_sum {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) (s : Finset ι) (f : ι → S) :
    ((∑ i ∈ s, f i : S) : M) = ∑ i ∈ s, (f i : M) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

/-- Every non-isotropic (symplectic) subspace `S_E` has even dimension `2c` and admits a
symplectic basis `{e_i, f_i}_{i=1}^c` with `⟨e_i, f_j⟩_s = δ_{i,j}` and
`⟨e_i, e_j⟩_s = ⟨f_i, f_j⟩_s = 0`. -/
theorem exists_symplectic_basis_of_isSymplecticNonIsotropic
    {S_E : Submodule F (SymplecticSpace F J)} (hSE : IsSymplecticNonIsotropic S_E) :
    ∃ (c : ℕ) (e f : Fin c → SymplecticSpace F J),
      Module.finrank F S_E = 2 * c ∧
      (∀ i, e i ∈ S_E) ∧ (∀ i, f i ∈ S_E) ∧
      (∀ i j, symplecticInner (e i) (f j) = if i = j then 1 else 0) ∧
      (∀ i j, symplecticInner (e i) (e j) = 0) ∧
      (∀ i j, symplecticInner (f i) (f j) = 0) ∧
      (∀ x ∈ S_E, ∃ a b : Fin c → F, x = ∑ i, (a i • e i + b i • f i)) ∧
      (∀ a b : Fin c → F, ∑ i, (a i • e i + b i • f i) = 0 → a = 0 ∧ b = 0) := by
  have hnd : ((symplecticBilinForm F J).restrict S_E).Nondegenerate :=
    (LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal
      symplecticBilinForm_isAlt.isRefl).mpr (by rwa [← symplecticDual_def])
  have halt : ((symplecticBilinForm F J).restrict S_E).IsAlt :=
    fun x ↦ symplecticBilinForm_isAlt x.1
  obtain ⟨c, b, hb⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J halt hnd
  let e : Fin c → SymplecticSpace F J := fun i ↦ (b (Sum.inr i) : SymplecticSpace F J)
  let f : Fin c → SymplecticSpace F J := fun i ↦ (b (Sum.inl i) : SymplecticSpace F J)
  have hfin : Module.finrank F S_E = 2 * c := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hef : ∀ i j, symplecticInner (e i) (f j) = if i = j then 1 else 0 := fun i j ↦ by
    have hij := congr_fun₂ hb (Sum.inr i) (Sum.inl j)
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply] at hij
    change (symplecticBilinForm F J) (e i) (f j) = _ at hij
    rw [symplecticBilinForm_apply] at hij
    simpa [Matrix.J, Matrix.one_apply, eq_comm] using hij
  have hee : ∀ i j, symplecticInner (e i) (e j) = 0 := fun i j ↦ by
    have hij := congr_fun₂ hb (Sum.inr i) (Sum.inr j)
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply] at hij
    change (symplecticBilinForm F J) (e i) (e j) = _ at hij
    rw [symplecticBilinForm_apply] at hij
    simpa [Matrix.J] using hij
  have hff : ∀ i j, symplecticInner (f i) (f j) = 0 := fun i j ↦ by
    have hij := congr_fun₂ hb (Sum.inl i) (Sum.inl j)
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply] at hij
    change (symplecticBilinForm F J) (f i) (f j) = _ at hij
    rw [symplecticBilinForm_apply] at hij
    simpa [Matrix.J] using hij
  refine ⟨c, e, f, hfin, fun i ↦ (b (Sum.inr i)).2, fun i ↦ (b (Sum.inl i)).2, hef, hee, hff,
    fun x hx ↦ ?_, fun a b hab ↦ ?_⟩
  · refine ⟨fun i ↦ b.repr ⟨x, hx⟩ (Sum.inr i), fun i ↦ b.repr ⟨x, hx⟩ (Sum.inl i), ?_⟩
    have hsum : (⟨x, hx⟩ : S_E) = ∑ u : Fin c ⊕ Fin c, b.repr ⟨x, hx⟩ u • b u :=
      (b.sum_repr ⟨x, hx⟩).symm
    have hval := congrArg Subtype.val hsum
    rw [subtype_val_sum, Fintype.sum_sum_type, add_comm, ← Finset.sum_add_distrib] at hval
    exact hval
  · constructor
    · ext j
      have hlin : symplecticInner (∑ i, (a i • e i + b i • f i)) (f j) =
          ∑ i, (a i * symplecticInner (e i) (f j) + b i * symplecticInner (f i) (f j)) := by
        have hlin_aux : ∀ s : Finset (Fin c),
            symplecticInner (∑ i ∈ s, (a i • e i + b i • f i)) (f j) =
              ∑ i ∈ s, (a i * symplecticInner (e i) (f j) + b i * symplecticInner (f i) (f j)) := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert k s hk ih =>
            rw [Finset.sum_insert hk, symplecticInner_add_left, symplecticInner_add_left,
              symplecticInner_smul_left, symplecticInner_smul_left, ih, Finset.sum_insert hk]
        exact hlin_aux Finset.univ
      rw [hab, symplecticInner_zero_left] at hlin
      simp only [hef, hff, mul_zero, add_zero, mul_ite, mul_one] at hlin
      simpa using hlin.symm
    · ext j
      have hlin : symplecticInner (e j) (∑ i, (a i • e i + b i • f i)) =
          ∑ i, (a i * symplecticInner (e j) (e i) + b i * symplecticInner (e j) (f i)) := by
        have hlin_aux : ∀ s : Finset (Fin c),
            symplecticInner (e j) (∑ i ∈ s, (a i • e i + b i • f i)) =
              ∑ i ∈ s, (a i * symplecticInner (e j) (e i) + b i * symplecticInner (e j) (f i)) := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert k s hk ih =>
            rw [Finset.sum_insert hk, symplecticInner_add_right, symplecticInner_add_right,
              symplecticInner_smul_right, symplecticInner_smul_right, ih, Finset.sum_insert hk]
        exact hlin_aux Finset.univ
      rw [hab, symplecticInner_zero_right] at hlin
      simp only [hee, hef, mul_zero, zero_add, mul_ite, mul_one] at hlin
      simpa using hlin.symm

end SymplecticBilinearField


end Papers.arxiv_2605_23119
