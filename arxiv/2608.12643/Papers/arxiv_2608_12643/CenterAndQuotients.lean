module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Skuratovskii, "On minimal involutive
   generic sets of Extended Special Linear group $ESL_n(\mathbb{F}_p)$", arXiv:2608.12643,
   https://arxiv.org/abs/2608.12643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_12643/README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2608_12643.Defs
public import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.GroupTheory.ResiduallyFinite

/-!
# Automorphisms, Normalizers, Centers, and Projective Quotients of `ESL_n`

This module formalizes the Section 1 structural theory and the $\mathbb{F}_5$/$\mathbb{F}_4$
index proposition of Ruslan Skuratovskii, *"On minimal involutive generic sets of Extended
Special Linear group $ESL_n(\mathbb{F}_p)$"* (`arXiv:2608.12643`), inside
`namespace Papers.arxiv_2608_12643` under standard Lean axioms.

## Main declarations

* Order-$2$ automorphisms: `contragradientAutSL`, `contragradientAutESL`,
  `isInvolution_elemDiagConjAut`, and concrete involution theorems for `SL`/`ESL`.
* Normalizers & TI-subgroup analysis: `normalizer_zpowers_eq_centralizer_of_sq_eq_one`,
  `inf_conj_zpowers_eq_bot_of_notMem_normalizer`, `mem_normalizer_elemDiagESL_zero_zmod_iff`,
  `not_isTISubgroup_zpowers_elemDiagESL_zero`, `swapMatrixESL`,
  `swapMatrixESL_conj_elemDiagESL_zero_and_notMem_normalizer`,
  `mem_normalizer_elemDiagESL_zero_fin3_int_iff`, `mem_normalizer_elemDiagESL_one_fin3_int_iff`,
  `normalClosure_elemDiagESL_zero_fin3_int_ne_normalizer_and_ne_top`,
  `normalizer_zpowers_negOneESL_fin3_int`.
* Odd-dimension isomorphisms & retractions: `slEquivPSLIntOfOdd`, `peslEquivSLIntOfOdd`,
  `peslEquivPSLIntOfOdd`, `eslToSLRetractOfOdd`, `not_exists_surjective_hom_esl_fin2_int_to_sl`,
  `not_exists_surjective_hom_esl_even_int_to_sl`, `exists_surjective_hom_esl_int_to_sl_of_odd`,
  `exists_surjective_hom_esl_int_to_sl_iff`, `det_retractFormula_elemDiagESL_even_ne_one`.
* Scalar center & three field regimes: `mem_center_esl_iff_scalar`, `pslToPESL_injective`,
  `range_pslToPESL_normal`, `pslEquivPESLOfOneEqNegOne`, `pslEquivPESLOfExistsPowNegOne`,
  `relIndex_center_eq_two_of_exists_pow_neg_one`,
  `index_range_pslToPESL_eq_two_of_not_exists_pow_neg_one`.
* Finite-field theorems & index in `GL_m`: `pesl_fin2_zmod_of_mod_four_eq_three`,
  `pesl_even_zmod_of_mod_four_eq_three`, `pesl_fin2_zmod_of_mod_four_eq_one`,
  `exists_pow_two_mul_eq_neg_one_galoisField_iff`, `pesl_even_galoisField_of_neg_one_pow_eq_one`,
  `pesl_odd_zmod`, `relIndex_center_odd_zmod_eq_two`, `relIndex_center_zmod_two_eq_one_even`,
  `relIndex_center_zmod_two_eq_one_odd`, `index_extendedSpecialLinearGroup_zmod_five`,
  `index_extendedSpecialLinearGroup_galoisField_2_2`.
* Commutative diagrams: `peslMk_comp_slToESL`, `diagram_fin2_int`, `diagram_even_galoisField`,
  `diagram_even_zmod_mod_four_eq_three`, `diagram_odd_int`, `diagram_fin2_zmod_mod_four_eq_one`.

## Source correspondence (`ESLUMArxivA4fromAnat.tex`)

* Lines 375–377: `contragradientAutSL`, `contragradientAutESL`, `isInvolution_elemDiagConjAut`.
* Lines 384–414, 456–459: normalizer, centralizer, and TI-subgroup results.
* Lines 468–507 (`\label{SLn=2k+1}`, Diagram 1): odd-dim `SL ≃* PSL ≃* PESL`, `diagram_fin2_int`.
* Lines 528–535, 776–780: `eslToSLRetractOfOdd`, even-dim non-existence (`n = 2` and all `2k`),
  odd surjection, and full parity characterization `exists_surjective_hom_esl_int_to_sl_iff`.
* Lines 585–699, 714, 758 (`\label{n=2k+1}`, Diagrams 2–5): `mem_center_esl_iff_scalar`,
  finite-field center indices, `PSL`/`PESL` regimes, simplicity, and `p = 2` counterexamples.
* Lines 871–879: `index_extendedSpecialLinearGroup_zmod_five` and
  `index_extendedSpecialLinearGroup_galoisField_2_2`.
-/

public section

namespace Papers.arxiv_2608_12643

open Matrix

/-! ### 1. Shared Internal Helpers & Automorphisms of Order 2 -/

section OrderTwoAut

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

private theorem exists_slToESL_of_det_eq_one {g : ESL n R} (hg : (eslVal g).det = 1) :
    ∃ s : Matrix.SpecialLinearGroup n R, slToESL s = g :=
  ⟨⟨eslVal g, hg⟩, esl_ext (eslVal_slToESL ⟨eslVal g, hg⟩)⟩

private theorem sl_mem_center_of_slToESL_mem_center {s : Matrix.SpecialLinearGroup n R}
    (hs : slToESL s ∈ Subgroup.center (ESL n R)) :
    s ∈ Subgroup.center (Matrix.SpecialLinearGroup n R) :=
  Subgroup.mem_center_iff.mpr fun t ↦
    slToESL_injective (by simpa only [map_mul] using Subgroup.mem_center_iff.mp hs (slToESL t))

private noncomputable def peslEquivQuotientCenter :
    PESL n R ≃* ESL n R ⧸ Subgroup.center (ESL n R) :=
  (QuotientGroup.quotientKerEquivOfSurjective (peslMk (n := n) (R := R))
    peslMk_surjective).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (ker_peslMk (n := n) (R := R)))

private theorem sl_transvection_inv {i j : n} (hij : i ≠ j) (c : R) :
    (Matrix.SpecialLinearGroup.transvection hij c)⁻¹ =
      Matrix.SpecialLinearGroup.transvection hij (-c) :=
  inv_eq_of_mul_eq_one_right (by
    rw [← Matrix.SpecialLinearGroup.transvection_add, add_neg_cancel]; ext a b; simp)

private theorem eslTransvection_inv {i j : n} (hij : i ≠ j) (c : R) :
    (eslTransvection hij c)⁻¹ = eslTransvection hij (-c) := by
  apply inv_eq_of_mul_eq_one_right; apply esl_ext
  rw [eslVal_mul, eslVal_eslTransvection, eslVal_eslTransvection, eslVal_one]
  have h := congrArg Subtype.val (show Matrix.SpecialLinearGroup.transvection hij c *
      Matrix.SpecialLinearGroup.transvection hij (-c) = 1 by
    rw [← sl_transvection_inv, mul_inv_cancel])
  simpa [Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection] using h

private def slInvTransposeFun (M : Matrix.SpecialLinearGroup n R) :
    Matrix.SpecialLinearGroup n R :=
  ⟨((M⁻¹ : Matrix.SpecialLinearGroup n R) : Matrix n n R)ᵀ, by
    rw [Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe]⟩

private theorem slInvTransposeFun_invol (A : Matrix.SpecialLinearGroup n R) :
    slInvTransposeFun (slInvTransposeFun A) = A := by
  let AT : Matrix.SpecialLinearGroup n R :=
    ⟨(A : Matrix n n R)ᵀ, by rw [Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe]⟩
  have hinv : (slInvTransposeFun A)⁻¹ = AT := inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
    change ((A⁻¹ : Matrix.SpecialLinearGroup n R) : Matrix n n R)ᵀ * (A : Matrix n n R)ᵀ = 1
    rw [← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]
  exact Subtype.ext (by
    change (((slInvTransposeFun A)⁻¹ : Matrix.SpecialLinearGroup n R) : Matrix n n R)ᵀ =
      (A : Matrix n n R)
    rw [hinv]; simp [AT])

/-- The contragradient automorphism $M \mapsto (M^{-1})^{\mathsf{T}}$ of
`Matrix.SpecialLinearGroup n R`. -/
def contragradientAutSL : MulAut (Matrix.SpecialLinearGroup n R) where
  toFun := slInvTransposeFun
  invFun := slInvTransposeFun
  left_inv := slInvTransposeFun_invol
  right_inv := slInvTransposeFun_invol
  map_mul' A B := Subtype.ext <| by
    change (((A * B)⁻¹ : Matrix.SpecialLinearGroup n R) : Matrix n n R)ᵀ =
      ((A⁻¹ : Matrix.SpecialLinearGroup n R) : Matrix n n R)ᵀ *
      ((B⁻¹ : Matrix.SpecialLinearGroup n R) : Matrix n n R)ᵀ
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]

@[simp]
theorem coe_contragradientAutSL_apply (M : Matrix.SpecialLinearGroup n R) :
    ((contragradientAutSL M : Matrix.SpecialLinearGroup n R) : Matrix n n R) =
      ((M⁻¹ : Matrix.SpecialLinearGroup n R) : Matrix n n R)ᵀ := by
  rfl

@[simp]
theorem contragradientAutSL_sq : (contragradientAutSL (n := n) (R := R)) ^ 2 = 1 :=
  MulEquiv.ext fun M ↦ by
    rw [sq, MulAut.mul_apply, MulAut.one_apply]; exact slInvTransposeFun_invol M

private noncomputable def eslInvTransposeFun (g : ESL n R) : ESL n R :=
  mkESL (eslVal g⁻¹)ᵀ (by rw [Matrix.det_transpose]; exact eslVal_det_eq_one_or_neg_one g⁻¹)

private theorem eslInvTransposeFun_invol (g : ESL n R) :
    eslInvTransposeFun (eslInvTransposeFun g) = g := by
  let gT : ESL n R :=
    mkESL (eslVal g)ᵀ (by rw [Matrix.det_transpose]; exact eslVal_det_eq_one_or_neg_one g)
  have hinv : (eslInvTransposeFun g)⁻¹ = gT := inv_eq_of_mul_eq_one_right <| esl_ext <| by
    simp only [eslInvTransposeFun, gT, eslVal_mul, eslVal_mkESL, eslVal_one]
    rw [← Matrix.transpose_mul, ← eslVal_mul, mul_inv_cancel, eslVal_one, Matrix.transpose_one]
  exact esl_ext (by
    change eslVal (mkESL (eslVal (eslInvTransposeFun g)⁻¹)ᵀ _) = eslVal g
    rw [eslVal_mkESL, hinv]; simp [gT])

/-- The contragradient automorphism $M \mapsto (M^{-1})^{\mathsf{T}}$ of `ESL n R`. -/
noncomputable def contragradientAutESL : MulAut (ESL n R) where
  toFun := eslInvTransposeFun
  invFun := eslInvTransposeFun
  left_inv := eslInvTransposeFun_invol
  right_inv := eslInvTransposeFun_invol
  map_mul' g h := esl_ext <| by
    simp only [eslInvTransposeFun, eslVal_mul, eslVal_mkESL]
    rw [_root_.mul_inv_rev, eslVal_mul, Matrix.transpose_mul]

@[simp]
theorem eslVal_contragradientAutESL_apply (g : ESL n R) :
    eslVal (contragradientAutESL g) = (eslVal g⁻¹)ᵀ := by
  simp [contragradientAutESL, eslInvTransposeFun]

@[simp]
theorem contragradientAutESL_sq : (contragradientAutESL (n := n) (R := R)) ^ 2 = 1 :=
  MulEquiv.ext fun g ↦ by
    rw [sq, MulAut.mul_apply, MulAut.one_apply]; exact eslInvTransposeFun_invol g

private theorem contragradientAutSL_ne_one_of_two_le_card [Nontrivial R]
    (hcard : 2 ≤ Fintype.card n) : contragradientAutSL (n := n) (R := R) ≠ 1 := by
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  intro h
  let t : Matrix.SpecialLinearGroup n R := Matrix.SpecialLinearGroup.transvection hij 1
  have ht := congrArg (fun φ : MulAut (Matrix.SpecialLinearGroup n R) ↦
    ((φ t : Matrix.SpecialLinearGroup n R) : Matrix n n R) j i) h
  rw [coe_contragradientAutSL_apply, sl_transvection_inv, Matrix.transpose_apply,
    MulAut.one_apply] at ht
  simp only [t, Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, hij, hij.symm, ↓reduceIte, zero_add, and_self] at ht
  exact zero_ne_one (by linear_combination ht)

/-- The contragradient automorphism on `SL(2, ℤ)` is an involution of order $2$. -/
theorem isInvolution_contragradientAutSL_fin2_int :
    Group.IsInvolution (contragradientAutSL (n := Fin 2) (R := ℤ)) :=
  Group.isInvolution_iff.mpr ⟨contragradientAutSL_sq,
    contragradientAutSL_ne_one_of_two_le_card (by decide)⟩

/-- The contragradient automorphism on `SL(2, 𝔽_p)` is an involution of order $2$ for any prime
$p$. -/
theorem isInvolution_contragradientAutSL_fin2_zmod (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (contragradientAutSL (n := Fin 2) (R := ZMod p)) :=
  Group.isInvolution_iff.mpr ⟨contragradientAutSL_sq,
    contragradientAutSL_ne_one_of_two_le_card (by decide)⟩

/-- The contragradient automorphism on `SL(3, ℤ)` is an involution of order $2$. -/
theorem isInvolution_contragradientAutSL_fin3_int :
    Group.IsInvolution (contragradientAutSL (n := Fin 3) (R := ℤ)) :=
  Group.isInvolution_iff.mpr ⟨contragradientAutSL_sq,
    contragradientAutSL_ne_one_of_two_le_card (by decide)⟩

/-- The contragradient automorphism on `ESL(2, ℤ)` is an involution of order $2$. -/
theorem isInvolution_contragradientAutESL_fin2_int :
    Group.IsInvolution (contragradientAutESL (n := Fin 2) (R := ℤ)) := by
  refine Group.isInvolution_iff.mpr ⟨contragradientAutESL_sq, fun h ↦ ?_⟩
  let t : ESL (Fin 2) ℤ := eslTransvection (show (0 : Fin 2) ≠ 1 by decide) 1
  have ht := congrArg (fun φ : MulAut (ESL (Fin 2) ℤ) ↦ eslVal (φ t) 1 0) h
  rw [eslVal_contragradientAutESL_apply, eslTransvection_inv, Matrix.transpose_apply,
    MulAut.one_apply] at ht
  simp [t, Matrix.transvection] at ht

/-- Conjugation by `elemDiagESL i` is a non-trivial automorphism of order $2$ of
`Matrix.SpecialLinearGroup n R` whenever $2 \ne 0$ in $R$ and $|n| \ge 2$. -/
theorem isInvolution_elemDiagConjAut [NeZero (2 : R)] (hcard : 2 ≤ Fintype.card n) (i : n) :
    Group.IsInvolution (elemDiagConjAut (n := n) (R := R) i) := by
  refine Group.isInvolution_iff.mpr ⟨by rw [sq]; exact elemDiagConjAut_mul_self i, fun h ↦ ?_⟩
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hij⟩ := exists_ne i
  let t : Matrix.SpecialLinearGroup n R := Matrix.SpecialLinearGroup.transvection hij.symm 1
  have ht := congrArg (fun φ : MulAut (Matrix.SpecialLinearGroup n R) ↦
    ((φ t : Matrix.SpecialLinearGroup n R) : Matrix n n R) i j) h
  rw [MulAut.one_apply, coe_elemDiagConjAut_apply, eslVal_elemDiagESL, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at ht
  simp only [t, Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
    hij.symm, ↓reduceIte, zero_add, Matrix.single_apply, and_self, Function.update_self,
    Function.update_of_ne hij] at ht
  exact NeZero.ne (2 : R) (by linear_combination -ht)

end OrderTwoAut

/-! ### 2. Normalizers, Centralizers, and TI-Subgroup Analysis -/

section NormalizersAndTI

private theorem mem_zpowers_iff_of_sq_eq_one {G : Type*} [Group G] {g : G} (hg : g ^ 2 = 1)
    (y : G) : y ∈ Subgroup.zpowers g ↔ y = 1 ∨ y = g := by
  have hg2 : g ^ (2 : ℤ) = 1 := by simpa using hg
  constructor
  · rintro ⟨k, rfl⟩
    change g ^ k = 1 ∨ g ^ k = g
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, _root_.zpow_mul, hg2, _root_.one_zpow]
    · right; rw [_root_.zpow_add, _root_.zpow_mul, hg2, _root_.one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

/-- For any element $g$ of a group $G$ satisfying $g^2 = 1$, the normalizer of $\langle g \rangle$
coincides with the centralizer of $\{g\}$. -/
theorem normalizer_zpowers_eq_centralizer_of_sq_eq_one {G : Type*} [Group G] {g : G}
    (hg : g ^ 2 = 1) :
    Subgroup.normalizer (Subgroup.zpowers g : Set G) = Subgroup.centralizer {g} := by
  ext x; rw [Subgroup.mem_normalizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hx y hy; rcases Set.mem_singleton_iff.mp hy with rfl
    have hconj : x * y * x⁻¹ ∈ Subgroup.zpowers y := (hx y).mp (Subgroup.mem_zpowers y)
    rcases (mem_zpowers_iff_of_sq_eq_one hg _).mp hconj with h1 | hg'
    · have hy1 : y = 1 := by simpa [mul_assoc] using congrArg (fun z ↦ x⁻¹ * z * x) h1
      simp [hy1]
    · exact (by simpa [mul_assoc] using congrArg (· * x) hg' : x * y = y * x).symm
  · intro hx y
    have hcomm : g * x = x * g := hx g (Set.mem_singleton g)
    have hconj_g : x * g * x⁻¹ = g := by rw [← hcomm, mul_inv_cancel_right]
    simp only [mem_zpowers_iff_of_sq_eq_one hg]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (by simp)
      · exact Or.inr hconj_g
    · intro h
      have h' : x⁻¹ * (x * y * x⁻¹) * x = y := by group
      rcases h with h1 | hg'
      · left; rw [← h', h1]; group
      · right; rw [← h', hg', mul_assoc, hcomm, inv_mul_cancel_left]

/-- For any element $g$ with $g^2 = 1$ and any $x \notin N_G(\langle g \rangle)$, the conjugate
intersection $\langle g \rangle \cap (\langle g \rangle)^x$ is trivial. In particular, every
order-$2$ subgroup (including $\langle D_1 \rangle \le \mathrm{ESL}_2(\mathbb{F}_p)$) satisfies
the paper's line-384 TI-subgroup definition. -/
theorem inf_conj_zpowers_eq_bot_of_notMem_normalizer {G : Type*} [Group G] {g x : G}
    (hg : g ^ 2 = 1) (hx : x ∉ Subgroup.normalizer (Subgroup.zpowers g : Set G)) :
    Subgroup.zpowers g ⊓ Subgroup.map (MulAut.conj x).toMonoidHom (Subgroup.zpowers g) = ⊥ := by
  rw [eq_bot_iff]; intro y ⟨hy1, hy2⟩; rw [Subgroup.mem_bot]
  rcases (mem_zpowers_iff_of_sq_eq_one hg y).mp hy1 with rfl | hy_eq
  · rfl
  · rw [hy_eq] at hy2; exfalso; rcases Subgroup.mem_map.mp hy2 with ⟨z, hz, hxz⟩
    rw [normalizer_zpowers_eq_centralizer_of_sq_eq_one hg, Subgroup.mem_centralizer_iff] at hx
    rcases (mem_zpowers_iff_of_sq_eq_one hg z).mp hz with rfl | hz_eq
    · have h1 : (1 : G) = g := by simpa using hxz
      exact hx fun w hw ↦ by rcases Set.mem_singleton_iff.mp hw with rfl; simp [← h1]
    · rw [hz_eq] at hxz
      have hconj : x * g * x⁻¹ = g := by simpa [MulAut.conj_apply] using hxz
      exact hx fun w hw ↦ by
        rcases Set.mem_singleton_iff.mp hw with rfl
        simpa [mul_assoc] using (congrArg (· * x) hconj).symm

private theorem two_ne_zero_of_charP_prime {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    [CharP R p] (hp : p ≠ 2) : (2 : R) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff R p 2).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hprime := (Fact.out : p.Prime).two_le
  omega

private theorem one_ne_neg_one_of_two_ne_zero {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    (1 : R) ≠ -1 := fun h ↦ h2 (by linear_combination h)

private theorem mem_normalizer_elemDiagESL_iff {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) (i : n) (g : ESL n R) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers (elemDiagESL (R := R) i) : Set (ESL n R)) ↔
      ∀ j : n, j ≠ i → eslVal g i j = 0 ∧ eslVal g j i = 0 := by
  rw [normalizer_zpowers_eq_centralizer_of_sq_eq_one (elemDiagESL_sq _),
    Subgroup.mem_centralizer_iff]
  constructor
  · intro hg j hji
    have hcomm := congrArg eslVal (hg _ (Set.mem_singleton _))
    simp only [eslVal_mul, eslVal_elemDiagESL] at hcomm
    have hij := congrFun (congrFun hcomm i) j; have hji' := congrFun (congrFun hcomm j) i
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.update_self,
      Function.update_of_ne hji, neg_one_mul, mul_one, one_mul, mul_neg_one] at hij hji'
    exact ⟨(mul_eq_zero.mp (by linear_combination -hij : (2 : R) * _ = 0)).resolve_left h2,
      (mul_eq_zero.mp (by linear_combination hji' : (2 : R) * _ = 0)).resolve_left h2⟩
  · intro hzero y hy; rcases Set.mem_singleton_iff.mp hy with rfl
    apply esl_ext; simp only [eslVal_mul, eslVal_elemDiagESL]; ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb; simp
    · subst ha; simp [(hzero b hb).1]
    · subst hb; simp [(hzero a ha).2]
    · simp [Function.update_of_ne ha, Function.update_of_ne hb]

/-- In `ESL (Fin 2) (ZMod p)` for an odd prime $p$, the normalizer (= centralizer) of
$\langle D_1 \rangle$ consists precisely of the diagonal matrices in `ESL (Fin 2) (ZMod p)`. -/
theorem mem_normalizer_elemDiagESL_zero_zmod_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (g : ESL (Fin 2) (ZMod p)) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers (elemDiagESL (R := ZMod p) (0 : Fin 2)) :
        Set (ESL (Fin 2) (ZMod p))) ↔
      eslVal g 0 1 = 0 ∧ eslVal g 1 0 = 0 := by
  rw [mem_normalizer_elemDiagESL_iff (two_ne_zero_of_charP_prime hp)]
  exact ⟨fun h ↦ h 1 (by decide), fun h j hj ↦ by fin_cases j <;> [exact (hj rfl).elim; exact h]⟩

/-- For every odd prime $p$, `-I` belongs to the normalizer of $\langle D_1 \rangle$ in
`ESL (Fin 2) (ZMod p)` but not to $\langle D_1 \rangle$, showing that $\langle D_1 \rangle$ is
not self-normalizing (even though it satisfies the paper's line-384 TI-subgroup condition by
`inf_conj_zpowers_eq_bot_of_notMem_normalizer`). -/
theorem negOneESL_mem_normalizer_and_notMem_zpowers_elemDiagESL_zero {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) :
    (negOneESL : ESL (Fin 2) (ZMod p)) ∈
      Subgroup.normalizer (Subgroup.zpowers (elemDiagESL (R := ZMod p) (0 : Fin 2)) :
        Set (ESL (Fin 2) (ZMod p))) ∧
    (negOneESL : ESL (Fin 2) (ZMod p)) ∉
      Subgroup.zpowers (elemDiagESL (R := ZMod p) (0 : Fin 2)) := by
  have h1ne := one_ne_neg_one_of_two_ne_zero (two_ne_zero_of_charP_prime (R := ZMod p) hp)
  refine ⟨by rw [mem_normalizer_elemDiagESL_zero_zmod_iff hp, eslVal_negOneESL]; simp, fun h ↦ ?_⟩
  rcases (mem_zpowers_iff_of_sq_eq_one (elemDiagESL_sq _) _).mp h with h1 | hD
  · have h00 := congrFun (congrFun (congrArg eslVal h1) 0) 0
    simp only [eslVal_negOneESL, eslVal_one, Matrix.neg_apply, Matrix.one_apply_eq] at h00
    exact h1ne h00.symm
  · have h11 := congrFun (congrFun (congrArg eslVal hD) 1) 1
    simp only [eslVal_negOneESL, eslVal_elemDiagESL, Matrix.diagonal_apply_eq,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.neg_apply,
      Matrix.one_apply_eq] at h11
    exact h1ne h11.symm

/-- For every odd prime $p$, $\langle D_1 \rangle$ is not malnormal (`¬ TauCeti.IsTISubgroup`,
which requires $H \cap H^g = \perp$ for all $g \notin H$ and hence $N_G(H) = H$), even though it
satisfies the paper's line-384 TI-subgroup condition
(`inf_conj_zpowers_eq_bot_of_notMem_normalizer`). -/
theorem not_isTISubgroup_zpowers_elemDiagESL_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ¬ TauCeti.IsTISubgroup (Subgroup.zpowers (elemDiagESL (R := ZMod p) (0 : Fin 2))) := by
  intro hTI
  have h1ne := one_ne_neg_one_of_two_ne_zero (two_ne_zero_of_charP_prime (R := ZMod p) hp)
  have hne_bot : Subgroup.zpowers (elemDiagESL (R := ZMod p) (0 : Fin 2)) ≠ ⊥ := fun hbot ↦ by
    have h00 := congrFun (congrFun (congrArg eslVal
      (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers _))) 0) 0
    simp only [eslVal_elemDiagESL, Matrix.diagonal_apply_eq, Function.update_self,
      eslVal_one, Matrix.one_apply_eq] at h00
    exact h1ne h00.symm
  rcases negOneESL_mem_normalizer_and_notMem_zpowers_elemDiagESL_zero hp with ⟨hmem, hnot⟩
  exact hnot (hTI.normalizer_eq_self hne_bot ▸ hmem)

/-- Concrete $p = 3$ instantiation showing $\langle D_1 \rangle$ is not malnormal
(`¬ TauCeti.IsTISubgroup`) in `ESL (Fin 2) (ZMod 3)`. -/
theorem not_isTISubgroup_zpowers_elemDiagESL_zero_zmod3 :
    ¬ TauCeti.IsTISubgroup (Subgroup.zpowers (elemDiagESL (R := ZMod 3) (0 : Fin 2))) :=
  not_isTISubgroup_zpowers_elemDiagESL_zero (by decide)

/-- The $2 \times 2$ swap permutation matrix $\mathcal{P} = \begin{pmatrix}0&1\\1&0\end{pmatrix}$
in `ESL (Fin 2) R`. -/
noncomputable def swapMatrixESL {R : Type*} [CommRing R] : ESL (Fin 2) R :=
  mkESL !![0, 1; 1, 0] (Or.inr (by simp [Matrix.det_fin_two]))

@[simp]
theorem eslVal_swapMatrixESL {R : Type*} [CommRing R] :
    eslVal (swapMatrixESL (R := R)) = !![0, 1; 1, 0] := by simp [swapMatrixESL]

@[simp]
theorem swapMatrixESL_sq {R : Type*} [CommRing R] : (swapMatrixESL (R := R)) ^ 2 = 1 := by
  apply esl_ext; rw [eslVal_pow, sq, eslVal_swapMatrixESL, eslVal_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Erratum counterexample for the normalizer remark: in `ESL (Fin 2) (ZMod 3)`, conjugating
$D_1$ by the swap matrix $\mathcal{P}$ yields $D_2 \ne D_1$, so $\mathcal{P}$ does NOT normalize
$\langle D_1 \rangle$. -/
theorem swapMatrixESL_conj_elemDiagESL_zero_and_notMem_normalizer :
    swapMatrixESL * elemDiagESL (R := ZMod 3) (0 : Fin 2) * swapMatrixESL⁻¹ =
      elemDiagESL (R := ZMod 3) (1 : Fin 2) ∧
    elemDiagESL (R := ZMod 3) (1 : Fin 2) ≠ elemDiagESL (R := ZMod 3) (0 : Fin 2) ∧
    (swapMatrixESL (R := ZMod 3)) ∉
      Subgroup.normalizer (Subgroup.zpowers (elemDiagESL (R := ZMod 3) (0 : Fin 2)) :
        Set (ESL (Fin 2) (ZMod 3))) := by
  have hinv : (swapMatrixESL (R := ZMod 3))⁻¹ = swapMatrixESL :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using swapMatrixESL_sq (R := ZMod 3))
  refine ⟨esl_ext <| by
    rw [hinv, eslVal_mul, eslVal_mul, eslVal_swapMatrixESL, eslVal_elemDiagESL, eslVal_elemDiagESL]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct], fun h ↦ ?_, by
    rw [mem_normalizer_elemDiagESL_zero_zmod_iff (by decide), eslVal_swapMatrixESL]; simp⟩
  have h00 := congrFun (congrFun (congrArg eslVal h) 0) 0
  simp only [eslVal_elemDiagESL, Matrix.diagonal_apply_eq,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Function.update_self] at h00
  revert h00; decide

/-- Exact block-diagonal characterization of the normalizer of $\langle D_1 \rangle$ in
`ESL (Fin 3) ℤ`. -/
theorem mem_normalizer_elemDiagESL_zero_fin3_int_iff (g : ESL (Fin 3) ℤ) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers (elemDiagESL (R := ℤ) (0 : Fin 3)) :
        Set (ESL (Fin 3) ℤ)) ↔
      eslVal g 0 1 = 0 ∧ eslVal g 0 2 = 0 ∧ eslVal g 1 0 = 0 ∧ eslVal g 2 0 = 0 := by
  rw [mem_normalizer_elemDiagESL_iff (by decide : (2 : ℤ) ≠ 0)]
  refine ⟨fun h ↦ ⟨(h 1 (by decide)).1, (h 2 (by decide)).1, (h 1 (by decide)).2,
    (h 2 (by decide)).2⟩, fun ⟨h01, h02, h10, h20⟩ j hj ↦ ?_⟩
  fin_cases j <;> [exact (hj rfl).elim; exact ⟨h01, h10⟩; exact ⟨h02, h20⟩]

/-- Exact block-diagonal characterization of the normalizer of $\langle D_2 \rangle$ in
`ESL (Fin 3) ℤ`. -/
theorem mem_normalizer_elemDiagESL_one_fin3_int_iff (g : ESL (Fin 3) ℤ) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers (elemDiagESL (R := ℤ) (1 : Fin 3)) :
        Set (ESL (Fin 3) ℤ)) ↔
      eslVal g 0 1 = 0 ∧ eslVal g 1 0 = 0 ∧ eslVal g 1 2 = 0 ∧ eslVal g 2 1 = 0 := by
  rw [mem_normalizer_elemDiagESL_iff (by decide : (2 : ℤ) ≠ 0)]
  refine ⟨fun h ↦ ⟨(h 0 (by decide)).2, (h 0 (by decide)).1, (h 2 (by decide)).1,
    (h 2 (by decide)).2⟩, fun ⟨h01, h10, h12, h21⟩ j hj ↦ ?_⟩
  fin_cases j <;> [exact ⟨h10, h01⟩; exact (hj rfl).elim; exact ⟨h12, h21⟩]

/-- In `ESL (Fin 3) ℤ`, the normal closure of $\{D_1\}$ differs from the block-diagonal normalizer
(it contains $t_{01}(1) D_1 t_{01}(-1)$ with $(0, 1)$-entry $2$) and is strictly proper (every
element maps to $1$ modulo $2$, so $t_{01}(1)$ is not in the normal closure). -/
theorem normalClosure_elemDiagESL_zero_fin3_int_ne_normalizer_and_ne_top :
    let N := Subgroup.normalClosure ({elemDiagESL (R := ℤ) (0 : Fin 3)} : Set (ESL (Fin 3) ℤ))
    N ≠ Subgroup.normalizer (Subgroup.zpowers (elemDiagESL (R := ℤ) (0 : Fin 3)) :
        Set (ESL (Fin 3) ℤ)) ∧
    N ≠ ⊤ := by
  intro N
  have hD0 : elemDiagESL (R := ℤ) (0 : Fin 3) ∈ N :=
    Subgroup.subset_normalClosure (Set.mem_singleton _)
  constructor
  · intro heq
    let t : ESL (Fin 3) ℤ := eslTransvection (show (0 : Fin 3) ≠ 1 by decide) 1
    have h01 := ((mem_normalizer_elemDiagESL_zero_fin3_int_iff _).mp
      (heq ▸ (inferInstance : N.Normal).conj_mem _ hD0 t)).1
    rw [eslTransvection_inv, eslVal_mul, eslVal_mul, eslVal_eslTransvection, eslVal_elemDiagESL,
      eslVal_eslTransvection] at h01
    simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three] at h01
  · intro htop
    let φ : ESL (Fin 3) ℤ →* ESL (Fin 3) (ZMod 2) := mapESL (Int.castRingHom (ZMod 2))
    have hle : N ≤ φ.ker := Subgroup.normalClosure_le_normal fun g hg ↦ by
      rcases Set.mem_singleton_iff.mp hg with rfl
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      apply esl_ext; rw [eslVal_mapESL, eslVal_elemDiagESL, eslVal_one]
      ext a b; fin_cases a <;> fin_cases b <;> decide
    have ht_ker : φ (eslTransvection (R := ℤ) (show (0 : Fin 3) ≠ 1 by decide) 1) = 1 :=
      MonoidHom.mem_ker.mp (hle (htop.symm ▸ Subgroup.mem_top _))
    have h01 := congrFun (congrFun (congrArg eslVal ht_ker) 0) 1
    simp only [φ, eslVal_mapESL, eslVal_eslTransvection, eslVal_one, Matrix.map_apply,
      Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply] at h01
    revert h01; decide

/-- The subgroup $\langle -I \rangle$ is central in `ESL (Fin 3) ℤ`, so its normalizer is the
entire group `ESL (Fin 3) ℤ`. -/
theorem normalizer_zpowers_negOneESL_fin3_int :
    Subgroup.normalizer (Subgroup.zpowers (negOneESL (n := Fin 3) (R := ℤ)) :
      Set (ESL (Fin 3) ℤ)) = ⊤ := by
  rw [normalizer_zpowers_eq_centralizer_of_sq_eq_one negOneESL_sq, eq_top_iff]
  intro g _; rw [Subgroup.mem_centralizer_iff]
  rintro y rfl; exact (Subgroup.mem_center_iff.mp negOneESL_mem_center g).symm

end NormalizersAndTI

/-! ### 3. Scalar Center Characterization of `ESL n R` -/

section ScalarCenter

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- **Master Scalar-Center Theorem** over any commutative ring $R$ with $|n| \ge 2$:
an element $g \in \mathrm{ESL}_n(R)$ lies in the center iff $g = a \cdot I$ for some $a \in R$
with $a^{|n|} = 1$ or $a^{|n|} = -1$. -/
theorem mem_center_esl_iff_scalar {R : Type*} [CommRing R] (hcard : 2 ≤ Fintype.card n)
    (g : ESL n R) :
    g ∈ Subgroup.center (ESL n R) ↔
      ∃ a : R, (a ^ Fintype.card n = 1 ∨ a ^ Fintype.card n = -1) ∧
        eslVal g = Matrix.diagonal (fun _ ↦ a) := by
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hg
    have hcomm : ∀ {i j : n} (hij : i ≠ j),
        eslVal g * Matrix.single i j (1 : R) = Matrix.single i j (1 : R) * eslVal g := fun hij ↦ by
      have h := congrArg eslVal (Subgroup.mem_center_iff.mp hg (eslTransvection hij (1 : R)))
      simp only [eslVal_mul, eslVal_eslTransvection, Matrix.transvection, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_one, Matrix.one_mul] at h
      exact add_left_cancel h.symm
    have hoff : ∀ i j : n, i ≠ j → eslVal g i j = 0 := fun i j hij ↦ by
      simpa [Matrix.mul_apply, Matrix.single_apply, hij.symm] using
        congrFun (congrFun (hcomm hij.symm) i) i
    have hdiag : ∀ i j : n, eslVal g i i = eslVal g j j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rfl
      · simpa [Matrix.mul_apply, Matrix.single_apply] using congrFun (congrFun (hcomm hij) i) j
    obtain ⟨i0⟩ := (inferInstance : Nonempty n)
    have hmat : eslVal g = Matrix.diagonal (fun _ : n ↦ eslVal g i0 i0) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal_apply_eq, hdiag i i0]
      · simp [Matrix.diagonal_apply_ne _ hij, hoff i j hij]
    refine ⟨eslVal g i0 i0, ?_, hmat⟩
    have hdet := eslVal_det_eq_one_or_neg_one g
    rwa [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at hdet
  · rintro ⟨a, _, ha⟩; rw [Subgroup.mem_center_iff]
    intro h; apply esl_ext; rw [eslVal_mul, eslVal_mul, ha]
    ext i j; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

end ScalarCenter

/-! ### 4. Odd-Dimension Isomorphisms & Homomorphisms `ESL_n(ℤ) →* SL_n(ℤ)` -/

section OddDimAndRetract

variable {n : Type*} [DecidableEq n] [Fintype n]

private theorem int_eq_one_of_odd_pow_eq_one {r : ℤ} {k : ℕ} (hodd : Odd k) (hr : r ^ k = 1) :
    r = 1 := by
  have hk0 : k ≠ 0 := by rcases hodd with ⟨m, rfl⟩; omega
  rcases (pow_eq_one_iff_of_ne_zero hk0).mp hr with rfl | ⟨rfl, hev⟩
  · rfl
  · exact ((Nat.not_odd_iff_even.mpr hev) hodd).elim

private theorem esl_mem_zpowers_negOne_of_diagonal_pm_one {R : Type*} [CommRing R] {g : ESL n R}
    {a : R} (hval : eslVal g = Matrix.diagonal (fun _ ↦ a)) (ha : a = 1 ∨ a = -1) :
    g ∈ Subgroup.zpowers (negOneESL (n := n) (R := R)) := by
  rcases ha with rfl | rfl
  · rw [esl_ext (by simpa [Matrix.diagonal_one] using hval : eslVal g = eslVal 1)]; exact one_mem _
  · rw [esl_ext (by
      rw [hval, eslVal_negOneESL]; ext i j; by_cases hij : i = j <;> simp [hij] :
      eslVal g = eslVal negOneESL)]
    exact Subgroup.mem_zpowers _

/-- In odd dimension, `Subgroup.center (Matrix.SpecialLinearGroup n ℤ) = ⊥`. -/
theorem center_sl_int_eq_bot_of_odd (hodd : Odd (Fintype.card n)) :
    Subgroup.center (Matrix.SpecialLinearGroup n ℤ) = ⊥ := by
  rw [eq_bot_iff]; intro s hs; rw [Subgroup.mem_bot]
  rcases Matrix.SpecialLinearGroup.mem_center_iff.mp hs with ⟨r, hr, hscalar⟩
  have hr1 : r = 1 := int_eq_one_of_odd_pow_eq_one hodd hr
  subst hr1; ext i j
  simpa [Matrix.scalar_apply] using congrFun (congrFun hscalar.symm i) j

/-- In odd dimension $|n|$, `SL_n(ℤ) ≃* PSL_n(ℤ)`. -/
noncomputable def slEquivPSLIntOfOdd (hodd : Odd (Fintype.card n)) :
    Matrix.SpecialLinearGroup n ℤ ≃* ProjectiveSpecialLinearGroup n ℤ :=
  QuotientGroup.quotientBot.symm.trans
    (QuotientGroup.quotientMulEquivOfEq (center_sl_int_eq_bot_of_odd hodd).symm)

/-- In odd dimension $|n| \ge 2$, the center of `ESL n ℤ` is precisely $\langle -I \rangle$. -/
theorem center_esl_int_eq_zpowers_negOne_of_odd (hcard : 2 ≤ Fintype.card n)
    (hodd : Odd (Fintype.card n)) :
    Subgroup.center (ESL n ℤ) = Subgroup.zpowers negOneESL := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.zpowers_le.mpr negOneESL_mem_center)
  rcases (mem_center_esl_iff_scalar hcard g).mp hg with ⟨a, ha1 | ham1, hval⟩
  · exact esl_mem_zpowers_negOne_of_diagonal_pm_one hval
      (Or.inl (int_eq_one_of_odd_pow_eq_one hodd ha1))
  · have ha_neg : (-a) ^ Fintype.card n = 1 := by rw [neg_pow, hodd.neg_one_pow, ham1]; ring
    have ha : a = -1 := by have := int_eq_one_of_odd_pow_eq_one hodd ha_neg; omega
    exact esl_mem_zpowers_negOne_of_diagonal_pm_one hval (Or.inr ha)

/-- The odd-dimension retraction $\mathfrak{C} : \mathrm{ESL}_n(R) \to \mathrm{SL}_n(R)$ defined
by $\mathfrak{C}(A) = \det(A) \cdot A$. -/
def eslToSLRetractOfOdd {R : Type*} [CommRing R] (hodd : Odd (Fintype.card n)) :
    ESL n R →* Matrix.SpecialLinearGroup n R where
  toFun g := ⟨(eslVal g).det • eslVal g, by
    rw [Matrix.det_smul]
    rcases eslVal_det_eq_one_or_neg_one g with h1 | hm1
    · simp [h1]
    · rw [hm1, hodd.neg_one_pow]; ring⟩
  map_one' := by ext i j; simp
  map_mul' g h := Subtype.ext <| by
    change (eslVal (g * h)).det • eslVal (g * h) =
      ((eslVal g).det • eslVal g) * ((eslVal h).det • eslVal h)
    rw [eslVal_mul, Matrix.det_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
@[simp] theorem coe_eslToSLRetractOfOdd_apply {R : Type*} [CommRing R]
    (hodd : Odd (Fintype.card n)) (g : ESL n R) :
    ((eslToSLRetractOfOdd hodd g : Matrix.SpecialLinearGroup n R) : Matrix n n R) =
      (eslVal g).det • eslVal g := by rfl
@[simp] theorem eslToSLRetractOfOdd_slToESL {R : Type*} [CommRing R]
    (hodd : Odd (Fintype.card n)) (s : Matrix.SpecialLinearGroup n R) :
    eslToSLRetractOfOdd hodd (slToESL s) = s := by ext i j; simp
theorem eslToSLRetractOfOdd_surjective {R : Type*} [CommRing R] (hodd : Odd (Fintype.card n)) :
    Function.Surjective (eslToSLRetractOfOdd (n := n) (R := R) hodd) :=
  fun s ↦ ⟨slToESL s, eslToSLRetractOfOdd_slToESL hodd s⟩
theorem ker_eslToSLRetractOfOdd {R : Type*} [CommRing R] (hodd : Odd (Fintype.card n)) :
    (eslToSLRetractOfOdd (n := n) (R := R) hodd).ker = Subgroup.zpowers negOneESL := by
  ext g; rw [MonoidHom.mem_ker, mem_zpowers_iff_of_sq_eq_one negOneESL_sq]
  constructor
  · intro hg
    have hval : (eslVal g).det • eslVal g = 1 := by
      simpa only [coe_eslToSLRetractOfOdd_apply, Matrix.SpecialLinearGroup.coe_one] using
        congrArg Subtype.val hg
    rcases eslVal_det_eq_one_or_neg_one g with h1 | hm1
    · exact Or.inl (esl_ext (by simpa [h1] using hval))
    · refine Or.inr (esl_ext ?_); rw [hm1, neg_one_smul] at hval; rw [eslVal_negOneESL]
      simpa using congrArg Neg.neg hval
  · rintro (rfl | rfl)
    · exact map_one _
    · ext i j
      simp only [coe_eslToSLRetractOfOdd_apply, eslVal_negOneESL, Matrix.det_neg, Matrix.det_one,
        mul_one, hodd.neg_one_pow, neg_one_smul, neg_neg]; rfl
/-- Odd-dimension isomorphism `PESL n ℤ ≃* SL n ℤ` induced by `eslToSLRetractOfOdd`. -/
noncomputable def peslEquivSLIntOfOdd (hcard : 2 ≤ Fintype.card n) (hodd : Odd (Fintype.card n)) :
    PESL n ℤ ≃* Matrix.SpecialLinearGroup n ℤ :=
  peslEquivQuotientCenter.trans <|
    (QuotientGroup.quotientMulEquivOfEq ((center_esl_int_eq_zpowers_negOne_of_odd hcard hodd).trans
        (ker_eslToSLRetractOfOdd hodd).symm)).trans
      (QuotientGroup.quotientKerEquivOfSurjective (eslToSLRetractOfOdd hodd)
        (eslToSLRetractOfOdd_surjective hodd))
/-- Odd-dimension isomorphism `PESL n ℤ ≃* PSL n ℤ`. -/
noncomputable def peslEquivPSLIntOfOdd (hcard : 2 ≤ Fintype.card n)
    (hodd : Odd (Fintype.card n)) : PESL n ℤ ≃* ProjectiveSpecialLinearGroup n ℤ :=
  (peslEquivSLIntOfOdd hcard hodd).trans (slEquivPSLIntOfOdd hodd)
/-- Every matrix $s \in \mathrm{SL}_2(\mathbb{Z})$ with $s^2 = 1$ equals $\pm I$. -/
theorem sl_fin2_int_eq_one_or_neg_one_of_sq_eq_one (s : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hs : s ^ 2 = 1) :
    (s : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨ (s : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
  have hsq : (s : Matrix (Fin 2) (Fin 2) ℤ) * (s : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    simpa [sq] using congrArg Subtype.val hs
  set a := (s : Matrix (Fin 2) (Fin 2) ℤ) 0 0; set b := (s : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set c := (s : Matrix (Fin 2) (Fin 2) ℤ) 1 0; set d := (s : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hd : a * d - b * c = 1 := by
    rw [← Matrix.det_fin_two]; exact Matrix.SpecialLinearGroup.det_coe s
  have h00 : a * a + b * c = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 0) 0
  have h01 : a * b + b * d = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 0) 1
  have h10 : c * a + d * c = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 1) 0
  have h11 : c * b + d * d = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 1) 1
  have htr : a * (a + d) = 2 := by linear_combination h00 + hd
  have htr_d : d * (a + d) = 2 := by linear_combination h11 + hd
  have htr_ne : a + d ≠ 0 := by intro h0; rw [h0, mul_zero] at htr; omega
  have hb0 : b = 0 :=
    (mul_eq_zero.mp (by linear_combination h01 : b * (a + d) = 0)).resolve_right htr_ne
  have hc0 : c = 0 :=
    (mul_eq_zero.mp (by linear_combination h10 : c * (a + d) = 0)).resolve_right htr_ne
  have ha2 : a * a = 1 := by rw [hb0, zero_mul, add_zero] at h00; exact h00
  have had : a = d := by
    have := (mul_eq_zero.mp
      (by linear_combination htr - htr_d : (a - d) * (a + d) = 0)).resolve_right htr_ne
    omega
  rcases mul_eq_zero.mp (by linear_combination ha2 : (a - 1) * (a + 1) = 0) with h | h
  · left; ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, b, c, d, show a = 1 by omega, ← had, hb0, hc0]
  · right; ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, b, c, d, show a = -1 by omega, ← had, hb0, hc0]

private theorem closure_involutions_esl_fin2_int_eq_top :
    let i1 : ESL (Fin 2) ℤ := mkESL !![-1, 1; 0, 1] (Or.inr (by simp [Matrix.det_fin_two]))
    Subgroup.closure ({swapMatrixESL, i1, elemDiagESL (0 : Fin 2)} : Set (ESL (Fin 2) ℤ)) =
      ⊤ := by
  intro i1
  let H := Subgroup.closure ({swapMatrixESL, i1, elemDiagESL (0 : Fin 2)} : Set (ESL (Fin 2) ℤ))
  have hswap : swapMatrixESL (R := ℤ) ∈ H := Subgroup.subset_closure (by simp)
  have hi1 : i1 ∈ H := Subgroup.subset_closure (by simp)
  have hD0 : elemDiagESL (R := ℤ) (0 : Fin 2) ∈ H := Subgroup.subset_closure (by simp)
  have ht01 : slToESL (Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide)
      (1 : ℤ)) ∈ H := by
    have heq : i1 * elemDiagESL (R := ℤ) (0 : Fin 2) =
        slToESL (Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) 1) := by
      apply esl_ext; rw [eslVal_mul, eslVal_elemDiagESL, eslVal_slToESL]
      simp only [i1, eslVal_mkESL, Matrix.SpecialLinearGroup.transvection_coe]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [← heq]; exact mul_mem hi1 hD0
  have ht10 : slToESL (Matrix.SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide)
      (1 : ℤ)) ∈ H := by
    have heq : swapMatrixESL * slToESL (Matrix.SpecialLinearGroup.transvection
        (show (0 : Fin 2) ≠ 1 by decide) (1 : ℤ)) * swapMatrixESL =
        slToESL (Matrix.SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) 1) := by
      apply esl_ext
      rw [eslVal_mul, eslVal_mul, eslVal_swapMatrixESL, eslVal_slToESL, eslVal_slToESL]
      simp only [Matrix.SpecialLinearGroup.transvection_coe]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    rw [← heq]; exact mul_mem (mul_mem hswap ht01) hswap
  have hsl : slSubgroupESL (n := Fin 2) (R := ℤ) ≤ H := by
    have hcomap : (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ≤ H.comap slToESL := by
      rw [← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top,
        Subgroup.closure_le]
      rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, TransvectionStruct.toSpecialLinearGroup_def,
        show Matrix.SpecialLinearGroup.transvection hij c =
          (Matrix.SpecialLinearGroup.transvection hij (1 : ℤ)) ^ c by
          rw [Matrix.SpecialLinearGroup.transvection_zpow, smul_eq_mul, mul_one], map_zpow]
      apply Subgroup.zpow_mem
      fin_cases i <;> fin_cases j <;> [exact (hij rfl).elim; exact ht01; exact ht10;
        exact (hij rfl).elim]
    intro g hg; obtain ⟨s, rfl⟩ := exists_slToESL_of_det_eq_one (mem_slSubgroupESL_iff.mp hg)
    exact hcomap (Subgroup.mem_top s)
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one hsl (by simp)
    (det_elemDiagESL (R := ℤ) (0 : Fin 2))

/-- In dimension $n = 2$, there is NO surjective group homomorphism
`ESL (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℤ`. -/
theorem not_exists_surjective_hom_esl_fin2_int_to_sl :
    ¬ ∃ φ : ESL (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℤ, Function.Surjective φ := by
  rintro ⟨φ, hsurj⟩
  let i1 : ESL (Fin 2) ℤ := mkESL !![-1, 1; 0, 1] (Or.inr (by simp [Matrix.det_fin_two]))
  have hi1_sq : i1 ^ 2 = 1 := esl_ext <| by
    rw [eslVal_pow, sq, eslVal_one]; simp only [i1, eslVal_mkESL]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ)
  have hmemZ : ∀ g : ESL (Fin 2) ℤ, g ^ 2 = 1 → φ g ∈ Z := fun g hg ↦ by
    rcases sl_fin2_int_eq_one_or_neg_one_of_sq_eq_one (φ g)
      (by rw [← map_pow, hg, map_one]) with h1 | hm1
    · rw [show φ g = 1 from Subtype.ext h1]; exact one_mem _
    · rw [Subgroup.mem_center_iff]; intro s; exact Subtype.ext (by simp [hm1])
  have hle : (⊤ : Subgroup (ESL (Fin 2) ℤ)) ≤ Z.comap φ := by
    rw [← closure_involutions_esl_fin2_int_eq_top, Subgroup.closure_le]
    intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    rcases hg with rfl | rfl | rfl
    · exact hmemZ _ swapMatrixESL_sq
    · exact hmemZ _ hi1_sq
    · exact hmemZ _ (elemDiagESL_sq _)
  let t : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) 1
  obtain ⟨g, hg⟩ := hsurj t
  rcases Matrix.SpecialLinearGroup.mem_center_iff.mp
    (hg ▸ Subgroup.mem_comap.mp (hle (Subgroup.mem_top g))) with ⟨r, _, hscalar⟩
  have h01 := congrFun (congrFun hscalar 0) 1
  simp only [t, Matrix.scalar_apply, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.diagonal_apply_ne, ne_eq, Fin.zero_ne_one, not_false_eq_true, Matrix.add_apply,
    Matrix.one_apply_ne, Matrix.single_apply, and_self, ↓reduceIte, zero_add] at h01
  omega

private theorem fg_sl_int (m : ℕ) : Group.FG (Matrix.SpecialLinearGroup (Fin m) ℤ) := by
  let f : {p : Fin m × Fin m // p.1 ≠ p.2} → Matrix.SpecialLinearGroup (Fin m) ℤ :=
    fun p ↦ Matrix.SpecialLinearGroup.transvection p.2 1
  refine Group.fg_iff.mpr ⟨Set.range f, ?_, Set.finite_range f⟩
  rw [eq_top_iff, ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top,
    Subgroup.closure_le]
  rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
  rw [SetLike.mem_coe, TransvectionStruct.toSpecialLinearGroup_def,
    show Matrix.SpecialLinearGroup.transvection hij c =
      (Matrix.SpecialLinearGroup.transvection hij (1 : ℤ)) ^ c by
      rw [Matrix.SpecialLinearGroup.transvection_zpow, smul_eq_mul, mul_one]]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure
    (show Matrix.SpecialLinearGroup.transvection hij (1 : ℤ) ∈ Set.range f from
      ⟨⟨(i, j), hij⟩, rfl⟩)) c

private theorem residuallyFinite_sl_int (m : ℕ) :
    Group.ResiduallyFinite (Matrix.SpecialLinearGroup (Fin m) ℤ) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
  have hex : ∃ i j : Fin m,
      (g : Matrix (Fin m) (Fin m) ℤ) i j ≠ (1 : Matrix (Fin m) (Fin m) ℤ) i j := by
    by_contra hall; push Not at hall; exact hg (Subtype.ext (Matrix.ext hall))
  obtain ⟨i, j, hij⟩ := hex
  let d : ℤ := (g : Matrix (Fin m) (Fin m) ℤ) i j - (1 : Matrix (Fin m) (Fin m) ℤ) i j
  let N : ℕ := d.natAbs + 1
  have : NeZero N := ⟨Nat.succ_ne_zero _⟩
  refine ⟨Matrix.SpecialLinearGroup (Fin m) (ZMod N), inferInstance, inferInstance,
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)), fun hmap ↦ ?_⟩
  have hcast : (d : ZMod N) = 0 := by
    have h0 : ((g : Matrix (Fin m) (Fin m) ℤ) i j : ZMod N) =
        (1 : Matrix (Fin m) (Fin m) (ZMod N)) i j :=
      congrFun (congrFun (congrArg Subtype.val hmap) i) j
    have hone : (1 : Matrix (Fin m) (Fin m) (ZMod N)) i j =
        (((1 : Matrix (Fin m) (Fin m) ℤ) i j : ℤ) : ZMod N) := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hone] at h0; rw [Int.cast_sub, sub_eq_zero]; exact h0
  have hle : N ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hij))
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd d N).mp hcast))
  omega

/-- **Erratum disproof of Remark 1.4 in ALL even dimensions**: for every $k \ge 1$, there is NO
surjective group homomorphism `ESL (Fin (2 * k)) ℤ →* Matrix.SpecialLinearGroup (Fin (2 * k)) ℤ`.
-/
theorem not_exists_surjective_hom_esl_even_int_to_sl {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ φ : ESL (Fin (2 * k)) ℤ →* Matrix.SpecialLinearGroup (Fin (2 * k)) ℤ,
      Function.Surjective φ := by
  by_cases hk1 : k = 1
  · subst hk1; exact not_exists_surjective_hom_esl_fin2_int_to_sl
  rintro ⟨φ, hsurj⟩
  have hcomp_surj : Function.Surjective (φ.comp (slToESL (n := Fin (2 * k)) (R := ℤ))) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff,
      ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top, Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    rw [SetLike.mem_coe, TransvectionStruct.toSpecialLinearGroup_def]
    have hcard : 0 < ((Finset.univ.erase i).erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
    obtain ⟨l, hl⟩ := Finset.card_pos.mp hcard
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hil : i ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
    obtain ⟨a, ha⟩ := hsurj (Matrix.SpecialLinearGroup.transvection hil c)
    obtain ⟨b, hb⟩ := hsurj (Matrix.SpecialLinearGroup.transvection hlj 1)
    have hdet1 : (eslVal (a * b * a⁻¹ * b⁻¹)).det = 1 := by
      have hi : ∀ u : ESL (Fin (2 * k)) ℤ, (eslVal u⁻¹).det = (eslVal u).det := fun u ↦ by
        have h1 : (eslVal u).det * (eslVal u⁻¹).det = 1 := by
          rw [← Matrix.det_mul, ← eslVal_mul, mul_inv_cancel, eslVal_one, Matrix.det_one]
        rcases eslVal_det_eq_one_or_neg_one u with hu | hu <;> rw [hu] at h1 <;> omega
      rw [eslVal_mul, eslVal_mul, eslVal_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
        hi a, hi b]
      rcases eslVal_det_eq_one_or_neg_one a with ha' | ha' <;>
        rcases eslVal_det_eq_one_or_neg_one b with hb' | hb' <;> simp [ha', hb']
    obtain ⟨s, hs⟩ := exists_slToESL_of_det_eq_one hdet1
    refine ⟨s, ?_⟩
    rw [MonoidHom.comp_apply, hs, map_mul, map_mul, map_mul, map_inv, map_inv, ha, hb]
    simpa [commutatorElement_def, mul_one] using
      Matrix.SpecialLinearGroup.commutatorElement_transvection hil hlj hij c 1
  have : Group.FG (Matrix.SpecialLinearGroup (Fin (2 * k)) ℤ) := fg_sl_int (2 * k)
  have : Group.ResiduallyFinite (Matrix.SpecialLinearGroup (Fin (2 * k)) ℤ) :=
    residuallyFinite_sl_int (2 * k)
  have hinj : Function.Injective (φ.comp (slToESL (n := Fin (2 * k)) (R := ℤ))) :=
    Group.ResiduallyFinite.injective_of_surjective hcomp_surj
  let d0 : ESL (Fin (2 * k)) ℤ := elemDiagESL ⟨0, by omega⟩
  obtain ⟨s₀, hs₀⟩ := hcomp_surj (φ d0)
  let h : ESL (Fin (2 * k)) ℤ := slToESL s₀⁻¹ * d0
  have hφh : φ h = 1 := by
    simp only [h, map_mul, map_inv]; rw [show φ (slToESL s₀) = φ d0 from hs₀, inv_mul_cancel]
  have hdet_h : (eslVal h).det = -1 := by
    rw [eslVal_mul, Matrix.det_mul, eslVal_slToESL, Matrix.SpecialLinearGroup.det_coe, one_mul,
      det_elemDiagESL]
  have hcomm_sl : ∀ x : Matrix.SpecialLinearGroup (Fin (2 * k)) ℤ,
      slToESL x * h = h * slToESL x := fun x ↦ by
    have hc_sl : h * slToESL x * h⁻¹ * (slToESL x)⁻¹ ∈ slSubgroupESL :=
      mul_mem (slSubgroupESL_normal.conj_mem _ (mem_slSubgroupESL_iff.mpr (by simp)) h)
        (inv_mem (mem_slSubgroupESL_iff.mpr (by simp)))
    obtain ⟨t, ht⟩ := exists_slToESL_of_det_eq_one (mem_slSubgroupESL_iff.mp hc_sl)
    have ht1 : t = 1 := hinj <| by
      simp only [MonoidHom.comp_apply, ht, map_one, map_mul, map_inv, hφh]; group
    rw [ht1, map_one] at ht
    exact (by simpa [mul_assoc] using congrArg (· * (slToESL x * h)) ht.symm :
      h * slToESL x = slToESL x * h).symm
  have hcenter : h ∈ Subgroup.center (ESL (Fin (2 * k)) ℤ) :=
    Subgroup.mem_center_iff.mpr fun g ↦ by
      rcases eslVal_det_eq_one_or_neg_one g with hg1 | hgm1
      · obtain ⟨x, rfl⟩ := exists_slToESL_of_det_eq_one hg1; exact hcomm_sl x
      · obtain ⟨x, hx⟩ := exists_slToESL_of_det_eq_one (by
          rw [eslVal_mul, Matrix.det_mul, hgm1, hdet_h]; ring : (eslVal (g * h)).det = 1)
        exact mul_right_cancel (b := h) (calc g * h * h = slToESL x * h := by rw [hx]
          _ = h * slToESL x := hcomm_sl x
          _ = h * g * h := by rw [hx, ← mul_assoc])
  rcases (mem_center_esl_iff_scalar (by rw [Fintype.card_fin]; omega) h).mp hcenter with
    ⟨a, _, hval⟩
  rw [hval, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_comm 2 k, pow_mul] at hdet_h
  have hsq : 0 ≤ (a ^ k) ^ 2 := sq_nonneg (a ^ k)
  omega

/-- In every odd dimension $|n|$, there exists a surjective homomorphism
`ESL n ℤ →* Matrix.SpecialLinearGroup n ℤ`, given by `eslToSLRetractOfOdd`. -/
theorem exists_surjective_hom_esl_int_to_sl_of_odd (hodd : Odd (Fintype.card n)) :
    ∃ φ : ESL n ℤ →* Matrix.SpecialLinearGroup n ℤ, Function.Surjective φ :=
  ⟨eslToSLRetractOfOdd hodd, eslToSLRetractOfOdd_surjective hodd⟩

/-- **Sharp characterization repairing Remark 1.4**: for every $m \ge 1$, a surjective group
homomorphism `ESL (Fin m) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ` exists if and only if $m$ is
odd. -/
theorem exists_surjective_hom_esl_int_to_sl_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ φ : ESL (Fin m) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ, Function.Surjective φ) ↔
      Odd m :=
  ⟨fun hex ↦ by
    by_contra hnot; rcases Nat.not_odd_iff_even.mp hnot with ⟨k, rfl⟩
    rw [← two_mul] at hex hm; exact not_exists_surjective_hom_esl_even_int_to_sl (by omega) hex,
   fun hodd ↦ exists_surjective_hom_esl_int_to_sl_of_odd (by rwa [Fintype.card_fin])⟩

/-- Witness that the odd-dimension formula $\mathfrak{C}(A) = \det(A) \cdot A$ does not land in
$\mathrm{SL}_{2k}(\mathbb{Z})$ in even dimensions $2k$ ($k \ge 1$): on
$D_1 \in \mathrm{ESL}_{2k}(\mathbb{Z})$, $\det(\det(D_1) \cdot D_1) = -1 \ne 1$. -/
theorem det_retractFormula_elemDiagESL_even_ne_one {k : ℕ} (hk : 1 ≤ k) :
    let g : ESL (Fin (2 * k)) ℤ := elemDiagESL ⟨0, by omega⟩
    ((eslVal g).det • eslVal g).det = -1 ∧ ((eslVal g).det • eslVal g).det ≠ 1 := by
  intro g
  have hdet : ((eslVal g).det • eslVal g).det = -1 := by
    rw [Matrix.det_smul, Fintype.card_fin, det_elemDiagESL, (even_two_mul k).neg_one_pow, one_mul]
  exact ⟨hdet, by rw [hdet]; decide⟩

end OddDimAndRetract

/-! ### 5. Exact Regimes for `Z(SL) ≤ Z(ESL)` and `pslToPESL` over a Field -/

section FieldRegimes

variable {n : Type*} [DecidableEq n] [Fintype n] {F : Type*} [Field F]

/-- `pslToPESL` is ALWAYS injective over any commutative ring $R$. -/
theorem pslToPESL_injective {R : Type*} [CommRing R] :
    Function.Injective (pslToPESL (n := n) (R := R)) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro q hq
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center (Matrix.SpecialLinearGroup n R)) q
  change pslToPESL (s : ProjectiveSpecialLinearGroup n R) = 1 at hq
  rw [pslToPESL_mk, ← MonoidHom.mem_ker, ker_peslMk] at hq
  rw [Subgroup.mem_bot]
  change (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup n R))) s = 1
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  exact sl_mem_center_of_slToESL_mem_center hq

/-- `(pslToPESL).range` is ALWAYS normal in `PESL n R`. -/
theorem range_pslToPESL_normal {R : Type*} [CommRing R] :
    (pslToPESL (n := n) (R := R)).range.Normal where
  conj_mem x hx g := by
    rcases hx with ⟨q, rfl⟩
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective
      (Subgroup.center (Matrix.SpecialLinearGroup n R)) q
    obtain ⟨h, rfl⟩ := peslMk_surjective g
    have hconj : h * slToESL s * h⁻¹ ∈ slSubgroupESL (n := n) (R := R) :=
      slSubgroupESL_normal.conj_mem _ (mem_slSubgroupESL_iff.mpr (by simp)) h
    obtain ⟨t, ht⟩ := exists_slToESL_of_det_eq_one (mem_slSubgroupESL_iff.mp hconj)
    refine ⟨(t : ProjectiveSpecialLinearGroup n R), ?_⟩
    rw [pslToPESL_mk, ht]
    change peslMk (h * slToESL s * h⁻¹) =
      peslMk h * pslToPESL (s : ProjectiveSpecialLinearGroup n R) * (peslMk h)⁻¹
    rw [pslToPESL_mk, map_mul, map_mul, map_inv]

/-- Regime 1 (`(1 : R) = -1`, characteristic $2$): `ESL = SL`, centers coincide (index $1$), and
`PSL n R ≃* PESL n R`. -/
theorem slSubgroupESL_eq_top_of_one_eq_neg_one {R : Type*} [CommRing R] (h : (1 : R) = -1) :
    slSubgroupESL (n := n) (R := R) = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [mem_slSubgroupESL_iff]
  exact (eslVal_det_eq_one_or_neg_one g).elim id (fun hm1 ↦ hm1.trans h.symm)

theorem map_center_sl_eq_center_esl_of_one_eq_neg_one {R : Type*} [CommRing R]
    (h : (1 : R) = -1) :
    (Subgroup.center (Matrix.SpecialLinearGroup n R)).map slToESL = Subgroup.center (ESL n R) := by
  refine le_antisymm (by rintro _ ⟨s, hs, rfl⟩; exact slToESL_mem_center_of_mem_center hs) ?_
  intro g hg
  have hg1 : (eslVal g).det = 1 := (mem_slSubgroupESL_iff (n := n) (R := R)).mp
    (slSubgroupESL_eq_top_of_one_eq_neg_one (n := n) h ▸ Subgroup.mem_top g)
  obtain ⟨s, rfl⟩ := exists_slToESL_of_det_eq_one hg1
  exact Subgroup.mem_map.mpr ⟨s, sl_mem_center_of_slToESL_mem_center hg, rfl⟩

theorem relIndex_center_eq_one_of_one_eq_neg_one {R : Type*} [CommRing R] (h : (1 : R) = -1) :
    ((Subgroup.center (Matrix.SpecialLinearGroup n R)).map slToESL).relIndex
      (Subgroup.center (ESL n R)) = 1 := by
  rw [Subgroup.relIndex_eq_one, map_center_sl_eq_center_esl_of_one_eq_neg_one h]

/-- Canonical isomorphism `PSL n R ≃* PESL n R` when `1 = -1` in $R$ (e.g. characteristic $2$). -/
noncomputable def pslEquivPESLOfOneEqNegOne {R : Type*} [CommRing R] (h : (1 : R) = -1) :
    ProjectiveSpecialLinearGroup n R ≃* PESL n R :=
  MulEquiv.ofBijective pslToPESL ⟨pslToPESL_injective, fun q ↦ by
    obtain ⟨g, rfl⟩ := peslMk_surjective q
    have hg1 : (eslVal g).det = 1 := (mem_slSubgroupESL_iff (n := n) (R := R)).mp
      (slSubgroupESL_eq_top_of_one_eq_neg_one (n := n) h ▸ Subgroup.mem_top g)
    obtain ⟨s, rfl⟩ := exists_slToESL_of_det_eq_one hg1
    exact ⟨(s : ProjectiveSpecialLinearGroup n R), pslToPESL_mk s⟩⟩

private noncomputable def scalarESL (a : F)
    (ha : a ^ Fintype.card n = 1 ∨ a ^ Fintype.card n = -1) : ESL n F :=
  mkESL (Matrix.diagonal (fun _ : n ↦ a)) (by
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]; exact ha)

private theorem scalarESL_mem_center (a : F)
    (ha : a ^ Fintype.card n = 1 ∨ a ^ Fintype.card n = -1) :
    scalarESL (n := n) a ha ∈ Subgroup.center (ESL n F) := by
  rw [Subgroup.mem_center_iff]
  intro g; apply esl_ext; simp only [scalarESL, eslVal_mul, eslVal_mkESL]
  ext i j; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- Regime 2 (`(1 : F) ≠ -1` and `∃ a : F, a ^ |n| = -1`): the center doubles in size
(`[Z(ESL) : Z(SL)] = 2`), and `pslToPESL` is an isomorphism `PSL n F ≃* PESL n F`. -/
theorem relIndex_center_eq_two_of_exists_pow_neg_one (h1ne : (1 : F) ≠ -1)
    (hex : ∃ a : F, a ^ Fintype.card n = -1) :
    ((Subgroup.center (Matrix.SpecialLinearGroup n F)).map slToESL).relIndex
      (Subgroup.center (ESL n F)) = 2 := by
  rcases hex with ⟨a, ha⟩
  let z : ESL n F := scalarESL a (Or.inr ha)
  have hz_center : z ∈ Subgroup.center (ESL n F) := scalarESL_mem_center a (Or.inr ha)
  have hz_det : (eslVal z).det = -1 := by simp [z, scalarESL, Matrix.det_diagonal, ha]
  rw [Subgroup.relIndex_eq_two_iff_exists_notMem_and]
  refine ⟨z, hz_center, ?_, fun b hb ↦ ?_⟩
  · rintro ⟨s, _, hs⟩
    have hd := congrArg (fun g : ESL n F ↦ (eslVal g).det) hs
    rw [eslVal_slToESL, Matrix.SpecialLinearGroup.det_coe, hz_det] at hd; exact h1ne hd
  · rcases eslVal_det_eq_one_or_neg_one b with hb1 | hbm1
    · obtain ⟨s, rfl⟩ := exists_slToESL_of_det_eq_one hb1
      exact Or.inr (Subgroup.mem_map.mpr ⟨s, sl_mem_center_of_slToESL_mem_center hb, rfl⟩)
    · obtain ⟨s, hs⟩ := exists_slToESL_of_det_eq_one
        (by rw [eslVal_mul, Matrix.det_mul, hbm1, hz_det]; ring : (eslVal (b * z)).det = 1)
      exact Or.inl (Subgroup.mem_map.mpr
        ⟨s, sl_mem_center_of_slToESL_mem_center (hs.symm ▸ mul_mem hb hz_center), hs⟩)

theorem pslToPESL_surjective_of_exists_pow_neg_one (hex : ∃ a : F, a ^ Fintype.card n = -1) :
    Function.Surjective (pslToPESL (n := n) (R := F)) := by
  rcases hex with ⟨a, ha⟩
  let z : ESL n F := scalarESL a (Or.inr ha)
  have hz_center : z ∈ Subgroup.center (ESL n F) := scalarESL_mem_center a (Or.inr ha)
  have hz_det : (eslVal z).det = -1 := by simp [z, scalarESL, Matrix.det_diagonal, ha]
  intro q; obtain ⟨g, rfl⟩ := peslMk_surjective q
  rcases eslVal_det_eq_one_or_neg_one g with hg1 | hgm1
  · obtain ⟨s, rfl⟩ := exists_slToESL_of_det_eq_one hg1
    exact ⟨(s : ProjectiveSpecialLinearGroup n F), pslToPESL_mk s⟩
  · obtain ⟨s, hs⟩ := exists_slToESL_of_det_eq_one
      (by rw [eslVal_mul, Matrix.det_mul, hgm1, hz_det]; ring : (eslVal (g * z)).det = 1)
    refine ⟨(s : ProjectiveSpecialLinearGroup n F), ?_⟩
    rw [pslToPESL_mk, hs, map_mul,
      (show peslMk z = 1 by rw [← MonoidHom.mem_ker, ker_peslMk]; exact hz_center), mul_one]

/-- Canonical isomorphism `PSL n F ≃* PESL n F` whenever `∃ a : F, a ^ |n| = -1`. -/
noncomputable def pslEquivPESLOfExistsPowNegOne (hex : ∃ a : F, a ^ Fintype.card n = -1) :
    ProjectiveSpecialLinearGroup n F ≃* PESL n F :=
  MulEquiv.ofBijective pslToPESL
    ⟨pslToPESL_injective, pslToPESL_surjective_of_exists_pow_neg_one hex⟩

/-- Regime 3 (`(1 : F) ≠ -1`, `2 ≤ |n|`, and `¬ ∃ a : F, a ^ |n| = -1`): the centers of
`SL n F` and `ESL n F` coincide (`Z(ESL) ≃* Z(SL)`), and `(pslToPESL).range` is a normal subgroup
of index $2$ in `PESL n F`. -/
theorem map_center_sl_eq_center_esl_of_not_exists_pow_neg_one (hcard : 2 ≤ Fintype.card n)
    (hno : ¬ ∃ a : F, a ^ Fintype.card n = -1) :
    (Subgroup.center (Matrix.SpecialLinearGroup n F)).map slToESL = Subgroup.center (ESL n F) := by
  refine le_antisymm (by rintro _ ⟨s, hs, rfl⟩; exact slToESL_mem_center_of_mem_center hs) ?_
  intro g hg
  rcases (mem_center_esl_iff_scalar hcard g).mp hg with ⟨a, ha1 | ham1, hval⟩
  · obtain ⟨s, rfl⟩ := exists_slToESL_of_det_eq_one
      (by rw [hval, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, ha1])
    exact Subgroup.mem_map.mpr ⟨s, sl_mem_center_of_slToESL_mem_center hg, rfl⟩
  · exact (hno ⟨a, ham1⟩).elim

/-- Center isomorphism `Z(ESL n F) ≃* Z(SL n F)` in Regime 3. -/
noncomputable def centerESLEquivCenterSLOfNotExistsPowNegOne (hcard : 2 ≤ Fintype.card n)
    (hno : ¬ ∃ a : F, a ^ Fintype.card n = -1) :
    Subgroup.center (ESL n F) ≃* Subgroup.center (Matrix.SpecialLinearGroup n F) :=
  ((Subgroup.equivMapOfInjective (Subgroup.center (Matrix.SpecialLinearGroup n F)) slToESL
    slToESL_injective).trans (MulEquiv.subgroupCongr
      (map_center_sl_eq_center_esl_of_not_exists_pow_neg_one hcard hno))).symm
theorem index_range_pslToPESL_eq_two_of_not_exists_pow_neg_one (h1ne : (1 : F) ≠ -1)
    (hcard : 2 ≤ Fintype.card n) (hno : ¬ ∃ a : F, a ^ Fintype.card n = -1) :
    (pslToPESL (n := n) (R := F)).range.index = 2 := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i0⟩ := (inferInstance : Nonempty n)
  let d : ESL n F := elemDiagESL i0
  have hd_det : (eslVal d).det = -1 := det_elemDiagESL i0
  rw [Subgroup.index_eq_two_iff_exists_notMem_and]; refine ⟨peslMk d, ?_, fun q ↦ ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective
      (Subgroup.center (Matrix.SpecialLinearGroup n F)) x
    change pslToPESL (s : ProjectiveSpecialLinearGroup n F) = peslMk d at hx
    rw [pslToPESL_mk] at hx
    have hmem : (slToESL s)⁻¹ * d ∈ Subgroup.center (ESL n F) := by
      rw [← ker_peslMk, MonoidHom.mem_ker, map_mul, map_inv, hx, inv_mul_cancel]
    rcases (map_center_sl_eq_center_esl_of_not_exists_pow_neg_one hcard hno).symm ▸ hmem with
      ⟨c, _, hc⟩
    have hdet := congrArg (fun g : ESL n F ↦ (eslVal g).det) hc
    have hinv_det : (eslVal (slToESL s)⁻¹).det = 1 := by
      rw [← map_inv, eslVal_slToESL, Matrix.SpecialLinearGroup.det_coe]
    rw [eslVal_slToESL, Matrix.SpecialLinearGroup.det_coe, eslVal_mul, Matrix.det_mul, hinv_det,
      one_mul, hd_det] at hdet; exact h1ne hdet
  · obtain ⟨g, rfl⟩ := peslMk_surjective q
    rcases eslVal_det_eq_one_or_neg_one g with hg1 | hgm1
    · obtain ⟨s, rfl⟩ := exists_slToESL_of_det_eq_one hg1
      exact Or.inr ⟨(s : ProjectiveSpecialLinearGroup n F), pslToPESL_mk s⟩
    · obtain ⟨s, hs⟩ := exists_slToESL_of_det_eq_one
        (by rw [eslVal_mul, Matrix.det_mul, hgm1, hd_det]; ring : (eslVal (g * d)).det = 1)
      exact Or.inl ⟨(s : ProjectiveSpecialLinearGroup n F), by rw [pslToPESL_mk, hs, map_mul]⟩
end FieldRegimes

/-! ### 6. Finite-Field Propositions & Theorems (Section 1) -/

section FiniteFieldResults
/-- For prime $p \equiv 3 \pmod 4$, $-1$ is a non-square in $\mathbb{F}_p$,
$Z(\mathrm{ESL}_2(\mathbb{F}_p)) \simeq Z(\mathrm{SL}_2(\mathbb{F}_p))$, and
$\mathrm{PSL}_2(\mathbb{F}_p)$ embeds as a normal subgroup of index $2$ in
$\mathrm{PESL}_2(\mathbb{F}_p)$. -/
theorem pesl_fin2_zmod_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ¬ IsSquare (-1 : ZMod p) ∧
    Nonempty (Subgroup.center (ESL (Fin 2) (ZMod p)) ≃*
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))) ∧
    ((Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))).map slToESL).relIndex
      (Subgroup.center (ESL (Fin 2) (ZMod p))) = 1 ∧
    (pslToPESL (n := Fin 2) (R := ZMod p)).range.Normal ∧
    (pslToPESL (n := Fin 2) (R := ZMod p)).range.index = 2 := by
  have h1ne := one_ne_neg_one_of_two_ne_zero (two_ne_zero_of_charP_prime (R := ZMod p) (by omega))
  have hnsq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; exact not_not.mpr hp
  have hno : ¬ ∃ a : ZMod p, a ^ Fintype.card (Fin 2) = -1 :=
    fun ⟨a, ha⟩ ↦ hnsq ⟨a, by simpa [sq] using ha.symm⟩
  refine ⟨hnsq, ⟨centerESLEquivCenterSLOfNotExistsPowNegOne (by decide) hno⟩, ?_,
    range_pslToPESL_normal, index_range_pslToPESL_eq_two_of_not_exists_pow_neg_one h1ne
      (by decide) hno⟩
  rw [Subgroup.relIndex_eq_one, map_center_sl_eq_center_esl_of_not_exists_pow_neg_one
    (by decide) hno]
/-- General even-dimension version ($n = 2k$, $k \ge 1$, $p \equiv 3 \pmod 4$): the centers
coincide and `PSL(2k, p) ◁ PESL(2k, p)` has index $2$. -/
theorem pesl_even_zmod_of_mod_four_eq_three {p k : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (hk : 1 ≤ k) :
    Nonempty (Subgroup.center (ESL (Fin (2 * k)) (ZMod p)) ≃*
      Subgroup.center (Matrix.SpecialLinearGroup (Fin (2 * k)) (ZMod p))) ∧
    (pslToPESL (n := Fin (2 * k)) (R := ZMod p)).range.Normal ∧
    (pslToPESL (n := Fin (2 * k)) (R := ZMod p)).range.index = 2 := by
  have h1ne := one_ne_neg_one_of_two_ne_zero (two_ne_zero_of_charP_prime (R := ZMod p) (by omega))
  have hnsq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; exact not_not.mpr hp
  have hno : ¬ ∃ a : ZMod p, a ^ Fintype.card (Fin (2 * k)) = -1 := fun ⟨a, ha⟩ ↦ by
    rw [Fintype.card_fin, mul_comm, pow_mul, sq] at ha; exact hnsq ⟨a ^ k, ha.symm⟩
  have hcard : 2 ≤ Fintype.card (Fin (2 * k)) := by rw [Fintype.card_fin]; omega
  exact ⟨⟨centerESLEquivCenterSLOfNotExistsPowNegOne hcard hno⟩, range_pslToPESL_normal,
    index_range_pslToPESL_eq_two_of_not_exists_pow_neg_one h1ne hcard hno⟩
/-- Erratum counterexample at $p = 2$: over $\mathbb{F}_2$, $-1 = 1$, so `ESL = SL`,
`PSL ≃* PESL`, and the center index `[Z(ESL) : Z(SL)]` is $1$ (not $2$) in even dimensions. -/
theorem relIndex_center_zmod_two_eq_one_even (k : ℕ) :
    ((Subgroup.center (Matrix.SpecialLinearGroup (Fin (2 * k)) (ZMod 2))).map slToESL).relIndex
      (Subgroup.center (ESL (Fin (2 * k)) (ZMod 2))) = 1 ∧
    Nonempty (ProjectiveSpecialLinearGroup (Fin (2 * k)) (ZMod 2) ≃*
      PESL (Fin (2 * k)) (ZMod 2)) :=
  ⟨relIndex_center_eq_one_of_one_eq_neg_one (by decide), ⟨pslEquivPESLOfOneEqNegOne (by decide)⟩⟩
/-- Erratum counterexample at $p = 2$ in odd dimensions: `[Z(ESL) : Z(SL)] = 1` (not $2$). -/
theorem relIndex_center_zmod_two_eq_one_odd (k : ℕ) :
    ((Subgroup.center (Matrix.SpecialLinearGroup (Fin (2 * k + 1)) (ZMod 2))).map
        slToESL).relIndex (Subgroup.center (ESL (Fin (2 * k + 1)) (ZMod 2))) = 1 ∧
    Nonempty (ProjectiveSpecialLinearGroup (Fin (2 * k + 1)) (ZMod 2) ≃*
      PESL (Fin (2 * k + 1)) (ZMod 2)) :=
  ⟨relIndex_center_eq_one_of_one_eq_neg_one (by decide), ⟨pslEquivPESLOfOneEqNegOne (by decide)⟩⟩
/-- For prime $p \equiv 1 \pmod 4$, $-1$ is a square in $\mathbb{F}_p$,
`[Z(ESL_2(p)) : Z(SL_2(p))] = 2`, `PSL_2(p) ≃* PESL_2(p)`, `PESL_2(p)` is simple, and
`ESL_2(p)` is inner-automorphism simple (`IsInnSimple`) with zero exceptions. -/
theorem pesl_fin2_zmod_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    IsSquare (-1 : ZMod p) ∧
    ((Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))).map slToESL).relIndex
      (Subgroup.center (ESL (Fin 2) (ZMod p))) = 2 ∧
    Nonempty (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p) ≃* PESL (Fin 2) (ZMod p)) ∧
    IsSimpleGroup (PESL (Fin 2) (ZMod p)) ∧ IsInnSimple (ESL (Fin 2) (ZMod p)) := by
  have h1ne := one_ne_neg_one_of_two_ne_zero (two_ne_zero_of_charP_prime (R := ZMod p) (by omega))
  have hsq : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hex : ∃ a : ZMod p, a ^ Fintype.card (Fin 2) = -1 := by
    rcases hsq with ⟨a, ha⟩; exact ⟨a, by simpa [sq] using ha.symm⟩
  let e := pslEquivPESLOfExistsPowNegOne (n := Fin 2) hex
  have hp4 : 4 ≤ Nat.card (ZMod p) := by
    rw [Nat.card_zmod]; have := (Fact.out : p.Prime).two_le; omega
  have : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) :=
    ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard hp4
  have : IsSimpleGroup (PESL (Fin 2) (ZMod p)) := e.symm.isSimpleGroup
  exact ⟨hsq, relIndex_center_eq_two_of_exists_pow_neg_one h1ne hex, ⟨e⟩, inferInstance,
    (isInnSimple_iff _).mpr peslEquivQuotientCenter.symm.isSimpleGroup⟩
/-- Criterion for solvability of $x^{2k} = -1$ in a finite field $\mathbb{F}_{p^m}$ of odd
characteristic: a solution exists iff $(p^m - 1) / \gcd(p^m - 1, 2k)$ is even. -/
theorem exists_pow_two_mul_eq_neg_one_galoisField_iff {p m k : ℕ} [Fact p.Prime] (hm : m ≠ 0)
    (hp : p ≠ 2) :
    (∃ x : GaloisField p m, x ^ (2 * k) = -1) ↔
      Even ((p ^ m - 1) / Nat.gcd (p ^ m - 1) (2 * k)) := by
  classical
  have hu_card : Nat.card (GaloisField p m)ˣ = p ^ m - 1 := by
    rw [Nat.card_units, GaloisField.card p m hm]
  have h1ne : (1 : GaloisField p m) ≠ -1 :=
    one_ne_neg_one_of_two_ne_zero (two_ne_zero_of_charP_prime hp)
  have hpm_odd : Odd (p ^ m) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  have hpm_pos : 1 < p ^ m := by
    have : 2 ^ 1 ≤ p ^ m := (Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hm)).trans
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le m)
    omega
  set N := p ^ m - 1
  have hN_even : Even N := by rcases hpm_odd with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have hN_pos : 0 < N := by omega
  obtain ⟨g, hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (GaloisField p m)ˣ)).mp
    inferInstance
  rw [hu_card] at hg; set d := Nat.gcd N (2 * k)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (2 * k) hN_pos
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_left N (2 * k)
  have hd_dvd_2k : d ∣ 2 * k := Nat.gcd_dvd_right N (2 * k)
  have hneg1_eq : (-1 : (GaloisField p m)ˣ) = g ^ (N / 2) := by
    have hhalf_sq : (g ^ (N / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp hN_even), ← hg, pow_orderOf_eq_one]
    have hhalf_ne : g ^ (N / 2) ≠ 1 := fun h1 ↦ by
      have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [hg] at hdvd
      have hN2_pos : 0 < N / 2 := by
        rcases hN_even with ⟨r, hr⟩; rw [hr, ← two_mul, Nat.mul_div_cancel_left r (by decide)]
        omega
      have := Nat.le_of_dvd hN2_pos hdvd; omega
    have hval_sq : ((g ^ (N / 2) : (GaloisField p m)ˣ) : GaloisField p m) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hhalf_sq, Units.val_one]
    exact (sq_eq_one_iff.mp hval_sq).elim (fun h1 ↦ (hhalf_ne (Units.ext h1)).elim)
      (fun hm1 ↦ (Units.ext hm1).symm)
  constructor
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; by_cases hk0 : 2 * k = 0
      · rw [hk0, pow_zero] at hx; exact h1ne hx
      · rw [zero_pow hk0] at hx; exact (neg_ne_zero.mpr one_ne_zero) hx.symm
    let u : (GaloisField p m)ˣ := Units.mk0 x hx0
    have hu : u ^ (2 * k) = -1 := Units.ext (by simpa [u] using hx)
    have hpow_one : (u ^ (2 * k)) ^ (N / d) = 1 := by
      rw [← pow_mul]; rcases hd_dvd_2k with ⟨c, hc⟩
      have hdvd : 2 * k * (N / d) = N * c := by
        rw [hc, mul_right_comm, Nat.mul_div_cancel' hd_dvd_N]
      rw [hdvd, pow_mul, ← hu_card, pow_card_eq_one', one_pow]
    rw [hu] at hpow_one
    exact (neg_one_pow_eq_one_iff_even h1ne.symm).mp
      (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow_one)
  · intro heven
    have h2d_dvd : 2 * d ∣ N := by
      rcases heven with ⟨r, hr⟩; exact ⟨r, by rw [← Nat.mul_div_cancel' hd_dvd_N, hr]; ring⟩
    have hodd_q : Odd (2 * k / d) := by
      by_contra hnot; rw [Nat.not_odd_iff_even] at hnot
      have h2_gcd : 2 ∣ Nat.gcd (N / d) (2 * k / d) :=
        Nat.dvd_gcd (even_iff_two_dvd.mp heven) (even_iff_two_dvd.mp hnot)
      rw [(Nat.coprime_div_gcd_div_gcd hd_pos).gcd_eq_one] at h2_gcd; omega
    let t : ℕ := N / (2 * d)
    have h2k_mul_t : 2 * k * t = (2 * k / d) * (N / 2) := by
      have h1 : 2 * (d * t) = N := by rw [← mul_assoc, Nat.mul_div_cancel' h2d_dvd]
      have h2 : d * t = N / 2 := by rw [← h1, Nat.mul_div_cancel_left _ (by decide)]
      rw [← h2, ← mul_assoc, Nat.div_mul_cancel hd_dvd_2k]
    refine ⟨((g ^ t : (GaloisField p m)ˣ) : GaloisField p m), ?_⟩
    have hu_eq : (g ^ t) ^ (2 * k) = -1 := by
      rw [← pow_mul, mul_comm, h2k_mul_t, mul_comm, pow_mul, ← hneg1_eq, hodd_q.neg_one_pow]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu_eq

private theorem prime_ne_two_of_neg_one_pow_div_gcd_eq_one {p m k : ℕ} [Fact p.Prime]
    (hm : m ≠ 0) (hcond : (-1 : ℤ) ^ ((p ^ m - 1) / Nat.gcd (p ^ m - 1) (2 * k)) = 1) :
    p ≠ 2 := by
  intro hp2; subst hp2
  have heven : Even ((2 ^ m - 1) / Nat.gcd (2 ^ m - 1) (2 * k)) :=
    (neg_one_pow_eq_one_iff_even (by decide)).mp hcond
  have h2dvd : 2 ∣ 2 ^ m - 1 :=
    dvd_trans (even_iff_two_dvd.mp heven) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have h2pow : 2 ∣ 2 ^ m := dvd_pow_self 2 hm
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  rcases h2pow with ⟨a, ha⟩; rcases h2dvd with ⟨b, hb⟩; omega

/-- Over `GaloisField p m` ($m \ne 0$) under $(-1)^{(p^m - 1)/\gcd(p^m - 1, 2k)} = 1$, the center
index is $2$ and
`PSL (Fin (2 * k)) (GaloisField p m) ≃* PESL (Fin (2 * k)) (GaloisField p m)`. -/
theorem pesl_even_galoisField_of_neg_one_pow_eq_one {p m k : ℕ} [Fact p.Prime] (hm : m ≠ 0)
    (hcond : (-1 : ℤ) ^ ((p ^ m - 1) / Nat.gcd (p ^ m - 1) (2 * k)) = 1) :
    ((Subgroup.center (Matrix.SpecialLinearGroup (Fin (2 * k))
        (GaloisField p m))).map slToESL).relIndex
      (Subgroup.center (ESL (Fin (2 * k)) (GaloisField p m))) = 2 ∧
    Nonempty (ProjectiveSpecialLinearGroup (Fin (2 * k)) (GaloisField p m) ≃*
      PESL (Fin (2 * k)) (GaloisField p m)) := by
  have hp : p ≠ 2 := prime_ne_two_of_neg_one_pow_div_gcd_eq_one hm hcond
  have hex : ∃ x : GaloisField p m, x ^ Fintype.card (Fin (2 * k)) = -1 := by
    rw [Fintype.card_fin]
    exact (exists_pow_two_mul_eq_neg_one_galoisField_iff hm hp).mpr
      ((neg_one_pow_eq_one_iff_even (by decide)).mp hcond)
  have h1ne := one_ne_neg_one_of_two_ne_zero
    (two_ne_zero_of_charP_prime (R := GaloisField p m) hp)
  exact ⟨relIndex_center_eq_two_of_exists_pow_neg_one h1ne hex,
    ⟨pslEquivPESLOfExistsPowNegOne hex⟩⟩

/-- For every odd dimension $n = 2k + 1 \ge 3$ ($k \ge 1$) and every prime $p$,
`PSL(2k+1, p) ≃* PESL(2k+1, p)`, `PESL(2k+1, p)` is simple, and `ESL(2k+1, p)` is
inner-automorphism simple (`IsInnSimple`). -/
theorem pesl_odd_zmod {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    Nonempty (ProjectiveSpecialLinearGroup (Fin (2 * k + 1)) (ZMod p) ≃*
      PESL (Fin (2 * k + 1)) (ZMod p)) ∧
    IsSimpleGroup (PESL (Fin (2 * k + 1)) (ZMod p)) ∧
    IsInnSimple (ESL (Fin (2 * k + 1)) (ZMod p)) := by
  have hex : ∃ a : ZMod p, a ^ Fintype.card (Fin (2 * k + 1)) = -1 :=
    ⟨-1, by rw [Fintype.card_fin]; exact (odd_two_mul_add_one k).neg_one_pow⟩
  let e := pslEquivPESLOfExistsPowNegOne (n := Fin (2 * k + 1)) hex
  have : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin (2 * k + 1)) (ZMod p)) :=
    ProjectiveSpecialLinearGroup.isSimpleGroup_of_three_le_card (by rw [Fintype.card_fin]; omega)
  have : IsSimpleGroup (PESL (Fin (2 * k + 1)) (ZMod p)) := e.symm.isSimpleGroup
  exact ⟨⟨e⟩, inferInstance, (isInnSimple_iff _).mpr peslEquivQuotientCenter.symm.isSimpleGroup⟩

/-- For every odd dimension $2k + 1$ and odd prime $p \ne 2$,
`[Z(ESL(2k+1, p)) : Z(SL(2k+1, p))] = 2`. -/
theorem relIndex_center_odd_zmod_eq_two {p k : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ((Subgroup.center (Matrix.SpecialLinearGroup (Fin (2 * k + 1)) (ZMod p))).map
        slToESL).relIndex
      (Subgroup.center (ESL (Fin (2 * k + 1)) (ZMod p))) = 2 :=
  relIndex_center_eq_two_of_exists_pow_neg_one
    (one_ne_neg_one_of_two_ne_zero (two_ne_zero_of_charP_prime (R := ZMod p) hp))
    ⟨-1, by rw [Fintype.card_fin]; exact (odd_two_mul_add_one k).neg_one_pow⟩

end FiniteFieldResults

/-! ### 7. Index of `ESL_m(𝔽_5)` and `ESL_m(𝔽_4)` inside `GL_m` -/

section DetIndexSpecialCases

private theorem gl_det_surjective {m : ℕ} (hm : 1 ≤ m) {R : Type*} [CommRing R] :
    Function.Surjective (Matrix.GeneralLinearGroup.det : GL (Fin m) R →* Rˣ) := fun u ↦ by
  let M : Matrix (Fin m) (Fin m) R :=
    Matrix.diagonal (Function.update (fun _ : Fin m ↦ (1 : R)) ⟨0, hm⟩ (u : R))
  have hdet : M.det = (u : R) := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
  refine ⟨Matrix.GeneralLinearGroup.mk'' M (by rw [hdet]; exact u.isUnit), Units.ext ?_⟩
  rw [Matrix.GeneralLinearGroup.val_det_apply]; simpa using hdet

private def pmOneUnitsSubgroup (R : Type*) [CommRing R] : Subgroup Rˣ where
  carrier := {u : Rˣ | (u : R) = 1 ∨ (u : R) = -1}
  one_mem' := Or.inl rfl
  mul_mem' := fun {a b} ha hb ↦ by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at ha hb ⊢
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  inv_mem' := fun {a} ha ↦ by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rcases ha with ha | ha
    · left; rw [show a = 1 from Units.ext ha]; simp
    · right; rw [show a = -1 from Units.ext ha]; simp

private theorem mem_pmOneUnitsSubgroup_iff {R : Type*} [CommRing R] {u : Rˣ} :
    u ∈ pmOneUnitsSubgroup R ↔ (u : R) = 1 ∨ (u : R) = -1 := Iff.rfl

private theorem extendedSpecialLinearGroup_eq_comap_det {m : ℕ} {R : Type*} [CommRing R] :
    extendedSpecialLinearGroup (Fin m) R =
      (pmOneUnitsSubgroup R).comap Matrix.GeneralLinearGroup.det := by
  ext g; rw [mem_extendedSpecialLinearGroup_iff, Subgroup.mem_comap]; rfl

/-- For every $m \ge 1$, `ESL_m(𝔽_5) ◁ GL_m(𝔽_5)` with index $2$. -/
theorem index_extendedSpecialLinearGroup_zmod_five {m : ℕ} (hm : 1 ≤ m) :
    (extendedSpecialLinearGroup (Fin m) (ZMod 5)).Normal ∧
    (extendedSpecialLinearGroup (Fin m) (ZMod 5)).index = 2 := by
  refine ⟨extendedSpecialLinearGroup_normal, ?_⟩
  rw [extendedSpecialLinearGroup_eq_comap_det,
    Subgroup.index_comap_of_surjective (pmOneUnitsSubgroup (ZMod 5)) (gl_det_surjective hm),
    Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨⟨2, 3, by decide, by decide⟩,
    by rw [mem_pmOneUnitsSubgroup_iff]; change ¬ ((2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = -1); decide,
    fun b ↦ ?_⟩
  rw [mem_pmOneUnitsSubgroup_iff, mem_pmOneUnitsSubgroup_iff, Units.val_mul]
  change ((b : ZMod 5) * 2 = 1 ∨ (b : ZMod 5) * 2 = -1) ∨
    ((b : ZMod 5) = 1 ∨ (b : ZMod 5) = -1)
  have h0 : (b : ZMod 5) ≠ 0 := fun hz ↦
    (show (0 : ZMod 5) ≠ 1 by decide) (by simpa [hz] using b.val_inv)
  generalize (b : ZMod 5) = x at h0 ⊢
  fin_cases x
  · exact (h0 rfl).elim
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (Or.inr (by decide : (2 : ZMod 5) * 2 = -1))
  · exact Or.inl (Or.inl (by decide : (3 : ZMod 5) * 2 = 1))
  · exact Or.inr (Or.inr (by decide : (4 : ZMod 5) = -1))

/-- For every $m \ge 1$, `ESL_m(𝔽_4) ◁ GL_m(𝔽_4)` with index $3$. -/
theorem index_extendedSpecialLinearGroup_galoisField_2_2 {m : ℕ} (hm : 1 ≤ m) :
    (extendedSpecialLinearGroup (Fin m) (GaloisField 2 2)).Normal ∧
    (extendedSpecialLinearGroup (Fin m) (GaloisField 2 2)).index = 3 := by
  refine ⟨extendedSpecialLinearGroup_normal, ?_⟩
  rw [extendedSpecialLinearGroup_eq_comap_det,
    Subgroup.index_comap_of_surjective (pmOneUnitsSubgroup (GaloisField 2 2))
      (gl_det_surjective hm)]
  have h1eq : (-1 : GaloisField 2 2) = 1 := by
    have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
    linear_combination -h2
  have hbot : pmOneUnitsSubgroup (GaloisField 2 2) = ⊥ := by
    rw [eq_bot_iff]; intro u hu; rw [Subgroup.mem_bot]
    exact Units.ext (hu.elim id fun hm1 ↦ hm1.trans h1eq)
  rw [hbot, Subgroup.index_bot, Nat.card_units, GaloisField.card 2 2 (by decide)]; norm_num

end DetIndexSpecialCases

/-! ### 8. The Five Commutative Diagrams of Section 1 -/

section CommutativeDiagrams

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- Universal square commutativity of Section 1: $\psi \circ \phi = \xi \circ \rho$. -/
theorem peslMk_comp_slToESL {R : Type*} [CommRing R] :
    (peslMk (n := n) (R := R)).comp (slToESL (n := n) (R := R)) =
      (pslToPESL (n := n) (R := R)).comp
        (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup n R))) := by
  ext s
  change peslMk (slToESL s) = pslToPESL (s : ProjectiveSpecialLinearGroup n R)
  rw [pslToPESL_mk]

/-- Commutative diagram for $n = 2$ over $\mathbb{Z}$: injective $\phi, \xi$, surjective
$\alpha, \psi$, and `ker ψ = Z(ESL_2(ℤ)) = ⟨-I⟩`. -/
theorem diagram_fin2_int :
    (peslMk (n := Fin 2) (R := ℤ)).comp slToESL =
      (pslToPESL (n := Fin 2) (R := ℤ)).comp
        (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ))) ∧
    Function.Injective (slToESL (n := Fin 2) (R := ℤ)) ∧
    Function.Surjective
      (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ))) ∧
    Function.Surjective (peslMk (n := Fin 2) (R := ℤ)) ∧
    Function.Injective (pslToPESL (n := Fin 2) (R := ℤ)) ∧
    (peslMk (n := Fin 2) (R := ℤ)).ker = Subgroup.zpowers negOneESL := by
  refine ⟨peslMk_comp_slToESL, slToESL_injective, QuotientGroup.mk'_surjective _,
    peslMk_surjective, pslToPESL_injective, ?_⟩
  rw [ker_peslMk]
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.zpowers_le.mpr negOneESL_mem_center)
  rcases (mem_center_esl_iff_scalar (by decide) g).mp hg with ⟨a, ha1 | ham1, hval⟩
  · rw [Fintype.card_fin] at ha1
    rcases mul_eq_zero.mp (by linear_combination ha1 : (a - 1) * (a + 1) = 0) with h | h
    · exact esl_mem_zpowers_negOne_of_diagonal_pm_one hval (Or.inl (by omega))
    · exact esl_mem_zpowers_negOne_of_diagonal_pm_one hval (Or.inr (by omega))
  · rw [Fintype.card_fin] at ham1; have := sq_nonneg a; omega

/-- Commutative diagram for $n = 2k$ over $\mathbb{F}_q$ under the parity condition: bijective
bottom arrow $\xi : \mathrm{PSL}_{2k}(\mathbb{F}_q) \xrightarrow{\sim}
\mathrm{PESL}_{2k}(\mathbb{F}_q)$. -/
theorem diagram_even_galoisField {p m k : ℕ} [Fact p.Prime] (hm : m ≠ 0)
    (hcond : (-1 : ℤ) ^ ((p ^ m - 1) / Nat.gcd (p ^ m - 1) (2 * k)) = 1) :
    (peslMk (n := Fin (2 * k)) (R := GaloisField p m)).comp slToESL =
      (pslToPESL (n := Fin (2 * k)) (R := GaloisField p m)).comp
        (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin (2 * k))
          (GaloisField p m)))) ∧
    Function.Injective (slToESL (n := Fin (2 * k)) (R := GaloisField p m)) ∧
    Function.Surjective (peslMk (n := Fin (2 * k)) (R := GaloisField p m)) ∧
    Function.Bijective (pslToPESL (n := Fin (2 * k)) (R := GaloisField p m)) :=
  ⟨peslMk_comp_slToESL, slToESL_injective, peslMk_surjective, pslToPESL_injective,
    pslToPESL_surjective_of_exists_pow_neg_one (by
      rw [Fintype.card_fin]
      exact (exists_pow_two_mul_eq_neg_one_galoisField_iff hm
        (prime_ne_two_of_neg_one_pow_div_gcd_eq_one hm hcond)).mpr
        ((neg_one_pow_eq_one_iff_even (by decide)).mp hcond))⟩
/-- Commutative diagram for $n = 2k$, $p \equiv 3 \pmod 4$: injective
$\xi : \mathrm{PSL}_{2k}(\mathbb{F}_p) \hookrightarrow \mathrm{PESL}_{2k}(\mathbb{F}_p)$ whose
image is normal of index $2$. -/
theorem diagram_even_zmod_mod_four_eq_three {p k : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (hk : 1 ≤ k) :
    (peslMk (n := Fin (2 * k)) (R := ZMod p)).comp slToESL =
      (pslToPESL (n := Fin (2 * k)) (R := ZMod p)).comp
        (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin (2 * k)) (ZMod p)))) ∧
    Function.Injective (slToESL (n := Fin (2 * k)) (R := ZMod p)) ∧
    Function.Surjective (peslMk (n := Fin (2 * k)) (R := ZMod p)) ∧
    Function.Injective (pslToPESL (n := Fin (2 * k)) (R := ZMod p)) ∧
    (pslToPESL (n := Fin (2 * k)) (R := ZMod p)).range.Normal ∧
    (pslToPESL (n := Fin (2 * k)) (R := ZMod p)).range.index = 2 := by
  rcases pesl_even_zmod_of_mod_four_eq_three hp hk with ⟨_, hnorm, hidx⟩
  exact ⟨peslMk_comp_slToESL, slToESL_injective, peslMk_surjective, pslToPESL_injective,
    hnorm, hidx⟩
/-- Commutative diagram for odd dimension $n = 2k + 1$ over $\mathbb{Z}$: retraction
$\mathfrak{C} \circ \phi = \mathrm{id}$, bijective left projection $\rho$, and bijective bottom
arrow $\xi$. -/
theorem diagram_odd_int (hodd : Odd (Fintype.card n)) :
    (peslMk (n := n) (R := ℤ)).comp slToESL =
      (pslToPESL (n := n) (R := ℤ)).comp
        (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup n ℤ))) ∧
    (eslToSLRetractOfOdd hodd).comp (slToESL (n := n) (R := ℤ)) = MonoidHom.id _ ∧
    Function.Bijective (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup n ℤ))) ∧
    Function.Bijective (pslToPESL (n := n) (R := ℤ)) := by
  refine ⟨peslMk_comp_slToESL, by ext s i j; simp,
    ⟨(MonoidHom.ker_eq_bot_iff _).mp
      ((QuotientGroup.ker_mk' _).trans (center_sl_int_eq_bot_of_odd hodd)),
     QuotientGroup.mk'_surjective _⟩, pslToPESL_injective, fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := peslMk_surjective q
  rcases eslVal_det_eq_one_or_neg_one g with hg1 | hgm1
  · obtain ⟨s, rfl⟩ := exists_slToESL_of_det_eq_one hg1
    exact ⟨(s : ProjectiveSpecialLinearGroup n ℤ), pslToPESL_mk s⟩
  · obtain ⟨s, hs⟩ := exists_slToESL_of_det_eq_one (by
      rw [eslVal_mul, Matrix.det_mul, hgm1, eslVal_negOneESL, Matrix.det_neg, Matrix.det_one,
        mul_one, hodd.neg_one_pow]; ring : (eslVal (g * negOneESL)).det = 1)
    refine ⟨(s : ProjectiveSpecialLinearGroup n ℤ), ?_⟩
    rw [pslToPESL_mk, hs, map_mul, (show peslMk (negOneESL (n := n) (R := ℤ)) = 1 from by
        rw [← MonoidHom.mem_ker, ker_peslMk]; exact negOneESL_mem_center), mul_one]
/-- Commutative diagram for $n = 2$, $p \equiv 1 \pmod 4$: bijective bottom arrow
$\xi : \mathrm{PSL}_2(\mathbb{F}_p) \xrightarrow{\sim} \mathrm{PESL}_2(\mathbb{F}_p)$. -/
theorem diagram_fin2_zmod_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (peslMk (n := Fin 2) (R := ZMod p)).comp slToESL =
      (pslToPESL (n := Fin 2) (R := ZMod p)).comp
        (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)))) ∧
    Function.Injective (slToESL (n := Fin 2) (R := ZMod p)) ∧
    Function.Surjective (peslMk (n := Fin 2) (R := ZMod p)) ∧
    Function.Bijective (pslToPESL (n := Fin 2) (R := ZMod p)) :=
  ⟨peslMk_comp_slToESL, slToESL_injective, peslMk_surjective, pslToPESL_injective,
    pslToPESL_surjective_of_exists_pow_neg_one (by
      rcases (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega) : IsSquare (-1 : ZMod p)) with ⟨a, ha⟩
      exact ⟨a, by simpa [sq] using ha.symm⟩)⟩
end CommutativeDiagrams
end Papers.arxiv_2608_12643
